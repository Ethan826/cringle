// Checks that .claude/skills holds exactly the files its VENDORED.json lists,
// byte for byte, and that Codex reads the same copies through .agents/skills.
// It cannot tell whether the manifest matches the release it names.
import { createHash } from 'node:crypto'
import { lstatSync, readdirSync, readFileSync, readlinkSync } from 'node:fs'
import { join, relative, sep } from 'node:path'
import { fileURLToPath } from 'node:url'

const manifestName = 'VENDORED.json'
const codexTarget = '../.claude/skills'

const digest = (path) =>
  createHash('sha256').update(readFileSync(path)).digest('hex')

/** Every entry below a directory that is not itself a directory. */
const filesUnder = (base) =>
  readdirSync(base, { recursive: true, withFileTypes: true })
    .filter((entry) => !entry.isDirectory())
    .map((entry) => ({
      path: relative(base, join(entry.parentPath, entry.name))
        .split(sep)
        .join('/'),
      regular: entry.isFile(),
    }))
    .filter(({ path }) => path !== manifestName)

const linkProblems = (root) => {
  const link = join(root, '.agents', 'skills')
  const stat = lstatSync(link, { throwIfNoEntry: false })
  return stat?.isSymbolicLink() && readlinkSync(link) === codexTarget
    ? []
    : [`.agents/skills must link to ${codexTarget}`]
}

/** Returns the number of listed files and every problem found. */
export const inspectSkills = (root) => {
  const base = join(root, '.claude', 'skills')
  const { files } = JSON.parse(readFileSync(join(base, manifestName), 'utf8'))
  const listed = Object.keys(files)
  const present = filesUnder(base)
  const paths = new Set(present.map(({ path }) => path))
  const problems = [
    ...linkProblems(root),
    ...(listed.length === 0 ? ['the manifest lists no files'] : []),
    ...listed
      .filter((path) => !paths.has(path))
      .map((path) => `missing: ${path}`),
    ...present.flatMap(({ path, regular }) => {
      if (!regular) return [`not a regular file: ${path}`]
      if (!Object.hasOwn(files, path)) return [`not in the manifest: ${path}`]
      return digest(join(base, path)) === files[path]
        ? []
        : [`changed: ${path}`]
    }),
  ]
  return { count: listed.length, problems }
}

if (import.meta.main) {
  const root = fileURLToPath(new URL('..', import.meta.url))
  const { count, problems } = inspectSkills(root)
  problems.forEach((problem) => console.error(`skills: FAIL: ${problem}`))
  if (problems.length > 0) process.exitCode = 1
  else console.log(`skills: ${count} files match ${manifestName}`)
}
