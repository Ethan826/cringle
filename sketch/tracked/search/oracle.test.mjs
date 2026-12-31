// The oracle and the library agree on the shapes of F53 to F56 and of rule 10.
// Some are larger than the exhaustive search reaches, and each search has to be
// able to express them.
import assert from "node:assert/strict";
import { test } from "node:test";
import { actual, logOf, modes } from "./actual.mjs";
import { problemsIn } from "./invariants.mjs";
import { expected } from "./oracle.mjs";
import { closed, numbered } from "./programs.mjs";

const leaf = type => ({ type });
const recovered = body => ({ type: "recover", body, next: leaf("ret") });
const caught = body => ({ type: "catch", body, next: leaf("ret") });
const seq = (first, second) => ({ type: "seq", first, second });
const last = (body, after) => ({ type: "last", body, last: after });
const ensuring = (body, cleanup) => ({ type: "ensuring", body, cleanup });

const agree = async body => {
  const program = numbered(closed(body));
  const { steps } = expected(program, 0);
  for (const mode of modes)
    for (let abortAt = 0; abortAt <= steps; abortAt++) {
      const want = expected(program, abortAt, mode === "rejecting");
      const run = await actual(program, abortAt, mode);
      const { events, primary, errors } = run;
      const got = { log: logOf(events), primary, errors, steps: run.steps };
      assert.deepEqual(got, want, `${mode}, abort at ${abortAt}`);
      assert.deepEqual(problemsIn(run), [], `${mode}, abort at ${abortAt}`);
    }
};

for (const tag of ["unread", "changes"]) {
  test(`F53: two tags throw while a program closes, ${tag}`, () =>
    agree(
      recovered(last(leaf(tag), recovered(ensuring(leaf(tag), leaf("io"))))),
    ));
  test(`F54: a tag throws an error that was caught before, ${tag}`, () =>
    agree(
      ensuring(
        leaf("stop"),
        seq(
          caught(recovered(leaf(tag))),
          recovered(ensuring(leaf(tag), leaf("raise"))),
        ),
      ),
    ));
  // The tag throws in the plain finally of a closing program, so its error is
  // listed at once. The same error is settled in one, and on its way in the other.
  const closing = body => recovered(last(leaf("stop"), body));
  const failing = recovered(ensuring(leaf(tag), leaf("raise")));
  const settled = seq(caught(recovered(leaf(tag))), closing(failing));
  const onItsWay = last(recovered(leaf(tag)), closing(recovered(leaf(tag))));
  test(`F56: a tag throws an old error in a closing finally, ${tag}`, async () => {
    await agree(ensuring(leaf("stop"), settled));
    await agree(ensuring(leaf("stop"), onItsWay));
  });
  test(`F55: a catch inside the recovery, ${tag}`, () =>
    agree(recovered(caught(leaf(tag)))));
}

const ask = of => ({ type: "ask", of });
const handle = (of, clause, body) => ({ type: "handle", of, clause, body });
const io = leaf("io");
const both = seq(ask(0), ask(1));
// Two operations with one key. The handler around every program is for 0.
const shapes = {
  "both handlers, in one order": handle(0, io, handle(1, io, both)),
  "both handlers, in the other": handle(1, io, handle(0, io, both)),
  "the handler of the other between": handle(1, io, handle(0, io, ask(1))),
  "nobody answers, inside a catch": caught(handle(0, io, ask(1))),
  "nobody answers, inside a recovery": recovered(ask(1)),
  "nobody answers, with cleanup": ensuring(ask(1), io),
  "a clause asks the other": handle(1, io, handle(0, ask(1), ask(0))),
  "a clause asks, and nobody answers": caught(handle(0, ask(1), ask(0))),
  "cleanup asks, and nobody answers": ensuring(io, ask(1)),
  "cleanup asks inside a catch": ensuring(io, caught(ask(1))),
  "cleanup asks after a stop": ensuring(leaf("stop"), seq(caught(ask(1)), io)),
  "a closing finally asks outward": last(leaf("stop"), handle(0, io, ask(1))),
  "a closing finally has the handler": last(
    leaf("stop"),
    handle(1, io, ask(1)),
  ),
  "the run cancels itself and asks": seq(leaf("halt"), caught(ask(1))),
};
for (const [name, body] of Object.entries(shapes))
  test(`rule 10: ${name}`, () => agree(body));

const asking = body => ({ type: "asking", body });
// A plain finally that asks after an exit is refused (rule 2). The request is
// not the body going on, so no invariant may object.
for (const [name, body] of Object.entries({
  "a step": io,
  "a throw": leaf("throw"),
  "a stop": leaf("stop"),
  "a resource": { type: "acquire", how: "works" },
  "a stop in ensuring": ensuring(leaf("stop"), io),
}))
  test(`rule 2: a plain finally asks after ${name}`, () => agree(asking(body)));
