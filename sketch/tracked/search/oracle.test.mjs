// The oracle and the library agree on the shapes of F53 to F56. These programs
// are larger than the exhaustive search reaches, and each search has to be able
// to express them.
import assert from "node:assert/strict";
import { test } from "node:test";
import { actual, logOf, modes } from "./actual.mjs";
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
