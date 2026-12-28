// Every runtime test of the sketch. `bun run check` runs it on Bun and Node.
import "./checks.mjs";
import "./widening.mjs";
import "./laws.mjs";
import "./price.mjs";
await import("./async.mjs");
await import("./cancellation.mjs");
await import("./scopes.mjs");
await import("./properties.mjs");
import "./closing.mjs";
