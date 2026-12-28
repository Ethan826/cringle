# Cringle

Cringle is research toward a small functional programming library for
TypeScript. It would have `Option` and `Result`, generator `do` notation
and typed effects, without a fiber runtime. There is no package to install
and no public API.

Start with [the vision](VISION.md), then [the handoff](HANDOFF.md).

| Folder | Contents |
| --- | --- |
| [sketch](sketch/do/README.md) | `Option`, `Result`, generator blocks and handlers for one module |
| [research/laws](research/laws/README.md) | Lean models of sequencing, widening and handlers |
| [research/tinyeffect](research/tinyeffect/README.md) | Tests of the closest existing library |
| [research/prior-art.md](research/prior-art.md) | A survey of related libraries |

[AGENTS.md](AGENTS.md) has the commands and the rules for agents.

Cringle is available under the [MIT License](LICENSE).
