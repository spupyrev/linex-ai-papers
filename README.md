# AI Papers on Linear Graph Layouts

This repository collects AI-assisted results on questions from
[Open Problems in Linear Graph Layouts](https://spupyrev.github.io/layoutproblems.html).
For background, see the [survey of known bounds on stack and queue numbers](https://spupyrev.github.io/linearlayouts.html).

| Paper | PDF | Formal proof | Code |
| --- | --- | --- | --- |
| [Some Planar 3-Trees Require Five Queues](#some-planar-3-trees-require-five-queues) | [PDF](queue-number-of-planar-3-trees/tex/planar_3trees_5queues.pdf) | [Lean 4](queue-number-of-planar-3-trees/lean/) | — |

## Research papers

### Some Planar 3-Trees Require Five Queues

  [Alam et al.](https://doi.org/10.1007/s00453-020-00697-4) showed that five queues
  suffice for every planar 3-tree and that some require at least four. This paper
  proves that some require all five, settling the [queue number of planar 3-trees](https://spupyrev.github.io/layoutproblems.html#queue-number-of-planar-3-trees).
  The [Lean formalization](queue-number-of-planar-3-trees/lean/REPORT.md) establishes the lower bound.

  GPT-6.2-Astra discovered the proof, which initially relied in part on computational
  checks of gadgets. Sergey Pupyrev restructured and simplified the argument.
  ChatGPT Codex (Sol/Astra) and Claude Code (Opus/Fable) helped with proof checking,
  editing, and Lean verification.
