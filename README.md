# AI Papers on Linear Graph Layouts

This repository collects AI-assisted results on questions from
[Open Problems in Linear Graph Layouts](https://spupyrev.github.io/layoutproblems.html).
For background, see the [survey of known bounds on stack and queue numbers](https://spupyrev.github.io/linearlayouts.html).

| Paper | PDF | Formal proof | Code |
| --- | --- | --- | --- |
| [Some Planar 3-Trees Require Five Queues](#some-planar-3-trees-require-five-queues) | [PDF](queue-number-of-planar-3-trees/tex/planar_3trees_5queues.pdf) | [Lean 4](queue-number-of-planar-3-trees/lean/) | — |
| [Tripod Reordering: A 33-Queue Layout of Planar Graphs](#tripod-reordering-a-33-queue-layout-of-planar-graphs) | [arXiv](https://arxiv.org/abs/2611.14817v1) | — | [BOB](https://github.com/spupyrev/bob#combinatorial-layouts) |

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

### Tripod Reordering: A 33-Queue Layout of Planar Graphs

  The paper identifies a gap in an earlier argument for a 42-queue bound.
  A new ordering of the vertices in each tripod gives layouts with at most
  33 queues for [planar graphs](https://spupyrev.github.io/layoutproblems.html#queue-number-of-planar-graphs)
  and 22 for [bipartite planar graphs](https://spupyrev.github.io/layoutproblems.html#queue-number-of-bipartite-planar-graphs).
  Both exact bounds remain open.

  The author developed the proof strategy and main ideas. He used ChatGPT Codex
  (Sol/Astra) and Claude Code (Opus/Fable) to help check the arguments, edit the
  manuscript, and implement the algorithm.
