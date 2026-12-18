# AI Papers on Linear Graph Layouts

This repository collects AI-assisted results on
[Open Problems in Linear Graph Layouts](https://spupyrev.github.io/layoutproblems.html),
together with formal proofs in Lean 4.

| Paper | Manuscript | Formal proof | Code |
| --- | --- | --- | --- |
| [Track Layouts of 2-Trees, 3-Trees and Planar Graphs](#track-layouts-of-2-trees-3-trees-and-planar-graphs) | [PDF](track-number-of-planar-graphs/tex_v2/planar-tracks-v2.pdf) | [Lean 4](track-number-of-planar-graphs/lean_v2/) | — |
| [Planar Graphs Have Track Number at Most 180](#planar-graphs-have-track-number-at-most-180) | [PDF](track-number-of-planar-graphs/tex/planar-tracks.pdf) | [Lean 4](track-number-of-planar-graphs/lean/) | — |
| [Some Planar 3-Trees Require Five Queues](#some-planar-3-trees-require-five-queues) | [PDF](queue-number-of-planar-3-trees/tex/planar_3trees_5queues.pdf) | [Lean 4](queue-number-of-planar-3-trees/lean/) | — |
| [Tripod Reordering: A 33-Queue Layout of Planar Graphs](#tripod-reordering-a-33-queue-layout-of-planar-graphs) | [arXiv](https://arxiv.org/abs/2611.14817v1) | [Lean 4](queue-layout-of-planar-graphs/lean/) | [BOB](https://github.com/spupyrev/bob#combinatorial-layouts) |

## History

- **2026-12-18** — Added [v2 of the track paper](#track-layouts-of-2-trees-3-trees-and-planar-graphs) with new bounds for 2-trees, 3-trees and planar 3-trees.
- **2026-12-17** — Added the [180-track paper](#planar-graphs-have-track-number-at-most-180) and its [Lean proof](track-number-of-planar-graphs/lean/).
- **2026-12-17** — Added the [Lean proof of the 33-queue bound](queue-layout-of-planar-graphs/lean/).
- **2026-12-02** — Added the [planar 3-trees paper](#some-planar-3-trees-require-five-queues) and its Lean proof.
- **2026-11-12** — Added [Tripod Reordering](#tripod-reordering-a-33-queue-layout-of-planar-graphs) paper.

## Research papers

### Track Layouts of 2-Trees, 3-Trees and Planar Graphs

  The paper bounds the maximum track number of 2-trees between 8 and 12,
  of 3-trees between 14 and 96, and of planar 3-trees between 10 and 20.
  The 20-track bound gives a second proof of the [180-track bound for planar graphs](#planar-graphs-have-track-number-at-most-180).
  The [Lean proof](track-number-of-planar-graphs/lean_v2/Track180/Main.lean#L115)
  verifies all four upper bounds.

  GPT-6.3-Astra discovered the proof and prepared the Lean formalization.
  The author restructured and simplified the argument and improved its presentation.

### Planar Graphs Have Track Number at Most 180

  The original paper improves the upper bound on the [track number of planar graphs](https://spupyrev.github.io/layoutproblems.html#track-number-of-planar-graphs)
  from [216](https://arxiv.org/abs/2612.26600v1) to 180. The proof partitions
  a plane triangulation into vertical paths and gives the quotient graph a
  60-track layout. Pairing each vertex’s quotient track with its breadth-first
  search depth modulo three yields a 180-track layout.
  The [Lean proof](track-number-of-planar-graphs/lean/Track180/Main.lean#L98)
  verifies the bound for all finite simple planar graphs.

  GPT-6.3-Astra discovered the proof and prepared the Lean formalization.
  The author restructured and simplified the argument and improved its presentation.

### Some Planar 3-Trees Require Five Queues

  [Alam et al.](https://doi.org/10.1007/s00453-020-00697-4) showed that five queues
  suffice for every planar 3-tree and that some require at least four. This paper
  proves that some require all five, settling the [queue number of planar 3-trees](https://spupyrev.github.io/layoutproblems.html#queue-number-of-planar-3-trees).
  The [Lean certificate](queue-number-of-planar-3-trees/lean/REPORT.md) proves the lower bound
  by showing that some finite stacked triangulation has no four-queue layout.

  GPT-6.2-Astra discovered the proof, which initially relied in part on computational
  checks of gadgets. Sergey Pupyrev restructured and simplified the argument.
  ChatGPT Codex (Sol/Astra) and Claude Code (Opus/Fable) helped with proof checking,
  editing, and Lean verification.

### Tripod Reordering: A 33-Queue Layout of Planar Graphs

  The paper identifies a gap in an earlier argument for a [42-queue bound](https://doi.org/10.1007/s00453-022-01037-4).
  A new ordering of the vertices in each tripod gives layouts with at most
  33 queues for [planar graphs](https://spupyrev.github.io/layoutproblems.html#queue-number-of-planar-graphs)
  and 22 for [bipartite planar graphs](https://spupyrev.github.io/layoutproblems.html#queue-number-of-bipartite-planar-graphs).
  Both exact bounds remain open.
  The [Lean proof of the 33-queue bound](queue-layout-of-planar-graphs/lean/Q33/Main.lean#L51)
  uses combinatorial planarity.

  The author developed the proof strategy and main ideas. He used ChatGPT Codex
  (Sol/Astra) and Claude Code (Opus/Fable) to help check the arguments, edit the
  manuscript, and implement the algorithm.

