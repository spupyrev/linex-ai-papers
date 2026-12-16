# AI Papers on Linear Graph Layouts

This repository collects AI-generated and AI-assisted results on questions from
[Open Problems in Linear Graph Layouts](https://spupyrev.github.io/layoutproblems.html).
For background, see the [survey of known bounds on stack and queue numbers](https://spupyrev.github.io/linearlayouts.html).

## Research papers

| Paper | PDF | LaTeX source | Formal proof |
| --- | --- | --- | --- |
| Some Planar 3-Trees Require Five Queues | [PDF](queue-number-of-planar-3-trees/tex/planar_3trees_5queues.pdf) | [tex](queue-number-of-planar-3-trees/tex/planar_3trees_5queues.tex) · [bib](queue-number-of-planar-3-trees/tex/refs.bib) | [Lean 4](queue-number-of-planar-3-trees/lean/) |

[Alam et al.](https://doi.org/10.1007/s00453-020-00697-4) showed that every
planar 3-tree admits a five-queue layout and some require at least four. This paper closes the gap by proving that some require
all five, settling the [queue number of planar 3-trees](https://spupyrev.github.io/layoutproblems.html#queue-number-of-planar-3-trees).
The [Lean formalization](queue-number-of-planar-3-trees/lean/REPORT.md) establishes
the lower bound.

The proof was discovered by GPT-6.2-Astra. The original
(lengthy) argument was partially based on computational verification of certain
gadgets. The author then restructured the proof, simplified arguments, and improved the presentation.
Various AI tools, including
ChatGPT Codex (Sol/Astra) and Claude Code (Opus/Fable), were used extensively for
checking proof arguments, editing the manuscript, and Lean verification.
