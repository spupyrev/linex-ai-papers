# Lean certificate for the five-queue lower bound

[Some Planar 3-Trees Require Five Queues](../tex/planar_3trees_5queues.pdf) · [Verification report](REPORT.md) · [Main proof](Five/Main.lean)

## Theorem

**Some finite stacked triangulation has no four-queue layout.** The proof
is existential and gives no explicit graph or size bound. The identification
of stacked triangulations with planar 3-trees and the known upper bound of
five are separate results.

```lean
import Five
open QueueProof QueueProof.Stacking

example :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph (Corner V)),
      Stacked H ∧ ¬ Nonempty (QueueLayout H 4) :=
  planar_five_lower_bound
```

The [second proof](Five/UltraMain.lean) establishes the same statement
using an ultrafilter in place of König’s lemma. The audit checks that each
proof uses its own compactness argument.

## Build and check

Install [Elan](https://github.com/leanprover/elan), Git, and Bash 4 or newer.
Run these commands from this `lean/` directory. The first run needs network
access for the toolchain, dependencies, and compiled Mathlib files.

```sh
./get-cache.sh
lake build
lake env lean Check.lean
```

[The cache script](get-cache.sh) builds Mathlib’s cache reader and fetches
only the imported modules and their dependencies. Run it again if the imports
change. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json)
pin Lean 4.19.0 and Mathlib v4.19.0.

## Expected output

All three commands should exit successfully. [Check.lean](Check.lean) checks
the statement above and audits every theorem in the imported project modules,
including private helpers. It rejects any axiom other than `propext`,
`Classical.choice`, and `Quot.sound`. Look for these lines in the output.

```text
'planar_five_lower_bound_ultra' depends on axioms: [propext, Classical.choice, Quot.sound]
'planar_five_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked axiom dependencies of 1246 theorem declarations
```

## Proof guide

[QueueLayout](QueueProof/Defs.lean) assigns each edge to a queue in
`Fin k` and orders the vertices. Reversing an edge preserves its queue.
If `a < c < d < b`, edges `ab` and `cd` must belong to different queues.

[Stacked](QueueProof/Stacking.lean) starts with a triangle. Each insertion
joins a new vertex to the three corners of an available face and replaces
that face with three new ones. The final graph must use every inserted
vertex and exactly the edges created by this construction.

| Step | Lean source |
| --- | --- |
| Exclude five pairwise nested edges in a four-queue layout | [Obstruction](QueueProof/Obstruction.lean) |
| Construct finite stacked triangulations and bound the chains of nested classes | [Realization](Five/Realization.lean), [ChainBound](Five/ChainBound.lean) |
| Pass to an ordered expansion by either compactness argument | [König](Five/KonigLimit.lean), [Ultrafilter](Five/UltraLimit.lean), [Transfer](Five/Transfer.lean) |
| Derive a contradiction and discharge the four-queue assumption | [Conclusion](Five/Conclusion.lean), [Finish](Five/Finish.lean) |

To build just one proof, run `lake build Five.Main` or `lake build Five.UltraMain`.
The full audit imports [Five](Five.lean), including the
[supplementary results](REPORT.md#supplementary-results).
See [SIMPLIFY.md](SIMPLIFY.md) for shorter arguments and tight examples.

This project is distributed under the [MIT license](LICENSE).
