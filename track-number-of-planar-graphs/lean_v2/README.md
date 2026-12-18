# Lean certificate for the track number upper bounds

[Track Layouts of 2-Trees, 3-Trees and Planar Graphs](../tex_v2/planar-tracks-v2.pdf) · [Verification report](REPORT.md) · [Main proof](Track180/Main.lean)

## Theorem

**Every 2-tree admits a 12-track layout, every 3-tree a 96-track layout
and every planar 3-tree a 20-track layout. Every planar graph admits a
180-track layout.** These are Theorem 1 (`thm:upper`) and Corollary 1
(`cor:planar`) of the [paper](../tex_v2/planar-tracks-v2.tex).

All graphs are finite and simple. The planar bound includes disconnected
graphs, isolated vertices and the empty graph. Planarity is defined by
rotation systems. The equivalence with plane drawings and the paper's
lower bounds are outside this certificate.

```lean
import Track180
open Planar Track180

example : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (KTree G 2 → Nonempty (TrackLayout G 12)) ∧
    (KTree G 3 → Nonempty (TrackLayout G 96)) ∧
    (PlanarThreeTree G → Nonempty (TrackLayout G 20)) ∧
    (IsPlanar G → Nonempty (TrackLayout G 180)) :=
  @Track180.upper_bounds
```

[Track180.ktree_tracks](Track180/Bounds.lean) proves the recurrence
following Theorem 1 for every positive `k`. [Check.lean](Check.lean)
also checks the six clique classes for 2-trees, the 42 classes for
3-trees and the 4,224-track bound for 4-trees.

## Build and check

Install [Elan](https://github.com/leanprover/elan), Git and Bash 4 or newer.
Run these commands from this directory. The first run needs network
access for the toolchain, dependencies and compiled Mathlib files.

```sh
./get-cache.sh
lake build
lake env lean Check.lean
```

[The cache script](get-cache.sh) fetches the imported Mathlib modules and
their dependencies. Run it again if the imports change. The
[toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean
4.19.0 and Mathlib v4.19.0. All project sources are included here.

## Expected output

All three commands should exit successfully. To make warnings fail the
build, run `lake --wfail build`. [Check.lean](Check.lean) audits every
theorem in the imported project modules, including private helpers.
It rejects any axiom other than `propext`, `Classical.choice` and
`Quot.sound`. Look for these lines in the output.

```text
'Track180.upper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Track180.planar_tracks' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked axiom dependencies of 1306 theorem declarations
```

## Proof guide

[TrackLayout](Track180/Basic.lean) assigns each vertex a track in `Fin t`.
One linear order induces the order on each track. Adjacent vertices have
different tracks. For edges `ab` and `cd` between the same two tracks,
`a < c` and `d < b` cannot both hold. Empty tracks are allowed.

[KTree](Track180/Extend.lean) uses insertion into a clique.
[PlanarThreeTree](Track180/Stacked.lean) uses insertion into a bounded
triangular face. Only the 180-track bound uses the [Planar](Planar/)
library. Its predicate [Planar.IsPlanar](Planar/Rotation.lean) requires a
rotation system satisfying Euler's formula in every component with an edge.

| Step | Lean source |
| --- | --- |
| Colour the tree of words and order each colour class | [Words](Track180/Words.lean) |
| Combine bag layouts and order the new clique classes | [Product](Track180/Product.lean), [Pairs](Track180/Pairs.lean), [Cliques](Track180/Cliques.lean) |
| Start with trees and iterate the construction for k-trees | [Forest](Track180/Forest.lean), [Extend](Track180/Extend.lean), [Bounds](Track180/Bounds.lean) |
| Combine five local tracks with four word colours | [Nice](Track180/Nice.lean), [Host](Track180/Host.lean) |
| Place the vertices of a planar 3-tree by face insertion | [Reserve](Track180/Reserve.lean), [Stacked](Track180/Stacked.lean) |
| Partition a triangulation into tripods and lay out the quotient | [Disk](Track180/Disk.lean), [Few](Track180/Few.lean), [Main](Track180/Main.lean) |
| Lift the 20-track layout to 180 tracks and combine components | [Width](Track180/Width.lean), [Lift](Track180/Lift.lean), [Reduction](Track180/Reduction.lean) |

The [verification report](REPORT.md#machine-checked-claims) relates each
step to the paper and explains the direct insertion argument.

## Optional resource limits on Linux

The Python 3 helper runs the same commands with resource limits.

```sh
python3 limited.py cache  # first build or new imports
python3 limited.py build
python3 limited.py check
```

[limited.py](limited.py) sets one Lean and Rayon thread, uses at most two
available CPUs and lowers the scheduling priority. It samples aggregate
resident memory every 0.1 seconds and stops the process group above 5 GiB.
Use `--mib 4096` to change the threshold. Short spikes can exceed the
limit and shared pages can be counted more than once.
