# Lean certificate for the 180-track upper bound

[Planar Graphs Have Track Number at Most 180](../tex/planar-tracks.pdf) · [Verification report](REPORT.md) · [Main proof](Track180/Main.lean)

## Theorem

**Every finite simple planar graph has a layout with at most 180
tracks.** This is Theorem 1 (`thm:main`) of the
[paper](../tex/planar-tracks.tex). The bound includes disconnected graphs,
isolated vertices and the empty graph. As in the 33-queue certificate,
planarity is defined by rotation systems. The equivalence with plane
drawings is outside the formalization.

```lean
import Track180
open Q33 Track180

example : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Planar G → Nonempty (TrackLayout G 180) :=
  Track180.planar_tracks
```

[Track180.vertical_quotient](Track180/Main.lean) proves the intermediate
result for any designated outer dart: a plane triangulation has a
partition into vertical paths (`lem:partition`) whose quotient admits a
60-track layout (`lem:quotient`). [Check.lean](Check.lean) spells out what it
means for each part to be a vertical path and checks the general lift
from `k` quotient tracks to `3 * k` tracks.

## Build and check

Install [Elan](https://github.com/leanprover/elan), Git and Bash 4 or newer.
Run these commands from this `lean/` directory. The first run needs network
access for the toolchain, dependencies and compiled Mathlib files.

```sh
./get-cache.sh
lake build
lake env lean Check.lean
```

[The cache script](get-cache.sh) fetches the imported Mathlib modules and
their dependencies. Run it again if the imports change. The
[toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean
4.19.0 and Mathlib v4.19.0.

## Expected output

All three commands should exit successfully. To make warnings fail the
build, run `lake --wfail build`. [Check.lean](Check.lean) audits every
theorem in the imported project modules, including private helpers.
It rejects any axiom other than `propext`, `Classical.choice` and
`Quot.sound`. Look for these lines in the output.

```text
'Track180.planar_tracks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Track180.vertical_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked axiom dependencies of 2127 theorem declarations
```

## Proof guide

[TrackLayout](Track180/Basic.lean) assigns each vertex a track in `Fin k`.
One linear order induces the order on each track. Adjacent vertices have
different tracks. For edges `ab` and `cd` between the same two tracks,
`a < c` and `d < b` cannot both hold. Empty tracks are allowed.

[Planar](Q33/Planar.lean) requires a cyclic order of outgoing darts at each
vertex. Reversing each dart and taking the next dart at its new origin
defines a permutation whose orbits are faces. Each component with an edge
must satisfy `|V| + |F| = |E| + 2`.

| Step | Lean source |
| --- | --- |
| Choose the vertical paths and control their contacts with the preceding level | [Route](Track180/Route.lean), [Three](Track180/Three.lean), [Few](Track180/Few.lean) |
| Reserve positions for tripods and order the attachment triangles | [Local](Track180/Local.lean), [Nice](Track180/Nice.lean), [Reserve](Track180/Reserve.lean) |
| Extract the paths and wrap their quotient into 60 tracks | [Paths](Track180/Paths.lean), [Wrap](Track180/Wrap.lean), [Main](Track180/Main.lean) |
| Lift to 180 tracks, restrict to subgraphs and combine components | [Lift](Track180/Lift.lean), [Reduction](Track180/Reduction.lean), [Combine](Track180/Combine.lean) |

The full audit imports [Track180](Track180.lean), including the
[supplementary results](REPORT.md#supplementary-results).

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
