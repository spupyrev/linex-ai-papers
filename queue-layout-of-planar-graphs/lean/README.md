# Lean certificate for the 33-queue upper bound

[Tripod Reordering: A 33-Queue Layout of Planar Graphs](https://arxiv.org/abs/2611.14817v1) · [Verification report](REPORT.md) · [Main proof](Q33/Main.lean)

## Theorem

**Every finite simple planar graph has a layout with at most 33 queues.**
This is Theorem 1, including disconnected graphs, isolated vertices, and
the empty graph. The proof uses a rotation system to define planarity.
The equivalence with plane drawings and the 22-queue bound for bipartite
planar graphs (Theorem 2) are outside the formalization.

```lean
import Q33
open QueueProof Q33

example : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Planar G → Nonempty (QueueLayout G 33) :=
  Q33.planar_queue_bound
```

The audit also checks that the intermediate data in
[Phase A](Q33/PhaseA/Data.lean) suffice to construct a 33-queue layout.
The main theorem derives these data from planarity.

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
'Q33.planar_queue_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked axiom dependencies of 3797 theorem declarations
```

## Proof guide

[QueueLayout](QueueProof/Defs.lean) assigns each edge to a queue in
`Fin k` and orders the vertices. Reversing an edge preserves its queue.
If `a < c < d < b`, edges `ab` and `cd` must belong to different queues.

[Planar](Q33/Planar.lean) requires a cyclic order of outgoing darts at each
vertex. Faces are the orbits of the permutation that reverses a dart and
takes the next dart at its new origin. Each connected component containing
an edge must satisfy `|V| + |F| = |E| + 2`.

| Step | Lean source |
| --- | --- |
| Split into components, handle small graphs, and triangulate larger components | [Main](Q33/Main.lean), [Small](Q33/Small.lean), [TriEuler](Q33/PhaseC/TriEuler.lean) |
| Construct the tripod decomposition and order its ports | [Rotation](Q33/PhaseC/Rotation.lean), [CornerRotation](Q33/PhaseC/CornerRotation.lean), [Complete](Q33/PhaseC/Complete.lean) |
| Expand five quotient queues into ten queues on ports | [Ports](Q33/PhaseB/Ports.lean), [ToData](Q33/PhaseB/ToData.lean), [Expand](Q33/PhaseA/Expand.lean) |
| Use 30 queues between tripods and three within them, then combine components | [Lift](Q33/PhaseA/Lift.lean), [Combine](Q33/Combine.lean) |

The full audit imports [Q33](Q33.lean), including the
[supplementary results](REPORT.md#supplementary-results).

## Optional resource limits on Linux

Use the Python 3 helper to limit CPU and memory use during each step.

```sh
python3 limited.py cache  # first build or new imports
python3 limited.py build
python3 limited.py check
```

[limited.py](limited.py) sets one Lean and Rayon thread, restricts the
process group to at most two available CPUs and lowers its scheduling
priority. It samples the group's total resident memory every 0.1 seconds
and stops the job above 5 GiB. Use `--mib 4096` to choose a different
threshold. This is a sampled guard. Short spikes can exceed the threshold
and shared pages can be counted more than once.
