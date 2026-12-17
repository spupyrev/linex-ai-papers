# A five-queue lower bound for stacked triangulations

**Some finite stacked triangulation has no four-queue layout.** This
project formalizes the lower bound in Lean 4. It uses stacked
triangulations as the model of planar 3-trees. The identification of
these graph classes and the upper bound of five are separate mathematical
results. Neither is a hypothesis of the Lean theorem. The proof gives
no explicit graph or size bound.

## Build and check

Install [Elan](https://github.com/leanprover/elan) and Git, with
`lake` on your path. In the directory containing `lakefile.toml`, run

```sh
lake build
lake env lean Check.lean
```

The [toolchain](lean-toolchain) selects Lean 4.19.0. The
[manifest](lake-manifest.json) pins Mathlib v4.19.0 at
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and its dependencies.
Allow network access on first use to fetch missing tools and packages.
All project sources are included. Neither a manuscript nor Python is
required for verification.

Both commands should finish with exit status zero. The build checks the
proofs and supplementary results imported by [Five.lean](Five.lean).
[Check.lean](Check.lean) checks both statements and verifies that each proof
uses the shared lemmas and its own compactness argument. It prints the
axioms of the main steps and checks every imported project theorem,
including private helpers and supplementary results. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.
See [expected output](#expected-axiom-output).

## What to review first

```lean
import Five.Main
open QueueProof QueueProof.Stacking

example :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph (Corner V)),
      Stacked H ∧ ¬ Nonempty (QueueLayout H 4) :=
  planar_five_lower_bound
```

1. In [Stacking](QueueProof/Stacking.lean), `Corner V = Fin 3 ⊕ V`
   consists of three outer vertices and finitely many inserted vertices.
   `Built` starts with a triangle. Each insertion consumes one available
   triangular face and creates three new ones. `Stacked H` requires
   every vertex of V to be inserted and H to equal the resulting simple
   graph. Each new vertex joins exactly the three corners at insertion.
2. In [Defs](QueueProof/Defs.lean), a `QueueLayout H 4` consists of a
   linear order and a symmetric assignment of adjacent pairs to `Fin 4`.
   If a < c < d < b, edges ab and cd must receive different queues.
   A rainbow is a family of pairwise strictly nested edges.
   [Obstruction](QueueProof/Obstruction.lean) proves that a four-queue layout
   excludes a five-edge rainbow.
3. In [Finish](Five/Finish.lean), negating the theorem yields
   `AllFour`, the assertion that every finite stacked triangulation has
   a four-queue layout. Either construction below turns it into an
   ordered expansion. [Conclusion](Five/Conclusion.lean) proves such an
   expansion impossible, discharging the assumption.

## Two proofs of the compactness step

| Import | Theorem | Passage from finite levels to the limit |
|---|---|---|
| [`Five.Main`](Five/Main.lean) | `planar_five_lower_bound` | König’s lemma selects compatible finite orders. |
| [`Five.UltraMain`](Five/UltraMain.lean) | `planar_five_lower_bound_ultra` | A nonprincipal ultrafilter selects comparisons that hold on a large set of depths. |

The two proofs share the finite graph construction, the transfer of
finite witnesses to a common level and the entire case analysis.
To check just one route, run `lake build Five.Main` or
`lake build Five.UltraMain`. The full audit requires both.

## Supplementary results

`import Five` includes both routes and all the supplementary results below.
The individual proof modules can be built independently of these files.

| Module | Additional results |
|---|---|
| [QueueProof.Basic](QueueProof/Basic.lean) | Pullbacks, position layouts and the four-edge obstruction |
| [Five.Extras.Reversal](Five/Extras/Reversal.lean) | Reversing vertex order inside each group |
| [Five.Extras.Deletion](Five/Extras/Deletion.lean) | Exact description of the edges left by the deletions |
| [Five.Extras.Bounds](Five/Extras/Bounds.lean) | Extending chains, private groups and general selection bounds |
| [Five.Extras.CaseAnalysis](Five/Extras/CaseAnalysis.lean) | Alternative proofs from the manuscript and stronger separation properties |
| [Five.Sharp](Five/Sharp.lean), [Five.Shortcuts](Five/Shortcuts.lean), [Five.SideShortcut](Five/SideShortcut.lean) | Local examples, sharper bounds and the six-head argument |

[REPORT.md](REPORT.md) maps the mathematical claims to Lean declarations
and explains the treatment of boundary cases. [SIMPLIFY.md](SIMPLIFY.md)
lists shorter arguments, weaker hypotheses and tight examples.
The project is distributed under the [MIT license](LICENSE).

## Expansion interface

The [interface](Five/Expansion.lean) separates the forest, the ordered
partition and the two numerical bounds. Both constructions supply every
field. The temporary assumption `AllFour` is discharged in [Finish](Five/Finish.lean).

```lean
structure Partition (V I : Type) where
  order : LinearOrder V
  groupOrder : LinearOrder I
  groups : Groups V I
  consecutive : groups.Consecutive order.lt groupOrder.lt
  allPrivate : ∀ U, groups.priv U

/-- lem:expansion-chain-bound, lines 664–670. The only two numerical
hypotheses passed to the case analysis. -/
structure Bounds {V I : Type} (G : SimpleGraph V) (P : Partition V I) : Prop where
  chains : P.groups.ChainBound G P.order.lt P.groupOrder.lt 4
  internal : ∀ U, Bounded (P.groups.block G U U) P.order.lt 3

/-- Lines 650–670 and 691–704. The geometry, the ordered partition
and its height bounds. The forest supplies the seed edge. -/
structure OrderedExpansion where
  V : Type
  I : Type
  graph : SimpleGraph V
  forest : Forest graph
  partition : Partition V I
  bounds : Bounds graph partition
```

| Field | Meaning and use |
|---|---|
| `V`, `I` | Vertices and group names. Neither order is assumed discrete or finite. |
| `graph` | Adjacencies after removing the shared vertices u and v. The case proofs name edges in this graph. |
| `forest` | Supplies the local face and head operations detailed below. These give infinite fans and disjoint sets of descendants. |
| `partition.order` | Compares vertices, including the positions of heads. Measures nesting, rank and height. |
| `partition.groupOrder` | Orders the intervals used in containment, chains and spokes. |
| `partition.groups` | The surjection onto group names partitions the vertices. The private flag and singleton condition also support the finite shared groups of the Ramsey lemma. |
| `partition.consecutive` | Every vertex in an earlier group precedes every vertex in a later one. This forces each fibre to be an interval. |
| `partition.allPrivate` | Deleting u and v leaves only private groups. Containment of positive classes may now use a common boundary without a further privacy test. |
| `bounds.chains` | Bounds by four the total size of chosen rainbows along any finite chain. A singleton chain bounds each class, so a maximum exists and the usual height-sum bound follows. |
| `bounds.internal` | Bounds every within-group rainbow by three. This is stronger than the singleton bound of four. |

### What the forest requires

[Forest](Five/Fans.lean) describes only the local information needed
from infinitely many rounds of stacking. The construction supplies all its fields in
[Tree.forest](Five/Realization.lean).

| Field | Why it is present |
|---|---|
| `Face`, `corner` | Three indexed slots identify the corners retained by a successor. A deleted u or v is represented by `none`. |
| `head`, `child` | Every face has a new head and three successors. Iterating the child opposite an edge constructs its fan. |
| `birth`, `older` | Surviving corners precede the new head in construction time. The previous head is a corner of every child, so the new head is strictly later. Construction time is unrelated to the layout order. |
| `head_inj` | Different faces have different heads. Equality of descendants can therefore be traced back to faces. |
| `child_inj` | A successor uniquely determines its parent and slot. This gives disjoint descendants for incomparable faces. |
| `replace` | Child k replaces slot k with the head, keeping the other slots. This recovers the fan and side-face triangles. |
| `touch` | The head is adjacent to each surviving corner. A deleted corner creates no adjacency obligation. |
| `covers` | Every edge lies in at least one face. Thus a fan can start on any requested edge. |
| `seed` | At least one edge exists, needed to start the final contradiction. It also rules out an empty expansion. |

Group names, class membership and adjacency are defined in [Groups](Five/Groups.lean).
A group pair may be named in either direction. `Above` requires two positive
classes, strict interval containment and privacy at every shared boundary.
[Height](Five/Height.lean) represents an edge set by a simple graph on the
same vertex type. `Has` uses `QueueProof.Rainbow`. Bounds quantify over actual
finite witnesses, so an unbounded class cannot satisfy the interface by
a convention about the supremum of an unbounded set of naturals.

### Why the expansion is impossible

Both routes use [`Five.OrderedExpansion.false`](Five/Conclusion.lean).
Starting with the interface, Lean derives maximality and the spoke count.
The fan arguments exclude internal classes of height three and then two.
The marked-edge step applies [`chainBound`](Five/ChainBound.lean) to the
finite graph with paired heads and two sides at k = 3. The final contradiction
uses a maximal cross class. [`heavy`](Five/Heavy.lean) excludes height
greater than one, and [`unit`](Five/Unit.lean) excludes height one.
Positivity rules out height zero.

The [shorter proof of the height-three step](Five/Isolation.lean)
starts with an attained three-rainbow and puts another edge inside its
innermost edge. [Heavy](Five/Heavy.lean) uses three triples in the same
middle group. [UnitOne](Five/UnitOne.lean) selects five disjoint triangles
and uses the first, third and fifth spans. [CaseShortcuts](Five/CaseShortcuts.lean)
uses escape and chooses a cross class of greatest weight.

### How the finite construction gives the expansion

The construction assumes `AllFour`, meaning every finite stacked triangulation
admits a four-queue layout.

1. [Realization](Five/Realization.lean) names faces in two rooted ternary
   trees starting in ust and vst. The base edge st is the seed. Each head
   is named by its face. Depth gives birth times. The full graph includes
   u and v. The private graph drops both, with `none` in each deleted
   corner slot. This supplies the vertex type, graph and forest.
2. At depth d, `V d` keeps vertices born by round d. `J d` is their graph
   and `H d` includes u and v as well. The ambient triangulation uses
   private vertices `Fin m × V d` and the outer triangle u,v,z₀. Lean
   verifies the insertion slots and ranks for `Stacking.build`.
   The separate [`afterDeletion`](Five/Extras/Deletion.lean) checks precisely which edges remain after
   deleting z₀ and the edges joining successive pairs.
3. The hypothetical layout gives a rainbow bound of four on this
   triangulation. [Finite Ramsey](Five/Ramsey.lean) and `chainBound`
   at k = 4 give a grouped copy. [Transfer](Five/Transfer.lean)
   deletes the two poles to give a grouped order on each private graph
   `J d`. These finite orders can initially be unrelated.

The proofs now split.

- [König](Five/KonigLimit.lean) records the vertex and group comparisons
  as a state in the finite set `Omega d`. Projecting to earlier levels
  forgets vertices born later. [König's lemma](Five/Konig.lean) gives
  compatible states. Each comparison holds or fails consistently from
  the first depth at which both vertices exist.
- [Ultrafilter](Five/UltraLimit.lean) chooses one grouped order per depth.
  A comparison holds in the limit when its set of depths belongs to the
  ultrafilter. Each comparison or its negation holds on such a set. This
  construction needs no projection between depths.

The proofs rejoin at [`StableLevels`](Five/Limit.lean). A finite collection
of comparisons can be satisfied at a common depth. For König this means
all sufficiently large depths. For the ultrafilter it follows by finite
intersection. The weak group order gives actual ordered groups by
identifying ties. Every violation of a height bound would have finitely
many witness edges. [`Approx.chains` and `Approx.internal`](Five/Transfer.lean)
would move those edges into a single finite level, contradicting its bounds.

[Finish](Five/Finish.lean) derives `AllFour` from the negation of the
target, builds the expansion by the chosen route and applies
`OrderedExpansion.false`.
This is an existence proof without an explicit vertex count.

## Expected axiom output

Key lines from `lake env lean Check.lean` follow.

```text
'Five.OrderedExpansion.false' depends on axioms: [propext, Classical.choice, Quot.sound]
'planar_five_lower_bound_ultra' depends on axioms: [propext, Classical.choice, Quot.sound]
'planar_five_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
