# Verification report for the 180-track upper bound

[Theorem](README.md#theorem) · [Build and check](README.md#build-and-check) · [Machine-checked claims](#machine-checked-claims) · [Supplementary results](#supplementary-results)

## Scope

[Track180.Main](Track180/Main.lean) proves Theorem 1 (`thm:main`) of
[Planar Graphs Have Track Number at Most 180](../tex/planar-tracks.pdf), together with the intermediate
result of `lem:partition` and `lem:quotient`.
Section and lemma labels below refer to [planar-tracks.tex](../tex/planar-tracks.tex).

* `Track180.vertical_quotient` takes a connected finite simple graph, a
  rotation system, a proof that the cube of its face permutation fixes
  every dart, the inequality `|E| + 2 ≤ |V| + |F|`, and any dart of the
  chosen outer face. It produces a partition into vertical paths and a
  60-track layout of their quotient.
* `Track180.planar_tracks` takes a finite simple graph satisfying
  [Q33.Planar](Q33/Planar.lean) and gives a 180-track layout.
  The proof supplies the triangulation, partition and layout. There is
  no extra hypothesis about a decomposition or a track bound.

The planarity definition uses Euler's formula on each component with an
edge. The equivalence with drawings in the plane is outside this proof.
The comparison bounds of 216 and 192 in `tab:bounds` are background.
The certificate proves the 180 bound directly.

[Check.lean](Check.lean) checks both statements and the general lift,
prints the axioms of the major steps and audits every theorem in the
imported `Track180` and `Q33` modules, including private helpers. The
[expected output](README.md#expected-output) lists the allowed axioms
and the theorem count.

## Proof overview

1. Give each vertex its distance from the first endpoint of the outer
   dart. Reserve three distinct sites for the outer vertices. In every
   subsequent disk, the old boundary arcs determine which corners of
   the reserved face are in use.
2. For three arcs, choose successors with priority for neighbours in the
   preceding level. Apply the trichromatic-face cut to the resulting
   local tree. For one or two arcs, remove the triangle incident to a
   boundary edge. Use its third vertex as a singleton tripod if it is
   interior and leave the tripod empty otherwise.
3. Allocate each new tripod a site and each of its paths a slot.
   The induction simultaneously assigns vertices to paths and proves
   that every edge has one of the allowed types. The disjoint spaces
   reserved for children prevent paths in different children from being
   identified.
4. Order attachment triangles in two classes and use their order to
   compare child components. Wrap the component heights with periods
   depending on the local label and slot. The total is
   `3 × 4 + 2 × (5 + 5 + 3) + 2 × (5 + 3 + 3) = 60`.
5. Lift the quotient layout through the width-one partition by wrapping
   BFS layers modulo three. Restrict the resulting 180-track layout to
   the original component and concatenate component orders.

## Machine-checked claims

[Disk recursion](#disk-recursion) · [Local layouts and attachment triangles](#local-layouts-and-attachment-triangles) · [Wrapping and the quotient](#wrapping-and-the-quotient) · [Final assembly](#final-assembly)

Declarations below are in `Track180` unless qualified by `Q33`. In the
first table the local disk declarations are in `Track180.MapData`.

### Disk recursion

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| `sec:partition`, boundary arcs and labels | [Disk, Arc, Boundary](Track180/Disk.lean) | defined |
| Successors terminate and interior steps decrease BFS depth | [route, Route.depth_iter](Track180/Route.lean) | proved |
| `lem:contact`, a walk with a lower contact ends at a lower corner | [Route.contact](Track180/Route.lean) | proved |
| A trichromatic face gives three labelled children | [Q33.PhaseC.labelled_step](Q33/PhaseC/Labels.lean) | proved |
| The three paths are vertical and avoid the child interiors | [Route.vertical](Track180/Route.lean), [off_legs, legs_cut](Track180/Split.lean) | proved |
| The three new faces receive the correct boundary arcs | [child, three](Track180/Three.lean) | proved for either arc order |
| One or two arcs, third vertex interior | [Peel.single](Track180/Peel.lean), [singleton_step](Track180/Few.lean) | proved |
| One or two arcs, third vertex on the boundary | [Peel.two_cut](Track180/Peel.lean), [rim](Track180/Few.lean) | proved |
| Assemble the induction and cover every interior vertex | [Cut.glue](Track180/Disk.lean), [solve](Track180/Few.lean) | proved |
| Initialize the partition on the outer triangle | [outer](Track180/Main.lean) | proved |

### Local layouts and attachment triangles

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| `sec:levels`, the three possible insertion types | [FlatOK, LimbOK, WedgeOK](Track180/Reserve.lean) | defined |
| Each insertion leaves three disjoint reservations | [reserve, initial](Track180/Reserve.lean) | proved |
| `lem:labels`, span at most two and no local X-crossing | [Gap.Edge.span, Gap.Edge.nx](Track180/Local.lean) | proved |
| Reduction to five labels, unique label at each triangle corner | [LEg.mono, Clique.uniq](Track180/Faces.lean) | proved |
| Prescribed labels and allowed contacts in each insertion case | [flat_insert, limb_insert, wedge_insert](Track180/Reserve.lean) | proved |
| `lem:nice`, a common label 2 or 4 in each class | [Clique.marked, Clique.anc](Track180/Faces.lean) | proved |
| Ordering by a shared track agrees with the triangle order | [Clique.tied, Clique.nice](Track180/Nice.lean) | proved |
| `sec:wrapping`, edges preserve order within and between components | [Same.mono, Up.mono](Track180/Host.lean) | proved |

### Wrapping and the quotient

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| Contact slots and allowed edge types | [Port.back, Port.Link](Track180/Wrap.lean) | defined |
| `tab:periods`, disjoint sets of codes in `Fin 60` | [Port.pack_bound, Port.pack_disjoint, Port.unpack](Track180/Wrap.lean) | proved |
| Opposite endpoint heights increase when a track repeats | [Port.Link.advanceH](Track180/Wrap.lean) | proved |
| No monochromatic quotient edge or X-crossing | [Port.Link.code_eq, Port.Link.key_lt](Track180/Wrap.lean) | proved |
| `lem:quotient`, 60 tracks for the nonempty parts | [quotientLayout](Track180/Wrap.lean) | proved from the edge condition supplied by [MapData.outer](Track180/Main.lean) |

### Final assembly

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| Each part is exactly the vertex set of one vertical path | [Vertical.paths](Track180/Paths.lean) | proved |
| `lem:partition` and `lem:quotient`, vertical paths with a 60-track quotient | [vertical_quotient](Track180/Main.lean) | proved |
| `lem:layered` with width one, factor-three lift for any width-one partition | [LayeredPartition.lift](Track180/Lift.lean) | proved |
| Connected triangulated maps admit 180 tracks | [triangulated](Track180/Main.lean) | proved |
| Triangulation and restriction | [Q33.PhaseC.triangulate](Q33/PhaseC/TriEuler.lean), [TrackLayout.pull](Track180/Basic.lean) | proved |
| Small graphs and components without edges | [TrackLayout.small, TrackLayout.edgeless](Track180/Basic.lean) | proved |
| Disconnected graphs | [TrackLayout.combine](Track180/Combine.lean), [planar_of_triangulated](Track180/Reduction.lean) | proved |
| `thm:main` | [planar_tracks](Track180/Main.lean) | proved |

## How the formal proof implements the paper

### The auxiliary graph and its reserved faces

The paper builds an auxiliary plane 3-tree and then lays out its levels.
Lean interleaves these operations. A [site](Track180/Host.lean) records
a component and a point in its local layout. A [port](Track180/Wrap.lean)
is a site paired with a slot in `Fin 3`. The component stores its wrapping
height separately from its address. The BFS depth of an original graph
vertex is a third quantity.

The invariant [Fits N r f R](Track180/Frame.lean) specifies how much
room remains for recursion. Here `N` bounds the construction, `r` counts
the remaining rounds, `f` gives the three corner sites and `R` is the set
of available sites. For a positive number of rounds the proof supplies

* a fresh site and an injective assignment of the three corner labels
  to slots,
* an edge condition for contacts between a new port and old corners,
* disjoint sets of sites for the three child faces, each excluding the
  new site, and
* a reservation for one fewer round at each of the child faces.

The three insertion cases in [Reserve](Track180/Reserve.lean) correspond
to the paper's value of `c(x)`. Each case gives enough slots for every
walk that can reach a preceding-level neighbour.

| Earlier corners at the new level | Insertion | Allowed local labels | Slots needed for lower contacts |
| --- | --- | --- | --- |
| 0 | Start a component at its root | 2 | 3 |
| 1 | Start a block from an existing vertex | 1, 2, 4 | 2 |
| 2 | Attach a triangle to an existing edge | Any | 1 |

The allowed contact relation can include extra pairs of ports. The
[quotient](Track180/Partition.lean) has exactly the nonempty parts as
vertices and requires a witnessing graph edge for adjacency. Distinct
ports of the same tripod remain adjacent if an edge joins them.

### A local tree for each disk

The cut in [Q33.PhaseC.Labels](Q33/PhaseC/Labels.lean) expects a parent
function defined on every vertex, with a rank decreasing by one on each
step to the root. [Route](Track180/Route.lean) extends the prescribed
successors inside a disk to such a function. It sends boundary vertices
toward the first vertex of the boundary list and exterior vertices toward
the same root. The walks used for the tripod stop on first reaching
the boundary. The extension therefore leaves their interior steps intact.

If an interior vertex has a neighbour on a lower arc, the successor rule
immediately chooses one. All vertices on a given walk have the same first
boundary hit. Thus the label of the hit determines whether its slot needs
to allow a lower contact. The trichromatic face gives distinct hit labels
for the three walks. This implements `lem:contact` directly in the edge
condition of [Insert](Track180/Frame.lean). Unused slots need no separate
renumbering.

For a disk with one or two arcs, [Peel](Track180/Peel.lean) treats both
orientations of the final boundary edge. If the third vertex is interior,
the remaining disk gains a singleton arc. Otherwise the new site remains
empty and two pieces inherit old arcs. A missing child is represented by
the empty region. The number of darts in the region strictly decreases
even when the tripod has no vertices.

### Local labels and the nice orders

[Local](Track180/Local.lean) follows the proof of `lem:labels`. A `Gap`
is an open face with its pair of ends `(a, b)` and its interval of
horizontal coordinates, and `Gap.Ok` contains the properties (P1) and
(P2). The interval has length `4 ^ n`, and the three subintervals of
length `4 ^ (n - 1)` start at its first, second and third quarter, as
the intervals `(l, l + w)`, `(l + w, l + 2w)` and `(l + 2w, l + 3w)`
of the paper. Repeated ends mark an open face with one corner in the
component. At height `s`, [Gap.up](Track180/Local.lean) chooses `s + 1`
when `s` is 1 or 3 modulo 5 and `s + 2` otherwise, so the label is 1, 2
or 4. Distinct ends use the span-one or span-two apex rule.
[Gap.sep](Track180/Local.lean) and [Gap.base_nx](Track180/Local.lean)
are the facts (ii) and (i) of the proof, and
[Gap.Edge.nx](Track180/Local.lean) is the induction excluding
X-crossings.

[Nice](Track180/Nice.lean) represents the merge in `lem:nice` by a
lexicographic key. Its first coordinate is the position of the anchor
on label 2 or 4. For a tie, the two adjacent heights immediately below
and above the anchor determine the merge. When the lower vertex is
missing, `cut` finds the greatest lower coordinate paired by an edge
with an upper coordinate no farther right. The noncrossing property
makes this choice monotone. `Clique.nice` proves that a strict order on
any shared label forces the same order of the keys.

[Host](Track180/Host.lean) appends the triangle key and a tie breaker
to the parent's address. Addresses are compared by length and then
lexicographically. Appending preserves a strict order of parents.
For a common parent, `Up.mono` uses the nice order.

### The two wrapping steps

The slots in [Wrap](Track180/Wrap.lean) run from 0 to 2. The following
table uses that numbering. Codes are disjoint intervals of `Fin 60`.

| Label | Slots allowed to reach back | Periods | Codes |
| --- | --- | --- | --- |
| 0 | 0 | 5, 3, 3 | 0–10 |
| 1 | 0, 1 | 5, 5, 3 | 11–23 |
| 2 | 0, 1, 2 | 4, 4, 4 | 24–35 |
| 3 | 0 | 5, 3, 3 | 36–46 |
| 4 | 0, 1 | 5, 5, 3 | 47–59 |

Suppose two ports on the same wrapped track have different component
heights. The gap is at least the period. For period 5, their neighbours
can move toward each other by at most two heights each. For period 4,
the lower port has label 2 and can move up by at most one. For period 3,
the upper port cannot reach back. In all three cases the opposite endpoints
remain strictly ordered. Equal heights are handled by `Port.Link.nx`.

The last wrap in [Lift](Track180/Lift.lean) uses BFS layers. Each vertex
receives its quotient track together with its layer modulo three.
Within a track, compare layers first and use the quotient order to
break ties. Width one ensures that the layer and the quotient vertex
identify a unique original vertex. This proves the factor-three bound
for an arbitrary quotient layout.

## Supplementary results

[Track180.lean](Track180.lean) imports the [main proof](Track180/Main.lean)
and [Tripods](Track180/Tripods.lean). The latter constructs the original
Q33 decomposition in `setup_of_triangulation` and proves layered width
one for its `portPartition`. These results use a fixed BFS parent function.
The main proof uses the priority rule in each disk. Both constructions
share [LayeredPartition](Track180/Partition.lean).

### Source guide

| Files | Role in the proof |
| --- | --- |
| [Basic](Track180/Basic.lean), [Partition](Track180/Partition.lean) | Track layouts, pullbacks, layered partitions and their quotients |
| [Frame](Track180/Frame.lean), [Reserve](Track180/Reserve.lean) | Reserved faces and their insertion rules |
| [Disk](Track180/Disk.lean), [Route](Track180/Route.lean), [Split](Track180/Split.lean), [Three](Track180/Three.lean), [Peel](Track180/Peel.lean), [Few](Track180/Few.lean) | Disk recursion and the contact condition |
| [Local](Track180/Local.lean), [Faces](Track180/Faces.lean), [Nice](Track180/Nice.lean), [Host](Track180/Host.lean) | Local layouts and component order |
| [Paths](Track180/Paths.lean), [Wrap](Track180/Wrap.lean), [Lift](Track180/Lift.lean) | Ordered paths and the two wrapping steps |
| [Combine](Track180/Combine.lean), [Reduction](Track180/Reduction.lean), [Main](Track180/Main.lean) | Components, triangulation and final assembly |

All 43 selected modules from the
[33-queue certificate](https://github.com/spupyrev/linex-ai-papers/tree/ada3cfbb438577c9ea18d2d61b42ae0af3205531/queue-layout-of-planar-graphs/lean)
are included in [Q33](Q33/). [Restrict](Q33/Restrict.lean) includes the
definition of `part` from Q33.Combine to avoid a dependency on queue
layouts. The local Q33 copy also drops unused hypotheses from helper
lemmas and simplifies redundant proof steps. The new modules
adapt arguments from QueueProof.Basic, Q33.Combine, Q33.Main and
Q33.PhaseC.DTree. The audit and Linux helper follow the 33-queue project.
No checkout of that project is required.
