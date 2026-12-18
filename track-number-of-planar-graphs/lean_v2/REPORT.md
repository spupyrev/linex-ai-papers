# Verification report for the track number upper bounds

[Theorem](README.md#theorem) · [Build and check](README.md#build-and-check) · [Machine-checked claims](#machine-checked-claims) · [Supplementary results](#supplementary-results)

## Scope

[Track180.upper_bounds](Track180/Main.lean) proves Theorem 1 (`thm:upper`)
and Corollary 1 (`cor:planar`) of
[Track Layouts of 2-Trees, 3-Trees and Planar Graphs](../tex_v2/planar-tracks-v2.pdf).
Section and lemma labels refer to the
[LaTeX source](../tex_v2/planar-tracks-v2.tex).

The statements apply to finite simple graphs. The formalization supplies
the decompositions, orders and layouts. It also proves the recurrence
after Theorem 1 for every positive `k`. The lower bounds (`thm:lower`)
and the equivalence of rotation systems with plane drawings are outside
the certificate.

[Check.lean](Check.lean) checks the combined statement, the recurrence,
the quotient bound and the general lift as closed propositions. It audits
all theorems in the imported project modules, including private helpers.

## Proof overview

1. Colour words over `c` letters with `c + 2` colours. Between any two
   colours the edges form a matching, with both ends in the same order.
2. Give each vertex its local track and the colour of its bag's word.
   This yields `(c + 2) * t` tracks. For even `c` the new layout has
   `c * (c + 1)` ordered clique classes.
3. Start with three tracks and two classes for trees. The next two
   applications give 12 tracks for 2-trees and 96 tracks for 3-trees.
4. For planar 3-trees, combine five local tracks with four word colours.
   Reserve sites for the three new faces at each insertion.
5. Use the same 20-track layout for the quotient of a triangulation
   partitioned into tripods. Each bag has at most three vertices per
   layer. Splitting each track into three slots and wrapping the layers
   modulo three gives `3 * 3 * 20 = 180` tracks.

## Machine-checked claims

[Words and bags](#words-and-bags) · [Trees and k-trees](#trees-and-k-trees) · [Planar 3-trees](#planar-3-trees) · [Planar graphs](#planar-graphs)

Declarations are in `Track180` unless qualified by `Planar`. The tables
distinguish the paper's general lemmas from the forms used in Lean.

### Words and bags

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| `sec:prelim`, proper tracks and no X-crossing | [TrackLayout](Track180/Basic.lean) | defined |
| `lem:words`(a), distinct colours in a closed neighbourhood | [Words.distinct, Words.siblings, Words.skip](Track180/Words.lean) | proved for the full word tree |
| `lem:words`(b), ordered matchings | [Words.Edge.matching, Words.Edge.mono](Track180/Words.lean) | proved for the full word tree |
| `lem:upper`, words, bag addresses and track orders | [Board.word, Board.idx, Board.place](Track180/Product.lean) | defined |
| `lem:upper`, proper colouring and no X-crossing | [Board.Link.proper, Board.Link.mono](Track180/Product.lean) | proved for the product construction |
| Matching index and one endpoint determine the other | [Board.partner](Track180/Pairs.lean) | proved for even `c` |
| `lem:upper`, the new clique classes are nicely ordered | [Board.joint_nice, Board.iterate](Track180/Cliques.lean) | proved for the product construction |

### Trees and k-trees

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| `sec:prelim`, k-trees and clique classes | [KTreeOn, KTree, CliqueClasses](Track180/Extend.lean) | defined |
| `lem:base`, three tracks and two classes for trees | [Forest.base, Forest.supply](Track180/Forest.lean), [ktree_tracks](Track180/Bounds.lean) | proved for `k = 1` |
| Insert into any earlier k-clique | [Board.supply, KTreeOn.embed](Track180/Extend.lean) | proved directly, bypassing `lem:tpart` |
| Restrict the layout and clique order to the graph | [KTree.layout](Track180/Extend.lean) | proved |
| `thm:upper`(a), 12 tracks and six classes | [two_classes, two_tracks](Track180/Bounds.lean) | proved |
| `thm:upper`(b), 96 tracks | [three_tracks](Track180/Bounds.lean) | proved |
| Recurrence and 4,224-track example | [ktree_tracks, four_tracks](Track180/Bounds.lean) | proved |

### Planar 3-trees

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| `sec:prelim`, insertion into a bounded face | [Stacking, PlanarThreeTree](Track180/Stacked.lean) | defined |
| `lem:base`, five tracks and two classes | [LEg.mono, Clique.marked](Track180/Faces.lean), [Clique.nice](Track180/Nice.lean) | proved for the local layouts used here |
| Combine four word colours with five tracks | [localBoard, siteLayout](Track180/Host.lean) | proved |
| Each insertion leaves three disjoint reservations | [Fits, Apart](Track180/Frame.lean), [reserve, initial](Track180/Reserve.lean) | proved |
| `thm:upper`(c), 20 tracks | [Stacking.place, planar_three_tracks](Track180/Stacked.lean) | proved |

### Planar graphs

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| Combinatorial planarity | [Planar.IsPlanar](Planar/Rotation.lean) | defined |
| Reduce to a connected triangulation | [Planar.triangulate](Planar/TriEuler.lean), [connected_of_triangulated](Track180/Reduction.lean) | proved |
| Split a disk and assign the three paths | [Planar.labelled_step](Planar/Labels.lean), [MapData.Route.vertical](Track180/Route.lean), [MapData.legs_cut](Track180/Split.lean) | proved |
| Cover the disk for one, two or three boundary arcs | [MapData.three](Track180/Three.lean), [MapData.solve](Track180/Few.lean) | proved |
| Consequence of `lem:hpart` and `thm:upper`(c) used in the corollary | [tripod_quotient](Track180/Main.lean) | width three and 20 quotient tracks proved directly for triangulations |
| `lem:lift`, multiply the track count by three times the width | [LayeredPartition.lift](Track180/Lift.lean), [LayeredPartition.liftWidth](Track180/Width.lean) | proved |
| `cor:planar`, including disconnected graphs | [planar_of_triangulated](Track180/Reduction.lean), [planar_tracks](Track180/Main.lean) | proved |
| Theorem 1 and Corollary 1 together | [upper_bounds](Track180/Main.lean) | proved |

## How the formal proof implements the paper

### Definitions

* [TrackLayout](Track180/Basic.lean) assigns each vertex a track in `Fin t`
  and gives the vertex set a linear order. Its restriction orders each
  track. Adjacent vertices have different tracks. For edges $ab$ and $de$
  with $a,d$ on one track and $b,e$ on another, $a<d$ and $e<b$ cannot both
  hold. Empty tracks are permitted.
* [KTree](Track180/Extend.lean) requires at least $k$ vertices and a
  construction starting from the empty set. With $m$ vertices present, the
  next vertex has precisely the vertices of an earlier clique of size
  $\min(k,m)$ as its earlier neighbours. Thus the first $k$ vertices form
  the initial clique. The construction may stop there.
* [PlanarThreeTree](Track180/Stacked.lean) starts with a triangle and one
  available bounded face. An insertion takes a fresh vertex, joins it to
  exactly the corners of an available face among the existing vertices, and
  replaces that face by the three resulting faces.
* [Planar.IsPlanar](Planar/Rotation.lean) uses cyclic orders on outgoing darts. Reversing
  a dart and taking the next dart at its new origin gives the face
  permutation. Each connected component with an edge must satisfy Euler's
  formula with the number of orbits in that component.
* [CliqueClasses](Track180/Extend.lean) colours all cliques, including
  nonmaximal ones. The witness includes a linear order whose restriction to
  each class agrees with the vertex order on every shared track. Values
  assigned to sets which are not cliques are irrelevant.

### Ordering the words

[Words.lean](Track180/Words.lean) works on the full tree of finite words
over $c$ letters. The root is 0 and child $i$ of $p$ is $cp+i+1$, with
$0\le i<c$. The state records the previous and current colours, which are
distinct. Each child receives one of the remaining $c$ colours. The root
uses a fictitious previous colour.

The lemma `Words.Edge.matching` establishes uniqueness of a neighbour of a
given colour. The proof of `Words.Edge.mono` inserts words in numerical
order. The only earlier neighbour of a new word is its parent. The existing
matching splits the allowable positions into lower and upper constraints
according to the parent's position. A rational number between the two sets
can avoid every occupied position. The positions of earlier words remain
fixed. This gives an order on the entire word tree.

### Combining the bags

[Product.lean](Track180/Product.lean) describes a local layout by its
tracks, positions, allowed contacts and ordered sets of possible attachment
points. A bag address records the class, order key and tie breaker for each
attachment. Reading only the classes gives the word. The product assigns a
vertex its local track and its word colour, then orders that track by word
rank, bag address and local position.

The proof of `Board.Link.mono` separates contacts within bags from contacts
between a parent and child. For distinct word edges, the matching order
controls both endpoints. For the same word edge, the address order preserves
parent order and breaks ties using the nice order of parent cliques. The
proof covers both orientations of an edge.

### Inserting vertices

[Extend.lean](Track180/Extend.lean) proves the bound directly from a
construction order. Its invariant `Supply` says that a covered set of at
most $k$ points extends by a fresh point while avoiding any prescribed
finite occupied set. A label may cover more points than the clique uses.
Every pair of covered points is an allowed contact.

A product label covers a parent attachment together with one child
attachment. To extend a set of at most $k+1$ points entirely in the child,
create a new bag below that child. Otherwise at least one point lies in the
parent. At most $k$ points lie in the child, so the local extension property
applies there. The same parent attachment remains available. The proof of
`KTreeOn.embed` maintains coverage of every clique after each insertion.
This replaces the use of a BFS tree-partition and partial k-tree completion
in the paper.

[Forest.lean](Track180/Forest.lean) supplies the initial layout. Vertices
are finite lists of natural numbers. Appending one letter creates a child.
Depth modulo three gives the tracks. Edges of types 1–2 and 2–0 share one
class, ordered by the endpoint on track 2. The other class consists of edges
of type 0–1.

[Pairs.lean](Track180/Pairs.lean) handles every even $c$. Label the $c+2$
colours by infinity and residues modulo $c+1$. The matching index of a
finite pair is its sum modulo $c+1$. Infinity paired with $a$ has index
$2a$. The odd modulus guarantees that the index and one endpoint
determine the other.
[Cliques.lean](Track180/Cliques.lean) combines the matching index with the
child clique class. The sum of the two word ranks orders word edges
consistently at any shared colour. Ties use the child address and its clique
order.

[Bounds.lean](Track180/Bounds.lean) proves by induction that every $k$-tree
with $k$ positive has a layout with the following track and clique-class
counts.

$$
(t_1,c_1)=(3,2),\qquad
(t_{k+1},c_{k+1})=((c_k+2)t_k,(c_k+1)c_k).
$$

For $k=2,3$ this gives $(12,6)$ and $(96,42)$, respectively. The next track
count is $44\cdot96=4224$.

### Face insertion for planar 3-trees

[Local](Track180/Local.lean), [Faces](Track180/Faces.lean) and
[Nice](Track180/Nice.lean) give a five-track layout with two ordered classes
of attachment triangles. [Host](Track180/Host.lean) applies the word
construction with four colours, producing the common 20-track layout
`siteLayout`.

[Frame](Track180/Frame.lean) and [Reserve](Track180/Reserve.lean) reserve
disjoint sets of positions for the three descendants of a face to any
prescribed finite depth. [Stacked](Track180/Stacked.lean) maintains those
reservations for all available faces throughout an arbitrary sequence of
insertions. Each inserted vertex gets a distinct site with the prescribed
contacts to its three corners. This proves the 20-track bound directly for
stacked triangulations. The proof needs the five-track layout only for the
local configurations arising in this construction. It does not formalize the
full outerplanar statement of `lem:base`.

### The planar corollary

[Reduction](Track180/Reduction.lean) reduces the result to connected
triangulated maps. It handles small components, restriction to subgraphs,
isolated vertices and the empty graph. [Combine](Track180/Combine.lean)
concatenates component layouts in the same order on all tracks.

The proof uses the tripod construction of Dujmović et al. (`DJMMUW20`,
`lem:hpart`). The disk recursion places each tripod at a site.
[Route](Track180/Route.lean) uses one BFS tree. [Disk](Track180/Disk.lean),
[Split](Track180/Split.lean), [Three](Track180/Three.lean),
[Peel](Track180/Peel.lean) and [Few](Track180/Few.lean) handle the cuts and
glue the child solutions. Each tripod has at most three slots, each with at
most one vertex per layer.

[Main](Track180/Main.lean) proves `tripod_quotient`. It constructs the
width-three partition and places its nonempty bags directly on the same
20-track layout used in Theorem 1(c). This proves the required quotient
bound without separately completing the quotient to a planar 3-tree.
[Width](Track180/Width.lean) splits each quotient track into one track per
slot. [Lift](Track180/Lift.lean) wraps the layers modulo three. The factor
is $3\ell$ for arbitrary width $\ell$, giving $3\cdot3\cdot20=180$.

## Supplementary results

[Check.lean](Check.lean) verifies two examples of the graph definitions.
The complete graph on `k + 1` vertices has a k-tree construction. The
complete graph on four vertices arises by inserting one vertex into the
initial bounded triangle. The file also checks the first three applications
of the [recurrence](Track180/Bounds.lean) and verifies the general lift
independently of the disk recursion.

### Source guide

| Files | Role in the proof |
| --- | --- |
| [Words](Track180/Words.lean), [Product](Track180/Product.lean) | Word colours, consistent orders and the product layout |
| [Forest](Track180/Forest.lean), [Extend](Track180/Extend.lean), [Pairs](Track180/Pairs.lean), [Cliques](Track180/Cliques.lean), [Bounds](Track180/Bounds.lean) | Base case, extension to k-trees and iteration |
| [Local](Track180/Local.lean), [Faces](Track180/Faces.lean), [Nice](Track180/Nice.lean), [Host](Track180/Host.lean) | Local tracks and the 20-track layout |
| [Frame](Track180/Frame.lean), [Reserve](Track180/Reserve.lean), [Stacked](Track180/Stacked.lean) | Available faces and insertions |
| [Disk](Track180/Disk.lean), [Route](Track180/Route.lean), [Split](Track180/Split.lean), [Three](Track180/Three.lean), [Peel](Track180/Peel.lean), [Few](Track180/Few.lean) | Tripod partition |
| [Partition](Track180/Partition.lean), [Width](Track180/Width.lean), [Lift](Track180/Lift.lean) | Quotients, slots and layer orders |
| [Basic](Track180/Basic.lean), [Combine](Track180/Combine.lean), [Reduction](Track180/Reduction.lean), [Main](Track180/Main.lean) | Track layouts, components, triangulation and final assembly |

The [Planar](Planar/) library adapts the rotation systems, triangulation,
separation and tripod lemmas from the `Q33` modules of the
[33-queue certificate](https://github.com/spupyrev/linex-ai-papers/tree/f0dff5ca7ee287012bf681f3bd7ea121f5bed34c/queue-layout-of-planar-graphs/lean).
Only the 180-track corollary uses this library. Its proof does not invoke
the 33-queue bound.

The local intervals, face reservations, disk recursion and reduction build
on the [earlier track-number certificate](https://github.com/spupyrev/linex-ai-papers/tree/f0dff5ca7ee287012bf681f3bd7ea121f5bed34c/track-number-of-planar-graphs/lean).
All required project sources are included here.
