# Shorter proofs and local sharpness

The six simplifications below are used in both proofs. [Check.lean](Check.lean)
checks dependencies of the two final theorems. [REPORT.md](REPORT.md)
distinguishes these arguments from additional results verified separately.

The finite examples test the hypotheses of individual lemmas. They make
no claim about extending a local configuration to an ordered expansion.

## Suggested manuscript edits in order of impact

1. **Apply the marked-edge lemma just once.** Let (a,b) be the
   innermost edge of a three-rainbow in UU. The same argument as in
   the paper gives a marked UU-edge strictly inside (a,b). This already
   gives a four-rainbow. There is no need to start a new fan or to check
   disjointness from a previous copy. See
   [Shortcuts.noInternalThree](Five/Isolation.lean).
2. **Remove the second Ramsey step in unit-one.** Select five disjoint
   triangles and sort by first vertex. Triangles 1, 3 and 5 already have
   separated spans. See [fiveTriangles](Five/UnitOne.lean).
3. **Shorten boundary-pairs.** Three triples in a fixed middle group
   already contradict the two unit bounds. See [middleThree](Five/Heavy.lean).
4. **Use finiteness for isolation.** At height three every incident
   cross class has height at most one. There are finitely many such
   classes and each contributes at most two exceptional neighbours.
   For the two endpoints, let m count the union of their exceptions. Of the
   first N+m copies, at least N avoid them. This removes the specific
   counts four and eight from the argument. See
   [finiteIsolation](Five/Isolation.lean) and [cleanMarked](Five/InternalThree.lean).
5. **Drop the freshness and height assumptions of lem:rich.** A tail
   avoids the two outer endpoints. See [rich](Five/InternalTwo.lean).
6. **Shorten the last paragraph.** Apply escape to a seed edge and then
   maximize the weight. See [crossExists](Five/CaseShortcuts.lean)
   and [Shortcuts.maximalExists](Five/CaseShortcuts.lean).

The [alternative group bounds](Five/SideShortcut.lean) and the
six-head argument below are supplementary. Both final theorems use
seven heads per side of the marked graph.

## Hypotheses and constants

| Result | What the proof needs | Evidence |
|---|---|---|
| Height and rank, lines 99–103 | A bound on actual rainbow sizes suffices for attainment. Finiteness of the entire graph is unnecessary. | [Bounded.attained, rank_attained, rank_strict](Five/Height.lean) |
| Groups and chains, lines 402–425 | Only groups sharing a boundary need the privacy check. An explicit global bound on all classes is redundant once the chain bound is stated for witnesses. | [Above, classBound, sum_heights](Five/Groups.lean) |
| Fans, lines 427–445 | The birth time need only increase. A separate successor-round axiom is redundant since every child retains its parent's head. | [Forest.step, Fan.increasing, Fan.fresh](Five/Fans.lean) |
| Reversal, lines 449–452 | Reversing a single internal class requires agreement with the reverse order on its fibre. Cross classes also use consecutiveness in both orders. No height bound is needed. | [internal_reverse, cross_reverse, within_height](Five/Extras/Reversal.lean) |
| lem:nesting, lines 454–474 | Adjacency implies avoidance. Corresponding ends of different sorted rainbows need only be distinct. Once two cuts agree, the two pivot ends suffice for adjacency to y, with the left ends avoiding y. The constant 2r+2 is sharp at r = 1 and r = 2. General sharpness remains open here. | [Bow.lemNesting](Five/Common.lean), [pivotPair](Five/Shortcuts.lean), [sharp_one and sharp_two](Five/Sharp.lean) |
| lem:sandwich, lines 495–505 | No positivity hypothesis is needed beyond the displayed edges. Even without xc, the only possible neighbour of x in K is c. Adjacency xc then gives freezing. | [onlyPossible, medianRule](Five/Common.lean) |
| lem:two-spoke, lines 522–533 | For x < y the two adjacencies xq and yp already force x ≤ g ≤ y given the outer spokes and height bound. The upper bound of three common neighbours is attained. | [twoSpoke](Five/Common.lean), [Shortcuts.twoSpoke](Five/Common.lean) and [twoSpokeSharp](Five/Shortcuts.lean) |

### Interface audit

The [field table](README.md#expansion-interface) records the uses in
the proof. In particular, injectivity of heads and of child
slots proves disjointness, birth times exclude older corners, and
coverage starts fans even on edges selected far inside a patch.
The seed is used at completion. The internal bound starts the descent
from height three. A singleton chain would only give four. The number
of roots, a global queue assignment on the limit, an exact gap between
birth times and a separate infinitude assumption are unnecessary.
The private flags matter to the finite chain lemma. In the expansion,
all flags are true and the shared singleton rule is vacuous.

## Hand checks for tightness

**Nesting at r = 1.** Use positions 0 through 6 with y at 3. Take the
three disjoint edges (0,1), (2,4) and (5,6), plus the six edges from y.
All edges fit one queue, as seen by ordering their left and right ends
nondecreasingly in [q1](Five/Sharp.lean). Thus three edges do not suffice.

**Nesting at r = 2.** Place y at 10 among positions 0 through 20 and join
it to every other position. Take the five disjoint rainbows below.

| Outer | Inner |
|---|---|
| (12,20) | (15,19) |
| (8,18) | (14,17) |
| (7,16) | (9,11) |
| (4,13) | (5,6) |
| (0,3) | (1,2) |

Put the inner edges and the star edges to positions 5 through 17 in
one queue. Put the outer edges and the remaining star edges in another.
Within each queue both coordinates are nondecreasing in the order given
in [q2](Five/Sharp.lean). Thus there is no three-rainbow. Lean checks both lists
directly. The optional [search](scripts/nesting.py) illustrates how to
find examples with Python 3.

**Two-spoke.** Use groups {0,1,2} and {3,4,5,6}. Take g = 1, p = 4 and
q = 5. Join g to 3 and 6, and join all three vertices of the first group
to both 4 and 5. The two lists (0,4), (0,5), (1,5), (1,6) and
(1,3), (1,4), (2,4), (2,5) are queues. All three common neighbours occur.

For the [nesting argument](Five/Shortcuts.lean) with a common cut j
after reflection, compare the right ends at index max(1,j) in one-based
numbering. Use the farther one when j = 0 and the nearer one otherwise.
Only these two pivot adjacencies matter once the cut is known.

## The construction and the finite chain argument

| Result | Hypotheses and constants |
|---|---|
| [Ramsey.pairs](Five/Ramsey.lean) | Finite colours on increasing pairs suffice. There is no symmetry assumption. The recursive bound need not be optimal. |
| [lem:chain-bound](Five/ChainBound.lean) | Three homogeneous copies suffice to compare overlapping records and prove transitivity. The proof uses k+1 for monotonicity and combining rainbows. Connectivity propagates direction, and the ambient graph may have extra edges. |
| [Shortcuts.chainBound](Five/ChainBound.lean) | Retain connectivity of H−S. If that part is nonempty, require just one edge from it to S. This replaces connectivity of H and nonemptiness of S and permits isolated shared vertices. |
| [H_d and the copies](Five/Realization.lean) | The lower bound uses only the embedding, distinctness outside S and edge preservation. Exactness after deletion is independently checked by [`afterDeletion`](Five/Extras/Deletion.lean). |
| [Ω_d](Five/KonigLimit.lean) and [restriction](Five/Transfer.lean) | Two vertex comparisons encode a state. Arbitrary group labels and empty groups can be discarded. Injectivity and preservation of edges between private vertices suffice for restriction. |
| [König](Five/Konig.lean) | Finite nonempty levels and composable projections suffice. No surjectivity is used. Mark states reached from infinitely many chosen later states, then use finite pigeonhole at the next level. |
| [lem:expansion-chain-bound](Five/Limit.lean) | Eventual preservation of edges, membership, privacy and strict comparisons suffices for each finite witness. The depth may depend on the witness. |

For the weaker chain lemma, fix a private group U. If no edge leaves
it, connectivity of the private part puts every private vertex in U.
The assumed edge to S then leaves U, a contradiction. Thus a positive
class UW can be prepended to UU whenever UU is positive. This costs
at least one unit of height. [`privateFromExit`](Five/ChainBound.lean) proves the private bound.
Both applications obtain the required edge from connectivity of H and
nonemptiness of S, then invoke `Shortcuts.chainBound`.

## Fan placement and internal classes

| Result | Hypotheses and constants |
|---|---|
| [Maximality](Five/Chains.lean) and [eq:count](Five/FanTools.lean) | Positive weights and the chain budget suffice. The proof of the numerical count needs only the left spokes. No fan or internal-height assumption enters. |
| [Placement](Five/Placement.lean) | The forest fields imply disjointness. A tail suffices for avoiding any finite set. |
| [lem:nine](Five/SideShortcut.lean) | The inclusive bound nine can be lowered to eight, or seven if K contains an edge. Each side has at most 4 − h(KK) groups. Eight external groups is an upper bound, with sharpness unresolved. |
| [lem:selection](Five/FanTools.lean) | [Part (a)](Five/Extras/Bounds.lean) works for every n. Part (b) requires injectivity separately at each end, without disjointness across ends. The constant rank argument is unchanged. |
| [lem:fanedges](Five/FanTools.lean) | Part (a) needs only the four disjoint edges and the spokes. Three fail for this local argument by sharp_one. Part (b) needs distinct Q ends only. Three suffice because the median rule leaves at most two exceptions. Two fail locally by [fanTwo](Five/Shortcuts.lean). |
| [lem:escape](Five/FanTools.lean) | Part (i) uses only the first endpoint's membership and four late pairs. Part (ii) uses a complete bipartite graph on two vertices per side. |
| [lem:marked-edge](Five/InternalThree.lean) | The proof applies to subgraphs. When S = T, use the spoke from s directly. Six heads suffice for the side step, as proved separately below. F_N uses seven heads per side. |
| [lem:isolation](Five/Extras/CaseAnalysis.lean) | Weight four fixes the sole possible group per side. Two exceptions per side suffice. The one-step proof only needs [finiteness](Five/Isolation.lean). |
| [lem:no-internal-three](Five/Extras/CaseAnalysis.lean) | The three rank descents in the original proof can be replaced by [one application inside a three-rainbow](Five/Isolation.lean). |
| [lem:rich](Five/InternalTwo.lean) | Freshness and height two can both be dropped. The nested pair gives height at least two. In `outsideHeads` a single tail avoids both outer endpoints and all exceptional heads. The central-head argument applies to the original fan. |

### Six path edges suffice locally

[Shortcuts.sideBow](Five/SideShortcut.lean) needs only t and six heads.
In a one-queue order, a path edge on one side of s must touch the
extreme vertex on that side, or the spoke to that extreme encloses it.
Each extreme meets at most two path edges. At most one edge can straddle
s, since it must join the two nearest vertices. This accounts for at
most five edges. [pathFive](Five/SideShortcut.lean) verifies the sharp
example with successive path positions 1,0,2,4,6,5 and hub 3.

### Height two

The constants in [lem:no-internal-two](Five/InternalTwo.lean) have
different roles. Six disjoint two-rainbows are
needed for this application of nesting at r = 2. The eight triples supply six
interior indices and two witnesses at the extremes. In the straddling
case it suffices to compare m₈ with p₂ through p₇, as in
[sixLeft](Five/InternalTwo.lean). The proof of [sameGroup](Five/InternalTwo.lean)
uses only three m vertices and works in either group order. Thus the
preliminary deduction that a different group lies to the right can
be delayed until [stay](Five/InternalTwo.lean), where it is needed.
The six patches must be disjoint. The [tail argument](Five/InternalTwo.lean)
allows us to drop the additional separation check between a patch and
the inner fan. The stronger geometric property is still proved in
[`patch_triangle`](Five/Extras/CaseAnalysis.lean). The final internal bound is just arithmetic.

### Within-group reversal

Both proofs handle the two possible orientations directly, including
the case of an m vertex after y. Reflection is still used. The separate
[within-group reversal theorem](Five/Extras/Reversal.lean) checks the symmetry
described in the paper. Neither theorem depends on it.

## Section 5 and completion

| Lemma | Hypotheses and possible changes |
|---|---|
| [O](Five/Tools.lean) | Opposite endpoint orders, distinct middle witnesses and the two unit bounds suffice. Neither the two boundary edges nor betweenness of the groups is used. |
| [S-prime](Five/Tools.lean) | For each push inequality one needs the edges from the comparison t and the extreme t to c, plus the edge joining the chosen t and w. Distinctness between different w vertices is unnecessary. The fourth t supplies the outer comparison when w crosses c. Three fail by [primeThree](Five/Shortcuts.lean). |
| [S](Five/Tools.lean) | Infinitude is used only to synchronize two comparisons and thin by sides. Four already synchronized triples suffice by [squareFour](Five/Tools.lean). |
| [boundary-pairs](Five/Heavy.lean) | After the two unit bounds are proved, at most two triples can use any fixed middle group. See [middleThree](Five/Heavy.lean). |
| [heavy](Five/Heavy.lean) | At height two, every intermediate group works. No canonical choice is needed. An actual middle edge and strict rank growth exclude height three. |
| [middle-independent](Five/UnitOne.lean) | The exclusion for a given T needs no fan at M. Escape supplies existence only for the independence corollary. |
| [P1](Five/UnitOne.lean) | The infinite family from escape already has height at least two. Only A and B need testing, so the separate finite counts in the other groups can be omitted. The second assertion uses only the left end of the first edge and right end of the last as common neighbours. |
| [unit-one](Five/UnitOne.lean) | S-prime works on either side, so no global reversal is needed before testing z and v. In G = M, five triangles suffice for three disjoint spans by [fiveTriangles](Five/UnitOne.lean). |
| [R](Five/Unit.lean) | Positivity and maximality suffice. The base-to-middle exclusion uses a full chain and the single-group case. |
| [spokes](Five/Unit.lean) | Test independence at the ends of the pair from R regardless of whether a third group exists. Only a remaining group needs the three-spoke chains. |
| [two-groups](Five/Unit.lean) | The three slots come directly from the chain bound. Maximality supplies two occupied slots via R. No exact count of intermediate groups is needed. |
| [outside-three-neighbours](Five/Unit.lean) | Three witnesses give the median. Once XR is nonmaximal its weight is at most three, so the unspecified enclosing class need not be named. |
| [unit](Five/Unit.lean) | Synchronize just three pairs at each selection. The explicit hypothesis of unit height follows from heavy. The four groups need no explicit sorting by [row and first](Five/Unit.lean). |
| [completion](Five/Conclusion.lean) | A seed edge suffices. [crossExists](Five/CaseShortcuts.lean) uses escape instead of sorting the four-clique. |

### Local sharpness of the two thresholds

**Fan edges between groups.** In [fanTwo](Five/Shortcuts.lean) take
P = {0,1,2}, Q = {3,4} and x = 1. The disjoint edges (0,3) and
(2,4) have all four ends joined to x. The only cross edges in order
are (0,3), (1,3), (1,4), (2,4). These fit one queue. This example
tests precisely the star and disjoint-edge argument.

**S-prime.** In [primeThree](Five/Shortcuts.lean) put 0,1,2 in P and
3 through 9 in C, ordered numerically. Use p = (0,1,2), t = (5,6,7),
w = (3,4,9) and c = 8. The three triples satisfy the required adjacency,
order and distinctness conditions. Each list below is nondecreasing
in both coordinates.

| Class | Edges in a single queue |
|---|---|
| CC | (3,5), (4,6), (5,8), (6,8), (7,8), (7,9) |
| PC, first queue | (0,3), (1,4), (1,6), (2,7), (2,8), (2,9) |
| PC, second queue | (0,5), (0,8), (1,8) |

Thus CC is unit and PC has no three-rainbow. Four triples are necessary
for the stated local implication.

### Why five triangles suffice

Sort five disjoint triangles by first vertex. Last vertices increase by
non-nesting. If the first span reaches the third, compare the middle
vertex of the second triangle to the first vertex of the third.
On one side the first triangle encloses the left edge of the second.
On the other, the third encloses its right edge. Both contradict the
unit bound. Applying this to consecutive triples gives disjoint spans
for triangles 1, 3 and 5. See [fiveTriangles](Five/UnitOne.lean).
