# Verification report for the five-queue lower bound

This report maps the lower-bound proof in [Some Planar 3-Trees Require Five Queues](../tex/planar_3trees_5queues.pdf)
to its Lean formalization. Section names and labels such as `lem:chain-bound`
refer to the [LaTeX source](../tex/planar_3trees_5queues.tex).

The [theorem and build instructions](README.md) give the exact result
and how to check it. The [claim index](#machine-checked-claims) connects
the mathematical steps to their Lean proofs. The section on
[interpretations](#interpretations-and-explicit-intermediate-steps)
explains which details require care when reading the manuscript.
The formalization requires no increase in the stated constants.

## Terminology

- A **group** is an interval in the vertex order. The **class** AB
  consists of the edges with an end in each of A and B. It is internal
  if A = B and cross otherwise. A positive class contains an edge.
- **Height** is the maximum number of pairwise nested edges in the class.
  A unit class has height one. A **chain** orders positive classes by
  strict containment of their group intervals, subject to the
  [shared boundary condition](Five/Groups.lean). Its sum of heights
  is at most four in the expansion. The [weight](Five/Chains.lean) of
  a class is the largest such sum for a chain starting there.
- For A < B, an **intermediate group** M lies strictly between them
  and contains a common neighbour of the endpoints of an AB-edge.
  The classes AM and MB are **spokes**.
- A [fan](Five/Fans.lean) follows an edge through successive face
  insertions that retain it. The inserted vertices are the **heads**.
  Consecutive heads are adjacent. Each is adjacent to both base vertices.

## What the two proofs share

Both proofs use the same [stacking certificate](Five/Realization.lean),
[finite chain bound](Five/ChainBound.lean) and [contradiction from an
ordered expansion](Five/Conclusion.lean). Their only difference is how
they pass from arbitrarily deep finite levels to consistent comparisons.

The [König route](Five/KonigLimit.lean) uses compatible restrictions.
The [ultrafilter route](Five/UltraLimit.lean) only needs one grouped
order at each depth. It uses the restriction from H_d to its private
vertices, with no maps between distinct levels. A single
[transfer argument](Five/Transfer.lean) handles both notions of agreement.
In the ultrafilter route comparisons may oscillate along the natural
numbers. What matters is simultaneous agreement on a set of depths
belonging to the ultrafilter.

### Shared case analysis and additional checks

| Manuscript | Argument used in both proofs | Also checked |
|---|---|---|
| `lem:isolation`, `lem:no-internal-three` | [Finite isolation](Five/Isolation.lean) and one application of the marked-edge lemma to an innermost edge | [At most four exceptions and the three iterations](Five/Extras/CaseAnalysis.lean) |
| `lem:rich` | [Shortcuts.rich](Five/InternalTwo.lean) uses one tail to avoid both endpoints and all exceptional heads | [The statement with explicit freshness and height assumptions](Five/Extras/CaseAnalysis.lean) |
| `lem:boundary-pairs` | [middleThree](Five/Heavy.lean) bounds the number of triples directly by two using the two unit spokes | Both orientations of `lem:O` and the full boundary-pairs conclusion |
| `lem:unit-one` | [fiveTriangles](Five/UnitOne.lean) gives three separated spans from five ordered triangles | [The infinite family in `Triangle.separated`](Five/Extras/CaseAnalysis.lean) |
| Completing the Proof | [Escape and maximum weight](Five/CaseShortcuts.lean) yield a maximal cross class | [The four-clique and ascending chain proof](Five/Extras/CaseAnalysis.lean) |

[Within-group reversal](Five/Extras/Reversal.lean) is verified separately. Neither final proof
needs it. The marked graph has seven heads per side.
Six suffice for the local path argument. Seven are needed to extract the
four disjoint alternating edges used in `lem:marked-edge`.

## Machine-checked claims

The names below are local to the linked files. [Check.lean](Check.lean)
prints selected dependencies and audits all the project theorems.

| Manuscript | Source and claims |
|---|---|
| Introduction (height and rank) | [Height](Five/Height.lean) proves attainment under a bound, empty height, positive rank of an edge, strict rank growth and `layoutBound`. |
| Groups and Chains | [Groups](Five/Groups.lean) defines the classes, spokes and chain relation, and proves `classBound` and `sum_heights`. |
| Fans and Placement of Fans | [Fans](Five/Fans.lean) proves disjoint descendants, common neighbours, paired fan edges, side-face descriptions and fresh tails. |
| Nested Edges and Common Neighbours | [Common](Five/Common.lean) proves reflection, `lemNesting`, `medianRule` and `twoSpoke`. |
| The Ordered Expansion and Placement of Fans | [Expansion](Five/Expansion.lean) defines the interface and proves `reflect`. See [Reversal](Five/Extras/Reversal.lean) for `reverseGroups` and [Bounds](Five/Extras/Bounds.lean) for infinitude. |
| `lem:chain-bound` | [Ramsey](Five/Ramsey.lean) proves `pairs`. [ChainBound](Five/ChainBound.lean) proves uniformity of records, monotonicity, the interval partition, combination of rainbows, the private bound and `Shortcuts.chainBound`. The connected case `chainBound` supplies the edge into the shared set. |
| The Ordered Expansion (construction of H_d, `fig:side-faces`) | [Realization](Five/Realization.lean) proves `connectedPrivate`, `connected`, `stacked`, `copies`, `afterDeletion` and `grouped`, and constructs the infinite `forest`. [Deletion](Five/Extras/Deletion.lean) verifies `afterDeletion`. |
| The Ordered Expansion (compatible orders and `lem:expansion-chain-bound`) | [Konig](Five/Konig.lean) proves the compatible branch lemma. [KonigLimit](Five/KonigLimit.lean) verifies the finite states and projections. [UltraLimit](Five/UltraLimit.lean) gives the alternative. [Limit](Five/Limit.lean) builds the order, groups and expansion using [Transfer](Five/Transfer.lean). |
| The Ordered Expansion (maximality and `eq:count`) | [Chains](Five/Chains.lean) proves `fullMax` and `maximality`. [Bounds](Five/Extras/Bounds.lean) proves `noExtension`. [FanTools](Five/FanTools.lean) proves `eqCount`. |
| Placement of Fans and Tools for Fans | [Placement](Five/Placement.lean) verifies disjointness. [FanTools](Five/FanTools.lean) proves `lemNine`, `selectionB`, `fanEdgesA/B`, `escape` and `escapeTwo`. [Bounds](Five/Extras/Bounds.lean) proves `selectionA`. |
| Internal Classes (Height Three) | [InternalThree](Five/InternalThree.lean) verifies F_N, both sides, `markedEdge`, the fan embedding and `cleanMarked`. [Isolation](Five/Isolation.lean) proves `finiteIsolation` and `Shortcuts.noInternalThree`. |
| Internal Classes (Height Two and `lem:internal`) | [InternalTwo](Five/InternalTwo.lean) proves `outsideHeads`, `Shortcuts.rich`, the eight triples and six disjoint patches, both nesting steps, `noInternalTwo` and `internalOne`. |
| Case Analysis (Tools) | [Tools](Five/Tools.lean) proves `lemO`, `lemSprime` and `Batch.lemS` with both vertex orientations. |
| Heights Four to Two | [Heavy](Five/Heavy.lean) proves `Batch.boundaryPairs` and `heavy`. Every maximal class has height one. |
| Height One | [UnitOne](Five/UnitOne.lean) proves `middleIndependent`, `clP1`, `clP1Three`, `Shortcuts.fiveTriangles` and `unitOne`. |
| Fan Edges Between Intermediate Groups | [Unit](Five/Unit.lean) proves `lemR`, `spokes`, `twoGroups`, `outsideThreeNeighbours` and `unit`. |
| Completing the Proof (lower bound in `thm:main`) | [CaseShortcuts](Five/CaseShortcuts.lean) proves `crossExists` and `maximalExists`. [Conclusion](Five/Conclusion.lean) derives `OrderedExpansion.false`. [Finish](Five/Finish.lean) discharges the four-queue assumption. |

## Interpretations and explicit intermediate steps

- **Rank (Introduction).**
  A rank witness of positive size consists of the specified
  outer edge and an arbitrary rainbow strictly inside it. Size zero is
  allowed as a default. Heights and ranks are used with bounded witnesses.
- **Shared boundaries (Groups and Chains).**
  A shared boundary of properly nested closed intervals is
  a common left or common right boundary, including a singleton inner
  interval. The implementation tests both endpoint names independently
  of the order in which a pair is written.
- **Fan indexing (`sec:fans`).**
  Index zero names h₁. Paired edge i uses heads 2i and
  2i+1 in Lean. The forest allows a missing third corner in the expansion.
  The statement that the first head is adjacent to z is used only when z
  survives the deletion, as specified in *Placement of Fans*.
- **Within-group reversal (`sec:basic`).**
  Within-group reversal can exchange which cross edge
  contains the other. The invariant is nesting within the same class.
  The proof makes no assertion of global preservation between classes.
- **Nesting (`lem:nesting`).**
  Adjacency already implies avoidance of y by looplessness.
  In the case j = 0 the extra edge uses the farther right end. In the
  case j > 0 it uses the nearer right end of the two j-th edges. The
  within-group version follows by taking the internal class as the graph.
- **Median rule and two spokes (`lem:sandwich`, `lem:two-spoke`).**
  The median rule takes the three vertices in their order
  directly. For the two-spoke lemma, the three values of the injection
  mean before g, equal to g and after g. The two excluded cases exhibit
  the three edges in the proof. The reverse group order swaps their ends
  and reverses their sequence.
- **Finite chain bound (`lem:chain-bound`).**
  Ramsey colours increasing pairs by all comparisons
  within and between the two copies. A recursive bound suffices.
  The proof uses three copies to compare overlapping records
  and prove transitivity of the grouping relation. The assumption
  k ≥ 2 supplies them. Connectivity of H−S gives a uniform direction
  and connectivity of H supplies an edge leaving each private group.
  Chain weights are attained finite sums. The proof of the private bound
  needs only one such exit edge per group.
- **Stacked copies (`fig:side-faces`).**
  The graph with the stacking certificate is the
  ambient graph on m pairs plus the outer triangle. Each H_d includes
  uv, both base vertices and both trees of heads. `Tree.Link` lists
  its edges before dropping u and v. `Face.child` permutes the surviving slots
  when forming a child. `move`, `index` and `slot_eq` translate between
  this convention and stable slot names. For m > 0, `afterDeletion`
  proves the edge equivalence in both directions after deleting z₀
  and every tᵢsᵢ₊₁. The lower bound itself only needs the forward
  inclusion of the copies in the stacked graph.
- **Finite witnesses (`lem:expansion-chain-bound`).**
  The chain bound is required for actual finite rainbow
  witnesses. Singleton chains give finite class bounds. Choosing maxima
  then recovers the manuscript's chain sum. An infinite chain violating
  the bound would already contain a violating finite prefix.
- **Restriction of orders (`sec:expansion`).**
  A state stores two non-strict comparisons, so renaming
  a group leaves the state unchanged. Restriction keeps only the image
  of the surviving group map. For positive classes, interval inclusion
  and strictness can be read off from their endpoints. No intervening
  group has to survive. The bound needs the implication from a chain
  on the smaller graph to one on the larger graph. `Grouped.restrict`
  proves this even for an injective edge-preserving map of private
  vertices. The projections compose. They need not be surjective.
- **Limit order (`sec:expansion`).**
  Before a vertex is born, `view` uses a default base
  vertex to make it a total function. The proof of `stable` compares
  actual vertices once both have appeared. Quotienting the resulting
  group preorder by ties gives the group names. Representatives,
  endpoints, nesting comparisons and edges in a finite witness all
  stabilize at a common depth. This also handles classes with shared
  endpoints. The deleted vertices u and v are absent from the vertex
  type, so a slot containing either gives no adjacency in the limit.
- **Marked edges (`lem:marked-edge`).**
  Copies are expressed by an equality criterion for their
  images and by preservation of each required edge. This allows extra
  ambient edges, including fan edges between consecutive marked pairs.
  Sorting the names S,T of the groups does not interchange the actual
  hub s with t. When S = T, any side vertex outside that group is adjacent
  to the original s. This justifies the path step even with sorted names.
- **Alternative proof of `lem:no-internal-three`.**
  In [CaseAnalysis](Five/Extras/CaseAnalysis.lean), the discarded indices lie
  in the first N+8. The next fan starts in stw₁ on the first side.
  The rank inequalities only require
  strict enclosure, so subsequent disjointness from the previous copy
  is unnecessary.
- **Paired fan edges (`lem:rich`).**
  Sort three pairs with the same comparisons to a,b.
  In the straddling case the middle pair either spans the outer edge or
  one adjacent pair supplies the second head in a forbidden gap.
- **An edge inside six edges at y (`lem:no-internal-two`).**
  The side faces for the two ends of the pair 3i,3i+1
  are indexed by 3i and 3i+2. The central face gives m. The reversed
  case is written in the original order as (p₁,m₁) enclosing (pⱼ,qⱼ)
  enclosing (p₈,y). This avoids the within-group reversal used in the
  manuscript. The side-face definition in *Fans* covers the initial face
  yg₀g₁ with g₀ = hₖ₊₁, so it also covers the first triple.
- **Six fans stay in S (`lem:no-internal-two`).**
  The inner fan starts in the face pᵢqᵢmᵢ.
  A fresh tail suffices to avoid the endpoints of the first outer edge.
  Each separate wing includes its own base head in its support.
- **Square triples (`lem:Sprime`, `lem:S`).**
  The two orders of the group names and the two
  vertex orientations are handled with explicit witnesses. The comparison
  of tₖ,wₖ is split in both directions when using the internal bound.
- **Maximal classes of height at least two (`lem:heavy`).**
  The middle edge is obtained by sorting an attained
  rainbow. In the two-group case both groups work.
- **Disjoint spans (`lem:unit-one`).**
  The manuscript and both Lean proofs use five triangles ordered by
  their first vertices. Triangles 1, 3 and 5 have pairwise disjoint spans.
  The separate result `Triangle.separated` gives an infinite family by
  applying the transitive two-colour Ramsey lemma to first vertices
  and taking alternate members.
- **Maximal unit classes (`lem:unit`).**
  Chain inequalities are checked for Q before A,
  between A and X, between X and Y, and after Y. The four-group argument
  uses the three available classes at the least group and its reflection.
  The last step also checks equality with P and Q by using both rows.

## Scope of the result

The conclusion is existential. It supplies no particular finite example or
size bound. The equivalence with planar 3-trees and the known
upper bound of five remain external. No theorem about general 3-trees is
used.
