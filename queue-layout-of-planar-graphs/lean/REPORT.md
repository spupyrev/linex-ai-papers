# Verification report for the 33-queue upper bound

[Theorem](README.md#theorem) · [Build and check](README.md#build-and-check) · [Machine-checked claims](#machine-checked-claims) · [Supplementary results](#supplementary-results)

## Scope

[Q33.planar_queue_bound](Q33/Main.lean) proves Theorem 1 of
[Tripod Reordering: A 33-Queue Layout of Planar Graphs](https://arxiv.org/abs/2611.14817v1)
for every finite simple graph satisfying [Q33.Planar](Q33/Planar.lean).
The construction supplies every intermediate hypothesis. The equivalence
of combinatorial planarity with plane drawings and the 22-queue bound for
bipartite planar graphs (Theorem 2) are outside this certificate.

Labels such as `thm:main` refer to `queues33.tex` in the
[arXiv source archive](https://arxiv.org/src/2611.14817v1).
[Check.lean](Check.lean) audits the main result and all other theorems
in the imported project modules.

## Proof overview

1. Split the graph into components. Edgeless components are immediate
   and any component of at most 67 vertices admits the bound by size.
   For larger components `PhaseC.triangulate` gives a connected triangulation
   with an injective edge-preserving map from the component.
2. Build the BFS decomposition and quotient on that triangulation.
   `Setup.slot_orders` and `Setup.corner_orders` supply the two inputs to
   [`Setup.walk_of_orders`](Q33/PhaseC/SlotRotation.lean). The construction treats empty paths directly,
   so the leaf-triangle insertion is not needed (see below).
3. `Setup.walk_of_orders` combines the positive-level and outer tripods.
   `Setup.walk_of_links` chooses a single sibling order and gives
   `PhaseB.WalkData (S.reorder r).base ℕ`. The level-one order is preserved.
4. [`Setup.ports`](Q33/PhaseC/Complete.lean) applies `WalkData.toPorts`.
   `Ports.layout_of_ports` feeds `Ports.toData` into `PhaseA.phaseA`.
   The count is `3 × (5 × 2) + 1 + 2 = 33`. Pull the layout back with
   `QueueLayout.pull` and concatenate the component orders with `combine`.

The track argument uses one general slot tree for ordinary and degenerate
regions. [Tracks.lean](Q33/P3T/Tracks.lean) defines the apex height rule,
the order within tracks and the order of triangle corners.
[GT.lean](Q33/P3T/GT.lean) proves track planarity by recursion.
The component and tower proofs then give the two level queues and the
three binding queues. [Classes.lean](Q33/PhaseC/Classes.lean) uses
`Setup.owner_contains` to relate each binding edge to the assigned face.

## Machine-checked claims

[Queue assignment and component bounds](#queue-assignment-and-component-bounds) ·
[Port order](#port-order) ·
[Triangulation and separation](#triangulation-and-separation) ·
[Tripod recursion](#tripod-recursion) ·
[Boundary labels](#boundary-labels) ·
[Quotient queues](#quotient-queues) ·
[Rotation and binding edges](#rotation-and-binding-edges) ·
[Final assembly](#final-assembly)

### Queue assignment and component bounds

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| Introduction, rainbow characterization (HR92), easy direction | `QueueProof.QueueLayout.noRainbow`, `Five.layoutBound` | proved |
| Introduction, converse for a fixed order | `Q33.layoutOfBounded`, `Q33.twoQueues` | proved |
| `sec:new-path-reordering`, expansion `Ĥ^△` | `Q33.PhaseA.Data.Family`, `Data.Expanded`, `Data.xpos` | defined |
| `lem:new-path-order`, per queue (no 3-rainbow) | `Q33.PhaseA.Data.noThree`, core `Data.core` | proved from Phase A hypotheses |
| `lem:new-path-order` (no 11-rainbow) | `Q33.PhaseA.Data.noEleven` | proved from Phase A hypotheses |
| ten queues of `Ĥ^△` | `Data.familyQueues` (2 per family), `Data.tenQueues` | proved |
| `sec:new-compatibility`, order by layer, tripod, port | `Data.key`, `Data.ord` (`Data.key_inj` uses `sep`) | proved |
| inter-bag edges, 30 queues | `Data.dir`, `Data.col`, `Data.qval_no_nest` (cases with `tri a ≠ tri b`) | proved |
| intra-layer intra-bag edges, 1 queue | `Data.qval_no_nest` (blocks of at most three vertices) | proved |
| inter-layer intra-bag edges, 2 queues | `Data.Cross`, `Data.crossNoThree`, `Data.crossQueues` | proved from `noncross` |
| proof of `thm:main`, count `30 + 1 + 2` | `Q33.PhaseA.Data.layout`, `Q33.PhaseA.phaseA` | proved |
| reduction to connected inputs | `Q33.combine`, `Q33.planar_comp`, `Q33.connected_layout` | proved |
| small inputs | `Q33.smallLayout` (≤ `2k+1` vertices), `Q33.edgelessLayout` | proved |
| deleting added vertices and edges (`sec:preprocessing`, last paragraph) | `QueueProof.QueueLayout.pull` in `Q33.connected_layout` | proved |

### Port order

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| `sec:tripod-decomposition`, `lem:new-structure`(iii), intra-tripod noncrossing | Phase A fields `sep`, `layer_adj`, `miss`, `noncross` for the vertices of the layered partition | proved by `tri_sep`, `tri_miss`, `tri_noncross` and `Setup.base` |
| `sec:preprocessing`, `sec:new-quotient`, `lem:new-structure`(i),(ii) | rotation fields of `Ports` | proved via `Setup.walk_of_orders` and `WalkData.toPorts` |
| `sec:new-assignment`, `thm:outerplane-drawing`, `lem:multi-p3t` | Phase A fields `queue`, `binding_parent`, `binding_lev`, `lev_mono`, `comp_mono` | proved via `Setup.base`, `GTower.bind_queue` and `GC.queue` |
| `sec:new-path-reordering`, at most one interval meets all three ports | `Q33.PhaseB.Ports.atMostOne` | proved from `Ports` |
| port names `α, β, γ` and the order `β ≺ α ≺ γ` | `Ports.alpha`, `Ports.beta`, `Ports.rankIn`, `Ports.rank` | defined |
| proof of `lem:new-admissible-ports`, pattern `α…β…γ…α` | `Ports.beta_lt_gamma`, `Ports.alpha_split` | proved from `Ports` |
| `lem:new-admissible-ports`(i) | `Ports.levelPorts` | proved from `Ports` |
| binding edges of a child cannot span a port (full rotation) | `Ports.noSpan` | proved from `Ports.sector`, `Ports.port_low` |
| `lem:new-admissible-ports`(ii) | `Ports.bindingPorts` | proved from `Ports` |
| Phase B.2 ⇒ Phase A | `Q33.PhaseB.Ports.toData`, `Q33.PhaseB.Ports.layout_of_ports` | proved |

### Triangulation and separation

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| BFS layering | `Q33.PhaseC.layer_adj`, `Q33.PhaseC.exists_parent` | proved |
| Jordan curve theorem (separation by cycles), used implicitly throughout | `Q33.PhaseC.even_is_boundary`, `exists_sides`, `side_vertex`, `side_walk` | proved |
| Euler's formula for connected planar inputs | `Q33.PhaseC.euler_connected` | proved |
| `sec:preprocessing`, augment to a plane triangulation | `Q33.PhaseC.triangulate` (corner cycles and face centres; `Tri.T`, `Tri.rot`, `Tri.euler_T`, `Tri.T_connected`, `Tri.long_of_card`) | proved |
| Sperner's lemma (`sec:tripod-decomposition`, cites AZ10) | `Q33.PhaseC.sperner` (mod-2 count over darts) | proved for triangulated maps |
| tree paths from interior vertices reach the boundary | `Q33.PhaseC.interior_nbr`, `hit`, `hit_not_interior`, `interior_before` | proved |
| tricoloured face and its three disjoint paths | `Q33.PhaseC.tripod_step` | proved, given the boundary parity |
| a vertex off the boundary is interior or exterior; interior vertices have no edges to the outside | `Q33.PhaseC.interior_or_exterior`, `nbr_closure`, `no_edge_to_outside` | proved |
| even subsets of a simple cycle are empty or the whole cycle | `Q33.PhaseC.SimpleCycle.even_constant` | proved |
| Jordan curve theorem: a simple cycle has exactly two sides, each connected | `Q33.PhaseC.SimpleCycle.jordan_sides` | proved |
| a region bounded by a simple cycle splits along a chord into two disjoint regions | `Q33.PhaseC.chord_split` | proved |
| cut along a chord with list boundaries, allowing degenerate pieces | `Q33.PhaseC.region_cut` (`SimpleCycle.ofList`, `cut_one`, `cut_two`, `cut_chains`) | proved |
| tree paths as walks with distinct vertices | `Q33.PhaseC.upDarts`, `upDarts_chain`, `upDarts_nodup` | proved |
| the chord through a face: tree path, face edge, tree path | `Q33.PhaseC.chordOf`, `chordOf_chain`, `chordOf_head`, `chordOf_last`, `chordOf_nodup`, `chordOf_inner`, `chordOf_touch` | proved |
| boundary arcs `Y`, `Z ++ X` of a closed boundary `X ++ Y ++ Z` | `Q33.PhaseC.arcs_of_split` | proved |
| chord ends lie on the boundary | `Q33.PhaseC.hit_mem`, `Bdry.mem_of_onBoundary`, `Bdry.not_interior` | proved |
| cut of a region along any chord between two boundary vertices | `Q33.PhaseC.chord_cut` (with `ChordOK`, `chordOf_ok`) | proved |
| a tree path avoiding the boundary of a side stays interior to it | `Q33.PhaseC.path_interior_side` | proved |
| a nonempty side has a boundary of length at least three | `Q33.PhaseC.closed_length`, `Bdry.ofClosed` | proved |

### Tripod recursion

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| first cut of the tripod step (chord `w₁ … v₁ v₂ … w₂`) | `Q33.PhaseC.first_cut` | proved |
| second chord `w₃ … v₃ v₁` is a chord of the side containing `t₀` | `Q33.PhaseC.chord2_ok` | proved, given the third path interior to that side |
| second cut, including: the third tree path is interior to the side of `t₀` and both chord ends lie on its boundary | `Q33.PhaseC.second_cut` (`not_chord_vert`, `path_interior_side`) | proved |
| third cut along the face edge `v₂v₃` | `Q33.PhaseC.third_cut` | proved |
| **one step of the tripod recursion**: tricoloured face, three disjoint paths, and the split into `R₃, R₂, R₁, T₀` with `T₀` the face itself | `Q33.PhaseC.tripod_split` (`after_first`, `Splits`, `part_eq_face`) | proved |
| termination: `R₁, R₂, R₃` are smaller than the region | `Q33.PhaseC.split_sizes` | proved |
| partition: an interior vertex off the new tripod is interior to one of `R₁, R₂, R₃` | `Q33.PhaseC.step_partition` | proved |
| Sperner's hypothesis from the boundary list; three coloured arcs give an odd count | `Q33.PhaseC.sperner_count`, `three_runs`, `runArc_odd` | proved |
| **the tripod recursion**: interior vertices of a region are partitioned into tripods of at most three vertical paths | `Q33.PhaseC.exists_good`, `tid_spec`, `tid_child` | proved |
| **layered partition of a triangulated map** (partition part of the planar product structure theorem, layered width 3) | `Q33.PhaseC.root_tree`, `tid_spec`, `tri_sep` | proved |
| `lem:new-structure`(iii) for the first recursive region: vertices interior to `R₃` have no edge to `p³` | `Q33.PhaseC.path3_interior`, `sep_R3` | proved |
| `lem:new-structure`(iii) for the second region: vertices interior to `R₂` have no edge to `p²` | `Q33.PhaseC.sep_R2` (boundary parity propagated along the chord, `edge_parity`, `prop_walk`, `Bdry.cycle_two`) | proved |
| `lem:new-structure`(iii) for the third region: vertices interior to `R₁` have no edge to `p¹` (at `v₁`, both boundary darts of `T₀ + R₁` lie on the face `t₀`) | `Q33.PhaseC.sep_R1`, `sep_v1` | proved |
| exterior form of the separations: `R_j` has no dart at any vertex of `p^j` | `Q33.PhaseC.ext_R1`, `ext_R2`, `ext_v1` (`sep_R1`, `sep_R2` are corollaries) | proved |
| **`lem:new-structure`(iii) for the whole recursion**: of two distinct tripods, one has a path with no edge to the other (`miss`, for non-outer vertices) | `Q33.PhaseC.child_miss`, `later_miss`, `tri_miss` | proved |
| two chords of a disk with interleaved ends cross (wedge argument with the inner side of the second cycle) | `Q33.PhaseC.crossing`, `wedge`, `out_dart`, `in_dart` | proved |
| the cycle through a rung between two tree paths | `Q33.PhaseC.ladder`, `ladder_closed`, `ladder_fst_iff` | proved |
| **intra-tripod noncrossing** (`noncross`, for every pair of paths of a tripod) | `Q33.PhaseC.noncross12` (paths of `d.fst`, `d.snd`, region `R₃`), `noncross_tripod` (the other pairs by rotating the face dart, `tripod_split_at`), `tri_noncross` | proved |

### Boundary labels

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| orientation of a boundary cycle: a region contains all its darts or none; its darts at a boundary vertex are one wedge of the rotation | `Q33.PhaseC.orient_coherent`, `wedge_mem` | proved |
| a region is determined by its boundary off `∂s` and at one dart of `∂s` | `Q33.PhaseC.explicit_bdry` (`SimpleCycle.even_constant`) | proved |
| **explicit boundaries of a tripod step**: with hits `w₁, w₂, w₃` and arcs `A₃ : w₁ → w₂`, `A₁ : w₂ → w₃`, `A₂ : w₃ → w₁` of the parent boundary, `∂R₃ = A₃ ++ revWalk (chordOf d)`, `∂R₁ = A₁ ++ revWalk (chordOf (φ d))`, `∂R₂ = A₂ ++ revWalk (chordOf (φ² d))` | `Q33.PhaseC.explicit_step` (`three_arcs`, `arc_facts`, `free_dart`, `D2_face_chain`) | proved |
| label colourings: three nonempty runs refining at most three boundary segments; the run colouring has an odd number of bichromatic boundary darts | `Q33.PhaseC.refine_runs`, `runArc_odd` | proved |
| arcs of a boundary cycle are determined (as chains) by their ends and a vertex they avoid | `Q33.PhaseC.arc_chain_eq`, `D1_walk`; explicit arcs between consecutive runs `run_arc` |  proved |
| a child's boundary as a closed list `(piece of one run)(piece of another run)(inner chord vertices)`, for hits in forward or backward run order | `Q33.PhaseC.child_fwd`, `child_rev`, `fwd_closed`, `child_seg` | proved |
| **the labelled tripod step**: for a boundary in three runs, the tricoloured face of the run colouring splits the region, and each of the three parts is bounded by a closed list in three labelled segments | `Q33.PhaseC.labelled_step` (`ChildSeg`) | proved |
| the decomposition runs until regions are empty (leaves have no darts), so every face is the face of a node; vertex-free regions are split by empty tripods | `Good`, `exists_good` | proved |
| tripods of a good tree: every interior vertex lies on a path of the tripod named by `DTree.tid`, at that tripod's node | `Q33.PhaseC.tid_spec` (`DTree.tid`, `DTree.pid`, `DTree.nodes`) | proved |
| a vertex interior to a child has the tripod and path computed in that child (paths of the new tripod are interior to no child) | `Q33.PhaseC.tid_child` (`not_int_of_bdry`, `dart_of_bdry`) | proved |
| tripods are read in any subtree; every boundary segment of every region of a good tree is owned by one label (a tripod or an outer vertex), if the root segments are | `Q33.PhaseC.tid_sub`, `Q33.PhaseC.owned_sub` (`DTree.Sub`, `SegOwned`, `own`, `chord_tail_corner`) | proved |
| quotient edges: an edge between distinct labels joins the tripod of a node to a vertex on the boundary of that node's region | `Q33.PhaseC.edge_label` (`node_of_interior`, `nbr_on_bdry`, `path_not_child`) | proved |
| a nonempty tripod has a neighbour with the label of every boundary vertex of its region (Sperner colours by runs) | `Q33.PhaseC.touch_labels` (`corner_adj`, `on_bdry_of_dart`) | proved |
| top-down assignments over the tree: values of interior vertices are computed in any subtree, and subtree environments agree with the assignment on boundaries | `Q33.PhaseC.assign_subE`, `Q33.PhaseC.env_bdry` (`DTree.assign`, `DTree.upd`, `DTree.SubE`) | proved |
| levels (`levV`: one more than the least boundary level; outer vertices `0`): boundary levels differ by at most one, adjacent labels differ by at most one, a node's tripod is never below a label | `Q33.PhaseC.within_subE`, `Q33.PhaseC.lev_edge` | proved |

### Quotient queues

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| general slot trees for level components (leaf, empty split, vertex with left/top/right slots whose ends depend on empty chords), covering all degenerate regions: no two edges between two tracks cross | `Q33.P3T.GT.planar` (`GT`, `GT.hgt`, `GT.edges`, `planar_mE`, `planar_add`, `planar_base3`) | proved |
| components of the general model (root and three pendant slots): track planarity and the two level queues | `Q33.P3T.GC.planar`, `Q33.P3T.GC.queue` | proved |
| augmentation by virtual apexes keeps every edge and its end heights; owner faces of middle faces (digons and monogons included) are genuine triangles of the augmented layout when flagged, and their roles are monotone along the lexicographic face order | `Q33.P3T.GT.edges_aug`, `Q33.P3T.GT.ofaces_ok`, `Q33.P3T.GC.faces_mono` (`faces_mono'`) | proved |
| tower of general components (several children per owner face): the three binding queues | `Q33.P3T.GTower.bind_queue` | proved |
| child segments: both run pieces nonempty, coloured by the two hits, in cyclically consecutive runs, as a suffix of one run, a prefix of the next run with the first chord dart, and the rest of the chord; runs are the segments when all three segments are nonempty | `ChildSeg`, `child_seg`, `StepAt` (strengthened) | proved |
| levels are constant on segments; run levels and injective run colours of the children of a node; a tripod lies one level above the least level of its boundary | `Q33.PhaseC.lev_seg` (`seg_const_sub`), `Q33.PhaseC.node_runs`, `Q33.PhaseC.lev_tri`, `lev_within` | proved |
| slots of level components read off the tree (`toGT`, `toGC`, children by run-piece levels): slot edges are component edges, and the upper labels of every slot sit at the component addresses of its two ends (orientation of the run pieces) | `Q33.PhaseC.slot_edges`, `Q33.PhaseC.slot_inv` (`SlotRel`, `SInv`, `AtE`) | proved |
| every region is root-type (one boundary level) or a slot; every edge between distinct labels on one level is an edge of the slot layout of its level component | `Q33.PhaseC.classify`, `Q33.PhaseC.level_edge` (`up_edge`, `cyc_unique`, `cyc_not_both`) | proved |
| places: the component root and address of every tripod vertex, by recursion over the tree; slot contexts compute places, so addresses are functional | `Q33.PhaseC.place_slot`, `Q33.PhaseC.atE_unique` (`place`, `cctx`, `slot_types`) | proved |
| heights of slots in the augmented component, and owner faces of slots as owner faces of the component | `Q33.PhaseC.slot_hgt`, `Q33.PhaseC.slot_faces` (`toGT_aug`, `toGT_left`, `toGT_top`, `toGT_right`) | proved |
| faces: regions in the middle face of a slot node have only owner corners as labels; every root-type region lies on level 0 or below such a face region of the component one level down (low labels of subtrees are labels of the ancestor) | `Q33.PhaseC.face_inv`, `Q33.PhaseC.root_face` (`FaceRel`, `InFace`, `low_labels`, `slot_min`) | proved |
| slots are determined by their address, so vertices at one address of a component share a tripod; for an edge one level up, the lower end is on the boundary of the upper end's component root | `Q33.PhaseC.slot_det`, `Q33.PhaseC.atE_same`, `Q33.PhaseC.bind_edge` (`slot_cases`, `bdry_range`) | proved |
| the root tree (outer face, BFS from an outer vertex, singleton outer segments); laminarity of subtrees and uniqueness of the node of a face dart; the partition fields over the tree's tripods: `sep`, `miss` (a later tripod misses the off-chord port of its child), `noncross`, `port_low` for interior vertices, levels constant on tripods | `Q33.PhaseC.root_tree`, `laminar`, `node_unique`, `tri_sep`, `tri_miss`, `tri_noncross`, `tri_low`, `tri_level` (`child_miss`, `later_miss`) | proved |
| the tower of level components of the triangulation: components (outer triangle and component roots, a finite type), layouts, levels, parents with their owner faces, breadth-first ranks | `Q33.PhaseC.Setup.tower` (`cpar`, `cpar_lev`, `cpar_face`, `exists_crank`, `Q33.P3T.exists_rank`) | proved |
| tower vertices of all vertices (outer vertices in the outer triangle): constant on tripods, determining tripods, with the level of the component | `Q33.PhaseC.Setup.vtx_tri`, `vtx_inj`, `vtx_lev` | proved |
| **the decomposition tree as data**: every region whose boundary comes in three segments has a good tree recording, at every node, the labelled tripod step (runs, tricoloured face, the three parts with explicit boundaries in three segments) and, at leaves, the absence of interior vertices | `Q33.PhaseC.exists_good` (`DTree`, `Good`, `StepAt`, `RegOK`) | proved |
| a vertex is determined by tripod, path and layer (`Data.sep`) | `Q33.PhaseC.tri_sep`, `Setup.sep` | proved |
| `P̂3T`, binding roles: for triangles on the same three tracks, the lexicographic order by (bottom, middle, top) is weakly monotone in each role (from track planarity and totality of the in-order) | `Q33.P3T.roles_mono`, `in3_total` | proved |
| boundary parity: an odd number of bichromatic boundary darts suffices | `Q33.PhaseC.boundary_colour_even`, `sperner_bichromatic`, `tripod_step_arcs` | proved |
| edge classes of the quotient (span 1/2 for level edges, `2 +` role in the owner face for binding edges); the five classes are queues in `≺_Ĥ`; binding edges to one child component share their parent; level/binding classes join equal/consecutive levels | `Q33.PhaseC.Setup.tcls`, `Setup.queue`, `binding_parent`, `level_lev`, `binding_lev` (via `owner_corner`, `bind_model`, `level_model`, `GC.edges_sp`) | proved |
| the non-rotation fields of `Ports` (`sep`, `layer_adj`, `miss`, `noncross`, `port_low`) for the tower | `Q33.PhaseC.Setup.sep`, `layer_adj`, `miss`, `noncross`, `port_low` | proved |

### Rotation and binding edges

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| orientation of the tree: every region excludes the darts of its boundary list; hence every child's chord is traversed forward, from the hit of corner `j` to that of `j+1`; the children's arcs partition the boundary in cyclic order | `Q33.PhaseC.excl_child`, `node_arcs`, `chord_fwd`, `node_cyc` | proved |
| wedges: at a boundary vertex the darts of an excluding region are those closer, in rotation steps, to the reversed incoming dart than the outgoing dart is; a nested region gives a sub-interval | `Q33.PhaseC.wedge_iff`, `sub_wedge`, `sub_region_wedge` | proved |
| the walk around a tripod (blocks by child, then chord position, then rotation steps): the tripod vertices on a nested region form one chord interval, the region's darts form an interval of the walk, and consecutive children are ordered along the tripod | `Q33.PhaseC.klt`, `mem_bxs`, `arc_inter`, `ts_child`, `tsc_child`, `inc_convex`, `convex_sep`, `chord_junction`, `part_order` | proved |
| walk order of items: node steps for one and two tripod runs; the induction engine over families of regions; faces (two corners, invariant on segment owners); slots of the component with the tripod as an end (increasing block-relative in-order), and the slot children of the node of the tripod | `Q33.PhaseC.nsl1`, `nsl2`, `rs_engine`, `rs_face`, `Setup.rs_slot`, `Setup.rs_block` | proved |
| `sec:new-assignment`, interleaving the three lists of one owner | `Q33.P3T.merge_pair`, `merge_three`, `Setup.Lists.merge`, `Setup.Lists.globalOrder` | proved using `common_owner` and `hit_common` |
| `sec:new-assignment`, common support of the two upper lists | `Setup.boundary_edge`, `owner_bottom`, `hit_common` | proved for actual internal contacts |
| `lem:multi-p3t`, first binding edges in global order | `Setup.first_order`, `Setup.walk_of_links` | proved using `corner_orders` and the root, slot and outer links |
| Outer tripods | `Setup.outer_link` | proved |
| `lem:new-structure`, cyclic port arcs with parallel edges and loops | `Setup.creator_exists`, `Creator.key_inj`, `Creator.key_arc` | proved for every start |
| `lem:multi-p3t`, component roots | `Creator.root_noM`, `root_inorder`, `root_rotation` | proved |
| Connectivity within a level component and below a tripod | `Setup.component_connected`, `Setup.low_connected` | proved |
| `lem:new-admissible-ports`, separation between contacts of one child along the full walk | `Sweep.separates`, `Creator.raw_sector`, `realized_sector` | proved |
| `lem:multi-p3t`, cut and two intervals | `Creator.realize`, `rotated_TM`, `slot_link` | proved via `Setup.slot_orders` |
| `lem:multi-p3t`, contacts at a slot apex including the central triangle | `Creator.central_end`, `slot_inorder`, `face_order` | proved |
| `lem:multi-p3t` (iii), order in both traversals | `Setup.higher_end`, `Creator.upper_cmp`, `lower_cmp`, `slot_level` | proved |
| `sec:new-assignment`, digons at each end of a triangular face | `Setup.Corners.rs_beside`, `Setup.zone_iff` | proved |
| `lem:multi-p3t` (ii), binding edges at the apex and ends | `Creator.apex_order`, `Setup.end_runs`, `Setup.rs_end` | proved |
| `lem:multi-p3t` (ii), separation | `Creator.binding_order`, `pattern_of_binding`, `Setup.slot_orders` | proved |
| `sec:new-assignment`, parent-face uniqueness and assignment to owner corners | `Setup.pf_unique`, `cpar_of_pf`, `unique_owner`, `owner_contains`, `zone_labels`, `bind_model` | proved |
| `lem:multi-p3t` (ii), different owners at a common corner | `Setup.slot_bounds`, `rs_bottom`, `Creator.root_bottom`, `slot_bottom_order`, `lower_advances`, `Setup.distinct_owners` | proved |
| `lem:multi-p3t` (ii), two contacts staying in one region | `Creator.descend_tsc`, `pull`, `Setup.keep_sides`, `follow_down`, `opposite` | proved |
| `sec:new-assignment`, agreement of lists in one owner | `Creator.split_clock`, `clockwise`, `Setup.common_owner`, `corner_orders` | proved |

### Final assembly

| Paper claim | Lean declaration | Status |
| --- | --- | --- |
| Composition of Phases B and C | `Setup.walk_of_orders`, `Setup.ports`, `Q33.ports_of_triangulation`, `Q33.connected_layout` | proved |
| `thm:main` | `Q33.planar_queue_bound` | proved |

## Hypotheses of Phase A

`Q33.PhaseA.Data` records ports by their *position* in the chosen port
order, so the names of `sec:new-path-reordering` are `β = 0`, `α = 1`,
`γ = 2`. Quotient edges between distinct tripods are the edges of `G`
between distinct tripods, so parallel copies, repeated opposite tripods and
repeated child components keep their identities and ports at both ends.

| Field | Content | Paper source | Discharged in |
|---|---|---|---|
| `sep` | `(tripod, port, layer)` determines the vertex | vertical paths meet each layer once | Phase C |
| `layer_adj` | BFS layers of adjacent vertices differ by ≤ 1 | `sec:preprocessing` | Phase C |
| `lev_mono`, `comp_mono` | levels and child components are consecutive in `≺_Ĥ` | `sec:new-assignment` | Phase B |
| `binding_lev` | binding queues join consecutive levels | `sec:p3t` | Phase B |
| `queue` | each of the five classes is a queue of `Ĥ` | `lem:multi-p3t` | Phase B |
| `binding_parent` | one parent endpoint per child and binding queue | `lem:multi-p3t`(i) | Phase B |
| `level_ports` | `lem:new-admissible-ports`(i) | | Phase B |
| `binding_ports` | `lem:new-admissible-ports`(ii) | | Phase B |
| `miss` | of two tripods, one has a port missed by the other | `lem:new-structure`(iii) | Phase C |
| `noncross` | no opposite connections between the first and third paths in consecutive layers | proof of `thm:main` (inter-layer edges within a tripod) | Phase C |

Phase A does not assume the expanded queue bound: `noThree` and `noEleven`
are proved from the fields above.

## Hypotheses of Phase B.2

`Ports` replaces Phase A's `level_ports`, `binding_ports` and `port` by the
rotation at each tripod. An incidence is an ordered adjacent pair `(a,b)`
leaving the tripod of `a` that is not an edge of a vertical path; loops
contribute both darts. For each side `X ∈ {t, mb}`, `tpos u X` numbers the
full rotation (including edges to the preceding level) along the traversal
of `I_X(u)`, starting at its first incidence; `I_X(u)` is the set of
restricted incidences at positions below `ilen u X`.

| Field | Paper source | Discharged in |
|---|---|---|
| `tpos_lt`, `tpos_inj` | the rotation lists every incidence once | Phase B.1 / C.3 |
| `arc` | `lem:new-structure`(ii): ports are consecutive | Phase C.3 |
| `disjoint` | `I_t(u)`, `I_mb(u)` are complementary | Phase B.1 |
| `cls_par` | parallel copies get the same queue (`sec:new-assignment`) | Phase B.1 |
| `level_lev` | level queues join one level | Phase B.1 |
| `level_side`, `binding_side` | `lem:multi-p3t`(ii), (iii), interval containment | Phase B.1 |
| `level_contig` | `lem:new-structure`(i) and "the interval boundaries do not split the edges to either neighbor" | Phase B.1 / C.3 |
| `level_first`, `binding_first` | `lem:multi-p3t`(ii), (iii), first-edge compatibility | Phase B.1 |
| `sector` | proof of `lem:new-admissible-ports`(ii): the bounded sector of a child cycle has no incidence to level `≤ i` | Phase C.3 |
| `port_low` | every vertical path has an edge to a boundary tripod of level `≤ i` | Phase C.2 |
| `miss`, `noncross` | as in Phase A, for vertical paths | Phase C |

The port order is not assumed: `Ports.rank` implements the rule of
`sec:new-path-reordering` literally (read `I_t` if it meets all three ports,
otherwise `I_mb` if it does, otherwise any order).

## Corrections, clarifications and simpler arguments

0. **Euler's formula is only used as an inequality.** The Jordan argument
   (`even_is_boundary`) needs `|E| + 2 ≤ |V| + |F|` only, which makes the
   Euler count for the triangulation a pair of injections.

1. **Blocks of size at most three.** The final proof says that every
   noninitial tripod has a block of *size three* in each layer. A tripod can
   have fewer than three vertices in a layer (its paths have different
   lengths). Lean uses only the bound *at most three*, which follows from
   `sep` and `port : V → Fin 3` (`Data.qval_no_nest`, first case).
2. **The triangle case is vacuous.** In `lem:new-path-order` the paper
   first shows that the three quotient edges share a vertex, excluding a
   triangle by an order argument. Lean proves directly
   (`Data.common_side`) that the three edges share their *left* tripod or
   their *right* tripod: for each pair, nesting in `≺_Ĥ` is excluded by the
   queue property, so the pair shares the endpoint on one side, and three
   such pairwise choices always contain a common side.
3. **Both choices of the common endpoint.** If the common tripod `u` is
   the right endpoint, the port names are read from the right
   (`β, α, γ = b₃, b₂, b₁`). For binding edges this case forces `u` to lie
   in the later level (by `lev_mono`), which is the case the paper settles
   with `lem:multi-p3t`(i) and `lem:new-structure`(iii).
4. **Where `lem:new-structure`(iii) is used.** Only through `miss`: two
   tripods joined by three edges with three distinct ports at both ends are
   impossible (`Data.not_full`). An initial tripod uses one port, so it
   misses the other two.
5. **First occurrences.** `lem:new-admissible-ports`(i) is proved by comparing
   the *first* incidences to `v_β` and `v_γ` in the interval
   (`Ports.first_to`): the first incidence to `v_γ` cannot precede the first
   incidence to `v_β`, otherwise the `β` incidence would lie inside the
   group of `v_γ` (`level_contig`). This explains why first occurrences
   control the selected incidences.
6. **Fewer than three ports.** Phase A and Phase B.2 never use that a
   noninitial tripod has three nonempty paths: a 3-rainbow at a common
   tripod needs three distinct ports there, and the port rule only matters
   when an interval meets three ports. The leaf-triangle insertion of
   `sec:preprocessing` is therefore not needed for these phases.
7. **Ten queues for `Ĥ^△`.** Lean builds two queues per family with the
   first lemma and lifts the colour of an expanded pair to every parallel
   copy (`Data.col`); `Data.tenQueues` also gives the ten queues directly
   from `noEleven`.

### Child orders and degenerate faces

The assignment rule matters for uniqueness. A digon can lie between
two triangles that both contain its endpoints. `Setup.unique_owner`
uses the unique parent face and the rule for the upper side to choose
one owner for every nonempty region with a single boundary level.
`Setup.owner_contains` covers every boundary label, even when there
is no child component in the region.

An arbitrary enumeration of children with the same owner suffices for
the five quotient queues. The first-edge comparisons additionally
constrain this order. `Setup.reorder` varies the priority among siblings.
The proofs `reorder_pos` and `reorder_cls` show that the orders within each component and
the edge classes used in the comparisons are unchanged.

The merge in `sec:new-assignment` is implemented by inserting new entries
after the last common predecessor, twice. The final strict rank increases
along every required comparison and hence rules out directed cycles.
This uses the paper's agreement condition and the support implication
`M ∩ T ⊆ B`. Both are proved in Lean. The upper-side zone includes
root-type regions inside a face, including those reached after intermediate
slot subdivisions. This permits a child with exactly the upper pair of
boundary labels to witness membership in the zone itself. A component
root with at least two distinct boundary labels therefore always touches
the bottom corner of the resulting owner.

### Empty paths and the leaf triangle

The main recursion permits a path of length zero. It stops when there
are no darts in the region. Each split removes the selected face, even
when all three paths are empty (`split_sizes`, `exists_good`). A node
with no vertices can split a slot without introducing a new tripod
into the vertex order. This is why the general slot tree `P3T.GT`
includes empty splits. The track construction can use virtual vertices
to express owners. Only actual contacts enter the three lists.

The leaf-triangle insertion of `sec:preprocessing` is therefore not
formalized; the main construction does not use it.

### Rotation and the two directed intervals

The quotient keeps original darts as incidence identifiers. This keeps
parallel copies distinct and retains both orientations of loops. At a
positive-level tripod the walk key compares the child block, position
on its chord and distance around the local rotation. `Creator.key_arc`
establishes the port arcs. At the three outer singletons only one port
is present. `Setup.outer_link` orders each traversal by destination,
breaking ties by the ordered pair of original vertices. This suffices
for the port conclusions without imposing a geometric order at a
single-port vertex.

`rs_engine` propagates comparisons along a chord through nodes with
one or two runs of the current tripod. `rs_face`, `Setup.rs_slot`
and `Setup.rs_block` apply it to the neighbouring tripods. For the
sector condition, `Sweep.separates` uses the mod-2 face colouring and
connectivity on the two sides. Edges toward the preceding level are
still in the full walk when proving `Creator.raw_sector`. The argument
uses the missed port for an individual later tripod only.

The construction uses the unshifted walk at a component root. In a
slot the pivot lies in the left block unless the left end is two
tracks higher than the right end. Then the pivot lies in the face
block. The chord order in a triangular region puts contacts with
adjacent digons at the end next to their common side. This gives the
order at the apex. At a higher end, follow the child slot retaining
that end. If the new apex is higher the child has only upper contacts.
Otherwise the face has only lower contacts. These comparisons give
`Creator.binding_order`, hence `Setup.slot_orders`.

### Checking the first-edge comparisons

For distinct owners the two edges must share the corner at which the
comparison is made. Walk indices at different tripods are local numbers.
For example, each of two walks may start at index zero even if the two
owners are strictly ordered. `Comparisons.distinct` makes the common
corner explicit, and `first_order` derives it from the common source
tripod. `Setup.slot_bounds` limits the possible owners at an end of a
slot. At the bottom, the chord comparison orders the middle corners,
then breaks ties by the top corners. At the middle and top, the reverse
traversal advances an owner coordinate. Track monotonicity gives the
lexicographic order in `Setup.distinct_owners`.

For one owner, consider two components incident at both the bottom and
a second corner. `Creator.clockwise` proves that their clockwise
comparisons at the two corners are opposite, for arbitrary contacts.
The two creating nodes are comparable by laminarity. If the components
separate into different blocks of the later node, `Creator.split_clock`
uses the side of the split and the chosen cut. If they stay in one
block, `Setup.opposite` descends the tree. At a split, `Creator.pull`
forces one of the contacts to follow the other component. Even when
one component contains the other's region, the two boundary labels
retain their order until a single-level boundary forces the contact
into the same subtree. Strict descent excludes two distinct components
in the same clockwise order.

Reading the second corner backwards now gives agreement of the first
edges (`Setup.common_owner`). Together with `hit_common` this justifies
the two merges. The resulting priority is used once across all three
binding classes. [`Setup.corner_orders`](Q33/PhaseC/Complete.lean) gives
these comparisons to `Setup.walk_of_orders`.

## Supplementary results

[Q33.lean](Q33.lean) imports both the [main proof](Q33/Main.lean) and
[FaceOwner](Q33/PhaseC/FaceOwner.lean). The latter proves
`Setup.unique_owner` even for a region with no child component.
The main proof handles empty paths directly, as explained in
[Empty paths and the leaf triangle](#empty-paths-and-the-leaf-triangle).

### Source guide

| Files | Role in the proof |
| --- | --- |
| [Defs](QueueProof/Defs.lean), [Basic](QueueProof/Basic.lean) | Queue layouts, rainbows and pullbacks |
| [Height](Q33/Height.lean), [TwoQueue](Q33/TwoQueue.lean) | Rainbow ranks and the conversion of a rainbow bound to a layout |
| [Planar](Q33/Planar.lean), [Restrict](Q33/Restrict.lean) | Rotation systems and planarity of components |
| [P3T](Q33/P3T/) | Track layouts, owner faces and binding queues |
| [Phase A](Q33/PhaseA/) | Expansion and lift to 33 queues |
| [Phase B](Q33/PhaseB/) | Rotation intervals and the port order |
| [Phase C](Q33/PhaseC/) | Triangulation, tripod recursion and construction of the port data |
| [Combine](Q33/Combine.lean), [Small](Q33/Small.lean), [Main](Q33/Main.lean) | Disconnected graphs, small graphs and final assembly |

The layout definitions, pullbacks, rainbow ranks, and audit are adapted
from the [five-queue project](../../queue-number-of-planar-3-trees/lean/).
The rank declarations retain the namespace `Five`. All sources needed
for the 33-queue proof are included in this project.
