import Q33.PhaseC.Slots

/-!
# The global decomposition of a triangulated map

For a connected triangulated map and an outer dart `o`, the BFS tree from
`o.fst` and the region of all faces but the outer one, with the three outer
darts as segments, give a good decomposition tree (`root_tree`). Its root
segments are singletons, its boundary lies on level `0`, and the outer
vertices are the boundary vertices.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (o : G.Dart)

/-- The root segments: the three outer darts. -/
noncomputable def rootSeg : Fin 3 → List G.Dart := ![[o], [R.face o], [R.face (R.face o)]]

include euler tri3 hdeg in
/-- **The root tree.** -/
theorem root_tree : ∃ t₀ : DTree G,
    Good R ((SimpleGraph.dist_self : G.dist o.fst o.fst = 0)) (fun v h => bfsPar_spec hG o.fst v h) o t₀ ∧
      t₀.reg = inner R o ∧ t₀.seg = rootSeg R o := by
  have hrs : ¬ Interior (inner R o) o.fst := by
    rw [interior_inner R tri3]; exact fun h => h (.inl rfl)
  exact exists_good R hG euler ((SimpleGraph.dist_self : G.dist o.fst o.fst = 0)) (fun v h => bfsPar_spec hG o.fst v h) o tri3 hdeg
    (size (inner R o)) (inner R o) (rootSeg R o) le_rfl
    ⟨inner_mem R o, by simpa [rootSeg] using inner_boundary R tri3 o,
      by rw [inner_apply R tri3]; simp, hrs, fun _ => by simpa [rootSeg] using outer_closed R tri3 o⟩

variable {r : V} {par : V → V} {lay : V → ℕ} (hr0 : lay r = 0)
  (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

omit [Fintype V] in
theorem segOwned_root {α : Type} (F : V → α) {t₀ : DTree G} (h : t₀.seg = rootSeg R o) :
    SegOwned F t₀ := by
  intro i e he e' he'
  rw [h] at he he'
  fin_cases i <;> simp [rootSeg] at he he' <;> rw [he, he']

include hG in
/-- The outer vertices lie on level `0`. -/
theorem root_levels {t₀ : DTree G} (g : Good R hr0 hpar o t₀) :
    ∀ x ∈ t₀.bdry.map (fun e => e.fst), levV R hr0 hpar t₀ x = 0 := by
  intro x hx
  unfold levV
  rw [assign_out R hr0 hpar o levF g _ (bdry_not_int R hr0 hpar o hG g hx)]

include hG in
theorem root_rootT {t₀ : DTree G} (g : Good R hr0 hpar o t₀) (h : t₀.seg = rootSeg R o) :
    RootT (levV R hr0 hpar t₀) t₀ ∧ minLev (levV R hr0 hpar t₀) t₀ = 0 := by
  have hl := root_levels R hG o hr0 hpar g
  have hne : t₀.bdry ≠ [] := by unfold DTree.bdry; rw [h]; simp [rootSeg]
  have hm : minLev (levV R hr0 hpar t₀) t₀ = 0 := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact minLev_eq (fun x hx => (hl x hx).ge) ⟨_, List.mem_map_of_mem he, hl _ (List.mem_map_of_mem he)⟩
  exact ⟨fun x hx => by rw [hm]; exact hl x hx, hm⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

omit [Fintype V] in
/-- Subtrees of a node are the node or subtrees of a child. -/
theorem sub_top {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    {N : DTree G} (h : (DTree.node s P d ch).Sub N) : N = .node s P d ch ∨ ∃ j, (ch j).Sub N := by
  induction h with
  | refl => exact .inl rfl
  | @child s' P' d' ch' j h ih =>
    rcases ih with e|⟨k, hk⟩
    · cases e; exact .inr ⟨j, .refl⟩
    · exact .inr ⟨k, .child j hk⟩

/-- Children of a node have disjoint regions, disjoint from the face of the node. -/
theorem child_darts {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) :
    (∀ j k, j ≠ k → ∀ e, ¬ ((ch j).reg e = 1 ∧ (ch k).reg e = 1)) ∧
    ∀ j e, e ∈ orbit R d → (ch j).reg e ≠ 1 := by
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, sp₃, sp₂, sp₁, tf, -⟩ := step
  obtain ⟨hX, h₃, -, dis₃, sX, s₃, -⟩ := sp₃
  obtain ⟨hY, h₂, -, dis₂, sY, s₂, -⟩ := sp₂
  obtain ⟨hT, h₁, -, dis₁, sT, s₁, -⟩ := sp₁
  have c0 : ∀ e, (ch 0).reg e = 1 → ¬ X e = 1 := fun e h1 h2 => dis₃ e ⟨h2, h1⟩
  have c1X : ∀ e, (ch 1).reg e = 1 → X e = 1 := fun e h => sY e (s₁ e h)
  have c2X : ∀ e, (ch 2).reg e = 1 → X e = 1 := fun e h => s₂ e h
  have c1 : ∀ e, (ch 1).reg e = 1 → ¬ (ch 2).reg e = 1 := fun e h1 h2 => dis₂ e ⟨s₁ e h1, h2⟩
  refine ⟨fun j k hjk e ⟨h1, h2⟩ => ?_, fun j e he h => ?_⟩
  · fin_cases j <;> fin_cases k
    · exact hjk rfl
    · exact c0 e h1 (c1X e h2)
    · exact c0 e h1 (c2X e h2)
    · exact c0 e h2 (c1X e h1)
    · exact hjk rfl
    · exact c1 e h1 h2
    · exact c0 e h2 (c2X e h1)
    · exact c1 e h2 h1
    · exact hjk rfl
  · have hT0 : T₀ e = 1 := by rw [tf]; simp [ind, he]
    have hYe : Y e = 1 := sT e hT0
    fin_cases j
    · exact c0 e h (sY e hYe)
    · exact dis₁ e ⟨hT0, h⟩
    · exact dis₂ e ⟨hYe, h⟩

omit [Fintype V] in
theorem sub_leaf {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {N : DTree G} (h : (DTree.leaf s P).Sub N) :
    N = .leaf s P := by
  induction h with
  | refl => rfl
  | child j _ ih => cases ih

/-- **Laminarity.** Two subtrees of a good tree whose regions meet are nested. -/
theorem laminar : ∀ {t : DTree G}, Good R hr0 hpar d_out t → ∀ {N₁ N₂ : DTree G}, t.Sub N₁ → t.Sub N₂ →
    (∃ e, N₁.reg e = 1 ∧ N₂.reg e = 1) → N₁.Sub N₂ ∨ N₂.Sub N₁
  | .leaf s P, _, N₁, N₂, h₁, h₂, _ => by
    rw [sub_leaf h₁]; exact .inl h₂
  | .node s P d ch, g, N₁, N₂, h₁, h₂, ⟨e, e₁, e₂⟩ => by
    rcases sub_top h₁ with rfl|⟨j₁, k₁⟩
    · exact .inl h₂
    rcases sub_top h₂ with rfl|⟨j₂, k₂⟩
    · exact .inr h₁
    have g₁ := g.2.2.2 j₁
    have r₁ := reg_sub R hr0 hpar d_out g₁ k₁ e e₁
    have r₂ := reg_sub R hr0 hpar d_out (g.2.2.2 j₂) k₂ e e₂
    by_cases hj : j₁ = j₂
    · subst hj
      exact laminar g₁ k₁ k₂ ⟨e, e₁, e₂⟩
    · exact absurd ⟨r₁, r₂⟩ ((child_darts R hr0 hpar d_out g).1 j₁ j₂ hj e)

/-- Nodes with the same face dart are equal. -/
theorem node_unique {t : DTree G} (g : Good R hr0 hpar d_out t) {s₁ s₂ : G.Dart → F2}
    {P₁ P₂ : Fin 3 → List G.Dart} {d : G.Dart} {ch₁ ch₂ : Fin 3 → DTree G}
    (h₁ : t.Sub (.node s₁ P₁ d ch₁)) (h₂ : t.Sub (.node s₂ P₂ d ch₂)) :
    DTree.node s₁ P₁ d ch₁ = .node s₂ P₂ d ch₂ := by
  have dd : ∀ {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {ch : Fin 3 → DTree G},
      t.Sub (.node s P d ch) → s d = 1 := by
    intro s P ch h
    have gN : Good R hr0 hpar d_out (.node s P d ch) := good_sub R hr0 hpar d_out g h
    obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := gN
    obtain ⟨A, B', C, -, -, -, -, -, -, -, -, hd, -⟩ := step
    exact hd
  -- a proper subtree misses the face dart of the node
  have miss : ∀ {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {ch : Fin 3 → DTree G} {N : DTree G},
      t.Sub (.node s P d ch) → (DTree.node s P d ch).Sub N → N ≠ .node s P d ch → N.reg d ≠ 1 := by
    intro s P ch N h hN ne
    rcases sub_top hN with e|⟨j, hj⟩
    · exact absurd e ne
    · have gN := good_sub R hr0 hpar d_out g h
      intro hd
      exact (child_darts R hr0 hpar d_out gN).2 j d (by simp [mem_orbit, sameFace_refl])
        (reg_sub R hr0 hpar d_out (gN.2.2.2 j) hj d hd)
  rcases laminar R hr0 hpar d_out g h₁ h₂ ⟨d, dd h₁, dd h₂⟩ with q|q
  · by_contra hne
    exact miss h₁ q (Ne.symm hne) (dd h₂)
  · by_contra hne
    exact miss h₂ q hne (dd h₁)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hG tri3 in
/-- **The missing port of a child.** The path of the corner off the chord of
child `j` has no darts in that child. -/
theorem child_miss {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r) (j : Fin 3) {u : V}
    (hu : OnPath hr0 hpar hrs (corner R d (j + 2)) u) : ∀ c : G.Dart, c.fst = u → (ch j).reg c = 0 := by
  obtain ⟨ok, _, ⟨hrs', step⟩, _⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, ⟨B, eB, hsf⟩, sp₃, sp₂, sp₁, tf, kids⟩ := step
  have hsB : D2 s = listChain B.L := by rw [eB]; exact ok.2.1
  obtain ⟨-, -, -, t, -, VX, -, VY, -, V0, -, mc2, mc1, -, -, DY, -⟩ := hsf
  have hw : ∀ {x y : V}, runArc A B' (hit hr0 hpar hrs x) ≠ runArc A B' (hit hr0 hpar hrs y) →
      hit hr0 hpar hrs x ≠ hit hr0 hpar hrs y := fun h e => h (by rw [e])
  have ext1 := ext_R1 R hG hr0 hpar hrs tri3 ok.1 B hsB ok.2.2.1 (hw tri.1) (hw tri.2.2) d12 d13
    sp₃ sp₂ sp₁ t tf mc1 mc2 DY
  have ext2 := ext_R2 R hG hr0 hpar hrs tri3 ok.1 B hsB ok.2.2.1 hd (hw tri.1) d12 d23 sp₃ sp₂ sp₁ t
    mc1 DY
  obtain ⟨hX, h₃, -, dis₃, sX, s₃, -, -, dLX, cLX⟩ := sp₃
  obtain ⟨hY, h₂, -, dis₂, sY, s₂, -⟩ := sp₂
  obtain ⟨hT, h₁, -, dis₁, sT, s₁, -⟩ := sp₁
  have Xd : X d = 1 := sY d (sT d t)
  intro c hc
  fin_cases j
  · have hu' : OnPath hr0 hpar hrs (R.face d).snd u := hu
    have iX := path3_interior R hG hr0 hpar hrs ok.1 B hsB ok.2.2.1 d13 d23 hX dLX cLX sX Xd VX u hu'
    rcases F2_cases ((ch 0).reg c) with q|q
    · exact q
    · exact absurd ⟨iX c hc, q⟩ (dis₃ c)
  · have hu' : OnPath hr0 hpar hrs d.fst u := hu
    exact ext1 u hu' c hc
  · have hu' : OnPath hr0 hpar hrs d.snd u := hu
    exact ext2 u hu' c hc

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

/-- A tree path meets each layer at most once. -/
theorem onPath_inj {s : G.Dart → F2} (hrs : ¬ Interior s r) {c u v : V}
    (hu : OnPath hr0 hpar hrs c u) (hv : OnPath hr0 hpar hrs c v) (hl : lay u = lay v) : u = v := by
  obtain ⟨k, hk, rfl⟩ := hu
  obtain ⟨k', hk', rfl⟩ := hv
  have l1 := lay_iter hpar c k (fun m hm => iter_ne_root hr0 hpar hrs c m (by omega))
  have l2 := lay_iter hpar c k' (fun m hm => iter_ne_root hr0 hpar hrs c m (by omega))
  have : k = k' := by omega
  rw [this]

/-- The vertical path of a vertex: its corner index; `0` outside. -/
noncomputable def pathOf (t₀ : DTree G) (v : V) : Fin 3 :=
  if Interior t₀.reg v then t₀.pid hr0 hpar R v else 0

include hdeg hG tri3 in
/-- The node of an interior vertex, with its corner path and label. -/
theorem node_of {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {v : V} (hv : Interior t₀.reg v) :
    ∃ s P d ch, t₀.Sub (.node s P d ch) ∧ ∃ hrs : ¬ Interior s r,
      OnPath hr0 hpar hrs (corner R d (pathOf R hr0 hpar t₀ v)) v ∧
      own R hr0 hpar t₀ v = .inl (some d) := by
  obtain ⟨s, P, d, ch, hsub, hrs, hp, ht⟩ := node_of_interior R hr0 hpar d_out hdeg hG tri3 g hv
  refine ⟨s, P, d, ch, hsub, hrs, ?_, by unfold own; rw [if_pos hv, ht]⟩
  unfold pathOf; rw [if_pos hv]; exact hp

include hdeg hG tri3 in
/-- **`sep`.** A vertical path meets each layer at most once. -/
theorem tri_sep {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {u v : V}
    (ht : own R hr0 hpar t₀ u = own R hr0 hpar t₀ v) (hp : pathOf R hr0 hpar t₀ u = pathOf R hr0 hpar t₀ v)
    (hl : lay u = lay v) : u = v := by
  by_cases hu : Interior t₀.reg u <;> by_cases hv : Interior t₀.reg v
  · obtain ⟨s, P, d, ch, hsub, hrs, hpu, hou⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g hu
    obtain ⟨s', P', d', ch', hsub', hrs', hpv, hov⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g hv
    rw [hou, hov] at ht
    simp only [Sum.inl.injEq, Option.some.injEq] at ht
    subst ht
    have e := node_unique R hr0 hpar d_out g hsub hsub'
    cases e
    rw [hp] at hpu
    exact onPath_inj hr0 hpar hrs hpu hpv hl
  · exfalso; unfold own at ht; rw [if_pos hu, if_neg hv] at ht; cases ht
  · exfalso; unfold own at ht; rw [if_neg hu, if_pos hv] at ht; cases ht
  · unfold own at ht; rw [if_neg hu, if_neg hv] at ht; cases ht; rfl

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

theorem good_inv {t : DTree G} (g : Good R hr0 hpar d_out t) : t.reg ∈ Inv R := by
  cases t with
  | leaf s P => exact g.1.1
  | node s P d ch => exact g.1.1

include hdeg hG tri3 in
/-- A label `x` of a node misses a port towards the node's tripod. -/
theorem later_miss {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (hN : t₀.Sub (.node s P d ch))
    {x : V} (hx : x ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst)) (hxi : Interior t₀.reg x) :
    ∃ p : Fin 3, ∀ a b, G.Adj a b → own R hr0 hpar t₀ a = own R hr0 hpar t₀ x →
      own R hr0 hpar t₀ b = .inl (some d) → pathOf R hr0 hpar t₀ a ≠ p := by
  have gN := good_sub R hr0 hpar d_out g hN
  obtain ⟨s', P', d', ch', hsub', hrs', hpx, hox⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g hxi
  -- a dart of `x` in the region of the node
  obtain ⟨cl, nz⟩ := node_closed R hr0 hpar d_out hdeg hG gN
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have hb1 : D2 s c ≠ 0 := by
    rw [gN.1.2.1]; have := closed_chain_one cl nz hc; rw [this]; decide
  obtain ⟨e₀, he₀, ze₀⟩ := dart_of_bdry R gN.1.1 hb1
  have gx := good_sub R hr0 hpar d_out g hsub'
  have ix : Interior s' c.fst := onPath_interior hr0 hpar hrs' hpx
  have nix : ¬ Interior s c.fst := bdry_not_int R hr0 hpar d_out hG gN hx
  rcases laminar R hr0 hpar d_out g hsub' hN ⟨e₀, ix e₀ he₀, ze₀⟩ with q|q
  · rcases sub_top q with e|⟨k, hk⟩
    · exfalso; cases e; exact nix ix
    · refine ⟨k + 2, fun a b hab ha hb hpa => ?_⟩
      -- `a` lies on the path of corner `k + 2` of the label's node
      rw [hox] at ha
      have hai : Interior t₀.reg a := by
        by_contra hn; unfold own at ha; rw [if_neg hn] at ha; cases ha
      obtain ⟨s₁, P₁, d₁, ch₁, hs₁, hrs₁, hpa', hoa⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g hai
      rw [ha] at hoa
      simp only [Sum.inl.injEq, Option.some.injEq] at hoa
      subst hoa
      have e1 := node_unique R hr0 hpar d_out g hsub' hs₁
      cases e1
      rw [hpa] at hpa'
      have nd := child_miss R hr0 hpar d_out hG tri3 gx hrs' k hpa'
      -- `b` is interior to the child
      have hbi : Interior t₀.reg b := by
        by_contra hn; unfold own at hb; rw [if_neg hn] at hb; cases hb
      obtain ⟨s₂, P₂, d₂, ch₂, hs₂, hrs₂, hpb, hob⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g hbi
      rw [hb] at hob
      simp only [Sum.inl.injEq, Option.some.injEq] at hob
      subst hob
      have e2 := node_unique R hr0 hpar d_out g hN hs₂
      cases e2
      have bi : Interior (ch' k).reg b := fun e he =>
        reg_sub R hr0 hpar d_out (gx.2.2.2 k) hk e (onPath_interior hr0 hpar hrs₂ hpb e he)
      have := nd ⟨(a, b), hab⟩ rfl
      rw [interior_nbr R (good_inv R hr0 hpar d_out (gx.2.2.2 k)) bi hab] at this
      exact absurd this (by decide)
  · exfalso
    exact nix (fun e he => reg_sub R hr0 hpar d_out gN q e (ix e he))

include hdeg hG tri3 in
/-- **`miss`.** Of two distinct tripods, one has a port that no edge joins to
the other. -/
theorem tri_miss {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {s t : Option G.Dart ⊕ V} (hst : s ≠ t) :
    ∃ p : Fin 3,
      (∀ a b, G.Adj a b → own R hr0 hpar t₀ a = s → own R hr0 hpar t₀ b = t → pathOf R hr0 hpar t₀ a ≠ p) ∨
      (∀ a b, G.Adj a b → own R hr0 hpar t₀ a = t → own R hr0 hpar t₀ b = s → pathOf R hr0 hpar t₀ a ≠ p) := by
  have outer1 : ∀ {u : Option G.Dart ⊕ V} {a : V}, own R hr0 hpar t₀ a = u → (∃ x, u = .inr x) →
      pathOf R hr0 hpar t₀ a ≠ 1 := by
    rintro u a ha ⟨x, rfl⟩
    unfold pathOf
    by_cases hi : Interior t₀.reg a
    · unfold own at ha; rw [if_pos hi] at ha; cases ha
    · rw [if_neg hi]; decide
  by_cases E : ∃ a b, G.Adj a b ∧ own R hr0 hpar t₀ a = s ∧ own R hr0 hpar t₀ b = t
  · obtain ⟨a₀, b₀, hab, ha, hb⟩ := E
    by_cases ia : Interior t₀.reg a₀
    · by_cases ib : Interior t₀.reg b₀
      · obtain ⟨s', P, d, ch, hsub, H⟩ := edge_label R hr0 hpar d_out hdeg hG tri3 g ia hab
          (by rw [ha, hb]; exact hst)
        rcases H with ⟨hoa, -, hy⟩|⟨hob, -, hy⟩
        · obtain ⟨p, hp⟩ := later_miss R hr0 hpar d_out hdeg hG tri3 g hsub hy ib
          refine ⟨p, .inr fun a b hab' h1 h2 => hp a b hab' (h1.trans hb.symm) (h2.trans (ha.symm.trans hoa))⟩
        · obtain ⟨p, hp⟩ := later_miss R hr0 hpar d_out hdeg hG tri3 g hsub hy ia
          refine ⟨p, .inl fun a b hab' h1 h2 => hp a b hab' (h1.trans ha.symm) (h2.trans (hb.symm.trans hob))⟩
      · refine ⟨1, .inr fun a b _ h1 _ => outer1 h1 ⟨b₀, ?_⟩⟩
        rw [← hb]; unfold own; rw [if_neg ib]
    · refine ⟨1, .inl fun a b _ h1 _ => outer1 h1 ⟨a₀, ?_⟩⟩
      rw [← ha]; unfold own; rw [if_neg ia]
  · refine ⟨0, .inl fun a b hab h1 h2 => absurd ⟨a, b, hab, h1, h2⟩ E⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
/-- A vertex with the label of the tripod of a node lies on a path of that node. -/
theorem same_node {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (hsub : t₀.Sub (.node s P d ch))
    (hrs : ¬ Interior s r) {b : V} (hb : own R hr0 hpar t₀ b = .inl (some d)) :
    OnPath hr0 hpar hrs (corner R d (pathOf R hr0 hpar t₀ b)) b := by
  have hbi : Interior t₀.reg b := by
    by_contra hn; unfold own at hb; rw [if_neg hn] at hb; cases hb
  obtain ⟨s', P', d', ch', hsub', hrs', hpb, hob⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g hbi
  rw [hb] at hob
  simp only [Sum.inl.injEq, Option.some.injEq] at hob
  subst hob
  have e := node_unique R hr0 hpar d_out g hsub hsub'
  cases e
  exact hpb

include hdeg hG euler tri3 in
/-- **`noncross`** for every pair of distinct paths of a tripod. -/
theorem tri_noncross {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {a b c e : V}
    (hab : G.Adj a b) (hce : G.Adj c e) (h1 : own R hr0 hpar t₀ b = own R hr0 hpar t₀ a)
    (h2 : own R hr0 hpar t₀ c = own R hr0 hpar t₀ a) (h3 : own R hr0 hpar t₀ e = own R hr0 hpar t₀ a)
    (hl1 : lay c = lay a) (hl2 : lay b = lay a + 1) (hl3 : lay e = lay a + 1)
    (hp1 : pathOf R hr0 hpar t₀ e = pathOf R hr0 hpar t₀ a) (hp2 : pathOf R hr0 hpar t₀ c = pathOf R hr0 hpar t₀ b)
    (hp3 : pathOf R hr0 hpar t₀ a ≠ pathOf R hr0 hpar t₀ b) : False := by
  by_cases ha : Interior t₀.reg a
  · obtain ⟨s, P, d, ch, hsub, hrs, hpa, hoa⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g ha
    have hpb := same_node R hr0 hpar d_out hdeg hG tri3 g hsub hrs (h1.trans hoa)
    have hpc := same_node R hr0 hpar d_out hdeg hG tri3 g hsub hrs (h2.trans hoa)
    have hpe := same_node R hr0 hpar d_out hdeg hG tri3 g hsub hrs (h3.trans hoa)
    rw [hp2] at hpc; rw [hp1] at hpe
    have gN := good_sub R hr0 hpar d_out g hsub
    obtain ⟨ok, -, ⟨hrs', step⟩, -⟩ := gN
    obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
      L₁, ⟨B, eB, -⟩, -⟩ := step
    have hsB : D2 s = listChain B.L := by rw [eB]; exact ok.2.1
    exact noncross_tripod R hG euler hr0 hpar hrs ok.1 B hsB ok.2.2.1 tri3 (runArc A B') hd tri d12 d23 d13
      hp3 hab hce hpa hpe hpb hpc (by omega) (by omega)
  · exfalso
    unfold own at h1
    rw [if_neg ha] at h1
    by_cases hb : Interior t₀.reg b
    · rw [if_pos hb] at h1; cases h1
    · rw [if_neg hb] at h1; cases h1; exact G.loopless _ hab

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

omit [Fintype V] in
/-- The three paths of a tripod are disjoint. -/
theorem corner_disj {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    [Fintype V] (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r) {i j : Fin 3} (hij : i ≠ j)
    {x : V} (hi : OnPath hr0 hpar hrs (corner R d i) x) (hj : OnPath hr0 hpar hrs (corner R d j) x) : False := by
  obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, -⟩ := step
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact d12 x ⟨hi, hj⟩
  · exact d13 x ⟨hi, hj⟩
  · exact d12 x ⟨hj, hi⟩
  · exact hij rfl
  · exact d23 x ⟨hi, hj⟩
  · exact d13 x ⟨hj, hi⟩
  · exact d23 x ⟨hj, hi⟩
  · exact hij rfl

include hdeg hG tri3 in
/-- Vertices of one tripod lie on one level. -/
theorem tri_level {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {a b : V}
    (h : own R hr0 hpar t₀ a = own R hr0 hpar t₀ b) : levV R hr0 hpar t₀ a = levV R hr0 hpar t₀ b := by
  by_cases ha : Interior t₀.reg a
  · obtain ⟨s, P, d, ch, hsub, hrs, hpa, hoa⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g ha
    have hpb := same_node R hr0 hpar d_out hdeg hG tri3 g hsub hrs (h.symm.trans hoa)
    rw [lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hpa, lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hpb]
  · have : ¬ Interior t₀.reg b := by
      intro hb; unfold own at h; rw [if_neg ha, if_pos hb] at h; cases h
    unfold own at h; rw [if_neg ha, if_neg this] at h; cases h; rfl

include hdeg hG tri3 in
/-- **`port_low`** for interior vertices: the top of each path is joined to a
label of its region, on a level at most that of the tripod. -/
theorem tri_low {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {a : V} (ha : Interior t₀.reg a) :
    ∃ a' b', G.Adj a' b' ∧ own R hr0 hpar t₀ a' = own R hr0 hpar t₀ a ∧
      pathOf R hr0 hpar t₀ a' = pathOf R hr0 hpar t₀ a ∧ own R hr0 hpar t₀ b' ≠ own R hr0 hpar t₀ a ∧
      levV R hr0 hpar t₀ b' ≤ levV R hr0 hpar t₀ a := by
  obtain ⟨s, P, d, ch, hsub, hrs, hpa, hoa⟩ := node_of R hr0 hpar d_out hdeg hG tri3 g ha
  have gN := good_sub R hr0 hpar d_out g hsub
  set c := corner R d (pathOf R hr0 hpar t₀ a)
  have hpa' := hpa
  obtain ⟨k, hk, -⟩ := hpa'
  set n := hitN hr0 hpar hrs c
  have hn : n - 1 < n := by omega
  have ha' : OnPath hr0 hpar hrs c (par^[n - 1] c) := ⟨n - 1, hn, rfl⟩
  have ne : par^[n - 1] c ≠ r := iter_ne_root hr0 hpar hrs c (n - 1) hn
  have hb' : par (par^[n - 1] c) = hit hr0 hpar hrs c := by
    unfold hit; rw [← Function.iterate_succ_apply' par (n - 1) c]; congr 1; omega
  refine ⟨par^[n - 1] c, par (par^[n - 1] c), (hpar _ ne).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨dd, h1, h2⟩ := onTri_own R hr0 hpar d_out hdeg hG g hsub ⟨s, P, d, ch, hrs, _, rfl, ha'⟩
    rw [h1, hoa]; congr 2
    have := h2 a ⟨s, P, d, ch, hrs, _, rfl, hpa⟩
    rw [hoa] at this; simp only [Sum.inl.injEq, Option.some.injEq] at this; exact this.symm
  · have own' : own R hr0 hpar t₀ (par^[n - 1] c) = .inl (some d) := by
      obtain ⟨dd, h1, h2⟩ := onTri_own R hr0 hpar d_out hdeg hG g hsub ⟨s, P, d, ch, hrs, _, rfl, ha'⟩
      rw [h1]; have := h2 a ⟨s, P, d, ch, hrs, _, rfl, hpa⟩; rw [this] at hoa; exact hoa.symm ▸ rfl
    have hp' := same_node R hr0 hpar d_out hdeg hG tri3 g hsub hrs own'
    by_contra hne'
    exact corner_disj R hr0 hpar d_out gN hrs hne' hp' ha'
  · intro he
    rw [hoa] at he
    have hp' := same_node R hr0 hpar d_out hdeg hG tri3 g hsub hrs he
    rw [hb'] at hp'
    exact hit_not_interior hr0 hpar hrs c (onPath_interior hr0 hpar hrs hp')
  · have hb : par (par^[n - 1] c) ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) :=
      nbr_on_bdry R gN.1.1 gN.1.2.1 (node_closed R hr0 hpar d_out hdeg hG gN).1
        (onPath_interior hr0 hpar hrs ha') (hpar _ ne).1.symm (by rw [hb']; exact hit_not_interior hr0 hpar hrs c)
    have := (bdry_range R hr0 hpar d_out hdeg hG tri3 g hsub _ hb).2
    rw [lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hpa]
    exact this

end Q33.PhaseC
