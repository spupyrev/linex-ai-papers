import Q33.PhaseC.OuterFace

/-!
# Propagating boundary membership along a walk (`lem:new-structure`(iii))

At a vertex, the boundary of a region has even degree (`edge_parity`). Along a
walk on a boundary cycle `B`, whose inner vertices meet no other boundary
edges of a region `Z`, membership in `∂Z` is therefore constant
(`prop_walk`). This locates the arcs of the parent boundary in the parts of
a cut, and gives the separation of the recursive regions from the tree paths.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Two boundary darts at a vertex, and no others, have the same value. -/
theorem edge_parity {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {u : V} {a b : G.Dart}
    (fa : a.fst = u) (fb : b.fst = u) (hab : a ≠ b)
    (others : ∀ c : G.Dart, c.fst = u → c ≠ a → c ≠ b → D2 Z c = 0) : D2 Z a = D2 Z b := by
  have hv := congrFun (D1_D2 R hZ) u
  change (∑ c : G.Dart, if c.fst = u then D2 Z c else 0) = 0 at hv
  rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab] at hv
  · rw [if_pos fa, if_pos fb] at hv
    exact (by decide : ∀ x y : F2, x + y = 0 → x = y) _ _ hv
  · intro c _ hc
    by_cases h : c.fst = u
    · rw [if_pos h]; exact others c h hc.1 hc.2
    · rw [if_neg h]

/-- **Propagation along a walk.** -/
theorem prop_walk {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G) {K : V → Prop}
    {W : List G.Dart} (hW : W.Chain' fun d e : G.Dart => d.snd = e.fst)
    (onB : ∀ c ∈ W, c ∈ B.L ∨ c.symm ∈ B.L)
    (hns : ∀ i (h : i + 1 < W.length), W[i + 1] ≠ (W[i]).symm)
    (supp : ∀ c : G.Dart, D2 Z c ≠ 0 → (c ∈ B.L ∨ c.symm ∈ B.L) ∨ K c.fst)
    (inner : ∀ i (h : i + 1 < W.length), ¬ K (W[i]).snd) :
    ∀ i (h : i < W.length), D2 Z W[i] = D2 Z W[0] := by
  intro i h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega)]
    have chain := List.chain'_iff_get.mp hW i (by omega)
    simp only [List.get_eq_getElem] at chain
    have e1 : (W[i]).symm.fst = (W[i]).snd := rfl
    have par := edge_parity R hZ (u := (W[i]).snd) (a := (W[i]).symm) (b := W[i + 1]) e1 chain.symm
      (Ne.symm (hns i h)) (by
        intro c hc hca hcb
        by_contra hne
        rcases supp c hne with hcB|hK
        · rcases B.cycle_two (a := (W[i]).symm) (b := W[i + 1]) e1 chain.symm hc
            (by rw [Dart.symm_symm]; exact (onB _ (List.getElem_mem _)).symm)
            (onB _ (List.getElem_mem _)) hcB (Ne.symm (hns i h)) with h'|h'
          · exact hca h'
          · exact hcb h'
        · exact inner i h (hc ▸ hK))
    rw [← par, D2_mem_sym]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V}

theorem no_backtrack {W : List G.Dart} (hW : W.Chain' fun d e : G.Dart => d.snd = e.fst)
    (nd : (W.map fun d => d.fst).Nodup) (hne : W ≠ [])
    (last : (W.getLast hne).snd ∉ W.map fun d => d.fst) :
    ∀ i (h : i + 1 < W.length), W[i + 1] ≠ (W[i]).symm := by
  intro i h e
  have hs : (W[i + 1]).snd = (W[i]).fst := by rw [e]; rfl
  by_cases h2 : i + 2 < W.length
  · have c := List.chain'_iff_get.mp hW (i + 1) (by omega)
    simp only [List.get_eq_getElem] at c
    rw [hs] at c
    have := List.nodup_iff_injective_getElem.mp nd (a₁ := ⟨i, by simp; omega⟩)
      (a₂ := ⟨i + 2, by simp; omega⟩) (by simpa using c)
    simp at this
  · apply last
    have : W.getLast hne = W[i + 1] := by rw [List.getLast_eq_getElem]; congr 1; omega
    rw [this, hs]
    exact List.mem_map_of_mem (List.getElem_mem _)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

omit [Fintype V] in
/-- The ends of the darts of the second chord. -/
theorem chord2_ends {e c : G.Dart} (hc : c ∈ chord2 hr0 hpar hrs e) (x : V)
    (hx : x = c.fst ∨ x = c.snd) :
    OnPath hr0 hpar hrs e.fst x ∨ x = hit hr0 hpar hrs e.fst ∨ x = e.fst ∨ x = e.snd := by
  unfold chord2 at hc
  rcases List.mem_append.mp hc with h|h
  · rw [mem_revWalk] at h
    obtain ⟨m1, m2⟩ := pathTo_mem hr0 hpar hrs h
    rcases hx with rfl|rfl
    · change OnPath hr0 hpar hrs e.fst c.symm.snd ∨ c.symm.snd = hit hr0 hpar hrs e.fst at m2
      change OnPath hr0 hpar hrs e.fst c.symm.snd ∨ c.symm.snd = hit hr0 hpar hrs e.fst ∨ _
      rcases m2 with o|o
      · exact .inl o
      · exact .inr (.inl o)
    · exact .inl m1
  · rw [List.mem_singleton] at h
    subst h
    rcases hx with rfl|rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG in
/-- **Separation of `R₂`.** Vertices interior to `R₂` are not adjacent to the
second tree path. -/
theorem ext_R2 (tri3 : ∀ e, (R.face ^ 3) e = e) (_hs : s ∈ Inv R) (B : Bdry G) (_hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) {d : G.Dart} (_hd : s d = 1)
    (hw : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs d.snd)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {X R₃ Y R₂ T₀ R₁ : G.Dart → F2} {LX L₃ LY L₂ L₀ L₁ : List G.Dart}
    (sp₃ : Splits R s X R₃ LX L₃) (sp₂ : Splits R X Y R₂ LY L₂) (sp₁ : Splits R Y T₀ R₁ L₀ L₁)
    (t : T₀ d = 1)
    (mc1 : ∀ c ∈ chordOf hr0 hpar hrs d, (c ∈ LX ∧ c.symm ∈ L₃) ∨ (c.symm ∈ LX ∧ c ∈ L₃))
    (DY : ∀ c ∈ LY, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨
      c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) :
    ∀ u, OnPath hr0 hpar hrs d.snd u → ∀ c : G.Dart, c.fst = u → R₂ c = 0 := by
  obtain ⟨hX, -, -, -, sX, -, -, -, dLX, cLX⟩ := sp₃
  obtain ⟨hY, h₂, sum₂, dis₂, sY, -, -, -, dLY, -⟩ := sp₂
  obtain ⟨-, -, -, -, sT, -, -, -, -, -⟩ := sp₁
  have Yd : Y d = 1 := sT d t
  have Xd : X d = 1 := sY d Yd
  have Xo : X d_out = 0 := by
    rcases F2_cases (X d_out) with q|q; exact q; exact absurd (sX _ q) (by rw [hout]; decide)
  let BX := Bdry.ofClosed cLX (closed_length R hG cLX hX dLX Xo Xd)
  set e := (R.face ^ 2) d
  -- the walk `d` followed by the second tree path
  let W := d :: pathTo hr0 hpar hrs d.snd
  have hCW : chordOf hr0 hpar hrs d = revWalk (pathTo hr0 hpar hrs d.fst) ++ W := rfl
  have hW : W.Chain' fun a b : G.Dart => a.snd = b.fst := by
    have := chordOf_chain hr0 hpar hrs d
    rw [hCW, List.chain'_append] at this
    exact this.2.1
  have hnd : (W.map fun a => a.fst).Nodup := by
    have := chordOf_nodup hr0 hpar hrs d12
    rw [hCW, List.map_append, List.nodup_append] at this
    exact this.2.1
  have hne : W ≠ [] := List.cons_ne_nil _ _
  have hlast : (W.getLast hne).snd = hit hr0 hpar hrs d.snd := by
    by_cases h : pathTo hr0 hpar hrs d.snd = []
    · simp only [W, h, List.getLast_singleton]; exact (pathTo_nil_hit hr0 hpar hrs h).symm
    · simp only [W]; rw [List.getLast_cons h]; exact pathTo_last hr0 hpar hrs h
  have Wfst : ∀ x ∈ W.map (fun a => a.fst), x = d.fst ∨ OnPath hr0 hpar hrs d.snd x := by
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · exact .inl h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact .inr (pathTo_mem hr0 hpar hrs hc).1
  have notlast : (W.getLast hne).snd ∉ W.map fun a => a.fst := by
    rw [hlast]
    intro hm
    rcases Wfst _ hm with h|h
    · apply hw
      have ni : ¬ Interior s d.fst := h ▸ hit_not_interior hr0 hpar hrs d.snd
      rw [hit_self hr0 hpar hrs ni, ← h]
    · exact hit_not_interior hr0 hpar hrs d.snd (onPath_interior hr0 hpar hrs h)
  have hns := no_backtrack hW hnd hne notlast
  have onB : ∀ c ∈ W, c ∈ BX.L ∨ c.symm ∈ BX.L := fun c hc =>
    (mc1 c (by rw [hCW]; exact List.mem_append_right _ hc)).elim (fun h => .inl h.1)
      (fun h => .inr h.1)
  -- vertices of the second chord
  let K : V → Prop := fun x => ∃ c ∈ chord2 hr0 hpar hrs e, x = c.fst ∨ x = c.snd
  have efst : e.fst = (R.face d).snd := by
    show ((R.face ^ 2) d).fst = _
    rw [pow_two, Equiv.Perm.mul_apply, face_fst']
  have esnd : e.snd = d.fst := by
    show ((R.face ^ 2) d).snd = _
    have := face_fst' R ((R.face ^ 2) d)
    rw [← Equiv.Perm.mul_apply, ← pow_succ', tri3] at this
    exact this.symm
  have notK : ∀ u, OnPath hr0 hpar hrs d.snd u → ¬ K u := by
    rintro u hu ⟨c, hc, hx⟩
    have iu := onPath_interior hr0 hpar hrs hu
    rcases chord2_ends hr0 hpar hrs hc u hx with o|o|o|o <;> try rw [efst] at o
    · exact d23 u ⟨hu, o⟩
    · exact hit_not_interior hr0 hpar hrs _ (o ▸ iu)
    · exact (off_path hr0 hpar hrs iu (fun h => d23 u ⟨hu, h⟩)).2 o
    · rw [esnd] at o; exact (off_path hr0 hpar hrs iu (fun h => d12 u ⟨h, hu⟩)).2 o
  -- boundary darts of `Y` at a vertex off the second chord are darts of `∂X`
  have suppY : ∀ c, D2 Y c ≠ 0 → (c ∈ BX.L ∨ c.symm ∈ BX.L) ∨ K c.fst := by
    intro c hc
    rw [dLY] at hc
    obtain ⟨b, hb, hcb⟩ := listChain_supp hc
    rcases DY b hb with h|h|h
    · rcases hcb with rfl|rfl
      · exact .inl (.inl h)
      · exact .inl (.inr (by rw [Dart.symm_symm]; exact h))
    · right
      rcases hcb with rfl|rfl
      · exact ⟨c, h, .inl rfl⟩
      · exact ⟨b, h, .inr rfl⟩
    · right
      rw [mem_revWalk] at h
      rcases hcb with rfl|rfl
      · exact ⟨c.symm, h, .inr rfl⟩
      · exact ⟨b.symm, h, .inl rfl⟩
  have getP : ∀ i (h : i + 1 < W.length), W[i + 1] = (pathTo hr0 hpar hrs d.snd)[i]'(by
      simp [W] at h; omega) := fun i h => rfl
  have inner : ∀ i (h : i + 1 < W.length), ¬ K (W[i]).snd := by
    intro i h
    have c := List.chain'_iff_get.mp hW i (by omega)
    simp only [List.get_eq_getElem] at c
    rw [c, getP i h]
    exact notK _ (pathTo_mem hr0 hpar hrs (List.getElem_mem _)).1
  have prop := prop_walk R hY BX hW onB hns suppY inner
  have Xds : X d.symm = 0 := symm_out dLX BX rfl (onB d List.mem_cons_self) Xd
  have Yds : Y d.symm = 0 := by
    rcases F2_cases (Y d.symm) with q|q; exact q; exact absurd (sY _ q) (by rw [Xds]; decide)
  have DY0 : D2 Y d = 1 := by change Y d + Y d.symm = 1; rw [Yd, Yds]; rfl
  have dX : ∀ c, (c ∈ BX.L ∨ c.symm ∈ BX.L) → D2 X c = 1 := by
    intro c hc; rw [dLX]
    rcases hc with h|h
    · exact BX.chain_one h
    · have := BX.chain_one_symm h; rwa [Dart.symm_symm] at this
  have split : ∀ c, D2 X c = D2 Y c + D2 R₂ c := fun c => by
    rw [← sum₂, map_add]; rfl
  intro u hu c' hc'
  obtain ⟨k, hk, rfl⟩ := hu
  have hl : W.length = hitN hr0 hpar hrs d.snd + 1 := by
    simp [W, pathTo_length]
  have hk1 : k + 1 < W.length := by omega
  set a := W[k + 1]
  set b := (W[k]).symm
  have fa : a.fst = par^[k] d.snd := by
    simp only [a]; rw [getP k hk1]
    exact (upDarts_get hpar d.snd _ _ k _).1
  have fb : b.fst = par^[k] d.snd := by
    have c := List.chain'_iff_get.mp hW k (by omega)
    simp only [List.get_eq_getElem] at c
    show (W[k]).snd = _
    rw [c]; exact fa
  have hab : a ≠ b := hns k hk1
  have Ya : D2 Y a = 1 := by simp only [a]; rw [prop (k + 1) hk1]; exact DY0
  have Yb : D2 Y b = 1 := by simp only [b]; rw [D2_mem_sym, prop k (by omega)]; exact DY0
  have Ba : a ∈ BX.L ∨ a.symm ∈ BX.L := onB a (List.getElem_mem _)
  have Bb : b ∈ BX.L ∨ b.symm ∈ BX.L := by
    simp only [b, Dart.symm_symm]; exact (onB _ (List.getElem_mem _)).symm
  have nK : ¬ K (par^[k] d.snd) := notK _ ⟨k, hk, rfl⟩
  have off : OffBoundary R₂ (par^[k] d.snd) := by
    intro c hc
    by_contra hne
    have onc : c ∈ BX.L ∨ c.symm ∈ BX.L := by
      by_cases hXc : D2 X c = 0
      · have : D2 Y c ≠ 0 := by
          intro h0; rw [split, h0, zero_add] at hXc; exact hne hXc
        rcases suppY c this with h|h
        · exact h
        · exact absurd (hc ▸ h) nK
      · rw [dLX] at hXc
        obtain ⟨b', hb', e'⟩ := listChain_supp hXc
        rcases e' with rfl|rfl
        · exact .inl hb'
        · exact .inr (by rw [Dart.symm_symm]; exact hb')
    rcases BX.cycle_two fa fb hc Ba Bb onc hab with h|h
    · apply hne; rw [h]
      have := split a; rw [dX a Ba, Ya] at this
      exact ((by decide : ∀ t : F2, 1 = 1 + t → t = 0) _ this)
    · apply hne; rw [h]
      have := split b; rw [dX b Bb, Yb] at this
      exact ((by decide : ∀ t : F2, 1 = 1 + t → t = 0) _ this)
  rcases interior_or_exterior R h₂ off with hi|he
  · exfalso
    have r1 := hi a fa
    have r2 : R₂ a.symm = 1 := by
      rw [← h₂ a.symm]
      exact hi _ (by rw [R.face_apply, Dart.symm_symm, R.fst_next]; exact fa)
    change Y a + Y a.symm = 1 at Ya
    rcases F2_cases (Y a) with q|q
    · rw [q, zero_add] at Ya; exact dis₂ _ ⟨Ya, r2⟩
    · exact dis₂ _ ⟨q, r1⟩
  · exact he c' hc'

include hG in
/-- **Separation of `R₂`.** Vertices interior to `R₂` are not adjacent to the
second tree path. -/
theorem sep_R2 (tri3 : ∀ e, (R.face ^ 3) e = e) (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) {d : G.Dart} (hd : s d = 1)
    (hw : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs d.snd)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {X R₃ Y R₂ T₀ R₁ : G.Dart → F2} {LX L₃ LY L₂ L₀ L₁ : List G.Dart}
    (sp₃ : Splits R s X R₃ LX L₃) (sp₂ : Splits R X Y R₂ LY L₂) (sp₁ : Splits R Y T₀ R₁ L₀ L₁)
    (t : T₀ d = 1)
    (mc1 : ∀ c ∈ chordOf hr0 hpar hrs d, (c ∈ LX ∧ c.symm ∈ L₃) ∨ (c.symm ∈ LX ∧ c ∈ L₃))
    (DY : ∀ c ∈ LY, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨
      c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) :
    ∀ u x, OnPath hr0 hpar hrs d.snd u → Interior R₂ x → ¬ G.Adj u x := by
  intro u x hu hx adj
  have e := ext_R2 R hG hr0 hpar hrs tri3 hs B hsB hout hd hw d12 d23 sp₃ sp₂ sp₁ t mc1 DY u hu ⟨(u, x), adj⟩ rfl
  rw [interior_nbr R sp₂.2.1 hx adj] at e
  exact absurd e (by decide)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- The boundary chain of a triangular face. -/
theorem D2_face (tri3 : ∀ e, (R.face ^ 3) e = e) (d c : G.Dart) :
    D2 (ind (orbit R d)) c =
      (if c ∈ [d, R.face d, R.face (R.face d)] then 1 else 0) +
      (if c.symm ∈ [d, R.face d, R.face (R.face d)] then 1 else 0) := by
  change ind (orbit R d) c + ind (orbit R d) c.symm = _
  simp only [ind, mem_orbit, sameFace_tri R tri3]

/-- The darts of a triangular face at its vertex `d.fst` with nonzero face
boundary: `d` and the reverse of `φ²d`. -/
theorem face_darts_at (tri3 : ∀ e, (R.face ^ 3) e = e) {d c : G.Dart} (hc : c.fst = d.fst)
    (h : D2 (ind (orbit R d)) c ≠ 0) : c = d ∨ c = (R.face (R.face d)).symm := by
  have f1 : (R.face d).fst = d.snd := face_fst' R d
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have s3 : (R.face (R.face d)).snd = d.fst := by
    have := face_fst' R (R.face (R.face d))
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
    exact this.symm
  have ne12 : d.fst ≠ d.snd := d.adj.ne
  have ne13 : d.fst ≠ (R.face d).snd := by
    have := (R.face (R.face d)).adj.ne; rw [f2, s3] at this; exact this.symm
  rw [D2_face R tri3] at h
  by_cases h1 : c ∈ [d, R.face d, R.face (R.face d)]
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl|rfl|rfl
    · exact .inl rfl
    · exact absurd (f1.symm.trans hc) ne12.symm
    · exact absurd (f2.symm.trans hc) ne13.symm
  · by_cases h2 : c.symm ∈ [d, R.face d, R.face (R.face d)]
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h2
      have hs : c.symm.snd = d.fst := hc
      rcases h2 with h|h|h <;> rw [h] at hs
      · exact absurd hs ne12.symm
      · exact absurd hs ne13.symm
      · right; rw [← h, Dart.symm_symm]
    · rw [if_neg h1, if_neg h2] at h; exact absurd rfl h

/-- **`v₁` is separated from `R₁`.** If `Y = T₀ + R₁` with `T₀` the face of
`d`, and the only boundary darts of `Y` at `v₁ = d.fst` are `d` and the
reverse of `φ²d`, then `v₁` is not adjacent to the interior of `R₁`. -/
theorem ext_v1 (tri3 : ∀ e, (R.face ^ 3) e = e) {Y T₀ R₁ : G.Dart → F2} (hR₁ : R₁ ∈ Inv R)
    (sum : T₀ + R₁ = Y) (dis : ∀ e, ¬ (T₀ e = 1 ∧ R₁ e = 1)) {d : G.Dart}
    (tf : T₀ = ind (orbit R d))
    (bY : ∀ c : G.Dart, c.fst = d.fst → D2 Y c ≠ 0 → c = d ∨ c = (R.face (R.face d)).symm)
    (Yd : D2 Y d = 1) (Y2 : D2 Y (R.face (R.face d)).symm = 1) :
    ∀ c : G.Dart, c.fst = d.fst → R₁ c = 0 := by
  intro c₀ hc₀
  have T1 : T₀ d = 1 := by rw [tf]; simp [ind, mem_orbit, sameFace_refl]
  have split : ∀ c, D2 Y c = D2 T₀ c + D2 R₁ c := fun c => by rw [← sum, map_add]; rfl
  have f1 : (R.face d).fst = d.snd := face_fst' R d
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have s3 : (R.face (R.face d)).snd = d.fst := by
    have := face_fst' R (R.face (R.face d))
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
    exact this.symm
  have ne12 : d.fst ≠ d.snd := d.adj.ne
  have ne23 : d.snd ≠ (R.face d).snd := by have := (R.face d).adj.ne; rwa [f1] at this
  have ne13 : d.fst ≠ (R.face d).snd := by
    have := (R.face (R.face d)).adj.ne; rw [f2, s3] at this; exact this.symm
  have nd : d.symm ∉ [d, R.face d, R.face (R.face d)] := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
    refine ⟨d.symm_ne, fun h => ?_, fun h => ?_⟩
    · have := congrArg (·.snd) h; simp only [Dart.symm_toProd, Prod.snd_swap] at this
      exact ne13 this
    · have := congrArg (·.fst) h; simp only [Dart.symm_toProd, Prod.fst_swap] at this
      rw [f2] at this; exact ne23 this
  have n2 : (R.face (R.face d)).symm ∉ [d, R.face d, R.face (R.face d)] := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h => ?_, fun h => ?_, (R.face (R.face d)).symm_ne⟩
    · have := congrArg (·.snd) h; simp only [Dart.symm_toProd, Prod.snd_swap] at this
      rw [f2] at this; exact ne23 this.symm
    · have := congrArg (·.fst) h; simp only [Dart.symm_toProd, Prod.fst_swap] at this
      rw [s3, f1] at this; exact ne12 this
  have Td : D2 T₀ d = 1 := by
    rw [tf, D2_face R tri3, if_pos (by simp), if_neg nd]; rfl
  have T2 : D2 T₀ (R.face (R.face d)).symm = 1 := by
    rw [tf, D2_face R tri3, if_neg n2, Dart.symm_symm, if_pos (by simp)]; rfl
  have off : OffBoundary R₁ d.fst := by
    intro c hc
    have hs := split c
    by_cases hY : D2 Y c = 0
    · by_cases hT : D2 T₀ c = 0
      · rw [hY, hT, zero_add] at hs; exact hs.symm
      · rcases face_darts_at R tri3 hc (tf ▸ hT) with rfl|rfl
        · rw [Yd, Td] at hs; exact (by decide : ∀ t : F2, 1 = 1 + t → t = 0) _ hs
        · rw [Y2, T2] at hs; exact (by decide : ∀ t : F2, 1 = 1 + t → t = 0) _ hs
    · rcases bY c hc hY with rfl|rfl
      · rw [Yd, Td] at hs; exact (by decide : ∀ t : F2, 1 = 1 + t → t = 0) _ hs
      · rw [Y2, T2] at hs; exact (by decide : ∀ t : F2, 1 = 1 + t → t = 0) _ hs
  rcases interior_or_exterior R hR₁ off with hi|he
  · exact absurd ⟨T1, hi d rfl⟩ (dis d)
  · exact he c₀ hc₀

/-- **`v₁` is separated from `R₁`.** -/
theorem sep_v1 (tri3 : ∀ e, (R.face ^ 3) e = e) {Y T₀ R₁ : G.Dart → F2} (hR₁ : R₁ ∈ Inv R)
    (sum : T₀ + R₁ = Y) (dis : ∀ e, ¬ (T₀ e = 1 ∧ R₁ e = 1)) {d : G.Dart}
    (tf : T₀ = ind (orbit R d))
    (bY : ∀ c : G.Dart, c.fst = d.fst → D2 Y c ≠ 0 → c = d ∨ c = (R.face (R.face d)).symm)
    (Yd : D2 Y d = 1) (Y2 : D2 Y (R.face (R.face d)).symm = 1) :
    ∀ x, Interior R₁ x → ¬ G.Adj d.fst x := by
  intro x hx adj
  have e := ext_v1 R tri3 hR₁ sum dis tf bY Yd Y2 ⟨(d.fst, x), adj⟩ rfl
  rw [interior_nbr R hR₁ hx adj] at e
  exact absurd e (by decide)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Three boundary darts at a vertex, and no others: their values sum to zero. -/
theorem edge_parity3 {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {u : V} {a b c : G.Dart}
    (fa : a.fst = u) (fb : b.fst = u) (fc : c.fst = u) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (others : ∀ x : G.Dart, x.fst = u → x ≠ a → x ≠ b → x ≠ c → D2 Z x = 0) :
    D2 Z a + D2 Z b + D2 Z c = 0 := by
  have hv := congrFun (D1_D2 R hZ) u
  change (∑ x : G.Dart, if x.fst = u then D2 Z x else 0) = 0 at hv
  rw [← Finset.sum_subset (s₁ := {a, b, c}) (Finset.subset_univ _)] at hv
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, if_pos fa, if_pos fb,
      if_pos fc, ← add_assoc] at hv
    exact hv
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    by_cases h : x.fst = u
    · rw [if_pos h]; exact others x h hx.1 hx.2.1 hx.2.2
    · rw [if_neg h]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

omit [Fintype V] in
/-- The only dart of the second chord with an end at `v₁ = e.snd` is its last
dart `e` (when `v₁` is not on the third path). -/
theorem chord2_at {e c : G.Dart} (hc : c ∈ chord2 hr0 hpar hrs e)
    (h : c.fst = e.snd ∨ c.snd = e.snd)
    (n1 : ¬ OnPath hr0 hpar hrs e.fst e.snd) (n2 : e.snd ≠ hit hr0 hpar hrs e.fst)
    (_n3 : e.snd ≠ e.fst) : c = e := by
  unfold chord2 at hc
  rcases List.mem_append.mp hc with h'|h'
  · exfalso
    rw [mem_revWalk] at h'
    obtain ⟨m1, m2⟩ := pathTo_mem hr0 hpar hrs h'
    rcases h with h|h
    · change c.symm.snd = e.snd at h
      rcases m2 with o|o
      · rw [h] at o; exact n1 o
      · rw [h] at o; exact n2 o
    · change c.symm.fst = e.snd at h
      rw [h] at m1; exact n1 m1
  · exact List.mem_singleton.mp h'

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Boundary darts of a part of a cut are darts of the parent boundary or have
an end on the chord. -/
theorem supp_of_cut {Y : G.Dart → F2} {LY LX ch : List G.Dart} (dLY : D2 Y = listChain LY)
    (DY : ∀ c ∈ LY, c ∈ LX ∨ c ∈ ch ∨ c ∈ revWalk ch) :
    ∀ c, D2 Y c ≠ 0 → (c ∈ LX ∨ c.symm ∈ LX) ∨ ∃ c' ∈ ch, c = c' ∨ c = c'.symm := by
  intro c hc
  rw [dLY] at hc
  obtain ⟨b, hb, hcb⟩ := listChain_supp hc
  rcases DY b hb with h|h|h
  · rcases hcb with rfl|rfl
    · exact .inl (.inl h)
    · exact .inl (.inr (by rw [Dart.symm_symm]; exact h))
  · right
    rcases hcb with rfl|rfl
    · exact ⟨c, h, .inl rfl⟩
    · exact ⟨b, h, .inr rfl⟩
  · right
    rw [mem_revWalk] at h
    rcases hcb with rfl|rfl
    · exact ⟨c.symm, h, .inr (Dart.symm_symm c).symm⟩
    · exact ⟨b.symm, h, .inl rfl⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG in
/-- **Separation of `R₁`.** Vertices interior to `R₁` are not adjacent to the
first tree path. -/
theorem ext_R1 (tri3 : ∀ e, (R.face ^ 3) e = e) (_hs : s ∈ Inv R) (B : Bdry G)
    (_hsB : D2 s = listChain B.L) {d_out : G.Dart} (hout : s d_out = 0) {d : G.Dart}
    (hw12 : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs d.snd)
    (hw13 : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs (R.face d).snd)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {X R₃ Y R₂ T₀ R₁ : G.Dart → F2} {LX L₃ LY L₂ L₀ L₁ : List G.Dart}
    (sp₃ : Splits R s X R₃ LX L₃) (sp₂ : Splits R X Y R₂ LY L₂) (sp₁ : Splits R Y T₀ R₁ L₀ L₁)
    (t : T₀ d = 1) (tf : T₀ = ind (orbit R d))
    (mc1 : ∀ c ∈ chordOf hr0 hpar hrs d, (c ∈ LX ∧ c.symm ∈ L₃) ∨ (c.symm ∈ LX ∧ c ∈ L₃))
    (mc2 : ∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ L₂) ∨
      (c.symm ∈ LY ∧ c ∈ L₂))
    (DY : ∀ c ∈ LY, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨
      c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) :
    ∀ u, OnPath hr0 hpar hrs d.fst u → ∀ c : G.Dart, c.fst = u → R₁ c = 0 := by
  obtain ⟨hX, -, -, -, sX, -, -, -, dLX, cLX⟩ := sp₃
  obtain ⟨hY, -, sum₂, -, sY, -, -, -, dLY, cLY⟩ := sp₂
  obtain ⟨-, hR₁, sum₁, dis₁, sT, s₁, -, -, -, -⟩ := sp₁
  have Yd : Y d = 1 := sT d t
  have Xd : X d = 1 := sY d Yd
  have Xo : X d_out = 0 := by
    rcases F2_cases (X d_out) with q|q; exact q; exact absurd (sX _ q) (by rw [hout]; decide)
  have Yo : Y d_out = 0 := by
    rcases F2_cases (Y d_out) with q|q; exact q; exact absurd (sY _ q) (by rw [Xo]; decide)
  let BX := Bdry.ofClosed cLX (closed_length R hG cLX hX dLX Xo Xd)
  let BY := Bdry.ofClosed cLY (closed_length R hG cLY hY dLY Yo Yd)
  set e := (R.face ^ 2) d with he
  have efst : e.fst = (R.face d).snd := by rw [he, pow_two, Equiv.Perm.mul_apply, face_fst']
  have esnd : e.snd = d.fst := by
    have := face_fst' R ((R.face ^ 2) d)
    rw [← Equiv.Perm.mul_apply, ← pow_succ', tri3] at this
    rw [he]; exact this.symm
  have ef : e = R.face (R.face d) := by rw [he, pow_two]; rfl
  -- the chord through `d`
  have hCW : chordOf hr0 hpar hrs d =
      revWalk (pathTo hr0 hpar hrs d.fst) ++ d :: pathTo hr0 hpar hrs d.snd := rfl
  have onBX : ∀ c ∈ chordOf hr0 hpar hrs d, c ∈ BX.L ∨ c.symm ∈ BX.L := fun c hc =>
    (mc1 c hc).elim (fun h => .inl h.1) (fun h => .inr h.1)
  -- vertices of the second chord
  let K : V → Prop := fun x => ∃ c ∈ chord2 hr0 hpar hrs e, x = c.fst ∨ x = c.snd
  have notK : ∀ u, OnPath hr0 hpar hrs d.fst u → u ≠ d.fst → ¬ K u := by
    rintro u hu hne ⟨c, hc, hx⟩
    have iu := onPath_interior hr0 hpar hrs hu
    rcases chord2_ends hr0 hpar hrs hc u hx with o|o|o|o
    · rw [efst] at o; exact d13 u ⟨hu, o⟩
    · exact hit_not_interior hr0 hpar hrs _ (o ▸ iu)
    · rw [efst] at o; exact (off_path hr0 hpar hrs iu (fun h => d13 u ⟨hu, h⟩)).2 o
    · rw [esnd] at o; exact hne o
  have suppY := supp_of_cut dLY DY
  have suppK : ∀ c, D2 Y c ≠ 0 → (c ∈ BX.L ∨ c.symm ∈ BX.L) ∨ K c.fst := by
    intro c hc
    rcases suppY c hc with h|⟨c', hc', h⟩
    · exact .inl h
    · right; rcases h with rfl|rfl
      · exact ⟨c, hc', .inl rfl⟩
      · exact ⟨c', hc', .inr rfl⟩
  intro u hu c' hc'
  have hl := pathTo_length hr0 hpar hrs d.fst
  have hP : pathTo hr0 hpar hrs d.fst ≠ [] := by
    intro h; rw [h] at hl; obtain ⟨k, hk, -⟩ := hu; simp at hl; omega
  set P := pathTo hr0 hpar hrs d.fst with hPdef
  set g₀ := P.head hP
  have g0f : g₀.fst = d.fst := pathTo_head hr0 hpar hrs hP
  have g0m : g₀ ∈ P := List.head_mem hP
  have g0snd := (pathTo_mem hr0 hpar hrs g0m).2
  have onP : ∀ c ∈ P, c ∈ BX.L ∨ c.symm ∈ BX.L := by
    intro c hc
    have := onBX c.symm (by rw [hCW]; exact List.mem_append_left _ (by
      rw [mem_revWalk, Dart.symm_symm]; exact hc))
    rw [Dart.symm_symm] at this
    exact this.symm
  -- facts about the three vertices of the face
  have f1 : (R.face d).fst = d.snd := face_fst' R d
  have ne23 : d.snd ≠ (R.face d).snd := by have := (R.face d).adj.ne; rwa [f1] at this
  have selfp : ∀ {w : V}, Interior s w → OnPath hr0 hpar hrs w w := fun {w} hw => by
    rcases self_onPath_or hr0 hpar hrs (v := w) with o|⟨_, ni⟩
    · exact o
    · exact absurd hw ni
  have sp1 : ∀ w, (OnPath hr0 hpar hrs d.fst w ∨ w = hit hr0 hpar hrs d.fst) →
      w ≠ d.snd ∧ w ≠ (R.face d).snd := by
    intro w hw
    constructor
    · rintro rfl
      rcases hw with o|o
      · exact d12 _ ⟨o, selfp (onPath_interior hr0 hpar hrs o)⟩
      · have ni : ¬ Interior s d.snd := o ▸ hit_not_interior hr0 hpar hrs d.fst
        exact hw12 (by rw [hit_self hr0 hpar hrs ni, ← o])
    · rintro rfl
      rcases hw with o|o
      · exact d13 _ ⟨o, selfp (onPath_interior hr0 hpar hrs o)⟩
      · have ni : ¬ Interior s (R.face d).snd := o ▸ hit_not_interior hr0 hpar hrs d.fst
        exact hw13 (by rw [hit_self hr0 hpar hrs ni, ← o])
  have v1n : ¬ OnPath hr0 hpar hrs (R.face d).snd d.fst ∧ d.fst ≠ hit hr0 hpar hrs (R.face d).snd := by
    constructor
    · intro o
      exact d13 _ ⟨selfp (onPath_interior hr0 hpar hrs o) |> fun h => by
        obtain ⟨k, hk, hkk⟩ := hu; exact selfp (onPath_interior hr0 hpar hrs o), o⟩
    · intro h
      have ni : ¬ Interior s d.fst := h ▸ hit_not_interior hr0 hpar hrs _
      exact hw13 (by rw [hit_self hr0 hpar hrs ni, ← h])
  have ne13 : d.fst ≠ (R.face d).snd := by
    have := (R.face (R.face d)).adj.ne; rw [face_fst', ← ef, esnd] at this; exact this.symm
  have hdg : d ≠ g₀ := fun h => (sp1 _ g0snd).1 (by rw [← h])
  have hdt : d ≠ e.symm := fun h => ne23 (by
    have := congrArg (·.snd) h; simp only [Dart.symm_toProd, Prod.snd_swap] at this
    rw [this, efst])
  have hgt : g₀ ≠ e.symm := fun h => (sp1 _ g0snd).2 (by
    have := congrArg (·.snd) h; simp only [Dart.symm_toProd, Prod.snd_swap] at this
    rw [this, efst])
  have Xds : X d.symm = 0 := symm_out dLX BX rfl (onBX d (by rw [hCW]; simp)) Xd
  have Yds : Y d.symm = 0 := by
    rcases F2_cases (Y d.symm) with q|q; exact q; exact absurd (sY _ q) (by rw [Xds]; decide)
  have Yd1 : D2 Y d = 1 := by change Y d + Y d.symm = 1; rw [Yd, Yds]; rfl
  have elast : e ∈ chord2 hr0 hpar hrs e := by simp [chord2]
  have Ye1 : Y e = 1 := by rw [ef, hY, hY]; exact Yd
  have Yes : Y e.symm = 0 := symm_out dLY BY rfl
    ((mc2 e elast).elim (fun h => .inl h.1) (fun h => .inr h.1)) Ye1
  have Ye : D2 Y e.symm = 1 := by rw [D2_mem_sym]; change Y e + Y e.symm = 1; rw [Ye1, Yes]; rfl
  have efs : e.symm.fst = d.fst := by simp only [Dart.symm_toProd, Prod.fst_swap]; exact esnd
  have others : ∀ c : G.Dart, c.fst = d.fst → c ≠ d → c ≠ g₀ → c ≠ e.symm → D2 Y c = 0 := by
    intro c hc h1 h2 h3
    by_contra hne
    rcases suppY c hne with hL|⟨c', hc', hcc⟩
    · rcases BX.cycle_two (a := d) (b := g₀) rfl g0f hc (onBX d (by rw [hCW]; simp))
        (onP g₀ g0m) hL hdg with h|h
      · exact h1 h
      · exact h2 h
    · have hend : c'.fst = e.snd ∨ c'.snd = e.snd := by
        rcases hcc with rfl|rfl
        · exact .inl (hc.trans esnd.symm)
        · exact .inr (by
            have : c'.symm.fst = d.fst := hc
            simp only [Dart.symm_toProd, Prod.fst_swap] at this; rw [this, esnd])
      have := chord2_at hr0 hpar hrs hc' hend (by rw [esnd, efst]; exact v1n.1)
        (by rw [esnd, efst]; exact v1n.2) (by rw [esnd, efst]; exact ne13)
      subst this
      rcases hcc with rfl|rfl
      · rw [efst] at hc; exact ne13 hc.symm
      · exact h3 rfl
  have par3 := edge_parity3 R hY (a := d) (b := g₀) (c := e.symm) rfl g0f efs hdg hdt hgt others
  rw [Yd1, Ye] at par3
  have Yg : D2 Y g₀ = 0 := (by decide : ∀ t : F2, 1 + t + 1 = 0 → t = 0) _ par3
  obtain ⟨k, hk, rfl⟩ := hu
  cases k with
  | zero =>
    apply ext_v1 R tri3 hR₁ sum₁ dis₁ tf _ Yd1 (by rw [← ef]; exact Ye) c' hc'
    intro c hc hne
    by_contra hn
    push_neg at hn
    apply hne
    rw [← ef] at hn
    exact others c hc hn.1 (fun h => hne (by rw [h]; exact Yg)) hn.2
  | succ j =>
    have hWP : P.Chain' fun a b : G.Dart => a.snd = b.fst := upDarts_chain _ _ _ _
    have ndP : (P.map fun a => a.fst).Nodup := upDarts_nodup _ _ _ _
    have lastP : (P.getLast hP).snd ∉ P.map fun a => a.fst := by
      rw [pathTo_last hr0 hpar hrs hP]
      intro hm
      obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      have := onPath_interior hr0 hpar hrs (pathTo_mem hr0 hpar hrs hc).1
      rw [hce] at this
      exact hit_not_interior hr0 hpar hrs _ this
    have hnsP := no_backtrack hWP ndP hP lastP
    have getP : ∀ i (h : i < P.length), (P[i]).fst = par^[i] d.fst ∧ (P[i]).snd = par^[i + 1] d.fst :=
      fun i h => upDarts_get hpar d.fst _ _ i h
    have innerP : ∀ i (h : i + 1 < P.length), ¬ K (P[i]).snd := by
      intro i h
      rw [(getP i (by omega)).2]
      apply notK
      · exact ⟨i + 1, by rw [← hl]; exact h, rfl⟩
      · intro heq
        have := lay_iter hpar d.fst (i + 1) (fun m hm => iter_ne_root hr0 hpar hrs d.fst m (by
          rw [← hl]; omega))
        rw [heq] at this; omega
    have prop := prop_walk R hY BX hWP onP hnsP suppK innerP
    have P0 : P[0]'(List.length_pos_iff.mpr hP) = g₀ := (List.head_eq_getElem hP).symm
    have hjl : j + 1 < P.length := by rw [hl]; exact hk
    set a := P[j + 1]
    set b := (P[j]).symm
    have fa : a.fst = par^[j + 1] d.fst := (getP (j + 1) hjl).1
    have fb : b.fst = par^[j + 1] d.fst := (getP j (by omega)).2
    have hab : a ≠ b := hnsP j hjl
    have Ya : D2 Y a = 0 := by simp only [a]; rw [prop (j + 1) hjl, P0]; exact Yg
    have Yb : D2 Y b = 0 := by simp only [b]; rw [D2_mem_sym, prop j (by omega), P0]; exact Yg
    have Ba : a ∈ BX.L ∨ a.symm ∈ BX.L := onP a (List.getElem_mem _)
    have Bb : b ∈ BX.L ∨ b.symm ∈ BX.L := by
      simp only [b, Dart.symm_symm]; exact (onP _ (List.getElem_mem _)).symm
    have nK : ¬ K (par^[j + 1] d.fst) := by
      apply notK _ ⟨j + 1, hk, rfl⟩
      intro heq
      have := lay_iter hpar d.fst (j + 1) (fun m hm => iter_ne_root hr0 hpar hrs d.fst m (by omega))
      rw [heq] at this; omega
    have off : OffBoundary Y (par^[j + 1] d.fst) := by
      intro c hc
      by_contra hne
      rcases suppK c hne with hL|hK
      · rcases BX.cycle_two fa fb hc Ba Bb hL hab with h|h
        · rw [h] at hne; exact hne Ya
        · rw [h] at hne; exact hne Yb
      · exact nK (hc ▸ hK)
    have extY : ∀ c : G.Dart, c.fst = par^[j + 1] d.fst → Y c = 0 := by
      rcases interior_or_exterior R hY off with hi|he
      · exfalso
        have y1 := hi a fa
        have y2 : Y a.symm = 1 := by
          rw [← hY a.symm]
          exact hi _ (by rw [R.face_apply, Dart.symm_symm, R.fst_next]; exact fa)
        have hX1 : D2 X a = 1 := by
          rw [dLX]
          rcases Ba with h|h
          · exact BX.chain_one h
          · have := BX.chain_one_symm h; rwa [Dart.symm_symm] at this
        change X a + X a.symm = 1 at hX1
        rw [sY a y1, sY _ y2] at hX1
        exact absurd hX1 (by decide)
      · exact he
    rcases F2_cases (R₁ c') with q|q
    · exact q
    · exact absurd (s₁ c' q) (by rw [extY c' hc']; decide)

include hG in
/-- **Separation of `R₁`.** Vertices interior to `R₁` are not adjacent to the
first tree path. -/
theorem sep_R1 (tri3 : ∀ e, (R.face ^ 3) e = e) (hs : s ∈ Inv R) (B : Bdry G)
    (hsB : D2 s = listChain B.L) {d_out : G.Dart} (hout : s d_out = 0) {d : G.Dart}
    (hw12 : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs d.snd)
    (hw13 : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs (R.face d).snd)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {X R₃ Y R₂ T₀ R₁ : G.Dart → F2} {LX L₃ LY L₂ L₀ L₁ : List G.Dart}
    (sp₃ : Splits R s X R₃ LX L₃) (sp₂ : Splits R X Y R₂ LY L₂) (sp₁ : Splits R Y T₀ R₁ L₀ L₁)
    (t : T₀ d = 1) (tf : T₀ = ind (orbit R d))
    (mc1 : ∀ c ∈ chordOf hr0 hpar hrs d, (c ∈ LX ∧ c.symm ∈ L₃) ∨ (c.symm ∈ LX ∧ c ∈ L₃))
    (mc2 : ∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ L₂) ∨
      (c.symm ∈ LY ∧ c ∈ L₂))
    (DY : ∀ c ∈ LY, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨
      c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) :
    ∀ u x, OnPath hr0 hpar hrs d.fst u → Interior R₁ x → ¬ G.Adj u x := by
  intro u x hu hx adj
  have e := ext_R1 R hG hr0 hpar hrs tri3 hs B hsB hout hw12 hw13 d12 d13 sp₃ sp₂ sp₁ t tf mc1 mc2 DY u hu ⟨(u, x), adj⟩ rfl
  rw [interior_nbr R sp₁.2.1 hx adj] at e
  exact absurd e (by decide)

end Q33.PhaseC
