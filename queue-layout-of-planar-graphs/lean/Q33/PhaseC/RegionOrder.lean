import Q33.PhaseC.BoundaryRuns
import Mathlib.Data.List.GetD

/-!
# Order of nested regions around a tripod

For two nested excluding regions sharing a boundary vertex, the darts of the
inner region at that vertex are an interval of the rotation steps to the
reversed incoming dart of the outer one (`sub_region_wedge`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Darts of an excluding region at a boundary vertex. -/
theorem excl_wedge {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G) (hZB : D2 Z = listChain B.L)
    (hx : ∀ b ∈ B.L, Z b = 0) {b b' : G.Dart} (hb : b ∈ B.L) (hb' : b' ∈ B.L) (hcon : b.snd = b'.fst) :
    ∀ c, c.fst = b'.fst → (Z c = 1 ↔ rd R c b.symm < rd R b' b.symm) :=
  fun c hc => wedge_iff R hZ B hZB hx hb hb' hcon hc

theorem excl_rev_mem {Z : G.Dart → F2} (B : Bdry G) (hZB : D2 Z = listChain B.L)
    (hx : ∀ b ∈ B.L, Z b = 0) {b : G.Dart} (hb : b ∈ B.L) : Z b.symm = 1 := by
  have := congrFun hZB b
  rw [B.chain_one hb] at this
  change Z b + Z b.symm = 1 at this
  rw [hx b hb, zero_add] at this; exact this

/-- **Nested wedges.** -/
theorem sub_region_wedge {D E : G.Dart → F2} (hD : D ∈ Inv R) (hE : E ∈ Inv R) (BD BE : Bdry G)
    (hDB : D2 D = listChain BD.L) (hEB : D2 E = listChain BE.L)
    (xD : ∀ b ∈ BD.L, D b = 0) (xE : ∀ b ∈ BE.L, E b = 0) (sub : ∀ e, E e = 1 → D e = 1)
    {iD oD iE oE : G.Dart} (hiD : iD ∈ BD.L) (hoD : oD ∈ BD.L) (hiE : iE ∈ BE.L) (hoE : oE ∈ BE.L)
    (cD : iD.snd = oD.fst) (cE : iE.snd = oE.fst) (same : oE.fst = oD.fst) :
    ∀ c, c.fst = oD.fst → (E c = 1 ↔ D c = 1 ∧ rd R iE.symm iD.symm ≤ rd R c iD.symm ∧
      rd R c iD.symm < rd R oE iD.symm) := by
  have critD := excl_wedge R hD BD hDB xD hiD hoD cD
  have critE := excl_wedge R hE BE hEB xE hiE hoE cE
  -- the outgoing dart of `E` lies in `D` or leaves it
  have ho' : oE = oD ∨ D oE = 1 := by
    by_cases h : D oE = 1
    · exact .inr h
    · left
      have e1 : E oE.symm = 1 := excl_rev_mem BE hEB xE hoE
      have d1 : D oE.symm = 1 := sub _ e1
      have d0 : D oE = 0 := (by decide : ∀ t : F2, t ≠ 1 → t = 0) _ h
      have : D2 D oE ≠ 0 := by
        change D oE + D oE.symm ≠ 0; rw [d0, d1]; decide
      rw [hDB] at this
      obtain ⟨b, hb, e|e⟩ := listChain_supp this
      · rw [e]; exact BD.eq_of_fst hb hoD (by rw [← e, same])
      · exfalso
        rw [e, Dart.symm_symm] at d1
        rw [xD b hb] at d1; exact absurd d1 (by decide)
  have f1 : oD.fst = iD.symm.fst := by simpa using cD.symm
  have := sub_wedge R (o := oD) (ι := iD.symm) (o' := oE) (ι' := iE.symm)
    (D := fun c => D c = 1) (E := fun c => E c = 1) f1 same (by simpa using cE.trans same)
    critD (fun c hc => critE c (hc.trans same.symm)) (fun c _ h => sub c h) (by
      rcases ho' with h|h
      · exact .inl h
      · exact .inr h)
  exact this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Lexicographic order of keys `(position, steps)`. -/
def klex (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- **Darts of a nested region form an interval of the walk.** -/
theorem inc_convex {D E : G.Dart → F2} (hD : D ∈ Inv R) (hE : E ∈ Inv R) (BD BE : Bdry G)
    (hDB : D2 D = listChain BD.L) (hEB : D2 E = listChain BE.L)
    (xD : ∀ b ∈ BD.L, D b = 0) (xE : ∀ b ∈ BE.L, E b = 0) (sub : ∀ e, E e = 1 → D e = 1)
    (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CD : ∀ i (h : i < C.length), C[i] ∈ BD.L)
    {lo hi : ℕ} (hlh : lo ≤ hi) (hhi : hi + 1 < C.length)
    (CE : ∀ i (h : i + 1 < C.length), lo ≤ i → i < hi → C[i + 1] ∈ BE.L)
    (vE : ∀ i (h : i + 1 < C.length), C[i].snd ∈ BE.verts → lo ≤ i ∧ i ≤ hi)
    {i₁ i₂ i₃ : ℕ} (h₁ : i₁ + 1 < C.length) (h₂ : i₂ + 1 < C.length) (h₃ : i₃ + 1 < C.length)
    {e₁ e₂ e₃ : G.Dart} (f₁ : e₁.fst = C[i₁].snd) (f₂ : e₂.fst = C[i₂].snd) (f₃ : e₃.fst = C[i₃].snd)
    (E₁ : E e₁ = 1) (D₂ : D e₂ = 1) (E₃ : E e₃ = 1)
    (l₁ : klex (i₁, rd R e₁ C[i₁].symm) (i₂, rd R e₂ C[i₂].symm))
    (l₂ : klex (i₂, rd R e₂ C[i₂].symm) (i₃, rd R e₃ C[i₃].symm)) : E e₂ = 1 := by
  have cons : ∀ i (h : i + 1 < C.length), C[i].snd = C[i + 1].fst := by
    intro i h
    have := List.chain'_iff_get.mp chC i (by omega)
    simpa using this
  -- the vertices of `E` at the chord
  have onE : ∀ {e : G.Dart} {i : ℕ} (h : i + 1 < C.length), e.fst = C[i].snd → E e = 1 → lo ≤ i ∧ i ≤ hi := by
    intro e i h f he
    apply vE i h
    -- a vertex with a dart of `E` lies on its boundary
    have hni : ¬ Interior E e.fst := by
      intro hint
      have := sub _ (hint C[i + 1] (by rw [f, cons i h]))
      rw [xD _ (CD (i + 1) h)] at this; exact absurd this (by decide)
    have := on_bdry_of_dart R hE (L := BE.L) hEB
      ⟨by intro h; have := BE.hm; simp [h] at this, BE.chain, BE.wrap, BE.nd⟩ he hni
    unfold Bdry.verts; rw [← f]; exact this
  obtain ⟨a₁, b₁⟩ := onE h₁ f₁ E₁
  obtain ⟨a₃, b₃⟩ := onE h₃ f₃ E₃
  have i12 : i₁ ≤ i₂ := by rcases l₁ with h|⟨h, -⟩ <;> simp at h <;> omega
  have i23 : i₂ ≤ i₃ := by rcases l₂ with h|⟨h, -⟩ <;> simp at h <;> omega
  -- the boundary darts of `D` and `E` at the vertex of `e₂`
  have vE' : C[i₂].snd ∈ BE.verts := by
    by_cases hlo : lo < i₂
    · have := CE (i₂ - 1) (by omega) (by omega) (by omega)
      have e : i₂ - 1 + 1 = i₂ := by omega
      simp only [e] at this
      exact BE.snd_mem this
    · have : i₂ = lo := by omega
      by_cases hi' : i₂ < hi
      · have := CE i₂ (by omega) (by omega) hi'
        unfold Bdry.verts; rw [cons i₂ h₂]; exact List.mem_map_of_mem this
      · -- `i₁ = i₂ = i₃ = lo = hi`
        have e1 : i₁ = i₂ := by omega
        subst e1
        have := on_bdry_of_dart R hE (L := BE.L) hEB
          ⟨by intro h; have := BE.hm; simp [h] at this, BE.chain, BE.wrap, BE.nd⟩ E₁ (by
            intro hint
            have := sub _ (hint C[i₁ + 1] (by rw [f₁, cons i₁ h₁]))
            rw [xD _ (CD (i₁ + 1) h₁)] at this; exact absurd this (by decide))
        unfold Bdry.verts; rw [← f₁]; exact this
  obtain ⟨oE, hoE, iE, hiE, foE, siE, -⟩ := BE.at_vert vE'
  have iD := CD i₂ (by omega)
  have oD := CD (i₂ + 1) h₂
  have key := sub_region_wedge R hD hE BD BE hDB hEB xD xE sub iD oD hiE hoE (cons i₂ h₂)
    (siE.trans foE.symm) (foE.trans (cons i₂ h₂)) e₂ (f₂.trans (cons i₂ h₂))
  rw [key]
  have critD := excl_wedge R hD BD hDB xD iD oD (cons i₂ h₂) e₂ (f₂.trans (cons i₂ h₂))
  have upD := critD.mp D₂
  refine ⟨D₂, ?_, ?_⟩
  · -- lower bound
    by_cases hlo : lo < i₂
    · have e : iE = C[i₂] := BE.eq_of_snd hiE (by
        have := CE (i₂ - 1) (by omega) (by omega) (by omega)
        simp only [show i₂ - 1 + 1 = i₂ by omega] at this; exact this) (by rw [siE])
      rw [e, rd_self]; omega
    · have e1 : i₁ = i₂ := by omega
      subst e1
      have d12 : rd R e₁ C[i₁].symm < rd R e₂ C[i₁].symm := by
        rcases l₁ with h|⟨-, h⟩ <;> simp at h <;> omega
      have k1 := (sub_region_wedge R hD hE BD BE hDB hEB xD xE sub iD oD hiE hoE (cons i₁ h₂)
        (siE.trans foE.symm) (foE.trans (cons i₁ h₂)) e₁ (f₁.trans (cons i₁ h₂))).mp E₁
      omega
  · -- upper bound
    by_cases hhi' : i₂ < hi
    · have e : oE = C[i₂ + 1] := BE.eq_of_fst hoE (CE i₂ h₂ (by omega) hhi') (by rw [foE, cons i₂ h₂])
      rw [e]; exact upD
    · have e3 : i₃ = i₂ := by omega
      subst e3
      have d23 : rd R e₂ C[i₃].symm < rd R e₃ C[i₃].symm := by
        rcases l₂ with h|⟨-, h⟩ <;> simp at h <;> omega
      have k3 := (sub_region_wedge R hD hE BD BE hDB hEB xD xE sub iD oD hiE hoE (cons i₃ h₂)
        (siE.trans foE.symm) (foE.trans (cons i₃ h₂)) e₃ (f₃.trans (cons i₃ h₂))).mp E₃
      omega

end Q33.PhaseC

namespace Q33.PhaseC

theorem klex_trans {a b c : ℕ × ℕ} (h1 : klex a b) (h2 : klex b c) : klex a c := by
  unfold klex at *; omega

theorem klex_irrefl (a : ℕ × ℕ) : ¬ klex a a := by unfold klex; omega

theorem klex_total {a b : ℕ × ℕ} (h : a ≠ b) : klex a b ∨ klex b a := by
  unfold klex
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [ne_eq, Prod.mk.injEq] at h ⊢
  omega

/-- **Separation of convex sets.** Two disjoint convex sets of keyed elements
with one ordered pair of witnesses are ordered. -/
theorem convex_sep {α : Type} (key : α → ℕ × ℕ) (U S T : α → Prop)
    (inj : ∀ a b, U a → U b → key a = key b → a = b) (hS : ∀ a, S a → U a) (hT : ∀ a, T a → U a)
    (disj : ∀ a, S a → T a → False)
    (cS : ∀ a b c, S a → U b → S c → klex (key a) (key b) → klex (key b) (key c) → S b)
    (cT : ∀ a b c, T a → U b → T c → klex (key a) (key b) → klex (key b) (key c) → T b)
    {ws wt : α} (hws : S ws) (hwt : T wt) (hw : klex (key ws) (key wt)) :
    ∀ s t, S s → T t → klex (key s) (key t) := by
  intro s t hs ht
  have ne : key s ≠ key t := fun e => disj _ hs (by rw [inj _ _ (hS _ hs) (hT _ ht) e]; exact ht)
  rcases klex_total ne with h|h
  · exact h
  · exfalso
    -- `t < s`
    have nwt : key ws ≠ key t := fun e => disj _ hws (by rw [inj _ _ (hS _ hws) (hT _ ht) e]; exact ht)
    rcases klex_total nwt with h1|h1
    · exact disj _ (cS _ _ _ hws (hT _ ht) hs h1 h) ht
    · exact disj _ hws (cT _ _ _ ht (hS _ hws) hwt h1 hw)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The tripod interval `[lo, hi]` of chord positions on a boundary list `L`:
the chord darts between consecutive positions lie on `L`, and the tripod
vertices of `L` are exactly those positions. The tripod vertex at position
`i` is `C[i].snd`. -/
def TSC (C L : List G.Dart) (X : V → Prop) (lo hi : ℕ) : Prop :=
  lo ≤ hi ∧ hi + 1 < C.length ∧
  (∀ i (h : i + 1 < C.length), lo ≤ i → i < hi → C[i + 1] ∈ L) ∧
  (∀ v ∈ L.map (fun e => e.fst), X v → ∃ i, ∃ h : i < C.length, lo ≤ i ∧ i ≤ hi ∧ C[i].snd = v) ∧
  (∃ h : lo < C.length, C[lo].snd ∈ L.map fun e => e.fst)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **Tripod intervals of children**, in chord positions. -/
theorem tsc_child (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch))
    (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst) {lo hi : ℕ}
    (T : TSC C (DTree.node s P d ch).bdry X lo hi)
    (hxs : ∀ i (h : i < C.length), lo ≤ i → i ≤ hi → X C[i].snd)
    (hnd : ∀ i i' (h : i < C.length) (h' : i' < C.length), lo ≤ i → i ≤ hi → lo ≤ i' → i' ≤ hi →
      C[i].snd = C[i'].snd → i = i')
    (hseg : ∀ i : Fin 3, ∀ e ∈ P i, ∀ e' ∈ P i, X e.fst → X e'.fst)
    (htrip : ∀ c, ∀ e ∈ (ch c).seg 2, ¬ X e.fst)
    (nonmono : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ X v) (c : Fin 3) :
    (∀ v ∈ (ch c).bdry.map (fun e => e.fst), ¬ X v) ∨
    ∃ lo' hi', lo ≤ lo' ∧ hi' ≤ hi ∧ TSC C (ch c).bdry X lo' hi' := by
  obtain ⟨hlh, hhi, hC, hX, ⟨hlo0, hlo⟩⟩ := T
  set xs : ℕ → V := fun i => (C.getD i d).snd
  have xs_eq : ∀ i (h : i < C.length), xs i = C[i].snd := by
    intro i h; show (C.getD i d).snd = _; rw [List.getD_eq_getElem _ _ h]
  have cons : ∀ i (h : i + 1 < C.length), C[i].snd = C[i + 1].fst := by
    intro i h; have := List.chain'_iff_get.mp chC i (by omega); simpa using this
  have hcl : Closed (DTree.node s P d ch).bdry := by
    obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g ⟨_, (node_parts R hr0 hpar d_out g).2.2.2 d
      (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩
    rw [← eB]; exact ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩
  rcases ts_child R hr0 hpar d_out tri3 g hx X xs hlh
      (fun i h1 h2 => by rw [xs_eq i (by omega)]; exact hxs i (by omega) h1 h2)
      (fun i i' h1 h2 h3 h4 e => by
        rw [xs_eq i (by omega), xs_eq i' (by omega)] at e
        exact hnd i i' (by omega) (by omega) h1 h2 h3 h4 e)
      (fun i h1 h2 => ⟨C[i + 1], hC i (by omega) h1 h2, by rw [xs_eq i (by omega), cons i (by omega)],
        by rw [xs_eq (i + 1) (by omega)]⟩)
      (fun v hv xv => by
        obtain ⟨i, hi, i1, i2, e⟩ := hX v hv xv
        exact ⟨i, i1, i2, by rw [xs_eq i hi, e]⟩)
      (by rw [xs_eq lo hlo0]; exact hlo) hseg htrip nonmono c with H|H
  · exact .inl H
  · obtain ⟨lo', hi', l1, l2, l3, dar, vx, vlo⟩ := H
    refine .inr ⟨lo', hi', l1, l3, l2, by omega, ?_, ?_, ⟨by omega, ?_⟩⟩
    · intro i h i1 i2
      obtain ⟨b, hb, hbD, b1, -⟩ := dar i i1 i2
      have : b = C[i + 1] := closed_eq_fst hcl hbD (hC i h (by omega) (by omega))
        (by rw [b1, xs_eq i (by omega), cons i h])
      rw [← this]; exact hb
    · intro v hv xv
      obtain ⟨i, i1, i2, e⟩ := vx v hv xv
      exact ⟨i, by omega, i1, i2, by rw [← xs_eq i (by omega), e]⟩
    · rw [← xs_eq lo' (by omega)]; exact vlo

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- **Junction of consecutive chords** at a hit: the last dart of the chord of
`y` reversed is the first dart of the chord of `φ y`, or, if the path between
them is empty, its rotation successor is. -/
theorem chord_junction {s : G.Dart → F2} (hrs : ¬ Interior s r) (y : G.Dart) :
    ((chordOf hr0 hpar hrs y).getLast (chordOf_ne hr0 hpar hrs y)).symm =
        (chordOf hr0 hpar hrs (R.face y)).head (chordOf_ne hr0 hpar hrs _) ∨
      ((chordOf hr0 hpar hrs y).getLast (chordOf_ne hr0 hpar hrs y) = y ∧
        (chordOf hr0 hpar hrs (R.face y)).head (chordOf_ne hr0 hpar hrs _) = R.face y ∧
        R.next y.symm = R.face y) := by
  have fs : (R.face y).fst = y.snd := face_fst' R y
  unfold chordOf
  by_cases hq : pathTo hr0 hpar hrs y.snd = []
  · right
    have hq' : pathTo hr0 hpar hrs (R.face y).fst = [] := by rw [fs]; exact hq
    simp only [hq, hq', revWalk, List.reverse_nil, List.map_nil, List.nil_append, List.head_cons]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Rotation.face_apply]
  · left
    have hq' : pathTo hr0 hpar hrs (R.face y).fst = pathTo hr0 hpar hrs y.snd := by rw [fs]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hq]
    simp only [hq']
    rw [List.head_append_of_ne_nil (by simpa [revWalk] using hq)]
    simp [revWalk, List.head_reverse]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

theorem good_D2 {t : DTree G} (g : Good R hr0 hpar d_out t) : D2 t.reg = listChain t.bdry := by
  cases t with
  | leaf s P => exact g.1.2.1
  | node s P d ch => exact g.1.2.1

theorem face_pred (tri3 : ∀ e, (R.face ^ 3) e = e) (d : G.Dart) (c : Fin 3) :
    R.face ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d) = (R.face ^ (c : ℕ)) d := by
  fin_cases c
  · show R.face ((R.face ^ 2) d) = d
    rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact tri3 d
  · rfl
  · rfl

/-- Chord positions of tripod vertices are injective. -/
def ChordInj (C : List G.Dart) : Prop :=
  ∀ i i' (h : i < C.length) (h' : i' < C.length), C[i].snd = C[i'].snd → i = i'

/-- **Order of consecutive children along the tripod.** -/
theorem part_order (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart}
    {d : G.Dart} {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch))
    (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    {Dt : G.Dart → F2} (hDt : Dt ∈ Inv R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (subD : ∀ e, s e = 1 → Dt e = 1)
    (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
    (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)
    (c : Fin 3) {loa hia lob hib : ℕ} (Ta : TSC C (ch c).bdry X loa hia)
    (Tb : TSC C (ch (c - 1)).bdry X lob hib)
    {k : ℕ} (hk : k + 1 < C.length) (hh : C[k].snd = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst) :
    ∀ i i' (hi : i + 1 < C.length) (hi' : i' + 1 < C.length) (e e' : G.Dart),
      e.fst = C[i].snd → e'.fst = C[i'].snd → (ch c).reg e = 1 → (ch (c - 1)).reg e' = 1 →
      klex (i, rd R e C[i].symm) (i', rd R e' C[i'].symm) := by
  intro i i' hi hi' e e' fe fe' he he'
  obtain ⟨hrs', A₀, B₀, C₀, kk, Y₁, k₀, eR, -, -, -, -, -, hrun, -, hs1, hs2, hP, hhead, clc⟩ :=
    node_cyc R hr0 hpar d_out tri3 g hx
  have gch := g.2.2.2
  have xch := excl_child R hr0 hpar d_out g hx
  have parts := node_parts R hr0 hpar d_out g
  obtain ⟨BA, eBA⟩ := good_bdry R hr0 hpar d_out (gch c) ⟨e, he⟩
  obtain ⟨BB, eBB⟩ := good_bdry R hr0 hpar d_out (gch (c - 1)) ⟨e', he'⟩
  have DA : D2 (ch c).reg = listChain BA.L := by rw [eBA]; exact good_D2 R hr0 hpar d_out (gch c)
  have DB : D2 (ch (c - 1)).reg = listChain BB.L := by rw [eBB]; exact good_D2 R hr0 hpar d_out (gch (c - 1))
  have xA : ∀ b ∈ BA.L, (ch c).reg b = 0 := by rw [eBA]; exact xch c
  have xB : ∀ b ∈ BB.L, (ch (c - 1)).reg b = 0 := by rw [eBB]; exact xch (c - 1)
  have iA' := good_inv R hr0 hpar d_out (gch c)
  have iB' := good_inv R hr0 hpar d_out (gch (c - 1))
  have subA : ∀ e, (ch c).reg e = 1 → Dt e = 1 := fun e h => subD _ (child_reg_sub R hr0 hpar d_out g c e h)
  have subB : ∀ e, (ch (c - 1)).reg e = 1 → Dt e = 1 :=
    fun e h => subD _ (child_reg_sub R hr0 hpar d_out g (c - 1) e h)
  have cons : ∀ i (h : i + 1 < C.length), C[i].snd = C[i + 1].fst := by
    intro i h; have := List.chain'_iff_get.mp chC i (by omega); simpa using this
  -- the hit and the boundary darts of the two children there
  have k0fst : (k₀ c).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst := by
    have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ c :: (ch c).seg 2 = l → l.head h = k₀ c := by
      intro l h e; subst e; rfl
    have := chordOf_head hr0 hpar hrs ((R.face ^ (c : ℕ)) d)
    rw [hh' _ _ (hs2 c)] at this; exact this
  have k0A : k₀ c ∈ BA.L := by rw [eBA]; simp [DTree.bdry, hs1]
  have hv : C[k].snd ∈ BA.verts := by
    unfold Bdry.verts; rw [hh, ← k0fst]; exact List.mem_map_of_mem k0A
  obtain ⟨iA, hiA, siA⟩ := BA.snd_of_vert hv
  -- the last dart of child `c - 1`
  have yface : R.face ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d) = (R.face ^ (c : ℕ)) d := face_pred R tri3 d c
  set y := (R.face ^ ((c - 1 : Fin 3) : ℕ)) d
  have bdB : (ch (c - 1)).bdry = (ch (c - 1)).seg 0 ++ Y₁ (c - 1) ++ chordOf hr0 hpar hrs y := by
    have e2 : chordOf hr0 hpar hrs y = k₀ (c - 1) :: (ch (c - 1)).seg 2 := (hs2 (c - 1)).symm
    rw [e2]; simp [DTree.bdry, hs1]
  set β := (chordOf hr0 hpar hrs y).getLast (chordOf_ne hr0 hpar hrs y)
  have βB : β ∈ BB.L := by rw [eBB, bdB]; exact List.mem_append_right _ (List.getLast_mem _)
  have sβ : β.snd = C[k].snd := by
    rw [chordOf_last, hh]; congr 1
    rw [← yface]; exact (face_fst' R y).symm
  -- witnesses
  have wA : (ch c).reg iA.symm = 1 := excl_rev_mem BA DA xA hiA
  have wB : (ch (c - 1)).reg β.symm = 1 := excl_rev_mem BB DB xB βB
  have fA : iA.symm.fst = C[k].snd := by simpa using siA
  have fB : β.symm.fst = C[k].snd := by simpa using sβ
  have hw : rd R iA.symm C[k].symm < rd R β.symm C[k].symm := by
    have key := sub_region_wedge R hDt iA' Bt BA hDtB DA xDt xA subA (CDt k (by omega)) (CDt (k + 1) hk)
      hiA k0A (cons k hk) (by rw [siA, hh, k0fst]) (by rw [k0fst, ← hh, cons k hk]) iA.symm
      (by rw [fA, cons k hk])
    have up := ((key.mp wA).2.2)
    rcases chord_junction R hr0 hpar hrs y with j1|⟨j1, j2, j3⟩
    · have : β.symm = k₀ c := by
        rw [j1]
        have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ c :: (ch c).seg 2 = l → l.head h = k₀ c := by
          intro l h e; subst e; rfl
        simp only [yface]; exact hh' _ _ (hs2 c)
      rw [this]; exact up
    · -- the face dart: one more rotation step
      have j1' : β = y := j1
      have k0 : k₀ c = R.face y := by
        have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ c :: (ch c).seg 2 = l → l.head h = k₀ c := by
          intro l h e; subst e; rfl
        rw [← j2]; simp only [yface]; exact (hh' _ _ (hs2 c)).symm
      have nx : R.next β.symm = k₀ c := by
        calc R.next β.symm = R.next y.symm := by rw [j1']
          _ = R.face y := j3
          _ = k₀ c := k0.symm
      have ne : β.symm ≠ C[k].symm := by
        intro e1
        have : β = C[k] := by simpa using congrArg Dart.symm e1
        have hy : s y = 1 := parts.2.2.2 y (by
          simp only [ind, mem_orbit]; rw [if_pos]; exact ⟨_, rfl⟩)
        have hy' : s C[k] = 1 := by rw [← this, j1']; exact hy
        have := subD _ hy'
        rw [xDt _ (CDt k (by omega))] at this; exact absurd this (by decide)
      have em := rd_spec R (show β.symm.fst = C[k].symm.fst by rw [fB]; simp)
      have m0 : rd R β.symm C[k].symm ≠ 0 := fun h0 => ne (rd_eq_zero R (by rw [fB]; simp) h0)
      have e2 : (R.next ^ (rd R β.symm C[k].symm - 1)) (k₀ c) = C[k].symm := by
        rw [← nx, ← Equiv.Perm.mul_apply, ← pow_succ, show rd R β.symm C[k].symm - 1 + 1 =
          rd R β.symm C[k].symm by omega]; exact em
      have := rd_min R e2
      omega
  -- separation of the two convex sets
  have gd : ∀ i (h : i < C.length), C.getD i d = C[i] := fun i h => List.getD_eq_getElem _ _ h
  obtain ⟨la1, la2, la3, la4, -⟩ := Ta
  obtain ⟨lb1, lb2, lb3, lb4, -⟩ := Tb
  have vEA : ∀ i (h : i + 1 < C.length), C[i].snd ∈ BA.verts → loa ≤ i ∧ i ≤ hia := by
    intro i h hv'
    unfold Bdry.verts at hv'; rw [eBA] at hv'
    obtain ⟨i₀, h₀, l1, l2, e₀⟩ := la4 _ hv' (hX i h)
    have := cinj i₀ i h₀ (by omega) e₀
    subst this; exact ⟨l1, l2⟩
  have vEB : ∀ i (h : i + 1 < C.length), C[i].snd ∈ BB.verts → lob ≤ i ∧ i ≤ hib := by
    intro i h hv'
    unfold Bdry.verts at hv'; rw [eBB] at hv'
    obtain ⟨i₀, h₀, l1, l2, e₀⟩ := lb4 _ hv' (hX i h)
    have := cinj i₀ i h₀ (by omega) e₀
    subst this; exact ⟨l1, l2⟩
  have CEA : ∀ i (h : i + 1 < C.length), loa ≤ i → i < hia → C[i + 1] ∈ BA.L := by
    intro i h h1 h2; rw [eBA]; exact la3 i h h1 h2
  have CEB : ∀ i (h : i + 1 < C.length), lob ≤ i → i < hib → C[i + 1] ∈ BB.L := by
    intro i h h1 h2; rw [eBB]; exact lb3 i h h1 h2
  let U : ℕ × G.Dart → Prop := fun p => p.1 + 1 < C.length ∧ p.2.fst = (C.getD p.1 d).snd ∧ Dt p.2 = 1
  let key : ℕ × G.Dart → ℕ × ℕ := fun p => (p.1, rd R p.2 (C.getD p.1 d).symm)
  have sep := convex_sep key U (fun p => U p ∧ (ch c).reg p.2 = 1) (fun p => U p ∧ (ch (c - 1)).reg p.2 = 1)
    (by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨ha, fa, -⟩ ⟨hb, fb, -⟩ e
      simp only [key, Prod.mk.injEq] at e
      obtain ⟨rfl, e2⟩ := e
      have := rd_inj R (c' := (C.getD a d).symm) (by simpa using fa) (by simpa using fb) e2
      rw [this])
    (fun p h => h.1) (fun p h => h.1)
    (by
      rintro ⟨a, x⟩ ⟨-, h1⟩ ⟨-, h2⟩
      have e1 := parts.2.2.1 c (c - 1) x h1 h2
      have : c ≠ c - 1 := by fin_cases c <;> decide
      exact this e1)
    (by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c', z⟩ ⟨⟨ha, fa, -⟩, ea⟩ ⟨hb, fb, db⟩ ⟨⟨hc, fc, -⟩, ec⟩ l1 l2
      refine ⟨⟨hb, fb, db⟩, ?_⟩
      simp only [key, gd _ (by omega : a < C.length), gd _ (by omega : b < C.length),
        gd _ (by omega : c' < C.length)] at l1 l2 fa fb fc
      exact inc_convex R hDt iA' Bt BA hDtB DA xDt xA subA C chC CDt la1 la2 CEA vEA ha hb hc fa fb fc
        ea db ec l1 l2)
    (by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c', z⟩ ⟨⟨ha, fa, -⟩, ea⟩ ⟨hb, fb, db⟩ ⟨⟨hc, fc, -⟩, ec⟩ l1 l2
      refine ⟨⟨hb, fb, db⟩, ?_⟩
      simp only [key, gd _ (by omega : a < C.length), gd _ (by omega : b < C.length),
        gd _ (by omega : c' < C.length)] at l1 l2 fa fb fc
      exact inc_convex R hDt iB' Bt BB hDtB DB xDt xB subB C chC CDt lb1 lb2 CEB vEB ha hb hc fa fb fc
        ea db ec l1 l2)
    (ws := (k, iA.symm)) (wt := (k, β.symm))
    ⟨⟨hk, by simp only [gd k (by omega)]; exact fA, subA _ wA⟩, wA⟩
    ⟨⟨hk, by simp only [gd k (by omega)]; exact fB, subB _ wB⟩, wB⟩
    (by simp only [key, gd k (by omega)]; exact .inr ⟨rfl, hw⟩)
  have := sep (i, e) (i', e') ⟨⟨hi, by simp only [gd i (by omega)]; exact fe, subA _ he⟩, he⟩
    ⟨⟨hi', by simp only [gd i' (by omega)]; exact fe', subB _ he'⟩, he'⟩
  simp only [key] at this
  rw [gd i (by omega), gd i' (by omega)] at this
  exact this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **The two children at a hit.** At the hit of corner `c`, the darts of child
`c` come before the first dart of its chord, and those of child `c - 1` after
it (strictly when the path of corner `c` is empty). -/
theorem hit_rd (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart}
    {d : G.Dart} {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch))
    (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    {Dt : G.Dart → F2} (hDt : Dt ∈ Inv R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (subD : ∀ e, s e = 1 → Dt e = 1)
    {iD oD : G.Dart} (hiD : iD ∈ Bt.L) (hoD : oD ∈ Bt.L) (cD : iD.snd = oD.fst) (c : Fin 3)
    (hh : oD.fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst) :
    let k₀ := (chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)).head (chordOf_ne hr0 hpar hrs _)
    k₀.fst = oD.fst ∧
    (∀ w, w.fst = oD.fst → (ch c).reg w = 1 → rd R w iD.symm < rd R k₀ iD.symm) ∧
    (∀ w, w.fst = oD.fst → (ch (c - 1)).reg w = 1 → rd R k₀ iD.symm ≤ rd R w iD.symm) ∧
    (pathTo hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst = [] → k₀ = (R.face ^ (c : ℕ)) d ∧
      ∀ w, w.fst = oD.fst → (ch (c - 1)).reg w = 1 → rd R k₀ iD.symm < rd R w iD.symm) := by
  intro k₀
  obtain ⟨hrs', A₀, B₀, C₀, kk, Y₁, k₀', eR, -, -, -, -, -, hrun, -, hs1, hs2, hP, hhead, clc⟩ :=
    node_cyc R hr0 hpar d_out tri3 g hx
  have gch := g.2.2.2
  have xch := excl_child R hr0 hpar d_out g hx
  have parts := node_parts R hr0 hpar d_out g
  have hk₀ : k₀' c = k₀ := by
    have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀' c :: (ch c).seg 2 = l → l.head h = k₀' c := by
      intro l h e; subst e; rfl
    exact (hh' _ _ (hs2 c)).symm
  have k0fst : k₀.fst = oD.fst := by rw [hh]; exact chordOf_head hr0 hpar hrs _
  have yface : R.face ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d) = (R.face ^ (c : ℕ)) d := face_pred R tri3 d c
  refine ⟨k0fst, ?_, ?_, ?_⟩
  · intro w fw hw
    obtain ⟨BA, eBA⟩ := good_bdry R hr0 hpar d_out (gch c) ⟨w, hw⟩
    have DA : D2 (ch c).reg = listChain BA.L := by rw [eBA]; exact good_D2 R hr0 hpar d_out (gch c)
    have xA : ∀ b ∈ BA.L, (ch c).reg b = 0 := by rw [eBA]; exact xch c
    have subA : ∀ e, (ch c).reg e = 1 → Dt e = 1 := fun e h => subD _ (child_reg_sub R hr0 hpar d_out g c e h)
    have k0A : k₀ ∈ BA.L := by rw [eBA, ← hk₀]; simp [DTree.bdry, hs1]
    have hv : oD.fst ∈ BA.verts := by unfold Bdry.verts; rw [← k0fst]; exact List.mem_map_of_mem k0A
    obtain ⟨iA, hiA, siA⟩ := BA.snd_of_vert hv
    have key := sub_region_wedge R hDt (good_inv R hr0 hpar d_out (gch c)) Bt BA hDtB DA xDt xA subA hiD hoD
      hiA k0A cD (by rw [siA, k0fst]) k0fst w fw
    exact (key.mp hw).2.2
  · intro w fw hw
    obtain ⟨BB, eBB⟩ := good_bdry R hr0 hpar d_out (gch (c - 1)) ⟨w, hw⟩
    have DB : D2 (ch (c - 1)).reg = listChain BB.L := by
      rw [eBB]; exact good_D2 R hr0 hpar d_out (gch (c - 1))
    have xB : ∀ b ∈ BB.L, (ch (c - 1)).reg b = 0 := by rw [eBB]; exact xch (c - 1)
    have subB : ∀ e, (ch (c - 1)).reg e = 1 → Dt e = 1 :=
      fun e h => subD _ (child_reg_sub R hr0 hpar d_out g (c - 1) e h)
    set y := (R.face ^ ((c - 1 : Fin 3) : ℕ)) d
    have bdB : (ch (c - 1)).bdry = (ch (c - 1)).seg 0 ++ Y₁ (c - 1) ++ chordOf hr0 hpar hrs y := by
      have e2 : chordOf hr0 hpar hrs y = k₀' (c - 1) :: (ch (c - 1)).seg 2 := (hs2 (c - 1)).symm
      rw [e2]; simp [DTree.bdry, hs1]
    set β := (chordOf hr0 hpar hrs y).getLast (chordOf_ne hr0 hpar hrs y)
    have βB : β ∈ BB.L := by rw [eBB, bdB]; exact List.mem_append_right _ (List.getLast_mem _)
    have sβ : β.snd = oD.fst := by
      rw [chordOf_last, hh]; congr 1
      rw [← yface]; exact (face_fst' R y).symm
    obtain ⟨oB, hoB, foB⟩ := List.mem_map.mp (show oD.fst ∈ BB.L.map (fun e => e.fst) from by
      rw [← sβ]; exact BB.snd_mem βB)
    have key := sub_region_wedge R hDt (good_inv R hr0 hpar d_out (gch (c - 1))) Bt BB hDtB DB xDt xB subB
      hiD hoD βB hoB cD (by rw [sβ, foB]) foB w fw
    have lo := (key.mp hw).2.1
    rcases chord_junction R hr0 hpar hrs y with j1|⟨j1, j2, j3⟩
    · have : β.symm = k₀ := by
        have j1' : β.symm = (chordOf hr0 hpar hrs (R.face y)).head (chordOf_ne hr0 hpar hrs _) := j1
        rw [j1']; simp only [yface]; rfl
      rw [← this]; exact lo
    · have j1' : β = y := j1
      have nx : R.next β.symm = k₀ := by
        calc R.next β.symm = R.next y.symm := by rw [j1']
          _ = R.face y := j3
          _ = k₀ := by
            have j2' : (chordOf hr0 hpar hrs (R.face y)).head (chordOf_ne hr0 hpar hrs _) = R.face y := j2
            rw [← j2']; simp only [yface]; rfl
      have ne : β.symm ≠ iD.symm := by
        intro e1
        have : β = iD := by simpa using congrArg Dart.symm e1
        have hy : s y = 1 := parts.2.2.2 y (by
          simp only [ind, mem_orbit]; rw [if_pos]; exact ⟨_, rfl⟩)
        have hy' : s iD = 1 := by rw [← this, j1']; exact hy
        have := subD _ hy'
        rw [xDt _ hiD] at this; exact absurd this (by decide)
      have em := rd_spec R (show β.symm.fst = iD.symm.fst by simp [sβ, cD])
      have m0 : rd R β.symm iD.symm ≠ 0 := fun h0 => ne (rd_eq_zero R (by simp [sβ, cD]) h0)
      have e2 : (R.next ^ (rd R β.symm iD.symm - 1)) k₀ = iD.symm := by
        rw [← nx, ← Equiv.Perm.mul_apply, ← pow_succ, show rd R β.symm iD.symm - 1 + 1 =
          rd R β.symm iD.symm by omega]; exact em
      have := rd_min R e2
      omega
  · intro hp
    have k0e : k₀ = (R.face ^ (c : ℕ)) d := by
      show (chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)).head _ = _
      unfold chordOf; simp [hp, revWalk]
    refine ⟨k0e, ?_⟩
    intro w fw hw
    obtain ⟨BB, eBB⟩ := good_bdry R hr0 hpar d_out (gch (c - 1)) ⟨w, hw⟩
    have DB : D2 (ch (c - 1)).reg = listChain BB.L := by
      rw [eBB]; exact good_D2 R hr0 hpar d_out (gch (c - 1))
    have xB : ∀ b ∈ BB.L, (ch (c - 1)).reg b = 0 := by rw [eBB]; exact xch (c - 1)
    have subB : ∀ e, (ch (c - 1)).reg e = 1 → Dt e = 1 :=
      fun e h => subD _ (child_reg_sub R hr0 hpar d_out g (c - 1) e h)
    set y := (R.face ^ ((c - 1 : Fin 3) : ℕ)) d
    have ys : y.snd = ((R.face ^ (c : ℕ)) d).fst := by rw [← yface]; exact (face_fst' R y).symm
    have bdB : (ch (c - 1)).bdry = (ch (c - 1)).seg 0 ++ Y₁ (c - 1) ++ chordOf hr0 hpar hrs y := by
      have e2 : chordOf hr0 hpar hrs y = k₀' (c - 1) :: (ch (c - 1)).seg 2 := (hs2 (c - 1)).symm
      rw [e2]; simp [DTree.bdry, hs1]
    have hβ : (chordOf hr0 hpar hrs y).getLast (chordOf_ne hr0 hpar hrs y) = y := by
      unfold chordOf
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have : pathTo hr0 hpar hrs y.snd = [] := by rw [ys]; exact hp
      simp [this]
    have βB : y ∈ BB.L := by
      have : (chordOf hr0 hpar hrs y).getLast (chordOf_ne hr0 hpar hrs y) ∈ BB.L := by
        rw [eBB, bdB]; exact List.mem_append_right _ (List.getLast_mem _)
      rw [hβ] at this; exact this
    have sβ : y.snd = oD.fst := by
      have := chordOf_last hr0 hpar hrs y
      rw [hβ] at this; rw [this, ys, ← hh]
    obtain ⟨oB, hoB, foB⟩ := List.mem_map.mp (show oD.fst ∈ BB.L.map (fun e => e.fst) from by
      rw [← sβ]; exact BB.snd_mem βB)
    have key := sub_region_wedge R hDt (good_inv R hr0 hpar d_out (gch (c - 1))) Bt BB hDtB DB xDt xB subB
      hiD hoD βB hoB cD (by rw [sβ, foB]) foB w fw
    have lo := (key.mp hw).2.1
    have nx : R.next y.symm = k₀ := by rw [k0e, ← yface]; rfl
    have ne : y.symm ≠ iD.symm := by
      intro e1
      have : y = iD := by simpa using congrArg Dart.symm e1
      have hy : s y = 1 := parts.2.2.2 y (by
        simp only [ind, mem_orbit]; rw [if_pos]; exact ⟨_, rfl⟩)
      rw [this] at hy
      have := subD _ hy
      rw [xDt _ hiD] at this; exact absurd this (by decide)
    have em := rd_spec R (show y.symm.fst = iD.symm.fst by simp [sβ, cD])
    have m0 : rd R y.symm iD.symm ≠ 0 := fun h0 => ne (rd_eq_zero R (by simp [sβ, cD]) h0)
    have e2 : (R.next ^ (rd R y.symm iD.symm - 1)) k₀ = iD.symm := by
      rw [← nx, ← Equiv.Perm.mul_apply, ← pow_succ, show rd R y.symm iD.symm - 1 + 1 =
        rd R y.symm iD.symm by omega]; exact em
    have := rd_min R e2
    omega

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

/-- **One step of the order induction.** If darts of different parts are ordered
by the rank of their parts, items within a part are ordered (induction), and
items of a lower part precede those of a higher part, then items are ordered
along the walk. -/
theorem gsl {α β : Type} (key : α → ℕ × ℕ) (xd : α → Prop) (pt : α → ℕ) (it : α → β) (sl : β → Prop)
    (Ord : β → β → Prop)
    (HP : ∀ e e', xd e → xd e' → pt e < pt e' → klex (key e) (key e'))
    (IH : ∀ e e', xd e → xd e' → pt e = pt e' → klex (key e) (key e') → sl (it e) → sl (it e') →
      it e ≠ it e' → Ord (it e) (it e'))
    (Cr : ∀ e e', xd e → xd e' → pt e < pt e' → sl (it e) → sl (it e') → it e ≠ it e' → Ord (it e) (it e')) :
    ∀ e e', xd e → xd e' → klex (key e) (key e') → sl (it e) → sl (it e') → it e ≠ it e' →
      Ord (it e) (it e') := by
  intro e e' h h' l s s' n
  rcases lt_trichotomy (pt e) (pt e') with p|p|p
  · exact Cr e e' h h' p s s' n
  · exact IH e e' h h' p l s s' n
  · exact absurd (klex_trans l (HP e' e h' h p)) (klex_irrefl _)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- The far end of a dart of a region lies on its boundary or inside it. -/
theorem far_end {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {L : List G.Dart} (hZL : D2 Z = listChain L)
    (cl : Closed L) {e : G.Dart} (he : Z e = 1) : e.snd ∈ L.map (fun d => d.fst) ∨ Interior Z e.snd := by
  by_cases hi : Interior Z e.snd
  · exact .inr hi
  · left
    have hf : Z (R.face e) = 1 := by rw [hZ e]; exact he
    have := on_bdry_of_dart R hZ hZL cl hf (by rwa [show (R.face e).fst = e.snd from face_fst' R e])
    rwa [show (R.face e).fst = e.snd from face_fst' R e] at this

end Q33.PhaseC
