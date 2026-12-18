import Q33.PhaseC.WalkItems

/-!
# The induction engine for the walk order

`RS` for every region of a family closed under the parts of its nodes,
given the cross conditions between parts.
-/

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

theorem closed_of_good {t : DTree G} (g : Good R hr0 hpar d_out t) (hne : ∃ e, t.reg e = 1) :
    Closed t.bdry := by
  obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g hne
  rw [← eB]; exact ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩

/-- Regions not touching the tripod have no darts at it. -/
theorem rs_untouched {β : Type} {it : G.Dart → β} {sl : β → Prop} {Ord : β → β → Prop}
    {C : List G.Dart} {Dt : G.Dart → F2} {X : V → Prop} (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)
    {F : DTree G} (gF : Good R hr0 hpar d_out F) (hXint : ∀ v, X v → ¬ Interior F.reg v)
    (hno : ∀ v ∈ F.bdry.map (fun e => e.fst), ¬ X v) : RS R C Dt it sl Ord F.reg := by
  rintro e e' ⟨⟨i, hi, fi⟩, -⟩ - Ee
  exfalso
  have xe : X e.fst := by rw [fi]; exact hX i hi
  exact hno _ (on_bdry_of_dart R (good_inv R hr0 hpar d_out gF) (good_D2 R hr0 hpar d_out gF)
    (closed_of_good R hr0 hpar d_out gF ⟨e, Ee⟩) Ee (hXint _ xe)) xe

omit [Fintype V] in
/-- No darts with selected items: `RS` holds trivially. -/
theorem rs_none {β : Type} {it : G.Dart → β} {sl : β → Prop} {Ord : β → β → Prop}
    {C : List G.Dart} {Dt E : G.Dart → F2}
    (h : ∀ e, OnC C Dt e → E e = 1 → ¬ sl (it e)) : RS R C Dt it sl Ord E := by
  intro e e' oe _ Ee _ _ se
  exact absurd se (h e oe Ee)

variable (tri3 : ∀ e, (R.face ^ 3) e = e) {β : Type} (it : G.Dart → β) (sl : β → Prop)
  (Ord : β → β → Prop)
  {Dt : G.Dart → F2} (hDt : Dt ∈ Inv R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
  (xDt : ∀ b ∈ Bt.L, Dt b = 0)
  (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
  (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
  (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)

/-- Hypotheses a family member provides. -/
def EngOK (F : DTree G) : Prop :=
  Good R hr0 hpar d_out F ∧ Excl F ∧ (∀ e, F.reg e = 1 → Dt e = 1) ∧
    (∀ v, X v → ¬ Interior F.reg v) ∧ ∀ i : Fin 3, ∀ e ∈ F.seg i, ∀ e' ∈ F.seg i, X e.fst → X e'.fst

/-- The node data of a split, as exported by `x_runs`. -/
def NodeData (s : G.Dart → F2) (P : Fin 3 → List G.Dart) (d : G.Dart) (ch : Fin 3 → DTree G)
    (hrs : ¬ Interior s r) (A B' C' : List G.Dart) (k : Fin 3 → Fin 3) (Y₁ : Fin 3 → List G.Dart)
    (k₀ : Fin 3 → G.Dart) : Prop :=
  (DTree.node s P d ch).bdry = A ++ B' ++ C' ∧
  (∀ c, ![A, B', C'] (k c) = Y₁ (c + 1) ++ (ch c).seg 0) ∧ (∀ c, k (c + 1) + 1 = k c) ∧
  (∀ c, (ch c).seg 1 = Y₁ c ++ [k₀ c]) ∧
  (∀ c, k₀ c :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)) ∧
  (∀ c, (ch c).seg 0 ≠ []) ∧ (∀ c, Closed (ch c).bdry) ∧
  (∀ c (h : (ch c).seg 0 ≠ []), (((ch c).seg 0).head h).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).snd) ∧
  (∀ k : Fin 3, ∃ i : Fin 3, ∀ x ∈ ![A, B', C'] k, x ∈ P i) ∧
  (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → A = P 0 ∧ B' = P 1 ∧ C' = P 2)

include tri3 hDt hDtB xDt chC CDt cinj hX in
/-- **The engine.** -/
theorem rs_engine (Q Done : DTree G → Prop)
    (hQ : ∀ F, Q F → EngOK R hr0 hpar d_out (Dt := Dt) X F)
    (hDone : ∀ F, Done F → ∀ lo hi, TSC C F.bdry X lo hi → RS R C Dt it sl Ord F.reg)
    (mono : ∀ F, Q F → (∀ v ∈ F.bdry.map (fun e => e.fst), X v) → RS R C Dt it sl Ord F.reg)
    (step1 : ∀ s P d ch, Q (.node s P d ch) → ∀ (hrs : ¬ Interior s r) A B' C' k Y₁ k₀,
      NodeData R hr0 hpar s P d ch hrs A B' C' k Y₁ k₀ → ∀ c,
      (∀ e ∈ ![A, B', C'] (k c), X e.fst) → (∀ e ∈ ![A, B', C'] (k c - 1), ¬ X e.fst) →
      (∀ e ∈ ![A, B', C'] (k c + 1), ¬ X e.fst) →
      (Q (ch (c + 1)) ∨ Done (ch (c + 1))) ∧ (Q (ch c) ∨ Done (ch c)) ∧
      (∀ e e', OnC C Dt e → OnC C Dt e' → (ch (c + 1)).reg e = 1 → (ch c).reg e' = 1 →
        sl (it e) → sl (it e') → it e ≠ it e' → Ord (it e) (it e')) ∧
      (pathTo hr0 hpar hrs ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst = [] →
        (∀ e, OnC C Dt e → (ch (c + 1)).reg e = 1 → sl (it e) →
          sl (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d)) → it e ≠ it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d) →
          Ord (it e) (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d))) ∧
        (∀ e', OnC C Dt e' → (ch c).reg e' = 1 → sl (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d)) → sl (it e') →
          it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d) ≠ it e' → Ord (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d)) (it e'))))
    (step2 : ∀ s P d ch, Q (.node s P d ch) → ∀ (hrs : ¬ Interior s r) A B' C' k Y₁ k₀,
      NodeData R hr0 hpar s P d ch hrs A B' C' k Y₁ k₀ → ∀ c,
      (∀ e ∈ ![A, B', C'] (k c), X e.fst) → (∀ e ∈ ![A, B', C'] (k c - 1), ¬ X e.fst) →
      (∀ e ∈ ![A, B', C'] (k c + 1), X e.fst) →
      (Q (ch (c + 1)) ∨ Done (ch (c + 1))) ∧ (Q (ch c) ∨ Done (ch c)) ∧
      (Q (ch (c - 1)) ∨ Done (ch (c - 1))) ∧
      (∀ e e', OnC C Dt e → OnC C Dt e' → sl (it e) → sl (it e') → it e ≠ it e' →
        (((ch (c + 1)).reg e = 1 ∨ e = (R.face ^ ((c + 1 : Fin 3) : ℕ)) d) ∧
            ((ch c).reg e' = 1 ∨ e' = (R.face ^ (c : ℕ)) d ∨ (ch (c - 1)).reg e' = 1) ∨
          ((ch c).reg e = 1 ∨ e = (R.face ^ (c : ℕ)) d) ∧ (ch (c - 1)).reg e' = 1 ∨
          (ch (c + 1)).reg e = 1 ∧ e' = (R.face ^ ((c + 1 : Fin 3) : ℕ)) d ∨
          (ch c).reg e = 1 ∧ e' = (R.face ^ (c : ℕ)) d) → Ord (it e) (it e'))) :
    ∀ F, Q F → ∀ lo hi, TSC C F.bdry X lo hi → RS R C Dt it sl Ord F.reg := by
  have hxs : ∀ {lo hi : ℕ}, TSC C [] X lo hi → True := fun _ => trivial
  clear hxs
  suffices H : ∀ n F, size F.reg ≤ n → Q F → ∀ lo hi, TSC C F.bdry X lo hi → RS R C Dt it sl Ord F.reg from
    fun F hF lo hi T => H _ F le_rfl hF lo hi T
  intro n
  induction n with
  | zero =>
    intro F hs _ _ _ _
    apply rs_none
    intro e _ Ee
    exfalso
    have : 0 < size F.reg := Finset.card_pos.mpr ⟨e, by simp [Ee]⟩
    omega
  | succ n ih =>
    intro F hs hF lo hi T
    obtain ⟨gF, xF, subD, hXint, hseg⟩ := hQ F hF
    cases F with
    | leaf s P =>
      apply rs_none
      intro e _ Ee; exact absurd ⟨e, Ee⟩ gF.2
    | node s P d ch =>
      by_cases nonmono : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ X v
      swap
      · push_neg at nonmono; exact mono _ hF nonmono
      have touch : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), X v := by
        obtain ⟨_, h⟩ := T.2.2.2.2
        exact ⟨_, h, hX lo (by have := T.2.1; have := T.1; omega)⟩
      obtain ⟨hrs, A, B', C', k, Y₁, k₀, eR, hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall, unif, c, r1, r0⟩ :=
        x_runs R hr0 hpar d_out tri3 gF xF X hseg touch nonmono
      have ND : NodeData R hr0 hpar s P d ch hrs A B' C' k Y₁ k₀ :=
        ⟨eR, hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩
      have hxs : ∀ i (h : i < C.length), lo ≤ i → i ≤ hi → X C[i].snd :=
        fun i h _ h2 => hX i (by have := T.2.1; omega)
      have hnd : ∀ i i' (h : i < C.length) (h' : i' < C.length), lo ≤ i → i ≤ hi → lo ≤ i' → i' ≤ hi →
          C[i].snd = C[i'].snd → i = i' := fun i i' h h' _ _ _ _ e => cinj i i' h h' e
      have htrip : ∀ c, ∀ e ∈ (ch c).seg 2, ¬ X e.fst := by
        intro c' e he xe
        apply hXint _ xe
        have := chord_tail_corner R hr0 hpar hrs tri3 c' (x := e.fst) (by
          rw [← hs2 c', List.map_cons, List.tail_cons]; exact List.mem_map_of_mem he)
        obtain ⟨i, hi⟩ := this
        exact onPath_interior hr0 hpar hrs hi
      have szc : ∀ j, size (ch j).reg ≤ n := fun j => by
        have := child_size R hr0 hpar d_out gF j; simp only [DTree.reg] at hs; omega
      -- RS for a child of the family
      have IHc : ∀ j, Q (ch j) ∨ Done (ch j) → RS R C Dt it sl Ord (ch j).reg := by
        intro j hj
        have gj := gF.2.2.2 j
        have hXj : ∀ v, X v → ¬ Interior (ch j).reg v := fun v xv hv =>
          hXint v xv fun e he => child_reg_sub R hr0 hpar d_out gF j e (hv e he)
        rcases tsc_child R hr0 hpar d_out tri3 gF xF X C chC T hxs hnd hseg htrip nonmono j with h|⟨lo', hi', -, -, Tj⟩
        · exact rs_untouched R hr0 hpar d_out hX gj hXj h
        · rcases hj with hj|hj
          · exact ih _ (szc j) hj lo' hi' Tj
          · exact hDone _ hj lo' hi' Tj
      rcases unif (k c + 1) with r2|r2
      · obtain ⟨Qa, Qm, Qb, Cr⟩ := step2 s P d ch hF hrs A B' C' k Y₁ k₀ ND c r1 r0 r2
        exact nsl2 R hr0 hpar d_out tri3 gF xF hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX T hXint hseg
          htrip nonmono eR hrun hk hs1 hs2 hP hhead clc c r1 r0 r2 (IHc _ Qa) (IHc _ Qm) (IHc _ Qb) Cr
      · obtain ⟨Qa, Qb, Ca, Cb⟩ := step1 s P d ch hF hrs A B' C' k Y₁ k₀ ND c r1 r0 r2
        exact nsl1 R hr0 hpar d_out tri3 gF xF hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX T hXint hseg
          htrip nonmono eR hrun hk hs1 hs2 hP hhead c r1 r0 r2 (IHc _ Qa) (IHc _ Qb) Ca Cb

end Q33.PhaseC
