import Q33.PhaseC.WalkInduction

/-!
# The walk order inside faces of a component

Inside a face region whose selected items are two corners `u₁ < u₂`, the
darts toward `u₁` precede those toward `u₂`, provided the boundary order of
the segment owners is right (`FI`). Children inherit `FI` for free.
-/

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

omit [Fintype V] in
/-- Boundary segments are disjoint. -/
theorem seg_disj {P : Fin 3 → List G.Dart} (nd : ((P 0 ++ P 1 ++ P 2).map fun e => e.fst).Nodup)
    {i j : Fin 3} {e : G.Dart} (hi : e ∈ P i) (hj : e ∈ P j) : i = j := by
  simp only [List.map_append, List.nodup_append, List.disjoint_left] at nd
  obtain ⟨⟨-, -, d01⟩, -, d2⟩ := nd
  have m : ∀ q, e ∈ P q → e.fst ∈ (P q).map fun e => e.fst := fun q h => List.mem_map_of_mem h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; first
        | exact d01 (m _ hi) (m _ hj)
        | exact d01 (m _ hj) (m _ hi)
        | exact d2 (List.mem_append_left _ (m _ hi)) (m _ hj)
        | exact d2 (List.mem_append_right _ (m _ hi)) (m _ hj)
        | exact d2 (List.mem_append_left _ (m _ hj)) (m _ hi)
        | exact d2 (List.mem_append_right _ (m _ hj)) (m _ hi))

/-- **Face invariant**: after a segment of the tripod, `u₁` is not followed by `u₂`. -/
def FI {β : Type} (X : V → Prop) (oi : V → β) (u1 u2 : β) (F : DTree G) : Prop :=
  ∀ i : Fin 3, (∃ e ∈ F.seg i, X e.fst) →
    ¬ ((∃ e ∈ F.seg (i + 1), oi e.fst = u1) ∧ (∃ e ∈ F.seg (i + 2), oi e.fst = u2))

omit [Fintype V] in
/-- Children inherit `FI`: their third segment is the new tripod. -/
theorem fi_child {β : Type} {X : V → Prop} {oi : V → β} {u1 u2 : β} {F : DTree G}
    (hτ : ∀ e ∈ F.seg 2, oi e.fst ≠ u1 ∧ oi e.fst ≠ u2 ∧ ¬ X e.fst) : FI X oi u1 u2 F := by
  rintro i ⟨z, hz, xz⟩ ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
  fin_cases i
  · exact (hτ b hb).2.1 eb
  · exact (hτ a ha).1 ea
  · exact (hτ z hz).2.2 xz

variable (tri3 : ∀ e, (R.face ^ 3) e = e)

include tri3 in
/-- **Runs next to a tripod run** in the order required by `FI`. -/
theorem fi_runs {β : Type} {X : V → Prop} {oi : V → β} {u1 u2 : β} (n12 : u1 ≠ u2)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (ND : NodeData R hr0 hpar s P d ch hrs A B' C' k Y₁ k₀)
    (hsegX : ∀ i : Fin 3, ∀ e ∈ P i, ∀ e' ∈ P i, X e.fst → X e'.fst)
    (hsegO : ∀ i : Fin 3, ∀ e ∈ P i, ∀ e' ∈ P i, oi e.fst = oi e'.fst)
    (fi : FI X oi u1 u2 (.node s P d ch)) (c : Fin 3)
    (r1 : ∀ e ∈ ![A, B', C'] (k c), X e.fst) (r0 : ∀ e ∈ ![A, B', C'] (k c - 1), ¬ X e.fst)
    (r2 : ∀ e ∈ ![A, B', C'] (k c + 1), ¬ X e.fst) :
    ∀ a ∈ ![A, B', C'] (k c - 1), ∀ b ∈ ![A, B', C'] (k c + 1), ¬ (oi a.fst = u2 ∧ oi b.fst = u1) := by
  obtain ⟨eR, hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND
  rintro a ha b hb ⟨ea, eb⟩
  obtain ⟨i₁, h₁⟩ := hin (k c - 1)
  obtain ⟨i₂, h₂⟩ := hin (k c + 1)
  obtain ⟨i, h⟩ := hin (k c)
  have zm : ((ch c).seg 0).head (hP c) ∈ ![A, B', C'] (k c) := by
    rw [hrun c]; exact List.mem_append_right _ (List.head_mem _)
  set z := ((ch c).seg 0).head (hP c)
  have xz := r1 z zm
  by_cases e12 : i₁ = i₂
  · subst e12
    exact n12 (by rw [← eb, ← ea]; exact hsegO _ _ (h₂ b hb) _ (h₁ a ha))
  have n1 : i ≠ i₁ := by
    rintro rfl; exact r0 a ha (hsegX _ _ (h z zm) _ (h₁ a ha) xz)
  have n2 : i ≠ i₂ := by
    rintro rfl; exact r2 b hb (hsegX _ _ (h z zm) _ (h₂ b hb) xz)
  have ne : ∀ q : Fin 3, P q ≠ [] := by
    intro q
    rcases three_cover i i₁ i₂ q n1 e12 n2 with rfl|rfl|rfl
    · exact List.ne_nil_of_mem (h z zm)
    · exact List.ne_nil_of_mem (h₁ a ha)
    · exact List.ne_nil_of_mem (h₂ b hb)
  obtain ⟨hA, hB, hC⟩ := hall (ne 0) (ne 1) (ne 2)
  have hv : ![A, B', C'] = P := by rw [hA, hB, hC]; exact vec3 P
  rw [hv] at ha hb zm
  have nd : ((P 0 ++ P 1 ++ P 2).map fun e => e.fst).Nodup := by
    have := (closed_of_good R hr0 hpar d_out g ⟨d, (node_parts R hr0 hpar d_out g).2.2.2 d
      (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩).2.2.2
    exact this
  have ei : i = k c := seg_disj nd (h z (by rw [hv]; exact zm)) zm
  have ei₁ : i₁ = k c - 1 := seg_disj nd (h₁ a (by rw [hv]; exact ha)) ha
  have ei₂ : i₂ = k c + 1 := seg_disj nd (h₂ b (by rw [hv]; exact hb)) hb
  apply fi (k c) ⟨z, zm, xz⟩
  refine ⟨⟨b, hb, eb⟩, a, ?_, ea⟩
  rw [show k c + 2 = k c - 1 from (by decide : ∀ q : Fin 3, q + 2 = q - 1) _]; exact ha

variable {β : Type} (it : G.Dart → β) (sl : β → Prop) (Ord : β → β → Prop)
  {Dt : G.Dart → F2} (hDt : Dt ∈ Inv R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
  (xDt : ∀ b ∈ Bt.L, Dt b = 0)
  (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
  (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
  (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)

include tri3 hDt hDtB xDt chC CDt cinj hX in
/-- **The walk inside a face**: darts toward `u₁` come before darts toward `u₂`. -/
theorem rs_face (oi : V → β) (u1 u2 : β) (h12 : Ord u1 u2) (n12 : u1 ≠ u2)
    (hit' : ∀ e, it e = oi e.snd) (xsl : ∀ v, X v → ¬ sl (oi v))
    {F₀ : DTree G} (gF₀ : Good R hr0 hpar d_out F₀) (xF₀ : Excl F₀) (subF₀ : ∀ e, F₀.reg e = 1 → Dt e = 1)
    (hXF₀ : ∀ v, X v → ¬ Interior F₀.reg v)
    (hsegX : ∀ F, F₀.Sub F → ∀ i : Fin 3, ∀ e ∈ F.seg i, ∀ e' ∈ F.seg i, X e.fst → X e'.fst)
    (hsegO : ∀ F, F₀.Sub F → ∀ i : Fin 3, ∀ e ∈ F.seg i, ∀ e' ∈ F.seg i, oi e.fst = oi e'.fst)
    (hU : ∀ e, F₀.reg e = 1 → X e.fst → sl (it e) → it e = u1 ∨ it e = u2)
    (hint : ∀ v, Interior F₀.reg v → oi v ≠ u1 ∧ oi v ≠ u2) :
    ∀ F, F₀.Sub F → FI X oi u1 u2 F → ∀ lo hi, TSC C F.bdry X lo hi → RS R C Dt it sl Ord F.reg := by
  have inF₀ : ∀ F, F₀.Sub F → ∀ e, F.reg e = 1 → F₀.reg e = 1 := fun F h => reg_sub R hr0 hpar d_out gF₀ h
  have intF₀ : ∀ F, F₀.Sub F → ∀ v, Interior F.reg v → Interior F₀.reg v :=
    fun F h v hv e he => inF₀ F h e (hv e he)
  have noInt : ∀ e, F₀.reg e = 1 → X e.fst → sl (it e) → ¬ Interior F₀.reg e.snd := by
    intro e he xe se hi
    have := hint _ hi
    rcases hU e he xe se with h|h <;> rw [hit'] at h
    · exact this.1 h
    · exact this.2 h
  have xOn : ∀ e, OnC C Dt e → X e.fst := by
    rintro e ⟨⟨i, hi, fi⟩, -⟩; rw [fi]; exact hX i hi
  -- facts at a node of the family
  have NF : ∀ s P d ch, F₀.Sub (DTree.node s P d ch) → FI X oi u1 u2 (.node s P d ch) →
      ∀ (hrs : ¬ Interior s r) A B' C' k Y₁ k₀, NodeData R hr0 hpar s P d ch hrs A B' C' k Y₁ k₀ →
      (∀ j, F₀.Sub (ch j) ∧ FI X oi u1 u2 (ch j)) ∧
      (∀ q, ∀ a ∈ ![A, B', C'] q, ∀ b ∈ ![A, B', C'] q, oi a.fst = oi b.fst) ∧
      (∀ j e, (ch j).reg e = 1 → X e.fst → sl (it e) →
        (∃ a ∈ ![A, B', C'] (k j), it e = oi a.fst) ∨ (∃ a ∈ ![A, B', C'] (k j + 1), it e = oi a.fst)) ∧
      (∀ i : Fin 3, X ((R.face ^ (i : ℕ)) d).fst → sl (it ((R.face ^ (i : ℕ)) d)) →
        ∃ a ∈ ![A, B', C'] (k i), it ((R.face ^ (i : ℕ)) d) = oi a.fst) ∧
      (∀ e, s e = 1 → F₀.reg e = 1) := by
    intro s P d ch h fi hrs A B' C' k Y₁ k₀ ND
    have gN := good_sub R hr0 hpar d_out gF₀ h
    have parts := node_parts R hr0 hpar d_out gN
    obtain ⟨eR, hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND
    have sF₀ : ∀ e, s e = 1 → F₀.reg e = 1 := inF₀ _ h
    have sint : ∀ v, Interior s v → Interior F₀.reg v := intF₀ _ h
    refine ⟨fun j => ⟨.child j h, ?_⟩, ?_, ?_, ?_, sF₀⟩
    · apply fi_child
      intro e he
      have hin' : Interior s e.fst := by
        obtain ⟨i, hi⟩ := chord_tail_corner R hr0 hpar hrs tri3 j (x := e.fst) (by
          rw [← hs2 j, List.map_cons, List.tail_cons]; exact List.mem_map_of_mem he)
        exact onPath_interior hr0 hpar hrs hi
      exact ⟨(hint _ (sint _ hin')).1, (hint _ (sint _ hin')).2, fun xe => hXF₀ _ xe (sint _ hin')⟩
    · intro q a ha b hb
      obtain ⟨i, hi⟩ := hin q
      exact hsegO _ h i a (hi a ha) b (hi b hb)
    · intro j e he xe se
      have hs := child_reg_sub R hr0 hpar d_out gN j e he
      rcases child_items R hr0 hpar d_out tri3 gN hrs hrun hk hs1 hs2 hP hhead clc j he with
        ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨a, hi, ea⟩|hi
      · exact .inl ⟨a, ha, by rw [hit', ea]⟩
      · exact .inr ⟨a, ha, by rw [hit', ea]⟩
      · obtain ⟨i', hi'⟩ := seg2_onPath R hr0 hpar tri3 hrs j (hs2 j) hi
        exact absurd (sint _ (by rw [← ea]; exact onPath_interior hr0 hpar hrs hi')) (noInt e (sF₀ e hs) xe se)
      · exact absurd (sint _ fun e' he' => child_reg_sub R hr0 hpar d_out gN j e' (hi e' he'))
          (noInt e (sF₀ e hs) xe se)
    · intro i xe se
      have hs : s ((R.face ^ (i : ℕ)) d) = 1 := parts.2.2.2 _ (by
        simp only [ind, mem_orbit]; rw [if_pos ⟨i, rfl⟩])
      rcases self_onPath_or hr0 hpar hrs (v := ((R.face ^ (i : ℕ)) d).snd) with h'|⟨h0, -⟩
      · exact absurd (sint _ (onPath_interior hr0 hpar hrs h')) (noInt _ (sF₀ _ hs) xe se)
      · have hp : pathTo hr0 hpar hrs ((R.face ^ (i : ℕ)) d).snd = [] := by
          apply List.eq_nil_of_length_eq_zero; rw [pathTo_length]; exact h0
        refine ⟨((ch i).seg 0).head (hP i), by rw [hrun i]; exact List.mem_append_right _ (List.head_mem _), ?_⟩
        rw [hhead i, pathTo_nil_hit hr0 hpar hrs hp, hit']
  intro F hF fiF lo hi T
  refine rs_engine R hr0 hpar d_out tri3 it sl Ord hDt Bt hDtB xDt X C chC CDt cinj hX
    (fun F => F₀.Sub F ∧ FI X oi u1 u2 F) (fun _ => False) ?_ (fun _ h => h.elim) ?_ ?_ ?_ F ⟨hF, fiF⟩ lo hi T
  · rintro F ⟨h, -⟩
    exact ⟨good_sub R hr0 hpar d_out gF₀ h, excl_sub R hr0 hpar d_out gF₀ xF₀ h,
      fun e he => subF₀ e (inF₀ F h e he), fun v xv hv => hXF₀ v xv (intF₀ F h v hv), hsegX F h⟩
  · rintro F ⟨h, -⟩ allX
    apply rs_none
    intro e oe Ee se
    have gF := good_sub R hr0 hpar d_out gF₀ h
    rcases far_end R (good_inv R hr0 hpar d_out gF) (good_D2 R hr0 hpar d_out gF)
        (closed_of_good R hr0 hpar d_out gF ⟨e, Ee⟩) Ee with hb|hi
    · rw [hit'] at se; exact xsl _ (allX _ hb) se
    · exact noInt e (inF₀ F h e Ee) (xOn e oe) se (intF₀ F h _ hi)
  · rintro s P d ch ⟨h, fi⟩ hrs A B' C' k Y₁ k₀ ND c r1 r0 r2
    obtain ⟨Qc, runO, cj, tj, sF₀⟩ := NF s P d ch h fi hrs A B' C' k Y₁ k₀ ND
    have gN := good_sub R hr0 hpar d_out gF₀ h
    have parts := node_parts R hr0 hpar d_out gN
    have FR := fi_runs R hr0 hpar d_out tri3 n12 gN hrs ND (hsegX _ h) (hsegO _ h) fi c r1 r0 r2
    obtain ⟨eR, hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND
    have kc2 : k (c + 1) = k c - 1 := by have := hk c; rw [← this]; ring
    have kc3 : k (c + 1) + 1 = k c := hk c
    have iA : ∀ e, (ch (c + 1)).reg e = 1 → X e.fst → sl (it e) →
        ∃ a ∈ ![A, B', C'] (k c - 1), it e = oi a.fst := by
      intro e he xe se
      rcases cj (c + 1) e he xe se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩
      · rw [kc2] at ha; exact ⟨a, ha, ea⟩
      · rw [kc3] at ha; exact absurd (ea ▸ se) (xsl _ (r1 a ha))
    have iB : ∀ e, (ch c).reg e = 1 → X e.fst → sl (it e) →
        ∃ b ∈ ![A, B', C'] (k c + 1), it e = oi b.fst := by
      intro e he xe se
      rcases cj c e he xe se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩
      · exact absurd (ea ▸ se) (xsl _ (r1 a ha))
      · exact ⟨a, ha, ea⟩
    have ordAB : ∀ y y', F₀.reg y = 1 → F₀.reg y' = 1 → X y.fst → X y'.fst → sl (it y) → sl (it y') →
        it y ≠ it y' → (∃ a ∈ ![A, B', C'] (k c - 1), it y = oi a.fst) →
        (∃ b ∈ ![A, B', C'] (k c + 1), it y' = oi b.fst) → Ord (it y) (it y') := by
      rintro y y' hy hy' xy xy' sy sy' ne ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
      rcases hU y hy xy sy with h1|h1 <;> rcases hU y' hy' xy' sy' with h2|h2
      · exact absurd (h1.trans h2.symm) ne
      · rw [h1, h2]; exact h12
      · exact absurd ⟨by rw [← ea, h1], by rw [← eb, h2]⟩ (FR a ha b hb)
      · exact absurd (h1.trans h2.symm) ne
    have cs : ∀ j e, (ch j).reg e = 1 → F₀.reg e = 1 := fun j e he =>
      sF₀ e (child_reg_sub R hr0 hpar d_out gN j e he)
    refine ⟨.inl (Qc (c + 1)), .inl (Qc c), ?_, ?_⟩
    · intro e e' oe oe' he he' se se' ne
      have xe := xOn e oe; have xe' := xOn e' oe'
      exact ordAB e e' (cs _ e he) (cs _ e' he') xe xe' se se' ne (iA e he xe se) (iB e' he' xe' se')
    · intro hp
      have fτ : ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst = ((R.face ^ (c : ℕ)) d).snd := by
        have := face_fst' R ((R.face ^ (c : ℕ)) d)
        rw [show c = c + 1 - 1 by ring, face_pred R tri3 d (c + 1)] at this
        rw [show c + 1 - 1 = c by ring] at this
        exact this
      have xτ : X ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst := by
        have hd := r1 (((ch c).seg 0).head (hP c)) (by rw [hrun c]; exact List.mem_append_right _ (List.head_mem _))
        rw [hhead c, ← fτ, pathTo_nil_hit hr0 hpar hrs hp] at hd
        exact hd
      have sτ : s ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d) = 1 := parts.2.2.2 _ (by
        simp only [ind, mem_orbit]; rw [if_pos ⟨_, rfl⟩])
      refine ⟨?_, ?_⟩
      · intro e oe he se sτl ne
        obtain ⟨a, ha, ea⟩ := iA e he (xOn e oe) se
        obtain ⟨a', ha', ea'⟩ := tj (c + 1) xτ sτl
        rw [kc2] at ha'
        exact absurd (by rw [ea, ea', runO _ a ha a' ha']) ne
      · intro e' oe' he' sτl se' ne
        obtain ⟨a', ha', ea'⟩ := tj (c + 1) xτ sτl
        rw [kc2] at ha'
        exact ordAB _ e' (sF₀ _ sτ) (cs _ e' he') xτ (xOn e' oe') sτl se' ne ⟨a', ha', ea'⟩
          (iB e' he' (xOn e' oe') se')
  · rintro s P d ch ⟨h, fi⟩ hrs A B' C' k Y₁ k₀ ND c r1 r0 r2
    obtain ⟨Qc, runO, cj, tj, sF₀⟩ := NF s P d ch h fi hrs A B' C' k Y₁ k₀ ND
    have gN := good_sub R hr0 hpar d_out gF₀ h
    have parts := node_parts R hr0 hpar d_out gN
    have only : ∀ q : Fin 3, ∀ a ∈ ![A, B', C'] q, sl (oi a.fst) → q = k c - 1 := by
      intro q a ha sa
      rcases (by decide : ∀ q q' : Fin 3, q = q' ∨ q = q' + 1 ∨ q = q' - 1) q (k c) with e|e|e
      · rw [e] at ha; exact absurd sa (xsl _ (r1 a ha))
      · rw [e] at ha; exact absurd sa (xsl _ (r2 a ha))
      · exact e
    have W : ∀ y, s y = 1 → X y.fst → sl (it y) → ∃ a ∈ ![A, B', C'] (k c - 1), it y = oi a.fst := by
      intro y hy xy sy
      rcases parts.1 y hy with ⟨j, hj⟩|ho
      · rcases cj j y hj xy sy with ⟨a, ha, ea⟩|⟨a, ha, ea⟩
        · exact ⟨a, by rw [← only _ a ha (ea ▸ sy)]; exact ha, ea⟩
        · exact ⟨a, by rw [← only _ a ha (ea ▸ sy)]; exact ha, ea⟩
      · have hm : y ∈ [d, R.face d, R.face (R.face d)] := by
          simp only [ind, mem_orbit] at ho; split_ifs at ho with h1
          · exact (sameFace_tri R tri3).mp h1
          · exact absurd ho (by decide)
        obtain ⟨i, rfl⟩ : ∃ i : Fin 3, y = (R.face ^ (i : ℕ)) d := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl|rfl|rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, by simp [pow_two]⟩
        obtain ⟨a, ha, ea⟩ := tj i xy sy
        exact ⟨a, by rw [← only _ a ha (ea ▸ sy)]; exact ha, ea⟩
    have inS : ∀ y, ((∃ j, (ch j).reg y = 1) ∨ ∃ i : Fin 3, y = (R.face ^ (i : ℕ)) d) → s y = 1 := by
      rintro y (⟨j, hj⟩|⟨i, rfl⟩)
      · exact child_reg_sub R hr0 hpar d_out gN j y hj
      · exact parts.2.2.2 _ (by simp only [ind, mem_orbit]; rw [if_pos ⟨_, rfl⟩])
    refine ⟨.inl (Qc _), .inl (Qc _), .inl (Qc _), ?_⟩
    intro e e' oe oe' se se' ne hpart
    have sE : s e = 1 ∧ s e' = 1 := by
      rcases hpart with ⟨h1|h1, h2|h2|h2⟩|⟨h1|h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩ <;>
        exact ⟨inS _ (by first | exact .inl ⟨_, h1⟩ | exact .inr ⟨_, h1⟩),
          inS _ (by first | exact .inl ⟨_, h2⟩ | exact .inr ⟨_, h2⟩)⟩
    exfalso
    obtain ⟨a, ha, ea⟩ := W e sE.1 (xOn e oe) se
    obtain ⟨b, hb, eb⟩ := W e' sE.2 (xOn e' oe') se'
    exact ne (by rw [ea, eb, runO _ a ha b hb])

end Q33.PhaseC
