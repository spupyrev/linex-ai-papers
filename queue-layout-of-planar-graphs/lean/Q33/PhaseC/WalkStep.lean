import Q33.PhaseC.TripodBlocks

/-!
# The induction step for orders along a tripod

`nsl1`: on a node where the tripod owns exactly one run `k c`, its darts lie in
child `c + 1`, then possibly the face dart at the hit of corner `c + 1`, then
child `c`. An order of items holds along the walk if it holds inside each child
and across the parts.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- Order of items along the walk inside a region. -/
def RS {β : Type} (C : List G.Dart) (Dt : G.Dart → F2) (it : G.Dart → β) (sl : β → Prop)
    (Ord : β → β → Prop) (E : G.Dart → F2) : Prop :=
  ∀ e e', OnC C Dt e → OnC C Dt e' → E e = 1 → E e' = 1 → klex (keyC R C e) (keyC R C e') →
    sl (it e) → sl (it e') → it e ≠ it e' → Ord (it e) (it e')

/-- **Node step, one tripod run.** -/
theorem nsl1 (tri3 : ∀ e, (R.face ^ 3) e = e) {β : Type} {it : G.Dart → β} {sl : β → Prop}
    {Ord : β → β → Prop}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    {Dt : G.Dart → F2} (hDt : Dt ∈ Inv R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (subD : ∀ e, s e = 1 → Dt e = 1)
    (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
    (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)
    {lo hi : ℕ} (T : TSC C (DTree.node s P d ch).bdry X lo hi)
    (hXint : ∀ v, X v → ¬ Interior s v)
    (hseg : ∀ i : Fin 3, ∀ e ∈ P i, ∀ e' ∈ P i, X e.fst → X e'.fst)
    (htrip : ∀ c, ∀ e ∈ (ch c).seg 2, ¬ X e.fst)
    (nonmono : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ X v)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (eR : (DTree.node s P d ch).bdry = A ++ B' ++ C')
    (hrun : ∀ c, ![A, B', C'] (k c) = Y₁ (c + 1) ++ (ch c).seg 0) (hk : ∀ c, k (c + 1) + 1 = k c)
    (hs1 : ∀ c, (ch c).seg 1 = Y₁ c ++ [k₀ c])
    (hs2 : ∀ c, k₀ c :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d))
    (hP : ∀ c, (ch c).seg 0 ≠ [])
    (hhead : ∀ c (h : (ch c).seg 0 ≠ []), (((ch c).seg 0).head h).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).snd)
    (c : Fin 3)
    (r1 : ∀ e ∈ ![A, B', C'] (k c), X e.fst) (r0 : ∀ e ∈ ![A, B', C'] (k c - 1), ¬ X e.fst)
    (r2 : ∀ e ∈ ![A, B', C'] (k c + 1), ¬ X e.fst)
    (IHa : RS R C Dt it sl Ord (ch (c + 1)).reg) (IHb : RS R C Dt it sl Ord (ch c).reg)
    (Ca : ∀ e e', OnC C Dt e → OnC C Dt e' → (ch (c + 1)).reg e = 1 → (ch c).reg e' = 1 →
      sl (it e) → sl (it e') → it e ≠ it e' → Ord (it e) (it e'))
    (Cb : pathTo hr0 hpar hrs ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst = [] →
      (∀ e, OnC C Dt e → (ch (c + 1)).reg e = 1 → sl (it e) →
        sl (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d)) → it e ≠ it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d) →
        Ord (it e) (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d))) ∧
      (∀ e', OnC C Dt e' → (ch c).reg e' = 1 → sl (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d)) → sl (it e') →
        it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d) ≠ it e' → Ord (it ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d)) (it e'))) :
    RS R C Dt it sl Ord s := by
  have parts := node_parts R hr0 hpar d_out g
  have gch := g.2.2.2
  set τ := (R.face ^ ((c + 1 : Fin 3) : ℕ)) d
  have kc1 : k (c - 1) = k c + 1 := by have := hk (c - 1); simp at this; rw [← this]
  have kc2 : k (c + 1) = k c - 1 := by have := hk c; rw [← this]; ring
  have kinj : ∀ a b, k a = k b → a = b := by
    intro a b e
    have kf : ∀ c, k c = k 0 - c := by
      intro c
      have h0 := hk 0; have h1 := hk 1
      fin_cases c
      · simp
      · show k 1 = k 0 - 1; rw [← h0]; simp
      · show k 2 = k 0 - 2
        have h1' : k (1 + 1) + 1 = k 1 := h1
        have h0' : k (0 + 1) + 1 = k 0 := h0
        simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl] at h1' h0'
        rw [← h0', ← h1']; ring
    rw [kf a, kf b] at e
    have := congrArg (k 0 - ·) e; simp at this; exact this
  have runL : ∀ k' : Fin 3, ∀ e ∈ ![A, B', C'] k', e ∈ (DTree.node s P d ch).bdry := by
    intro k' e he
    rw [eR]
    fin_cases k'
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he
  -- the X-runs are exactly `k c`
  have xrun : ∀ k', (∃ e ∈ ![A, B', C'] k', X e.fst) → k' = k c := by
    intro k' ⟨e, he, xe⟩
    have : k' = k c ∨ k' = k c - 1 ∨ k' = k c + 1 := by
      generalize k c = q; fin_cases q <;> fin_cases k' <;> decide
    rcases this with h|h|h
    · exact h
    · rw [h] at he; exact absurd xe (r0 e he)
    · rw [h] at he; exact absurd xe (r2 e he)
  -- tripod vertices lie on the boundary of the children containing their darts
  have onb : ∀ c' e, (ch c').reg e = 1 → X e.fst → e.fst ∈ (ch c').bdry.map fun e => e.fst := by
    intro c' e he xe
    have hni : ¬ Interior (ch c').reg e.fst := fun h =>
      hXint _ xe (fun e' he' => child_reg_sub R hr0 hpar d_out g c' e' (h e' he'))
    obtain ⟨cl', hD'⟩ : Closed (ch c').bdry ∧ D2 (ch c').reg = listChain (ch c').bdry := by
      obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := g
      obtain ⟨A, B'', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X', Y, T₀, LX, L₃, LY, L₂, L₀,
        L₁, -, -, -, -, -, kids⟩ := step
      obtain ⟨cl, dd, -⟩ := kids c'
      exact ⟨cl, dd⟩
    exact on_bdry_of_dart R (good_inv R hr0 hpar d_out (gch c')) hD' cl' he hni
  -- children other than `c + 1` and `c` carry no tripod darts
  have none₂ : ∀ e, (ch (c - 1)).reg e = 1 → ¬ X e.fst := by
    intro e he xe
    have hb := onb _ e he xe
    unfold DTree.bdry at hb
    rw [hs1 (c - 1), List.map_append, List.map_append, List.map_append, List.mem_append, List.mem_append,
      List.mem_append, List.map_singleton, List.mem_singleton] at hb
    rcases hb with (h|(h|h))|h
    · obtain ⟨e', he', ee⟩ := List.mem_map.mp h
      have m := runL _ _ (by rw [hrun (c - 1)]; exact List.mem_append_right _ he')
      exact absurd (ee ▸ xe) (r2 e' (by rw [← kc1]; rw [hrun (c - 1)]; exact List.mem_append_right _ he'))
    · obtain ⟨e', he', ee⟩ := List.mem_map.mp h
      have : e' ∈ ![A, B', C'] (k c - 1) := by
        rw [← kc2, hrun (c + 1), show c + 1 + 1 = c - 1 by fin_cases c <;> rfl]; exact List.mem_append_left _ he'
      exact r0 e' this (ee ▸ xe)
    · have : (k₀ (c - 1)).fst = (((ch (c + 1)).seg 0).head (hP (c + 1))).fst := by
        have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ (c - 1) :: (ch (c - 1)).seg 2 = l → l.head h = k₀ (c - 1) := by
          intro l h e; subst e; rfl
        have := chordOf_head hr0 hpar hrs ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d)
        rw [hh' _ _ (hs2 (c - 1))] at this
        rw [this, hhead (c + 1)]
        congr 1
        rw [show c - 1 = c + 1 + 1 by fin_cases c <;> rfl, ← face_pred R tri3 d (c + 1 + 1)]
        rw [show c + 1 + 1 - 1 = c + 1 by fin_cases c <;> rfl]
        exact face_fst' R _
      rw [h, this] at xe
      exact r0 _ (by rw [← kc2, hrun (c + 1)]; exact List.mem_append_right _ (List.head_mem _)) xe
    · obtain ⟨e', he', ee⟩ := List.mem_map.mp h
      exact htrip _ e' he' (ee ▸ xe)
  -- face darts at tripod vertices: only `τ`, at an empty corner
  have face_cls : ∀ e, ind (orbit R d) e = 1 → X e.fst →
      e = τ ∧ pathTo hr0 hpar hrs ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst = [] := by
    intro e he xe
    have hm : e ∈ [d, R.face d, R.face (R.face d)] := by
      simp only [ind, mem_orbit] at he; split_ifs at he with h1
      · exact (sameFace_tri R tri3).mp h1
      · exact absurd he (by decide)
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, e = (R.face ^ (i : ℕ)) d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, by simp [pow_two]⟩
    have cf := (corner_face R tri3 (d := d) i).1
    rcases self_onPath_or hr0 hpar hrs (v := corner R d i) with h|⟨h0, -⟩
    · exfalso
      have := seg2_paths R hr0 hpar d_out tri3 g hrs i (v := corner R d i) (.inl h)
      obtain ⟨e', he', ee⟩ := List.mem_map.mp this
      exact htrip i e' he' (by rw [ee, ← cf]; exact xe)
    · have hp : pathTo hr0 hpar hrs ((R.face ^ (i : ℕ)) d).fst = [] := by
        rw [cf]; apply List.eq_nil_of_length_eq_zero; rw [pathTo_length]; exact h0
      have hitc : ((R.face ^ (i : ℕ)) d).fst = (((ch (i - 1)).seg 0).head (hP (i - 1))).fst := by
        rw [hhead (i - 1), ← pathTo_nil_hit hr0 hpar hrs hp]
        congr 1
        have := face_fst' R ((R.face ^ ((i - 1 : Fin 3) : ℕ)) d)
        rw [face_pred R tri3 d i] at this; exact this
      have hX' : X (((ch (i - 1)).seg 0).head (hP (i - 1))).fst := by rw [← hitc]; exact xe
      have := xrun (k (i - 1)) ⟨_, by rw [hrun (i - 1)]; exact List.mem_append_right _ (List.head_mem _), hX'⟩
      have hi : i - 1 = c := kinj _ _ this
      have hi' : i = c + 1 := by rw [← hi]; ring
      subst hi'
      exact ⟨rfl, hp⟩
  -- the hit of corner `c + 1` is a tripod vertex at some chord position
  have hlh := T.1
  have hhi := T.2.1
  have hT4 := T.2.2.2.1
  have hitX : X (((ch c).seg 0).head (hP c)).fst :=
    r1 _ (by rw [hrun c]; exact List.mem_append_right _ (List.head_mem _))
  obtain ⟨kk, hkk, -, kkhi, ekk⟩ := hT4 _ (List.mem_map_of_mem (runL _ _ (by
    rw [hrun c]; exact List.mem_append_right _ (List.head_mem _)))) hitX
  have hkk' : kk + 1 < C.length := by omega
  have hh : C[kk].snd = hit hr0 hpar hrs ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst := by
    rw [ekk, hhead c]; congr 1
    have := face_fst' R ((R.face ^ (c : ℕ)) d)
    rw [show c = c + 1 - 1 by ring, face_pred R tri3 d (c + 1)] at this
    rw [show c + 1 - 1 = c by ring] at this
    exact this.symm
  -- intervals of the two children
  have hxs : ∀ i (h : i < C.length), lo ≤ i → i ≤ hi → X C[i].snd := fun i h _ h2 => hX i (by omega)
  have hnd : ∀ i i' (h : i < C.length) (h' : i' < C.length), lo ≤ i → i ≤ hi → lo ≤ i' → i' ≤ hi →
      C[i].snd = C[i'].snd → i = i' := fun i i' h h' _ _ _ _ e => cinj i i' h h' e
  have TC : ∀ c', (∃ e, (ch c').reg e = 1 ∧ X e.fst) → ∃ lo' hi', TSC C (ch c').bdry X lo' hi' := by
    intro c' ⟨e, he, xe⟩
    rcases tsc_child R hr0 hpar d_out tri3 g hx X C chC T hxs hnd hseg htrip nonmono c' with h|⟨lo', hi', -, -, h⟩
    · exact absurd xe (h _ (onb c' e he xe))
    · exact ⟨lo', hi', h⟩
  have xOn : ∀ e, OnC C Dt e → X e.fst := by
    rintro e ⟨⟨i, hi, fi⟩, -⟩; rw [fi]; exact hX i hi
  -- the parts
  let pt : G.Dart → ℕ := fun e => if (ch (c + 1)).reg e = 1 then 0 else if (ch c).reg e = 1 then 2 else 1
  have pt1 : ∀ e, OnC C Dt e → s e = 1 → pt e = 1 → e = τ ∧
      pathTo hr0 hpar hrs ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst = [] := by
    intro e he hs h1
    have n1 : (ch (c + 1)).reg e ≠ 1 := by intro h; simp [pt, h] at h1
    have n2 : (ch c).reg e ≠ 1 := by intro h; simp [pt, h, n1] at h1
    rcases parts.1 e hs with ⟨c', hc'⟩|hT
    · exfalso
      have : c' = c - 1 := by
        have cs : c' = c + 1 ∨ c' = c ∨ c' = c - 1 := by fin_cases c <;> fin_cases c' <;> decide
        rcases cs with rfl|rfl|h
        · exact absurd hc' n1
        · exact absurd hc' n2
        · exact h
      subst this
      exact none₂ e hc' (xOn e he)
    · exact face_cls e hT (xOn e he)
  intro e₁ e₂ he₁ he₂ se₁ se₂ l₁₂ s₁ s₂ n₁₂
  refine gsl (keyC R C) (fun e => OnC C Dt e ∧ s e = 1) pt it sl Ord ?_ ?_ ?_ e₁ e₂ ⟨he₁, se₁⟩ ⟨he₂, se₂⟩
    l₁₂ s₁ s₂ n₁₂
  · -- parts are ordered along the walk
    rintro e e' ⟨he, se⟩ ⟨he', se'⟩ hlt
    by_cases a1 : (ch (c + 1)).reg e = 1
    · by_cases b2 : (ch c).reg e' = 1
      · obtain ⟨loa, hia, Ta⟩ := TC (c + 1) ⟨e, a1, xOn e he⟩
        obtain ⟨lob, hib, Tb⟩ := TC c ⟨e', b2, xOn e' he'⟩
        obtain ⟨⟨i, hi, fi⟩, -⟩ := he
        obtain ⟨⟨i', hi', fi'⟩, -⟩ := he'
        have po := part_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX (c + 1)
          Ta (by rw [show c + 1 - 1 = c by ring]; exact Tb) hkk' hh i i' hi hi' e e' fi fi' a1
          (by rw [show c + 1 - 1 = c by ring]; exact b2)
        rw [keyC_eq R cinj (by omega) fi, keyC_eq R cinj (by omega) fi']
        exact po
      · have b1 : pt e' = 1 := by
          have : (ch (c + 1)).reg e' ≠ 1 := by
            intro h; simp [pt, a1, h] at hlt
          simp [pt, this, b2]
        obtain ⟨rfl, hp⟩ := pt1 e' he' se' b1
        obtain ⟨loa, hia, Ta⟩ := TC (c + 1) ⟨e, a1, xOn e he⟩
        exact (t0_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX (c + 1)
          hkk' hh hp).1 Ta e he a1
    · have a0 : pt e ≠ 0 := by simp [pt, a1]; split_ifs <;> decide
      have a2 : pt e ≠ 2 := by
        intro h2
        have : pt e' > 2 := by omega
        simp only [pt] at this; split_ifs at this <;> omega
      have a1' : pt e = 1 := by
        simp only [pt] at a0 a2 ⊢; split_ifs at a0 a2 ⊢ <;> first | rfl | exact absurd rfl a0 | exact absurd rfl a2
      obtain ⟨rfl, hp⟩ := pt1 e he se a1'
      have b2 : (ch c).reg e' = 1 := by
        simp only [pt] at hlt ⊢
        split_ifs at hlt with h1 h2 h3 h4 <;> first | omega | assumption
      obtain ⟨lob, hib, Tb⟩ := TC c ⟨e', b2, xOn e' he'⟩
      exact (t0_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX (c + 1)
        hkk' hh hp).2 (by rw [show c + 1 - 1 = c by ring]; exact Tb) e' he'
        (by rw [show c + 1 - 1 = c by ring]; exact b2)
  · -- inside a part
    rintro e e' ⟨he, se⟩ ⟨he', se'⟩ hpt l s1 s2 n
    by_cases a1 : (ch (c + 1)).reg e = 1
    · have p0 : pt e' = 0 := by rw [← hpt]; simp [pt, a1]
      have b1 : (ch (c + 1)).reg e' = 1 := by
        by_cases hb : (ch (c + 1)).reg e' = 1
        · exact hb
        · simp only [pt, hb, if_false] at p0; split_ifs at p0 <;> omega
      exact IHa e e' he he' a1 b1 l s1 s2 n
    · by_cases a2 : (ch c).reg e = 1
      · have p2 : pt e' = 2 := by rw [← hpt]; simp [pt, a1, a2]
        have b2 : (ch c).reg e' = 1 := by
          by_cases hb : (ch c).reg e' = 1
          · exact hb
          · simp only [pt, hb, if_false] at p2; split_ifs at p2 <;> omega
        exact IHb e e' he he' a2 b2 l s1 s2 n
      · have h1 : pt e = 1 := by simp [pt, a1, a2]
        obtain ⟨rfl, -⟩ := pt1 e he se h1
        obtain ⟨rfl, -⟩ := pt1 e' he' se' (by rw [← hpt]; exact h1)
        exact absurd rfl n
  · -- across the parts
    rintro e e' ⟨he, se⟩ ⟨he', se'⟩ hlt s1 s2 n
    by_cases a1 : (ch (c + 1)).reg e = 1
    · by_cases b2 : (ch c).reg e' = 1
      · exact Ca e e' he he' a1 b2 s1 s2 n
      · have b1 : pt e' = 1 := by
          have : (ch (c + 1)).reg e' ≠ 1 := by intro h; simp [pt, a1, h] at hlt
          simp [pt, this, b2]
        obtain ⟨rfl, hp⟩ := pt1 e' he' se' b1
        exact (Cb hp).1 e he a1 s1 s2 n
    · have a1' : pt e = 1 := by
        have : pt e ≠ 0 := by simp [pt, a1]; split_ifs <;> decide
        simp only [pt, a1, if_false] at this ⊢
        split_ifs with h2
        · exfalso; simp only [pt, a1, h2, if_false, if_true] at hlt; split_ifs at hlt <;> omega
        · rfl
      obtain ⟨rfl, hp⟩ := pt1 e he se a1'
      have b2 : (ch c).reg e' = 1 := by
        by_cases hb : (ch c).reg e' = 1
        · exact hb
        · exfalso
          have : pt e' ≤ 1 := by simp only [pt, hb, if_false]; split_ifs <;> omega
          omega
      exact (Cb hp).2 e' he' b2 s1 s2 n

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- Chord darts of a node are not darts of its boundary. -/
theorem chord_not_bdry {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    (c : Fin 3) {b : G.Dart} (hb : b ∈ chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)) :
    b ∉ (DTree.node s P d ch).bdry := by
  intro hbB
  obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g ⟨_, (node_parts R hr0 hpar d_out g).2.2.2 d
    (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩
  have hbL : b ∈ B.L := by rw [eB]; exact hbB
  have notI : ∀ v ∈ B.verts, ¬ Interior s v := fun v hv => B.not_interior R g.1.1 (by rw [eB]; exact g.1.2.1) hv
  have fB : b.fst ∈ B.verts := List.mem_map_of_mem hbL
  have sB : b.snd ∈ B.verts := B.snd_mem hbL
  unfold chordOf at hb
  rcases List.mem_append.mp hb with h|h
  · simp only [revWalk, List.mem_map, List.mem_reverse] at h
    obtain ⟨e, he, rfl⟩ := h
    have := (pathTo_mem hr0 hpar hrs he).1
    exact notI _ sB (by simpa using onPath_interior hr0 hpar hrs this)
  · rcases List.mem_cons.mp h with rfl|h
    · have hT : ind (orbit R d) ((R.face ^ (c : ℕ)) d) = 1 := by
        simp only [ind, mem_orbit]; rw [if_pos]; exact ⟨_, rfl⟩
      have h1 := (node_parts R hr0 hpar d_out g).2.2.2 _ hT
      have h0 := hx _ hbB
      change s _ = 0 at h0
      rw [h0] at h1; exact absurd h1 (by decide)
    · exact notI _ fB (onPath_interior hr0 hpar hrs (pathTo_mem hr0 hpar hrs h).1)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}

theorem closed_eq_snd {L : List G.Dart} (cl : Closed L) {a b : G.Dart} (ha : a ∈ L) (hb : b ∈ L)
    (h : a.snd = b.snd) : a = b := by
  obtain ⟨hne, ch, wr, nd⟩ := cl
  have hs := chain_snds_eq ch hne
  rw [wr] at hs
  have nd' : (L.map fun d => d.snd).Nodup := by
    rw [hs]
    have e : (L.map fun d => d.fst) = (L.head hne).fst :: (L.map fun d => d.fst).tail := by
      cases L with
      | nil => exact absurd rfl hne
      | cons x t => rfl
    rw [e] at nd
    exact (List.nodup_cons.mp nd).2.append (List.nodup_singleton _)
      (List.disjoint_singleton.mpr (List.nodup_cons.mp nd).1)
  exact List.inj_on_of_nodup_map nd' ha hb h

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **Hits end and start the tripod intervals of children.** -/
theorem hit_ends {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    {lo hi : ℕ} (hC : ∀ i (h : i + 1 < C.length), lo ≤ i → i < hi → C[i + 1] ∈ (DTree.node s P d ch).bdry)
    (c : Fin 3) {Y₁ : List G.Dart} {k₀ : G.Dart}
    (hs1 : (ch c).seg 1 = Y₁ ++ [k₀]) (hs2 : k₀ :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d))
    (hP : (ch c).seg 0 ≠ []) (clc : Closed (ch c).bdry)
    {lo' hi' : ℕ} (T : TSC C (ch c).bdry X lo' hi') (l1 : lo ≤ lo') (l2 : hi' ≤ hi) :
    (∀ i (h : i < C.length), lo' ≤ i → i ≤ hi' → C[i].snd = k₀.fst → i = hi') ∧
    (∀ i (h : i < C.length), lo' ≤ i → i ≤ hi' → C[i].snd = (((ch c).seg 0).head hP).fst → i = lo') := by
  have cons : ∀ i (h : i + 1 < C.length), C[i].snd = C[i + 1].fst := by
    intro i h; have := List.chain'_iff_get.mp chC i (by omega); simpa using this
  obtain ⟨-, hhi, T3, -, -⟩ := T
  have bc : (ch c).bdry = (ch c).seg 0 ++ Y₁ ++ chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d) := by
    rw [← hs2]; simp [DTree.bdry, hs1]
  constructor
  · intro i h i1 i2 e
    by_contra hne
    have hlt : i < hi' := by omega
    have m := T3 i (by omega) i1 hlt
    have k0m : k₀ ∈ (ch c).bdry := by simp [DTree.bdry, hs1]
    have := closed_eq_fst clc m k0m (by rw [← cons i (by omega), e])
    have hk : k₀ ∈ chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d) := by rw [← hs2]; exact List.mem_cons_self
    exact chord_not_bdry R hr0 hpar d_out g hx hrs c hk (this ▸ hC i (by omega) (by omega) (by omega))
  · intro i h i1 i2 e
    by_contra hne
    have hlt : lo' < i := by omega
    have m := T3 (i - 1) (by omega) (by omega) (by omega)
    simp only [show i - 1 + 1 = i by omega] at m
    have hne' : chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d) ≠ [] := chordOf_ne hr0 hpar hrs _
    have lm : (chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)).getLast hne' ∈ (ch c).bdry := by
      rw [bc]; exact List.mem_append_right _ (List.getLast_mem _)
    have ls : ((chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)).getLast hne').snd = (((ch c).seg 0).head hP).fst := by
      have wr := clc.2.2.1
      have hb : (ch c).bdry ≠ [] := clc.1
      have e1 : (ch c).bdry.getLast hb = (chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)).getLast hne' := by
        simp only [bc]; rw [List.getLast_append_of_ne_nil _ hne']
      have e2 : ((ch c).bdry.head hb) = ((ch c).seg 0).head hP := by
        simp only [bc]; rw [List.head_append_of_ne_nil (by simp [hP]), List.head_append_of_ne_nil hP]
      rw [← e1, ← e2]; exact wr
    have := closed_eq_snd clc m lm (by rw [e, ls])
    have hk : (chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)).getLast hne' ∈
        chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d) := List.getLast_mem _
    exact chord_not_bdry R hr0 hpar d_out g hx hrs c hk
      (this ▸ (by have := hC (i - 1) (by omega) (by omega) (by omega)
                  simp only [show i - 1 + 1 = i by omega] at this; exact this))

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **Node step, two tripod runs.** The tripod owns runs `k c` and `k c + 1`; its
darts lie in child `c + 1` (then the face dart at corner `c + 1`), child `c`
(then the face dart at corner `c`) and child `c - 1`. -/
theorem nsl2 (tri3 : ∀ e, (R.face ^ 3) e = e) {β : Type} {it : G.Dart → β} {sl : β → Prop}
    {Ord : β → β → Prop}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    {Dt : G.Dart → F2} (hDt : Dt ∈ Inv R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (subD : ∀ e, s e = 1 → Dt e = 1)
    (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
    (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)
    {lo hi : ℕ} (T : TSC C (DTree.node s P d ch).bdry X lo hi)
    (hXint : ∀ v, X v → ¬ Interior s v)
    (hseg : ∀ i : Fin 3, ∀ e ∈ P i, ∀ e' ∈ P i, X e.fst → X e'.fst)
    (htrip : ∀ c, ∀ e ∈ (ch c).seg 2, ¬ X e.fst)
    (nonmono : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ X v)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (eR : (DTree.node s P d ch).bdry = A ++ B' ++ C')
    (hrun : ∀ c, ![A, B', C'] (k c) = Y₁ (c + 1) ++ (ch c).seg 0) (hk : ∀ c, k (c + 1) + 1 = k c)
    (hs1 : ∀ c, (ch c).seg 1 = Y₁ c ++ [k₀ c])
    (hs2 : ∀ c, k₀ c :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d))
    (hP : ∀ c, (ch c).seg 0 ≠ [])
    (hhead : ∀ c (h : (ch c).seg 0 ≠ []), (((ch c).seg 0).head h).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).snd)
    (clc : ∀ c, Closed (ch c).bdry) (c : Fin 3)
    (r1 : ∀ e ∈ ![A, B', C'] (k c), X e.fst) (r0 : ∀ e ∈ ![A, B', C'] (k c - 1), ¬ X e.fst)
    (r2 : ∀ e ∈ ![A, B', C'] (k c + 1), X e.fst)
    (IHa : RS R C Dt it sl Ord (ch (c + 1)).reg) (IHm : RS R C Dt it sl Ord (ch c).reg)
    (IHb : RS R C Dt it sl Ord (ch (c - 1)).reg)
    (Cr : ∀ e e', OnC C Dt e → OnC C Dt e' → sl (it e) → sl (it e') → it e ≠ it e' →
      (((ch (c + 1)).reg e = 1 ∨ e = (R.face ^ ((c + 1 : Fin 3) : ℕ)) d) ∧
          ((ch c).reg e' = 1 ∨ e' = (R.face ^ (c : ℕ)) d ∨ (ch (c - 1)).reg e' = 1) ∨
        ((ch c).reg e = 1 ∨ e = (R.face ^ (c : ℕ)) d) ∧ (ch (c - 1)).reg e' = 1 ∨
        (ch (c + 1)).reg e = 1 ∧ e' = (R.face ^ ((c + 1 : Fin 3) : ℕ)) d ∨
        (ch c).reg e = 1 ∧ e' = (R.face ^ (c : ℕ)) d) → Ord (it e) (it e')) :
    RS R C Dt it sl Ord s := by
  have parts := node_parts R hr0 hpar d_out g
  have gch := g.2.2.2
  have kc1 : k (c - 1) = k c + 1 := by have := hk (c - 1); simp at this; rw [← this]
  have kc2 : k (c + 1) = k c - 1 := by have := hk c; rw [← this]; ring
  have kinj : ∀ a b, k a = k b → a = b := by
    intro a b e
    have kf : ∀ c, k c = k 0 - c := by
      intro c
      have h0 := hk 0; have h1 := hk 1
      fin_cases c
      · simp
      · show k 1 = k 0 - 1; rw [← h0]; simp
      · show k 2 = k 0 - 2
        have h1' : k (1 + 1) + 1 = k 1 := h1
        have h0' : k (0 + 1) + 1 = k 0 := h0
        simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl] at h1' h0'
        rw [← h0', ← h1']; ring
    rw [kf a, kf b] at e
    have := congrArg (k 0 - ·) e; simp at this; exact this
  have runL : ∀ k' : Fin 3, ∀ e ∈ ![A, B', C'] k', e ∈ (DTree.node s P d ch).bdry := by
    intro k' e he
    rw [eR]
    fin_cases k'
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he
  -- tripod vertices lie on the boundary of the children containing their darts
  have onb : ∀ c' e, (ch c').reg e = 1 → X e.fst → e.fst ∈ (ch c').bdry.map fun e => e.fst := by
    intro c' e he xe
    have hni : ¬ Interior (ch c').reg e.fst := fun h =>
      hXint _ xe (fun e' he' => child_reg_sub R hr0 hpar d_out g c' e' (h e' he'))
    obtain ⟨cl', hD'⟩ : Closed (ch c').bdry ∧ D2 (ch c').reg = listChain (ch c').bdry := by
      obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := g
      obtain ⟨A, B'', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X', Y, T₀, LX, L₃, LY, L₂, L₀,
        L₁, -, -, -, -, -, kids⟩ := step
      obtain ⟨cl, dd, -⟩ := kids c'
      exact ⟨cl, dd⟩
    exact on_bdry_of_dart R (good_inv R hr0 hpar d_out (gch c')) hD' cl' he hni
  -- the X-runs are `k c` and `k c + 1`
  have xrun : ∀ k', (∃ e ∈ ![A, B', C'] k', X e.fst) → k' = k c ∨ k' = k c + 1 := by
    intro k' ⟨e, he, xe⟩
    have : k' = k c ∨ k' = k c - 1 ∨ k' = k c + 1 := by
      generalize k c = q; fin_cases q <;> fin_cases k' <;> decide
    rcases this with h|h|h
    · exact .inl h
    · rw [h] at he; exact absurd xe (r0 e he)
    · exact .inr h
  set τ₁ := (R.face ^ ((c + 1 : Fin 3) : ℕ)) d
  set τ₂ := (R.face ^ (c : ℕ)) d
  -- face darts at tripod vertices
  have face_cls : ∀ e, ind (orbit R d) e = 1 → X e.fst →
      (e = τ₁ ∧ pathTo hr0 hpar hrs τ₁.fst = []) ∨ (e = τ₂ ∧ pathTo hr0 hpar hrs τ₂.fst = []) := by
    intro e he xe
    have hm : e ∈ [d, R.face d, R.face (R.face d)] := by
      simp only [ind, mem_orbit] at he; split_ifs at he with h1
      · exact (sameFace_tri R tri3).mp h1
      · exact absurd he (by decide)
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, e = (R.face ^ (i : ℕ)) d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, by simp [pow_two]⟩
    have cf := (corner_face R tri3 (d := d) i).1
    rcases self_onPath_or hr0 hpar hrs (v := corner R d i) with h|⟨h0, -⟩
    · exfalso
      have := seg2_paths R hr0 hpar d_out tri3 g hrs i (v := corner R d i) (.inl h)
      obtain ⟨e', he', ee⟩ := List.mem_map.mp this
      exact htrip i e' he' (by rw [ee, ← cf]; exact xe)
    · have hp : pathTo hr0 hpar hrs ((R.face ^ (i : ℕ)) d).fst = [] := by
        rw [cf]; apply List.eq_nil_of_length_eq_zero; rw [pathTo_length]; exact h0
      have hitc : ((R.face ^ (i : ℕ)) d).fst = (((ch (i - 1)).seg 0).head (hP (i - 1))).fst := by
        rw [hhead (i - 1), ← pathTo_nil_hit hr0 hpar hrs hp]
        congr 1
        have := face_fst' R ((R.face ^ ((i - 1 : Fin 3) : ℕ)) d)
        rw [face_pred R tri3 d i] at this; exact this
      have hX' : X (((ch (i - 1)).seg 0).head (hP (i - 1))).fst := by rw [← hitc]; exact xe
      rcases xrun (k (i - 1)) ⟨_, by rw [hrun (i - 1)]; exact List.mem_append_right _ (List.head_mem _), hX'⟩
        with h|h
      · have hi : i - 1 = c := kinj _ _ h
        have hi' : i = c + 1 := by rw [← hi]; ring
        subst hi'; exact .inl ⟨rfl, hp⟩
      · have hi : i - 1 = c - 1 := kinj _ _ (by rw [h, kc1])
        have hi' : i = c := by have := congrArg (· + 1) hi; simpa using this
        subst hi'; exact .inr ⟨rfl, hp⟩
  have hlh := T.1
  have hhi := T.2.1
  have hT3 := T.2.2.1
  have hT4 := T.2.2.2.1
  have xOn : ∀ e, OnC C Dt e → X e.fst := by
    rintro e ⟨⟨i, hi, fi⟩, -⟩; rw [fi]; exact hX i hi
  have hxs : ∀ i (h : i < C.length), lo ≤ i → i ≤ hi → X C[i].snd := fun i h _ h2 => hX i (by omega)
  have hnd : ∀ i i' (h : i < C.length) (h' : i' < C.length), lo ≤ i → i ≤ hi → lo ≤ i' → i' ≤ hi →
      C[i].snd = C[i'].snd → i = i' := fun i i' h h' _ _ _ _ e => cinj i i' h h' e
  -- the two hits on the tripod
  have kcm1 : k (c - 1) = k c + 1 := kc1
  have h1X : X (((ch c).seg 0).head (hP c)).fst :=
    r1 _ (by rw [hrun c]; exact List.mem_append_right _ (List.head_mem _))
  have h2X : X (((ch (c - 1)).seg 0).head (hP (c - 1))).fst :=
    r2 _ (by rw [← kcm1, hrun (c - 1)]; exact List.mem_append_right _ (List.head_mem _))
  obtain ⟨i₁, hi₁, l₁, u₁, e₁⟩ := hT4 _ (List.mem_map_of_mem (runL _ _ (by
    rw [hrun c]; exact List.mem_append_right _ (List.head_mem _)))) h1X
  obtain ⟨i₂, hi₂, l₂, u₂, e₂⟩ := hT4 _ (List.mem_map_of_mem (runL _ _ (by
    rw [hrun (c - 1)]; exact List.mem_append_right _ (List.head_mem _)))) h2X
  have hh₁ : C[i₁].snd = hit hr0 hpar hrs τ₁.fst := by
    rw [e₁, hhead c]; congr 1
    have := face_fst' R ((R.face ^ (c : ℕ)) d)
    rw [show c = c + 1 - 1 by ring, face_pred R tri3 d (c + 1)] at this
    rw [show c + 1 - 1 = c by ring] at this
    exact this.symm
  have hh₂ : C[i₂].snd = hit hr0 hpar hrs τ₂.fst := by
    rw [e₂, hhead (c - 1)]; congr 1
    have := face_fst' R ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d)
    rw [face_pred R tri3 d c] at this; exact this.symm
  have k0f : ∀ c', (k₀ c').fst = hit hr0 hpar hrs ((R.face ^ (c' : ℕ)) d).fst := by
    intro c'
    have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ c' :: (ch c').seg 2 = l → l.head h = k₀ c' := by
      intro l h e; subst e; rfl
    have := chordOf_head hr0 hpar hrs ((R.face ^ (c' : ℕ)) d)
    rw [hh' _ _ (hs2 c')] at this; exact this
  -- intervals of the children
  have TC : ∀ c', (∃ v ∈ (ch c').bdry.map (fun e => e.fst), X v) →
      ∃ lo' hi', lo ≤ lo' ∧ hi' ≤ hi ∧ TSC C (ch c').bdry X lo' hi' := by
    intro c' ⟨v, hv, xv⟩
    rcases tsc_child R hr0 hpar d_out tri3 g hx X C chC T hxs hnd hseg htrip nonmono c' with h|h
    · exact absurd xv (h v hv)
    · exact h
  have inB : ∀ c', ∀ e ∈ (ch c').seg 0, e.fst ∈ (ch c').bdry.map (fun e => e.fst) :=
    fun c' e he => List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ he))
  have k0B : ∀ c', (k₀ c').fst ∈ (ch c').bdry.map (fun e => e.fst) :=
    fun c' => List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ (by rw [hs1 c']; simp)))
  obtain ⟨la, ha, la0, ha0, Ta⟩ := TC (c + 1) ⟨_, k0B (c + 1), by
    rw [k0f, ← hh₁, e₁]; exact h1X⟩
  obtain ⟨lm, hm, lm0, hm0, Tm⟩ := TC c ⟨_, inB c _ (List.head_mem _), h1X⟩
  obtain ⟨lb, hb, lb0, hb0, Tb⟩ := TC (c - 1) ⟨_, inB (c - 1) _ (List.head_mem _), h2X⟩
  -- index bounds
  have idx : ∀ c' {lo' hi'}, TSC C (ch c').bdry X lo' hi' → ∀ e, OnC C Dt e → (ch c').reg e = 1 →
      lo' ≤ (keyC R C e).1 ∧ (keyC R C e).1 ≤ hi' := by
    intro c' lo' hi' Tc e he Ee
    have xe := xOn e he
    obtain ⟨⟨i, hi, fi⟩, -⟩ := he
    rw [keyC_eq R cinj (by omega) fi]
    obtain ⟨i', hi', l', u', ei'⟩ := Tc.2.2.2.1 _ (onb c' e Ee xe) xe
    have := cinj i' i hi' (by omega) (by rw [ei', fi])
    subst this; exact ⟨l', u'⟩
  have inI : ∀ c' {lo' hi'}, TSC C (ch c').bdry X lo' hi' → ∀ i (h : i < C.length),
      C[i].snd ∈ (ch c').bdry.map (fun e => e.fst) → X C[i].snd → lo' ≤ i ∧ i ≤ hi' := by
    intro c' lo' hi' Tc i h hv xv
    obtain ⟨i', hi', l', u', ei'⟩ := Tc.2.2.2.1 _ hv xv
    have := cinj i' i hi' h ei'
    subst this; exact ⟨l', u'⟩
  have c1v : C[i₁].snd = (k₀ (c + 1)).fst := by rw [k0f, ← hh₁]
  have c2v : C[i₂].snd = (k₀ c).fst := by rw [k0f, ← hh₂]
  have I₁a := inI (c + 1) Ta i₁ hi₁ (by rw [c1v]; exact k0B _) (by rw [e₁]; exact h1X)
  have I₁m := inI c Tm i₁ hi₁ (by rw [e₁]; exact inB c _ (List.head_mem _)) (by rw [e₁]; exact h1X)
  have I₂m := inI c Tm i₂ hi₂ (by rw [c2v]; exact k0B _) (by rw [e₂]; exact h2X)
  have I₂b := inI (c - 1) Tb i₂ hi₂ (by rw [e₂]; exact inB (c - 1) _ (List.head_mem _)) (by rw [e₂]; exact h2X)
  have eA := (hit_ends R hr0 hpar d_out g hx hrs X C chC hT3 (c + 1) (hs1 (c + 1)) (hs2 (c + 1)) (hP (c + 1))
    (clc (c + 1)) Ta la0 ha0).1 i₁ hi₁ I₁a.1 I₁a.2 c1v
  have eM1 := (hit_ends R hr0 hpar d_out g hx hrs X C chC hT3 c (hs1 c) (hs2 c) (hP c)
    (clc c) Tm lm0 hm0).2 i₁ hi₁ I₁m.1 I₁m.2 e₁
  have eM2 := (hit_ends R hr0 hpar d_out g hx hrs X C chC hT3 c (hs1 c) (hs2 c) (hP c)
    (clc c) Tm lm0 hm0).1 i₂ hi₂ I₂m.1 I₂m.2 c2v
  have eB := (hit_ends R hr0 hpar d_out g hx hrs X C chC hT3 (c - 1) (hs1 (c - 1)) (hs2 (c - 1)) (hP (c - 1))
    (clc (c - 1)) Tb lb0 hb0).2 i₂ hi₂ I₂b.1 I₂b.2 e₂
  have i12 : i₁ < i₂ := by
    have le : i₁ ≤ i₂ := by have := Tm.1; omega
    rcases Nat.lt_or_eq_of_le le with h|h
    · exact h
    · exfalso
      subst h
      -- the two hits are in different runs
      have m1 : C[i₁].snd ∈ (![A, B', C'] (k c)).map (fun e => e.fst) := by
        rw [e₁, hrun c]; exact List.mem_map_of_mem (List.mem_append_right _ (List.head_mem _))
      have m2 : C[i₁].snd ∈ (![A, B', C'] (k c + 1)).map (fun e => e.fst) := by
        rw [e₂, ← kcm1, hrun (c - 1)]; exact List.mem_map_of_mem (List.mem_append_right _ (List.head_mem _))
      have hcl : Closed (DTree.node s P d ch).bdry := by
        obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g ⟨_, (node_parts R hr0 hpar d_out g).2.2.2 d
          (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩
        rw [← eB]; exact ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩
      obtain ⟨-, -, -, nd⟩ := hcl
      rw [eR] at nd
      simp only [List.map_append, List.nodup_append, List.disjoint_left] at nd
      generalize hq : k c = q at m1 m2
      generalize C[i₁].snd = v at m1 m2
      fin_cases q
      · exact nd.1.2.2 m1 m2
      · exact nd.2.2 (List.mem_append_right _ m1) m2
      · exact nd.2.2 (List.mem_append_left _ m2) m1
  have hk1 : i₁ + 1 < C.length := by omega
  have hk2 : i₂ + 1 < C.length := by omega
  have kτ₁ : pathTo hr0 hpar hrs τ₁.fst = [] → (keyC R C τ₁).1 = i₁ := by
    intro hp; rw [keyC_eq R cinj hi₁ (by rw [hh₁, pathTo_nil_hit hr0 hpar hrs hp])]
  have kτ₂ : pathTo hr0 hpar hrs τ₂.fst = [] → (keyC R C τ₂).1 = i₂ := by
    intro hp; rw [keyC_eq R cinj hi₂ (by rw [hh₂, pathTo_nil_hit hr0 hpar hrs hp])]
  have Tm' : TSC C (ch (c + 1 - 1)).bdry X lm hm := by rw [show c + 1 - 1 = c by ring]; exact Tm
  have rm' : ∀ e, (ch c).reg e = 1 → (ch (c + 1 - 1)).reg e = 1 := by
    intro e h; rw [show c + 1 - 1 = c by ring]; exact h
  have tri_j : ∀ j q : Fin 3, j = q + 1 ∨ j = q ∨ j = q - 1 := by decide
  -- the parts
  obtain ⟨pt, hpt⟩ : ∃ pt : G.Dart → ℕ, ∀ e, OnC C Dt e → s e = 1 →
      (pt e = 0 ∧ (ch (c + 1)).reg e = 1) ∨ (pt e = 1 ∧ e = τ₁ ∧ pathTo hr0 hpar hrs τ₁.fst = []) ∨
      (pt e = 2 ∧ (ch c).reg e = 1) ∨ (pt e = 3 ∧ e = τ₂ ∧ pathTo hr0 hpar hrs τ₂.fst = []) ∨
      (pt e = 4 ∧ (ch (c - 1)).reg e = 1) := by
    refine ⟨fun e => if (ch (c + 1)).reg e = 1 then 0 else if (ch c).reg e = 1 then 2 else
      if (ch (c - 1)).reg e = 1 then 4 else if e = τ₁ then 1 else 3, ?_⟩
    intro e o se
    have hT : ¬ (ch (c + 1)).reg e = 1 → ¬ (ch c).reg e = 1 → ¬ (ch (c - 1)).reg e = 1 →
        ind (orbit R d) e = 1 := by
      intro n1 n2 n3
      rcases parts.1 e se with ⟨j, hj⟩|h
      · rcases tri_j j c with rfl|rfl|rfl
        · exact absurd hj n1
        · exact absurd hj n2
        · exact absurd hj n3
      · exact h
    simp only
    split_ifs with h0 h2 h4 h1
    · exact .inl ⟨rfl, h0⟩
    · exact .inr (.inr (.inl ⟨rfl, h2⟩))
    · exact .inr (.inr (.inr (.inr ⟨rfl, h4⟩)))
    · refine .inr (.inl ⟨rfl, h1, ?_⟩)
      rcases face_cls e (hT h0 h2 h4) (xOn e o) with ⟨-, hp⟩|⟨h, hp⟩
      · exact hp
      · rw [← h1, h]; exact hp
    · refine .inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))
      rcases face_cls e (hT h0 h2 h4) (xOn e o) with ⟨h, -⟩|⟨h, hp⟩
      · exact absurd h h1
      · exact ⟨h, hp⟩
  intro e e' o o' se se' l a b n
  refine gsl (keyC R C) (fun e => OnC C Dt e ∧ s e = 1) pt it sl Ord ?_ ?_ ?_ e e' ⟨o, se⟩ ⟨o', se'⟩ l a b n
  · rintro e e' ⟨o, se⟩ ⟨o', se'⟩ lt
    rcases hpt e o se with ⟨p, h⟩|⟨p, h, hp⟩|⟨p, h⟩|⟨p, h, hp⟩|⟨p, h⟩ <;>
    rcases hpt e' o' se' with ⟨q, h'⟩|⟨q, h', hp'⟩|⟨q, h'⟩|⟨q, h', hp'⟩|⟨q, h'⟩ <;>
    rw [p, q] at lt <;> (try omega)
    · rw [h']
      exact (t0_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX (c + 1)
        hk1 hh₁ hp').1 Ta e o h
    · obtain ⟨⟨i, hi, fi⟩, -⟩ := o
      obtain ⟨⟨i', hi', fi'⟩, -⟩ := o'
      rw [keyC_eq R cinj (by omega) fi, keyC_eq R cinj (by omega) fi']
      exact part_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX (c + 1)
        Ta Tm' hk1 hh₁ i i' hi hi' e e' fi fi' h (rm' _ h')
    · left; rw [h', kτ₂ hp']; have := (idx _ Ta e o h).2; omega
    · left; have := (idx _ Ta e o h).2; have := (idx _ Tb e' o' h').1; omega
    · rw [h]
      exact (t0_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX (c + 1)
        hk1 hh₁ hp).2 Tm' e' o' (rm' _ h')
    · left; rw [h, h', kτ₁ hp, kτ₂ hp']; exact i12
    · left; rw [h, kτ₁ hp]; have := (idx _ Tb e' o' h').1; omega
    · rw [h']
      exact (t0_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX c
        hk2 hh₂ hp').1 Tm e o h
    · obtain ⟨⟨i, hi, fi⟩, -⟩ := o
      obtain ⟨⟨i', hi', fi'⟩, -⟩ := o'
      rw [keyC_eq R cinj (by omega) fi, keyC_eq R cinj (by omega) fi']
      exact part_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX c
        Tm Tb hk2 hh₂ i i' hi hi' e e' fi fi' h h'
    · rw [h]
      exact (t0_order R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD X C chC CDt cinj hX c
        hk2 hh₂ hp).2 Tb e' o' h'
  · rintro e e' ⟨o, se⟩ ⟨o', se'⟩ eq l a b n
    rcases hpt e o se with ⟨p, h⟩|⟨p, h, hp⟩|⟨p, h⟩|⟨p, h, hp⟩|⟨p, h⟩ <;>
    rcases hpt e' o' se' with ⟨q, h'⟩|⟨q, h', hp'⟩|⟨q, h'⟩|⟨q, h', hp'⟩|⟨q, h'⟩ <;>
    rw [p, q] at eq <;> (try omega)
    · exact IHa e e' o o' h h' l a b n
    · exact absurd (by rw [h, h']) n
    · exact IHm e e' o o' h h' l a b n
    · exact absurd (by rw [h, h']) n
    · exact IHb e e' o o' h h' l a b n
  · rintro e e' ⟨o, se⟩ ⟨o', se'⟩ lt a b n
    apply Cr e e' o o' a b n
    rcases hpt e o se with ⟨p, h⟩|⟨p, h, hp⟩|⟨p, h⟩|⟨p, h, hp⟩|⟨p, h⟩ <;>
    rcases hpt e' o' se' with ⟨q, h'⟩|⟨q, h', hp'⟩|⟨q, h'⟩|⟨q, h', hp'⟩|⟨q, h'⟩ <;>
    rw [p, q] at lt <;> (try omega)
    · exact .inr (.inr (.inl ⟨h, h'⟩))
    · exact .inl ⟨.inl h, .inl h'⟩
    · exact .inl ⟨.inl h, .inr (.inl h')⟩
    · exact .inl ⟨.inl h, .inr (.inr h')⟩
    · exact .inl ⟨.inr h, .inl h'⟩
    · exact .inl ⟨.inr h, .inr (.inl h')⟩
    · exact .inl ⟨.inr h, .inr (.inr h')⟩
    · exact .inr (.inr (.inr ⟨h, h'⟩))
    · exact .inr (.inl ⟨.inl h, h'⟩)
    · exact .inr (.inl ⟨.inr h, h'⟩)

end Q33.PhaseC
