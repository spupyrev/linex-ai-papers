import Q33.PhaseC.WalkStep

/-!
# Items seen from a tripod

Where the tripods met by darts at a tripod vertex sit: places of interior
vertices of a region extend the region's context, or lie in a component
rooted inside the region.
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

omit [Fintype V] in
theorem sub_trans' {t t' t'' : DTree G} (h : t.Sub t') (h' : t'.Sub t'') : t.Sub t'' := by
  induction h' with
  | refl => exact h
  | child j _ ih => exact .child j ih

/-- **Places extend contexts.** -/
theorem place_ext (L : V → ℕ) : ∀ (N : DTree G) (ctx : Option (DTree G × List (Fin 3))) (v : V),
    place R hr0 hpar L N ctx v = none ∨
    (∃ c p q, ctx = some (c, p) ∧ place R hr0 hpar L N ctx v = some (c, p ++ q)) ∨
    ∃ c' q, place R hr0 hpar L N ctx v = some (c', q) ∧ N.Sub c' := by
  intro N
  induction N with
  | leaf s P => intro ctx v; left; rfl
  | node s P d ch ih =>
    intro ctx v
    have step : ∀ j, (place R hr0 hpar L (ch j) (match ctx with
        | none => none | some _ => none) v = none ∨ True) := fun _ => .inr trivial
    clear step
    have hc : ∀ (h : ¬ Interior s r) (j : Fin 3),
        place R hr0 hpar L (ch j) (cctx R hr0 hpar L s P d ch h ctx j) v = none ∨
        (∃ c p q, ctx = some (c, p) ∧
          place R hr0 hpar L (ch j) (cctx R hr0 hpar L s P d ch h ctx j) v = some (c, p ++ q)) ∨
        ∃ c' q, place R hr0 hpar L (ch j) (cctx R hr0 hpar L s P d ch h ctx j) v = some (c', q) ∧
          (DTree.node s P d ch).Sub c' := by
      intro h j
      rcases ih j (cctx R hr0 hpar L s P d ch h ctx j) v with H|⟨c, p, q, hcx, H⟩|⟨c', q, H, hs⟩
      · exact .inl H
      · unfold cctx at hcx
        rcases ctx with _|⟨c₀, p₀⟩ <;> (try simp only at hcx) <;> split_ifs at hcx <;>
          first
          | (obtain ⟨rfl, rfl⟩ := hcx; exact .inr (.inl ⟨c, p₀, _, rfl, by rw [H, List.append_assoc]⟩))
          | (obtain ⟨rfl, rfl⟩ := hcx; exact .inr (.inr ⟨_, _, H, .refl⟩))
      · exact .inr (.inr ⟨c', q, H, sub_trans' (.child j .refl) hs⟩)
    rw [place]
    split_ifs with h1 h2 h3 h4 h5 h6
    all_goals first
      | exact .inl rfl
      | exact .inr (.inr ⟨_, _, rfl, .refl⟩)
      | exact hc h1 0
      | exact hc h1 1
      | exact hc h1 2
      | (rcases ctx with _|⟨c₀, p₀⟩
         · exact .inl rfl
         · exact .inr (.inl ⟨c₀, p₀, [], rfl, by simp⟩))
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **Where a dart of a child ends**: on the parent run of its first segment,
on the parent run of its second segment, on the new tripod, or inside. -/
theorem child_items (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart}
    {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (hrun : ∀ c, ![A, B', C'] (k c) = Y₁ (c + 1) ++ (ch c).seg 0) (hk : ∀ c, k (c + 1) + 1 = k c)
    (hs1 : ∀ c, (ch c).seg 1 = Y₁ c ++ [k₀ c])
    (hs2 : ∀ c, k₀ c :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d))
    (hP : ∀ c, (ch c).seg 0 ≠ [])
    (hhead : ∀ c (h : (ch c).seg 0 ≠ []), (((ch c).seg 0).head h).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).snd)
    (clc : ∀ c, Closed (ch c).bdry) (c : Fin 3) {e : G.Dart} (he : (ch c).reg e = 1) :
    (∃ e' ∈ ![A, B', C'] (k c), e'.fst = e.snd) ∨ (∃ e' ∈ ![A, B', C'] (k c + 1), e'.fst = e.snd) ∨
    (∃ e' ∈ (ch c).seg 2, e'.fst = e.snd) ∨ Interior (ch c).reg e.snd := by
  have gc := g.2.2.2 c
  have kc1 : k (c - 1) = k c + 1 := by have := hk (c - 1); simp at this; rw [← this]
  rcases far_end R (good_inv R hr0 hpar d_out gc) (good_D2 R hr0 hpar d_out gc) (clc c) he with h|h
  · obtain ⟨e', he', ee⟩ := List.mem_map.mp h
    simp only [DTree.bdry, List.mem_append] at he'
    rcases he' with (h0|h1)|h2
    · exact .inl ⟨e', by rw [hrun c]; exact List.mem_append_right _ h0, ee⟩
    · rw [hs1 c] at h1
      rcases List.mem_append.mp h1 with h1|h1
      · exact .inr (.inl ⟨e', by rw [← kc1, hrun (c - 1), show c - 1 + 1 = c by ring]; exact List.mem_append_left _ h1, ee⟩)
      · rw [List.mem_singleton] at h1; subst h1
        refine .inr (.inl ⟨((ch (c - 1)).seg 0).head (hP (c - 1)), by
          rw [← kc1, hrun (c - 1)]; exact List.mem_append_right _ (List.head_mem _), ?_⟩)
        rw [hhead (c - 1), ← ee]
        have k0f : (k₀ c).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst := by
          have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ c :: (ch c).seg 2 = l → l.head h = k₀ c := by
            intro l h e; subst e; rfl
          have := chordOf_head hr0 hpar hrs ((R.face ^ (c : ℕ)) d)
          rw [hh' _ _ (hs2 c)] at this; exact this
        rw [k0f]; congr 1
        have := face_fst' R ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d)
        rw [face_pred R tri3 d c] at this; exact this.symm
    · exact .inr (.inr (.inl ⟨e', h2, ee⟩))
  · exact .inr (.inr (.inr h))

omit [Fintype V] in
/-- Vertices of the third segment of a child lie on the new tripod. -/
theorem seg2_onPath (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {d : G.Dart} (hrs : ¬ Interior s r)
    {Q2 : List G.Dart} {k₀ : G.Dart} (c : Fin 3)
    (hs2 : k₀ :: Q2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)) {e : G.Dart} (he : e ∈ Q2) :
    ∃ i, OnPath hr0 hpar hrs (corner R d i) e.fst := by
  apply chord_tail_corner R hr0 hpar hrs tri3 c
  rw [← hs2, List.map_cons, List.tail_cons]
  exact List.mem_map_of_mem he

omit [Fintype V] in
/-- The parent segments of a child lie on the runs. -/
theorem seg_in_runs (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (hrun : ∀ c, ![A, B', C'] (k c) = Y₁ (c + 1) ++ (ch c).seg 0) (hk : ∀ c, k (c + 1) + 1 = k c)
    (hs1 : ∀ c, (ch c).seg 1 = Y₁ c ++ [k₀ c])
    (hs2 : ∀ c, k₀ c :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d))
    (hP : ∀ c, (ch c).seg 0 ≠ [])
    (hhead : ∀ c (h : (ch c).seg 0 ≠ []), (((ch c).seg 0).head h).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).snd)
    (c : Fin 3) :
    (∀ e ∈ (ch c).seg 0, e ∈ ![A, B', C'] (k c)) ∧
    (∀ e ∈ (ch c).seg 1, ∃ a ∈ ![A, B', C'] (k c + 1), a.fst = e.fst) := by
  have kc1 : k (c - 1) = k c + 1 := by have := hk (c - 1); simp at this; rw [← this]
  refine ⟨fun e he => by rw [hrun c]; exact List.mem_append_right _ he, fun e he => ?_⟩
  rw [hs1 c] at he
  rcases List.mem_append.mp he with h1|h1
  · exact ⟨e, by rw [← kc1, hrun (c - 1), show c - 1 + 1 = c by ring]; exact List.mem_append_left _ h1, rfl⟩
  · rw [List.mem_singleton] at h1; subst h1
    refine ⟨((ch (c - 1)).seg 0).head (hP (c - 1)), by
      rw [← kc1, hrun (c - 1)]; exact List.mem_append_right _ (List.head_mem _), ?_⟩
    rw [hhead (c - 1)]
    have k0f : (k₀ c).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst := by
      have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ c :: (ch c).seg 2 = l → l.head h = k₀ c := by
        intro l h e; subst e; rfl
      have := chordOf_head hr0 hpar hrs ((R.face ^ (c : ℕ)) d)
      rw [hh' _ _ (hs2 c)] at this; exact this
    rw [k0f]; congr 1
    have := face_fst' R ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d)
    rw [face_pred R tri3 d c] at this; exact this.symm

end Q33.PhaseC
