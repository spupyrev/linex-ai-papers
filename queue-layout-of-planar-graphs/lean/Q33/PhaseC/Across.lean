import Q33.PhaseC.Global

/-!
# Faces across the upper sides of stack slots

The paper (step 3–4 of the face assignment) places the digons on the edge
`(m,t)` of a stack face into the triangle across that edge. In the slot
tree of a real node, this triangle is spanned by the apex `τ` (address
`[]`), the higher end and the apex of the child slot on that side (address
`[2]` or `[0]`); after the refactor of `toGT` the child slot always carries
`τ` as an end, so the triangle exists in the augmented slot tree.

Main results: `slot_edges_aug` (augmented slot edges are augmented
component edges), `slot_ends` (the ends of a slot form a base), and
`across_R`/`across_L` (the triangles across are genuine triangles of the
augmented component, `Tri3 ∧ Sides`).
-/

namespace Q33.P3T.GT

theorem aug_hgt_nil (t : GT) (a b : ℕ) : (aug t).hgt a b [] = apex a b := by
  cases t <;> rfl

theorem aug_apex (t : GT) : ((.inr [], .inl false) : E3 × E3) ∈ (aug t).edges ∧
    ((.inr [], .inl true) : E3 × E3) ∈ (aug t).edges := by
  cases t <;> simp [aug, edges]

theorem node_side (two : Bool) (l t r : GT) :
    ((.inr [0], .inl false) : E3 × E3) ∈ (aug (node two true true l t r)).edges ∧
    ((.inr [0], .inr []) : E3 × E3) ∈ (aug (node two true true l t r)).edges ∧
    ((.inr [2], .inr []) : E3 × E3) ∈ (aug (node two true true l t r)).edges ∧
    ((.inr [2], .inl true) : E3 × E3) ∈ (aug (node two true true l t r)).edges := by
  have hl := aug_apex l
  have hr := aug_apex r
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aug, edges, List.mem_append, List.mem_map]
  · exact .inl (.inl (.inr ⟨_, hl.1, rfl⟩))
  · exact .inl (.inl (.inr ⟨_, hl.2, rfl⟩))
  · exact .inr ⟨_, hr.1, rfl⟩
  · exact .inr ⟨_, hr.2, rfl⟩

end Q33.P3T.GT

namespace Q33.PhaseC
open SimpleGraph Classical P3T

theorem apex_comm (a b : ℕ) : apex a b = apex b a := by unfold apex; split_ifs <;> omega

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- **The left child in the augmented slot tree.** -/
theorem toGT_left_aug {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) :
    ∀ e ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 0))).aug.edges,
      mP (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) (.inl false)
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false)) e ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges := by
  have f0 : ∀ pe qe : E3, frame [0] pe qe = mE 0 pe qe := by
    intro pe qe; funext x; rcases x with (_|_)|q <;> rfl
  have f00 : frame [0, 0] (.inl false) (.inl false) =
      fun x => mE 0 (.inl false) (.inr []) (mE 0 (.inl false) (.inl false) x) := by
    funext x; rcases x with (_|_)|q <;> rfl
  intro e he
  by_cases hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v)
  · rw [toGT, dif_pos hrs, if_pos hreal]
    by_cases hs : (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []
    · have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ []) := fun h => h.2 hs
      have c2 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] := ⟨hreal, hs⟩
      simp only [if_pos c2, if_neg c1, if_neg (not_not.mpr hs), f00]
      simp only [GT.aug, GT.edges, List.mem_append, List.mem_map]
      refine .inl (.inl (.inr ⟨mP (mE 0 (.inl false) (.inl false)) e, ?_, rfl⟩))
      simp only [List.mem_append, List.mem_map, List.mem_cons]
      exact .inl (.inl (.inr ⟨e, he, rfl⟩))
    · have c1 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] := ⟨hreal, hs⟩
      have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []) := fun h => hs h.2
      simp only [if_pos c1, if_neg c2, if_pos hs, f0]
      simp only [GT.aug, GT.edges, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr ⟨e, he, rfl⟩))
  · rw [toGT, dif_pos hrs, if_neg hreal]
    have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ []) := fun h => hreal h.1
    have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []) := fun h => hreal h.1
    simp only [if_neg c1, if_neg c2, f0]
    simp only [GT.aug, GT.edges, List.mem_append, List.mem_map]
    exact .inl (.inl (.inr ⟨e, he, rfl⟩))

/-- **The right child in the augmented slot tree.** -/
theorem toGT_right_aug {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) :
    ∀ e ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 2))).aug.edges,
      mP (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) (.inl true)) e ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges := by
  have f2 : ∀ pe qe : E3, frame [2] pe qe = mE 2 pe qe := by
    intro pe qe; funext x; rcases x with (_|_)|q <;> rfl
  have f22 : frame [2, 2] (.inl true) (.inl true) =
      fun x => mE 2 (.inr []) (.inl true) (mE 2 (.inl true) (.inl true) x) := by
    funext x; rcases x with (_|_)|q <;> rfl
  intro e he
  by_cases hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v)
  · rw [toGT, dif_pos hrs, if_pos hreal]
    by_cases hs : (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []
    · have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ []) := fun h => h.2 hs
      have c2 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] := ⟨hreal, hs⟩
      simp only [if_pos c2, if_neg c1, if_neg (not_not.mpr hs), f22]
      simp only [GT.aug, GT.edges, List.mem_append, List.mem_map]
      refine .inr ⟨mP (mE 2 (.inl true) (.inl true)) e, ?_, rfl⟩
      simp only [List.mem_append, List.mem_map, List.mem_cons]
      exact .inr ⟨e, he, rfl⟩
    · have c1 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] := ⟨hreal, hs⟩
      have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []) := fun h => hs h.2
      simp only [if_pos c1, if_neg c2, if_pos hs, f2]
      simp only [GT.aug, GT.edges, List.mem_append, List.mem_map]
      exact .inr ⟨e, he, rfl⟩
  · rw [toGT, dif_pos hrs, if_neg hreal]
    have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ []) := fun h => hreal h.1
    have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []) := fun h => hreal h.1
    simp only [if_neg c1, if_neg c2, f2]
    simp only [GT.aug, GT.edges, List.mem_append, List.mem_map]
    exact .inr ⟨e, he, rfl⟩

/-- **The top child in the augmented slot tree.** -/
theorem toGT_top_aug {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v))
    (hnf : ¬ ∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3) (hc : (ch (pick L (minLev L (.node s P d ch)) ch 1)).seg 2 ≠ []) :
    ∀ e ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1))).aug.edges,
      mP (mE 1 (.inr []) (.inr [])) e ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges := by
  intro e he
  rw [toGT, dif_pos hrs, if_pos hreal]
  have e1 : (if (¬ ∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 1)).seg 2 ≠ []
      then toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1)) else GT.leaf) = toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1)) := if_pos ⟨hnf, hc⟩
  rw [e1]
  simp only [GT.aug, GT.edges, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨e, he, rfl⟩)

/-- **Augmented slot edges are augmented component edges.** -/
theorem slot_edges_aug {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    ∀ e ∈ (toGT R hr0 hpar L N).aug.edges, mP (frame p eL eR) e ∈ (toGC R hr0 hpar L c).aug.edges := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    intro e he
    have hc : (toGC R hr0 hpar L (.node s P d ch)).c j = toGT R hr0 hpar L (ch j) := by
      simp only [toGC, ne_eq, hj, not_false_eq_true, if_true]
    have fr : frame [j] (.inr []) (.inr []) = mE j (.inr []) (.inr []) := by
      funext x; rcases x with (_|_)|q <;> rfl
    rw [fr]
    rw [← hc] at he
    simp only [GC.aug, GC.edges, List.mem_append, List.mem_map]
    fin_cases j
    · exact .inl (.inl ⟨e, he, rfl⟩)
    · exact .inl (.inr ⟨e, he, rfl⟩)
    · exact .inr ⟨e, he, rfl⟩
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    intro e he
    have := ih _ (toGT_left_aug R hr0 hpar hrs e he)
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr p else eL) := by
      split_ifs <;> simp [frame]
    have key : ∀ x, frame (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0])) eL (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr p else eL) x =
        frame p eL eR (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) (.inl false)
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false) x) := by
      intro x; rw [frame_frame, hB]; rfl
    simp only [mP] at this ⊢
    rw [key, key]; exact this
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    intro e he
    have := ih _ (toGT_right_aug R hr0 hpar hrs e he)
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr p else eR) := by
      split_ifs <;> simp [frame]
    have key : ∀ x, frame (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])) (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr p else eR) eR x =
        frame p eL eR (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) (.inl true) x) := by
      intro x; rw [frame_frame, hB]; rfl
    simp only [mP] at this ⊢
    rw [key, key]; exact this
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    subst hN
    intro e he
    have := ih _ (toGT_top_aug R hr0 hpar hrs hreal hnf hc e he)
    simp only [mP] at this ⊢
    rw [frame_top p eL eR, frame_top p eL eR]; exact this

/-- **Ends of slots.** The heights of the two ends of a slot are a base, and
equal heights mean equal ends. -/
theorem slot_ends {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    Bs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) ∧
      ((toGC R hr0 hpar L c).aug.H eL = (toGC R hr0 hpar L c).aug.H eR → eL = eR) := by
  induction h with
  | root j => exact ⟨.inl rfl, fun _ => rfl⟩
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs
      ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) =
        apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := slot_hgt R hr0 hpar h []; rw [List.append_nil] at this; rw [this, a0]
    obtain ⟨s1, -, -, n1, -⟩ := apex_bs ih.1
    split_ifs
    · rw [hp]; exact ⟨.inr s1, fun e => absurd e.symm n1⟩
    · exact ⟨.inl rfl, fun _ => rfl⟩
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs
      ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) =
        apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := slot_hgt R hr0 hpar h []; rw [List.append_nil] at this; rw [this, a0]
    obtain ⟨-, s2, -, -, n2⟩ := apex_bs ih.1
    split_ifs
    · rw [hp]; exact ⟨.inr s2, fun e => absurd e n2⟩
    · exact ⟨.inl rfl, fun _ => rfl⟩
  | top => exact ⟨.inl rfl, fun _ => rfl⟩

/-- Edges and heights at the apexes of the side children of a real node. -/
theorem real_side {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v))
    (a b : ℕ) :
    ((.inr [], .inl false) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges ∧
    ((.inr [], .inl true) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges ∧
    ((.inr [0], .inl false) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges ∧
    ((.inr [0], .inr []) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges ∧
    ((.inr [2], .inr []) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges ∧
    ((.inr [2], .inl true) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges ∧
    (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b [0] = apex a (apex a b) ∧
    (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b [2] = apex (apex a b) b := by
  rw [toGT, dif_pos hrs, if_pos hreal]
  refine ⟨by simp [GT.aug, GT.edges], by simp [GT.aug, GT.edges], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (GT.node_side _ _ _ _).1
  · exact (GT.node_side _ _ _ _).2.1
  · exact (GT.node_side _ _ _ _).2.2.1
  · exact (GT.node_side _ _ _ _).2.2.2
  · simp only [GT.aug, GT.hgt, if_true]; exact GT.aug_hgt_nil _ _ _
  · simp only [GT.aug, GT.hgt, if_true]; exact GT.aug_hgt_nil _ _ _

/-- Heights of the augmented component along a slot frame. -/
theorem slot_H {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    ∀ x, (toGC R hr0 hpar L c).aug.H (frame p eL eR x) =
      (toGT R hr0 hpar L N).aug.H ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) x
  | .inl false => rfl
  | .inl true => rfl
  | .inr q => slot_hgt R hr0 hpar h q

/-- The triangle across the right side `(τ, eR)` of a real slot node. -/
noncomputable def acrossR (a b : ℕ) (p : List (Fin 3)) (eL eR : E3) : (E3 × E3 × E3) × Bool :=
  (mF (frame p eL eR) (sortFace (apex a b) b (.inr []) (.inl true) (.inr [2])), true)

/-- The triangle across the left side `(eL, τ)` of a real slot node. -/
noncomputable def acrossL (a b : ℕ) (p : List (Fin 3)) (eL eR : E3) : (E3 × E3 × E3) × Bool :=
  (mF (frame p eL eR) (sortFace (apex a b) a (.inr []) (.inl false) (.inr [0])), true)

/-- **The triangles across the sides of a real slot node** are genuine
triangles of the augmented component. -/
theorem across_ok {L : V → ℕ} {t₀ c : DTree G} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c (.node s P d ch) p eL eR iL iR) (hrs : ¬ Interior s r)
    (hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v)) :
    (Tri3 (toGC R hr0 hpar L c).aug.H (acrossR ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) p eL eR).1 ∧
      Sides (toGC R hr0 hpar L c).aug.edges (acrossR ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) p eL eR).1) ∧
    (Tri3 (toGC R hr0 hpar L c).aug.H (acrossL ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) p eL eR).1 ∧
      Sides (toGC R hr0 hpar L c).aug.edges (acrossL ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) p eL eR).1) := by
  set a := (toGC R hr0 hpar L c).aug.H eL
  set b := (toGC R hr0 hpar L c).aug.H eR
  obtain ⟨s1, s2, -, -, -⟩ := apex_bs (slot_ends R hr0 hpar h).1
  obtain ⟨e1, e2, e3, e4, e5, e6, h0, h2⟩ := real_side R hr0 hpar (L := L) (P := P) (ch := ch) hrs hreal a b
  have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs a b
  have HH := slot_H R hr0 hpar h
  have E := slot_edges_aug R hr0 hpar h
  have s1' : Sp (apex a b) a := by
    rcases s1 with h|h|h|h
    exacts [.inr (.inl h), .inl h, .inr (.inr (.inr h)), .inr (.inr (.inl h))]
  refine ⟨⟨GT.tri3_map _ HH (sortFace_tri ((toGT R hr0 hpar L (.node s P d ch)).aug.H a b) s2
      (P := .inr []) (Q := .inl true) (T := .inr [2]) a0 rfl ?_).1,
      GT.sides_map _ E (GT.sortFace_sides e2 e5 e6)⟩,
    ⟨GT.tri3_map _ HH (sortFace_tri ((toGT R hr0 hpar L (.node s P d ch)).aug.H a b) s1'
      (P := .inr []) (Q := .inl false) (T := .inr [0]) a0 rfl ?_).1,
      GT.sides_map _ E (GT.sortFace_sides e1 e4 e3)⟩⟩
  · show (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b [2] = _
    rw [h2]
  · show (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b [0] = _
    rw [h0, apex_comm a]

end Q33.PhaseC
