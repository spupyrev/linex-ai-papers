import Q33.PhaseC.LevelNeighbors

/-!
# Neighbours of an end inside a slot, in the augmented layout

The augmented versions of `slot_edges_rev` and `slot_nbr`: every augmented
edge of a component touching the subtree of a slot is an augmented edge of
the slot tree, and the augmented neighbours of an end inside the slot are the
apex of the slot or lie strictly above the end.
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- **Augmented edges into the left child of a slot node come from the child.** -/
theorem toGT_left_rev_aug {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) :
    ∀ e ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges, ∀ q,
      (e.1 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) ++ q) ∨
        e.2 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) ++ q)) →
      ∃ e' ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 0))).aug.edges,
        e = mP (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) (.inl false)
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false)) e' := by
  have f0 : ∀ pe qe : E3, frame [0] pe qe = mE 0 pe qe := by
    intro pe qe; funext x; rcases x with (_|_)|q <;> rfl
  have f00 : frame [0, 0] (.inl false) (.inl false) =
      fun x => mE 0 (.inl false) (.inr []) (mE 0 (.inl false) (.inl false) x) := by
    funext x; rcases x with (_|_)|q <;> rfl
  have nil1 : ∀ r, (Sum.inl false : E3) = .inr r → r = [] := fun r h => by cases h
  have nil3 : ∀ r, (Sum.inr [] : E3) = .inr r → r = [] := fun r h => by cases h; rfl
  intro e he q hq
  by_cases hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v)
  · rw [toGT, dif_pos hrs, if_pos hreal] at he
    by_cases hs : (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []
    · have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ []) := fun h => h.2 hs
      have c2 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] := ⟨hreal, hs⟩
      simp only [if_pos c2, if_neg c1, f00] at hq ⊢
      obtain ⟨e₁, h₁, rfl⟩ := GT.edges_child_rev _ 0 e he (0 :: q) (by simpa using hq)
      simp only [GT.child, if_neg (not_not.mpr hs)] at h₁
      have hq1 : e₁.1 = .inr (0 :: q) ∨ e₁.2 = .inr (0 :: q) := by
        rcases hq with h|h
        · exact .inl (GT.mE_cons (by simpa [mP, GT.cmap] using h) nil1 nil3).2
        · exact .inr (GT.mE_cons (by simpa [mP, GT.cmap] using h) nil1 nil3).2
      obtain ⟨e₂, h₂, rfl⟩ := GT.edges_child_rev _ 0 e₁ h₁ q hq1
      exact ⟨e₂, h₂, rfl⟩
    · have c1 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] := ⟨hreal, hs⟩
      have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []) := fun h => hs h.2
      simp only [if_pos c1, if_neg c2, f0] at hq ⊢
      obtain ⟨e₁, h₁, rfl⟩ := GT.edges_child_rev _ 0 e he q (by simpa using hq)
      simp only [GT.child, if_pos hs] at h₁
      exact ⟨e₁, h₁, rfl⟩
  · rw [toGT, dif_pos hrs, if_neg hreal] at he
    have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ []) := fun h => hreal h.1
    have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []) := fun h => hreal h.1
    simp only [if_neg c1, if_neg c2, f0] at hq ⊢
    obtain ⟨e₁, h₁, rfl⟩ := GT.edges_child_rev _ 0 e he q (by simpa using hq)
    exact ⟨e₁, h₁, rfl⟩

/-- **Augmented edges into the right child of a slot node come from the child.** -/
theorem toGT_right_rev_aug {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) :
    ∀ e ∈ (toGT R hr0 hpar L (.node s P d ch)).aug.edges, ∀ q,
      (e.1 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]) ++ q) ∨
        e.2 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]) ++ q)) →
      ∃ e' ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 2))).aug.edges,
        e = mP (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) (.inl true)) e' := by
  have f2 : ∀ pe qe : E3, frame [2] pe qe = mE 2 pe qe := by
    intro pe qe; funext x; rcases x with (_|_)|q <;> rfl
  have f22 : frame [2, 2] (.inl true) (.inl true) =
      fun x => mE 2 (.inr []) (.inl true) (mE 2 (.inl true) (.inl true) x) := by
    funext x; rcases x with (_|_)|q <;> rfl
  have nil2 : ∀ r, (Sum.inl true : E3) = .inr r → r = [] := fun r h => by cases h
  have nil3 : ∀ r, (Sum.inr [] : E3) = .inr r → r = [] := fun r h => by cases h; rfl
  intro e he q hq
  by_cases hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v)
  · rw [toGT, dif_pos hrs, if_pos hreal] at he
    by_cases hs : (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []
    · have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ []) := fun h => h.2 hs
      have c2 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] := ⟨hreal, hs⟩
      simp only [if_pos c2, if_neg c1, f22] at hq ⊢
      obtain ⟨e₁, h₁, rfl⟩ := GT.edges_child_rev _ 2 e he (2 :: q) (by simpa using hq)
      simp only [GT.child, if_neg (not_not.mpr hs)] at h₁
      have hq1 : e₁.1 = .inr (2 :: q) ∨ e₁.2 = .inr (2 :: q) := by
        rcases hq with h|h
        · exact .inl (GT.mE_cons (by simpa [mP, GT.cmap] using h) nil3 nil2).2
        · exact .inr (GT.mE_cons (by simpa [mP, GT.cmap] using h) nil3 nil2).2
      obtain ⟨e₂, h₂, rfl⟩ := GT.edges_child_rev _ 2 e₁ h₁ q hq1
      exact ⟨e₂, h₂, rfl⟩
    · have c1 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] := ⟨hreal, hs⟩
      have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []) := fun h => hs h.2
      simp only [if_pos c1, if_neg c2, f2] at hq ⊢
      obtain ⟨e₁, h₁, rfl⟩ := GT.edges_child_rev _ 2 e he q (by simpa using hq)
      simp only [GT.child, if_pos hs] at h₁
      exact ⟨e₁, h₁, rfl⟩
  · rw [toGT, dif_pos hrs, if_neg hreal] at he
    have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ []) := fun h => hreal h.1
    have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []) := fun h => hreal h.1
    simp only [if_neg c1, if_neg c2, f2] at hq ⊢
    obtain ⟨e₁, h₁, rfl⟩ := GT.edges_child_rev _ 2 e he q (by simpa using hq)
    exact ⟨e₁, h₁, rfl⟩

/-- **Augmented component edges touching a slot subtree are augmented slot edges.** -/
theorem slot_edges_rev_aug {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    ∀ e ∈ (toGC R hr0 hpar L c).aug.edges, ∀ q, (e.1 = .inr (p ++ q) ∨ e.2 = .inr (p ++ q)) →
      ∃ e' ∈ (toGT R hr0 hpar L N).aug.edges, e = mP (frame p eL eR) e' := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    intro e he q hq
    have hc : (toGC R hr0 hpar L (.node s P d ch)).c j = toGT R hr0 hpar L (ch j) := by
      simp only [toGC, ne_eq, hj, not_false_eq_true, if_true]
    have fr : frame [j] (.inr []) (.inr []) = mE j (.inr []) (.inr []) := by
      funext x; rcases x with (_|_)|q <;> rfl
    rw [fr, ← hc]
    have nil3 : ∀ r, (Sum.inr [] : E3) = .inr r → r = [] := fun r h => by cases h; rfl
    simp only [GC.aug, GC.edges, List.mem_append, List.mem_map] at he
    have hq' : (e.1 = .inr (j :: q) ∨ e.2 = .inr (j :: q)) := by simpa using hq
    have go : ∀ k : Fin 3, ∀ e₀ ∈ ((toGC R hr0 hpar L (.node s P d ch)).c k).aug.edges,
        e = mP (mE k (.inr []) (.inr [])) e₀ →
        ∃ e' ∈ ((toGC R hr0 hpar L (.node s P d ch)).c j).aug.edges, e = mP (mE j (.inr []) (.inr [])) e' := by
      intro k e₀ h₀ he₀
      subst he₀
      have : k = j := by
        rcases hq' with h|h
        · exact (GT.mE_cons h nil3 nil3).1
        · exact (GT.mE_cons h nil3 nil3).1
      subst this
      exact ⟨e₀, h₀, rfl⟩
    rcases he with (⟨e₀, h₀, he₀⟩|⟨e₀, h₀, he₀⟩)|⟨e₀, h₀, he₀⟩
    · exact go 0 e₀ h₀ he₀.symm
    · exact go 1 e₀ h₀ he₀.symm
    · exact go 2 e₀ h₀ he₀.symm
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    have hse0 := slot_ends_out R hr0 hpar h
    subst hN
    intro e he q hq
    obtain ⟨e', he', rfl⟩ := ih e he ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) ++ q)
      (by rw [List.append_assoc] at hq; exact hq)
    have hq'' : e'.1 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) ++ q) ∨
        e'.2 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) ++ q) := by
      rcases hq with h1|h1
      · left; exact frame_inr hse0 (by rw [List.append_assoc] at h1; exact h1)
      · right; exact frame_inr hse0 (by rw [List.append_assoc] at h1; exact h1)
    obtain ⟨e'', he'', rfl⟩ := toGT_left_rev_aug R hr0 hpar hrs e' he' q hq''
    refine ⟨e'', he'', ?_⟩
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr p else eL) := by
      split_ifs <;> simp [frame]
    have key : ∀ x, frame (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0])) eL (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr p else eL) x =
        frame p eL eR (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) (.inl false)
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false) x) := by
      intro x; rw [frame_frame, hB]; rfl
    simp only [mP]
    rw [key, key]
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    have hse0 := slot_ends_out R hr0 hpar h
    subst hN
    intro e he q hq
    obtain ⟨e', he', rfl⟩ := ih e he ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]) ++ q)
      (by rw [List.append_assoc] at hq; exact hq)
    have hq'' : e'.1 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]) ++ q) ∨
        e'.2 = .inr ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]) ++ q) := by
      rcases hq with h1|h1
      · left; exact frame_inr hse0 (by rw [List.append_assoc] at h1; exact h1)
      · right; exact frame_inr hse0 (by rw [List.append_assoc] at h1; exact h1)
    obtain ⟨e'', he'', rfl⟩ := toGT_right_rev_aug R hr0 hpar hrs e' he' q hq''
    refine ⟨e'', he'', ?_⟩
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr p else eR) := by
      split_ifs <;> simp [frame]
    have key : ∀ x, frame (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])) (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr p else eR) eR x =
        frame p eL eR (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) (.inl true) x) := by
      intro x; rw [frame_frame, hB]; rfl
    simp only [mP]
    rw [key, key]
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    have hse0 := slot_ends_out R hr0 hpar h
    subst hN
    have c1 : (toGT R hr0 hpar L (.node s P d ch)).aug.child 1 =
        (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1))).aug := by
      rw [toGT, dif_pos hrs, if_pos hreal]
      simp only [GT.aug, GT.child]
      rw [if_pos ⟨hnf, hc⟩]
    have m1 : (toGT R hr0 hpar L (.node s P d ch)).aug.cmap 1 = mE 1 (.inr []) (.inr []) := by
      rw [toGT, dif_pos hrs, if_pos hreal]; rfl
    intro e he q hq
    obtain ⟨e', he', rfl⟩ := ih e he (1 :: q) (by simpa [List.append_assoc] using hq)
    have hq'' : e'.1 = .inr (1 :: q) ∨ e'.2 = .inr (1 :: q) := by
      rcases hq with h1|h1
      · left; exact frame_inr hse0 (by simpa [mP, List.append_assoc] using h1)
      · right; exact frame_inr hse0 (by simpa [mP, List.append_assoc] using h1)
    obtain ⟨e'', he'', rfl⟩ := GT.edges_child_rev _ 1 e' he' q hq''
    rw [c1] at he''
    refine ⟨e'', he'', ?_⟩
    rw [m1]
    have key : ∀ x, frame (p ++ [1]) (.inr p) (.inr p) x = frame p eL eR (mE 1 (.inr []) (.inr []) x) := by
      intro x; rw [frame_mE]; simp [frame]
    simp only [mP]
    rw [key, key]


/-- **Neighbours of an end inside a slot, augmented**: the root of the slot, or vertices
strictly above the end, on its side. -/
theorem slot_nbr_aug {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) (hne : eL ≠ eR) {q : List (Fin 3)} :
    ((eR, .inr (p ++ q)) ∈ (toGC R hr0 hpar L c).aug.edges ∨ (.inr (p ++ q), eR) ∈ (toGC R hr0 hpar L c).aug.edges →
      q = [] ∨ ∃ q', q = 2 :: q' ∧
        (toGC R hr0 hpar L c).aug.H eR < (toGC R hr0 hpar L c).aug.H (.inr (p ++ q))) ∧
    ((eL, .inr (p ++ q)) ∈ (toGC R hr0 hpar L c).aug.edges ∨ (.inr (p ++ q), eL) ∈ (toGC R hr0 hpar L c).aug.edges →
      q = [] ∨ ∃ q', q = 0 :: q' ∧
        (toGC R hr0 hpar L c).aug.H eL < (toGC R hr0 hpar L c).aug.H (.inr (p ++ q))) := by
  have hse := slot_ends_out R hr0 hpar h
  have hb := (slot_ends R hr0 hpar h).1
  have nb := GT.nbr (toGT R hr0 hpar L N).aug _ _ hb
  have hg := slot_hgt R hr0 hpar h q
  -- local ends
  have locR : ∀ y : E3, frame p eL eR y = eR → y = .inl true := by
    intro y hy
    rcases y with (_|_)|r'
    · exact absurd hy hne
    · rfl
    · exact absurd hy.symm (hse.2 r')
  have locL : ∀ y : E3, frame p eL eR y = eL → y = .inl false := by
    intro y hy
    rcases y with (_|_)|r'
    · rfl
    · exact absurd hy.symm hne
    · exact absurd hy.symm (hse.1 r')
  have adjOf : ∀ (w : E3) (lw : E3), (∀ y : E3, frame p eL eR y = w → y = lw) →
      ((w, .inr (p ++ q)) ∈ (toGC R hr0 hpar L c).aug.edges ∨ (.inr (p ++ q), w) ∈ (toGC R hr0 hpar L c).aug.edges) →
      EAdj (toGT R hr0 hpar L N).aug.edges (.inr q) lw := by
    intro w lw hl he
    rcases he with he|he
    · obtain ⟨⟨y, z⟩, he', ee⟩ := slot_edges_rev_aug R hr0 hpar h _ he q (.inr rfl)
      simp only [mP, Prod.mk.injEq] at ee
      have hz := frame_inr hse ee.2.symm
      have hy := hl y ee.1.symm
      subst hz hy
      exact .inr he'
    · obtain ⟨⟨y, z⟩, he', ee⟩ := slot_edges_rev_aug R hr0 hpar h _ he q (.inl rfl)
      simp only [mP, Prod.mk.injEq] at ee
      have hy := frame_inr hse ee.1.symm
      have hz := hl z ee.2.symm
      subst hz hy
      exact .inl he'
  constructor
  · intro he
    rcases nb.1 q (adjOf eR _ locR he) with ⟨rfl, -⟩|⟨q', rfl, hlt⟩
    · exact .inl rfl
    · exact .inr ⟨q', rfl, by rw [hg]; exact hlt⟩
  · intro he
    rcases nb.2 q (adjOf eL _ locL he) with ⟨rfl, -⟩|⟨q', rfl, hlt⟩
    · exact .inl rfl
    · exact .inr ⟨q', rfl, by rw [hg]; exact hlt⟩

end Q33.PhaseC
