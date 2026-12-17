import Q33.PhaseC.Links

/-!
# The outer triangle (`lem:multi-p3t`)

An outer tripod has only port zero. Thus it suffices to order the two
intervals directly. In each traversal, sort all edges by their destination
in the initial tower order, breaking ties by the ordered pair of vertices.
The merged order preserves all comparisons at level one.
-/

namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

noncomputable def destIndex (a b : V) : ℕ :=
  S.pos (S.tri b) * Fintype.card (V × V) + (Fintype.equivFin (V × V) (a,b)).val

noncomputable def outerCut : ℕ :=
  (Finset.univ.sup (fun ab : V × V => S.destIndex ab.1 ab.2)) + 1

noncomputable def outerKey (a b : V) : ℕ :=
  if S.IsT a b then S.destIndex a b else 2 * S.outerCut - S.destIndex a b

variable {a b c d : V}
private theorem pair_lt (f : V → V → ℕ) (x y : V) :
    f x y < (Finset.univ.sup (fun ab : V × V => f ab.1 ab.2)) + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun ab : V × V => f ab.1 ab.2)
    (Finset.mem_univ (x,y)))

theorem dest_lt (a b : V) : S.destIndex a b < S.outerCut :=
  pair_lt S.destIndex a b

theorem outer_inj (h : S.outerKey a b = S.outerKey c d) : a = c ∧ b = d := by
  have e : S.destIndex a b = S.destIndex c d := by
    have := S.dest_lt a b
    have := S.dest_lt c d
    unfold outerKey at h
    split_ifs at h <;> omega
  unfold destIndex at e
  exact Prod.mk.inj ((Fintype.equivFin (V × V)).injective (Fin.ext (mul_add_inj
    (Fintype.equivFin (V × V) (a,b)).isLt (Fintype.equivFin (V × V) (c,d)).isLt e).2))

theorem dest_mono (h : S.destIndex a b ≤ S.destIndex c d) :
    S.pos (S.tri b) ≤ S.pos (S.tri d) := by
  by_contra! lt
  have h₁ := (Fintype.equivFin (V × V) (c,d)).isLt
  have h₂ := Nat.mul_le_mul_right (Fintype.card (V × V)) lt
  rw [Nat.succ_mul] at h₂
  unfold destIndex at h
  omega

theorem outer_mono {X : Side} (h : Earlier S.outerKey X a b c d)
    (m : OnSide S.outerKey S.outerCut X c d) :
    OnSide S.outerKey S.outerCut X a b ∧ S.pos (S.tri b) ≤ S.pos (S.tri d) := by
  have := S.dest_lt a b
  have := S.dest_lt c d
  refine ⟨?_, S.dest_mono (a := a) (c := c) ?_⟩ <;> cases X <;>
    simp only [Earlier, OnSide, outerKey] at * <;> split_ifs at * <;> omega

theorem outer_path {u : S.T} (hu : S.tlev u = 0) (ha : S.tri a = u) : S.path a = 0 := by
  have l : S.L a = 0 := by rw [← S.tlev_tri, ha, hu]
  have no : ¬ Interior S.t₀.reg a := by intro h; have := S.int_lev h; omega
  simp [path, pathOf, no]

theorem outer_sector {u : S.T} (ta : S.tri a = u) (_tc : S.tri c = u)
    {e f : V} (te : S.tri e = u) (_nd : S.tri d ≠ u)
    (lb : S.L b = S.tlev u + 1) (lf : S.L f = S.tlev u + 1)
    (same : (S.vtx b).1 = (S.vtx f).1)
    (h : S.outerKey a b ≤ S.outerKey c d) (h' : S.outerKey c d ≤ S.outerKey e f) :
    S.tlev u + 1 ≤ S.L d := by
  have la : S.L b = S.L a + 1 := by rw [lb, ← ta, S.tlev_tri]
  have le : S.L f = S.L e + 1 := by rw [lf, ← te, S.tlev_tri]
  have eq : S.IsT a b ↔ S.IsT e f := by
    have cls : S.tcls (S.tri a) (S.tri b) = S.tcls (S.tri e) (S.tri f) := by
      rw [S.tcls_bind (S.bind_ne la) la, S.tcls_bind (S.bind_ne le) le]
      apply Fin.ext
      simp only [bcls]
      rw [same, S.vtx_tri (S.tri_eq (ta.trans te.symm))]
    unfold IsT
    rw [cls]
    have n₁ : S.L b ≠ S.L a := by omega
    have n₂ : S.L f ≠ S.L e := by omega
    simp only [n₁, n₂, false_and, and_false, false_or]
    simp only [la, le, true_and]
  have ml {x y : V} (l : S.L y = S.tlev u + 1) (lt : S.destIndex x y ≤ S.destIndex c d) :
      S.tlev u + 1 ≤ S.L d := by
    have p := S.dest_mono lt
    rw [← l, ← S.tlev_tri, ← S.tlev_tri]
    rcases p.eq_or_lt with q|q
    · rw [S.pos_inj q]
    · exact S.lev_mono q
  have := S.dest_lt a b
  have := S.dest_lt c d
  have := S.dest_lt e f
  unfold outerKey at h h'
  rw [eq] at h
  by_cases t : S.IsT e f
  · apply ml (x := a) lb
    split_ifs at h h' <;> omega
  · apply ml (x := e) lf
    split_ifs at h h' <;> omega

/-- **Outer rotations.** All three outer vertices satisfy the local link
criteria with the same explicit formula. -/
theorem outer_link (u : S.T) (hu : S.tlev u = 0) : S.Link u S.outerKey S.outerCut where
  inj _ _ _ _ _ _ _ _ := S.outer_inj
  arc p := by
    left
    intro a b c d e f _ _ _ ta tc _ _ _ ha _
    rwa [S.outer_path hu tc, ← S.outer_path hu ta]
  upper a b _ _ ht := by rw [outerKey, if_pos ht]; exact S.dest_lt a b
  lower a b _ _ hm := by
    rw [outerKey, if_neg (fun t => S.not_TM t hm)]
    have := S.dest_lt a b
    omega
  contig X a b c d e f _ _ _ _ _ _ _ _ _ _ tf h₁ h₂ mem := by
    obtain ⟨mid, p₂⟩ := S.outer_mono h₂ mem
    rw [tf] at p₂
    exact S.pos_inj (le_antisymm p₂ (S.outer_mono h₁ mid).2)
  level X a b c d _ _ _ _ _ _ _ _ _ ne mem lt :=
    lt_of_le_of_ne (S.outer_mono lt mem).2 (fun e => ne (S.pos_inj e))
  sector _ _ _ _ _ _ _ _ _ ta tc te nd := S.outer_sector ta tc te nd
  outer _ X a b c d _ _ _ _ _ _ _ diff mem lt := by
    have p := (S.outer_mono lt mem).2
    have l : S.pos (S.tri b) < S.pos (S.tri d) := lt_of_le_of_ne p (fun e =>
      diff (congrArg Prod.fst (S.vtx_tri (S.tri_eq (S.pos_inj e)))))
    have le := S.comp_mono l
    unfold tcomp at le
    rw [S.tv_tri, S.tv_tri] at le
    exact lt_of_le_of_ne le (fun e => diff (S.tower.rank_inj _ _ e))

end Q33.PhaseC.Setup
