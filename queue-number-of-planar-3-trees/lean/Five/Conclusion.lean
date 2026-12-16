import Five.CaseShortcuts

/-! ## Completing the contradiction (Section 6, lines 1412–1429) -/
namespace Five
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {x y z w : V}

/-- Lines 1417–1421. Insert the fourth vertex in the sorted triangle. -/
theorem cliqueFour (xy : G.Adj x y) (yz : G.Adj y z) (xz : G.Adj x z)
    (xw : G.Adj x w) (yw : G.Adj y w) (zw : G.Adj z w) : Has G (· < ·) 2 := by
  obtain ⟨T,h⟩ := Triangle.sort xy yz xz
  have star (v) (m : v ∈ T.vertices) : G.Adj v w := by
    rw [h] at m
    rcases m with e|e|e <;> rw [e] <;> assumption
  have a := star T.l (.inl rfl)
  have b := star T.m (.inr (.inl rfl))
  have c := star T.r (.inr (.inr rfl))
  rcases lt_or_gt_of_ne a.ne with l|l
  · rcases lt_or_gt_of_ne c.ne with r|r
    · exact twoBow a T.right T.lm T.mr r
    rcases lt_or_gt_of_ne b.ne with m|m
    · exact twoBow T.outer b T.lm m r
    exact twoBow T.outer b.symm l m T.mr
  exact twoBow c.symm T.left l T.lm T.mr

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion)

/-- Lines 1417–1421. Take the first two heads at the seed edge. -/
theorem crossExists : ∃ A B, A ≠ B ∧ E.pos A B := by
  obtain ⟨a,b,e⟩ := E.forest.seed
  obtain ⟨F⟩ := E.forest.hasFan e
  by_cases hb : E.g b = E.g a
  · by_cases hu : E.g (F.h 0) = E.g a
    · by_cases hv : E.g (F.h 1) = E.g a
      · have h := cliqueFour (E.blockAdj e rfl hb) (E.blockAdj (F.common 0).2 hb hu)
          (E.blockAdj (F.common 0).1 rfl hu) (E.blockAdj (F.common 1).1 rfl hv)
          (E.blockAdj (F.common 1).2 hb hv) (E.blockAdj (F.consecutive 0) hu hv)
        exact ((by decide : ¬ 2 ≤ 1) (E.of_height (E.internalOne _) h)).elim
      exact ⟨_,_,hv,E.edge (F.common 1).1.symm rfl rfl⟩
    exact ⟨_,_,hu,E.edge (F.common 0).1.symm rfl rfl⟩
  exact ⟨_,_,hb,E.edge e.symm rfl rfl⟩

/-- Lines 1421–1425. Replace a non-maximal cross class by a strictly
larger one. Its weight increases, and is bounded by four. -/
theorem maximalExists : ∃ A B, A < B ∧ E.Max A B := by
  obtain ⟨A,B,n,p⟩ := E.crossExists
  suffices aux : ∀ k : ℕ, ∀ A B, A ≠ B → E.pos A B → 4 ≤ E.w A B + k →
      ∃ X Y, E.Max X Y by
    obtain ⟨X,Y,m⟩ := aux 4 A B n p (by omega)
    rcases lt_or_gt_of_ne (show X ≠ Y from m.1) with l|l
    · exact ⟨_,_,l,m⟩
    exact ⟨_,_,l,E.maxSwap m⟩
  intro k
  induction k with
  | zero =>
    intro X Y ne q l
    exact ⟨_,_,E.fullMax q ne (le_antisymm (E.w_le q) l)⟩
  | succ k ih =>
    intro X Y ne q l
    by_cases m : E.Max X Y
    · exact ⟨_,_,m⟩
    have z : ∃ D, E.groups.Above E.graph E.groupOrder.lt D (X,Y) := by
      by_contra h
      exact m ⟨ne,q,fun D a => h ⟨D,a⟩⟩
    obtain ⟨⟨U,W⟩,h⟩ := z
    have diff : U ≠ W := by
      rintro rfl
      have sub := h.2.2.1.1
      rw [Groups.interval_eq (le_refl U),Set.Icc_self] at sub
      have i : X = U := sub (.inl rfl)
      have j : Y = U := sub (.inr (.inl rfl))
      exact ne (i.trans j.symm)
    have := E.pos_iff.mp (show E.pos U W from h.1)
    have : E.h U W + E.w X Y ≤ E.w U W := E.chains.step h
    exact ih _ _ diff h.1 (by omega)

include E
/-- Section 6, lines 1412–1429. Contradiction from the
ordered expansion. The proof of unit uses heavy on all maximal classes. -/
theorem «false» : False := by
  obtain ⟨_,_,l,m⟩ := Shortcuts.maximalExists E
  exact E.unit l m
end OrderedExpansion
end Five
