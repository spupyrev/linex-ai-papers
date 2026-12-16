import Five.Unit

/-! ## Completion by a maximum weight (lines 1417–1425) -/
namespace Five.Shortcuts
open OrderedExpansion
attribute [local instance] OrderedExpansion.order OrderedExpansion.groupOrder

/-- Lines 1417–1421. Any seed edge immediately gives a cross
class by the already established escape lemma. -/
theorem crossExists (E : OrderedExpansion) : ∃ A B, A ≠ B ∧ E.pos A B := by
  obtain ⟨a,_,e⟩ := E.forest.seed
  obtain ⟨F⟩ := E.forest.hasFan e
  obtain ⟨B,n,h⟩ := E.escape F rfl (E.internalOne (E.g a))
  obtain ⟨_,⟨i,rfl⟩,g⟩ := h.nonempty
  exact ⟨_,_,n.symm,E.edge (F.common i).1 rfl g⟩

/-- Lines 1421–1425. Select a positive cross class of maximum weight.
Every proper enclosing class is cross and strictly heavier. -/
theorem maximalExists (E : OrderedExpansion) : ∃ A B, A < B ∧ E.Max A B := by
  let S := {n | ∃ X Y, X ≠ Y ∧ E.pos X Y ∧ E.w X Y = n}
  have bound : BddAbove S := by
    refine ⟨4,?_⟩
    rintro _ ⟨_,_,_,p,rfl⟩
    exact E.w_le p
  obtain ⟨A,B,ab,p⟩ := crossExists E
  obtain ⟨X,Y,ne,q,best⟩ := Nat.sSup_mem (s := S) ⟨_,A,B,ab,p,rfl⟩ bound
  have m : E.Max X Y := by
    refine ⟨ne,q,?_⟩
    rintro ⟨U,W⟩ above
    have diff : U ≠ W := by
      rintro rfl
      have sub := above.2.2.1.1
      rw [Groups.interval_eq (le_refl U),Set.Icc_self] at sub
      have i : X = U := sub (.inl rfl)
      have j : Y = U := sub (.inr (.inl rfl))
      exact ne (i.trans j.symm)
    have upper : E.w U W ≤ sSup S := le_csSup bound ⟨U,W,diff,above.1,rfl⟩
    have step : E.h U W + E.w X Y ≤ E.w U W := E.chains.step above
    have := E.pos_iff.mp (show E.pos U W from above.1)
    omega
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨X,Y,l,m⟩
  exact ⟨Y,X,l,E.maxSwap m⟩
end Five.Shortcuts
