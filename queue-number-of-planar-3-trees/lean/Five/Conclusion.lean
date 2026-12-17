import Five.CaseShortcuts

/-! ## Completing the contradiction (Section 6, lines 1412–1429) -/
namespace Five
namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion)

include E
/-- Section 6, lines 1412–1429. Contradiction from the
ordered expansion. The proof of unit uses heavy on all maximal classes. -/
theorem «false» : False := by
  obtain ⟨_,_,l,m⟩ := Shortcuts.maximalExists E
  exact E.unit l m
end OrderedExpansion
end Five
