import Five.Conclusion

open QueueProof QueueProof.Stacking

/-- thm:main, lines 1412–1429. Finish the proof with either construction.
The existence of the expansion is needed only under AllFour. -/
theorem Five.lowerBoundOfExpansion (make : Five.AllFour → Nonempty Five.OrderedExpansion) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph (Corner V)),
      Stacked H ∧ ¬ Nonempty (QueueLayout H 4) := by
  by_contra! no
  have all : Five.AllFour := fun V _ _ H s => no V _ _ H s
  obtain ⟨E⟩ := make all
  exact E.false
