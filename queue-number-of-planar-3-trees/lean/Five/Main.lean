import Five.KonigLimit
import Five.Finish

/-! ## The finite lower bound (thm:main, lines 140 and 1412–1429) -/
open QueueProof QueueProof.Stacking

/-- thm:main, lines 1412–1429. A finite stacked triangulation needs more
than four queues. The external upper bound is outside this statement. -/
theorem planar_five_lower_bound :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph (Corner V)),
      Stacked H ∧ ¬ Nonempty (QueueLayout H 4) :=
  Five.lowerBoundOfExpansion Five.expansion
