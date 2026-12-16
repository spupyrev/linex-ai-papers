import Five.UltraLimit
import Five.Finish

open QueueProof QueueProof.Stacking

/-- thm:main, lines 1412–1429. The same lower bound using the
ultrafilter construction in place of the compatible sequence. -/
theorem planar_five_lower_bound_ultra :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph (Corner V)),
      Stacked H ∧ ¬ Nonempty (QueueLayout H 4) :=
  Five.lowerBoundOfExpansion Five.Ultra.expansion
