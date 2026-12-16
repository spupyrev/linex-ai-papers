import Five.Limit
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! ## Alternative compactness argument for lines 650–670

Choose the finite orders independently. Each comparison or its negation
holds on a large set of depths. Only finite intersections of these sets
are needed. The shared transfer proof then gives both height bounds.
-/
namespace Five.Ultra
open Filter Tree

/-- Lines 657–662. A proposition agrees with its ultrafilter truth
value on a set belonging to the same ultrafilter. -/
theorem agrees (U : Ultrafilter ℕ) (p : ℕ → Prop) :
    ∀ᶠ n in (U : Filter ℕ), p n ↔ ∀ᶠ k in (U : Filter ℕ), p k := by
  have cases : ∀ᶠ n in (U : Filter ℕ), p n ∨ ¬ p n :=
    Eventually.of_forall fun n => Classical.em _
  rcases Ultrafilter.eventually_or.mp cases with h | h
  · exact h.mono fun _ hn => iff_of_true hn h
  exact h.mono fun _ hn => iff_of_false hn (fun e =>
    let ⟨_,a,b⟩ := (h.and e).exists
    a b)

/-- lem:expansion-chain-bound, lines 650–670. Use the same finite
graphs as the König route. No projection between depths is needed. -/
theorem expansion (all : AllFour) : Nonempty OrderedExpansion := by
  let D := fun n => (privateLevel all n).some
  let U := hyperfilter ℕ
  let levels : StableLevels (U : Filter ℕ) :=
    ⟨Nat.hyperfilter_le_atTop, D,
      fun x y => agrees U (fun n => (D n).order.le (view n x) (view n y)),
      fun x y => agrees U (fun n => (D n).record.2 (view n x) (view n y))⟩
  exact levels.expansionChainBound
end Five.Ultra
