import Q33.TwoQueue
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-!
# Small graphs

A rainbow of size `r` uses `2r` distinct vertices. Hence a graph with at
most `2k+1` vertices has a `k`-queue layout in every linear order. This
discharges the small inputs of Phase C, step 1: the remaining construction
may assume many vertices.
-/
namespace Q33
open QueueProof Five

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

theorem rainbow_card {r : ℕ} {a b : Fin r → V} (h : Rainbow G (· < ·) a b) :
    2 * r ≤ Fintype.card V := by
  have inj : Function.Injective (Sum.elim a b) := by
    have ne : ∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j := by
      intro i j n
      rcases h.2 i j n with ⟨x,y,z⟩|⟨x,y,z⟩
      · exact ⟨x.ne, (z.trans_le le_rfl).ne'⟩
      · exact ⟨x.ne', z.ne⟩
    have ab : ∀ i j, a i ≠ b j := by
      intro i j
      by_cases e : i = j
      · subst e; exact (h.1 i).2.ne
      · rcases h.2 i j e with ⟨x,y,z⟩|⟨x,y,z⟩
        · exact (x.trans y).ne
        · intro eq
          rw [eq] at y
          exact absurd (y.trans z) (lt_irrefl _)
    rintro (i|i) (j|j) e
    · by_cases n : i = j
      · rw [n]
      · exact absurd e (ne i j n).1
    · exact absurd e (ab i j)
    · exact absurd e.symm (ab j i)
    · by_cases n : i = j
      · rw [n]
      · exact absurd e (ne i j n).2
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- A graph with at most `2k+1` vertices has a `k`-queue layout. -/
noncomputable def smallLayout {k : ℕ} (h : Fintype.card V ≤ 2 * k + 1) : QueueLayout G k :=
  layoutOfBounded fun r ⟨_, _, w⟩ => by have := rainbow_card w; omega

end Q33
