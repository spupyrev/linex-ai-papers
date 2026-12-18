import Track180.Product

/-!
# Perfect matchings of the word colours (`lem:upper`)

One-factorization on c+2 colours for even c. Regard c+1 as infinity.
Two finite colours have matching index their sum modulo c+1. Pair
infinity with a in the matching indexed by twice a.
-/
namespace Track180.Board
variable {c : ℕ}

def matching (a b : Fin (c+2)) : Fin (c+1) :=
  let x := if a.val = c+1 then b.val else a.val
  let y := if b.val = c+1 then a.val else b.val
  ⟨(x+y) % (c+1),Nat.mod_lt _ (by omega)⟩

theorem swap (a b : Fin (c+2)) : matching a b = matching b a := by
  apply Fin.ext
  simp only [matching,add_comm]

private theorem reduce (x : ℕ) (h : x < c+1 + (c+1)) :
    x % (c+1) = if x < c+1 then x else x - (c+1) := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

/-- The matching index and one endpoint determine the other endpoint. -/
theorem partner (even : c % 2 = 0) (a b d e : Fin (c+2)) (h : a ≠ b) (g : d ≠ e)
    (p : matching a b = matching d e) (q : a = d) : b = e := by
  subst d
  have eq := congrArg Fin.val p
  simp only [matching] at eq
  split_ifs at eq <;> first
    | omega
    | rw [reduce _ (by omega),reduce _ (by omega)] at eq
      split_ifs at eq <;> omega
end Track180.Board
