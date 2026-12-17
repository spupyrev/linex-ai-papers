import Q33.Height

/-!
# From a rainbow bound to a queue layout with the same order

This is the converse of `Five.layoutBound` for a fixed linear order
(arXiv `queues33.tex`, Section 1, lines 90–91, citing Heath–Rosenberg).
Each edge is oriented from left to right and receives its rank minus one.
-/
namespace Q33
open QueueProof Five

variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {k : ℕ}

/-- The rank of the edge `uv` after orienting it from left to right. -/
noncomputable def orientedRank (G : SimpleGraph V) (u v : V) : ℕ :=
  if u < v then rank G (· < ·) u v else rank G (· < ·) v u

theorem orientedRank_symm (G : SimpleGraph V) {u v : V} (ne : u ≠ v) :
    orientedRank G v u = orientedRank G u v := by
  unfold orientedRank
  rcases lt_or_gt_of_ne ne with l|l
  · simp [l, not_lt.mpr l.le]
  · simp [l, not_lt.mpr l.le]

theorem orientedRank_bound (h : Bounded G (· < ·) k) {u v : V} (e : G.Adj u v) :
    0 < orientedRank G u v ∧ orientedRank G u v ≤ k := by
  unfold orientedRank
  split_ifs with l
  · exact ⟨rank_pos h e l, (rank_le h u v).trans h.le⟩
  · have l' : v < u := lt_of_le_of_ne (not_lt.mp l) e.ne.symm
    exact ⟨rank_pos h e.symm l', (rank_le h v u).trans h.le⟩

theorem orientedRank_of_lt {u v : V} (l : u < v) :
    orientedRank G u v = rank G (· < ·) u v := by
  simp [orientedRank, l]

/-- **First lemma.** A rainbow bound `k` in the order `<` yields a
`k`-queue layout using that very order. -/
noncomputable def layoutOfBounded (h : Bounded G (· < ·) k) : QueueLayout G k where
  ord := inferInstance
  queue u v e := ⟨orientedRank G u v - 1, by have := orientedRank_bound h e; omega⟩
  queue_symm u v e := by
    ext
    simp only
    rw [orientedRank_symm G e.ne]
  no_nest a b c d e f n := by
    intro eq
    have cd : c < d := n.2.1
    have ab : a < b := lt_trans n.1 (lt_trans n.2.1 n.2.2)
    have s := rank_strict h e n
    have p := rank_pos h f cd
    simp only [Fin.mk.injEq, orientedRank_of_lt ab, orientedRank_of_lt cd] at eq
    omega

@[simp] theorem layoutOfBounded_ord (h : Bounded G (· < ·) k) :
    (layoutOfBounded h).ord = ‹LinearOrder V› := rfl

/-- The queue of a left-to-right edge in `layoutOfBounded` is its rank minus one. -/
theorem layoutOfBounded_queue (h : Bounded G (· < ·) k) {u v : V} (e : G.Adj u v) :
    ((layoutOfBounded h).queue u v e).val = orientedRank G u v - 1 := rfl

omit [LinearOrder V] in
/-- Excluding an `(r+1)`-rainbow bounds all rainbows by `r` (via `Five.Has.take`). -/
theorem bounded_of_not_has {lt : V → V → Prop} {r : ℕ} (h : ¬ Has G lt (r+1)) :
    Bounded G lt r := by
  intro m hm
  by_contra! big
  exact h (hm.take big)

/-- **Two-queue lemma.** No 3-rainbow in `<` gives a 2-queue layout in `<`. -/
noncomputable def twoQueues (h : ¬ Has G (· < ·) 3) : QueueLayout G 2 :=
  layoutOfBounded (bounded_of_not_has h)

end Q33
