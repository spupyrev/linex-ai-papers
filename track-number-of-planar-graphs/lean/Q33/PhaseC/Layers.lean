import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# BFS layers (`sec:layered-partitions`, `sec:preprocessing`)

The layer of a vertex is its distance from a fixed root. In a connected
graph adjacent vertices lie in equal or consecutive layers, which is the
field `layer_adj` of the Phase A data. Every vertex other than the root has a
neighbour one layer closer to the root, its BFS parent.
-/
namespace Q33.PhaseC
open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Adjacent vertices have layers differing by at most one. -/
theorem layer_adj (hG : G.Connected) (r : V) {u v : V} (e : G.Adj u v) :
    G.dist r u ≤ G.dist r v + 1 := by
  have := hG.dist_triangle (u := r) (v := v) (w := u)
  rw [dist_eq_one_iff_adj.mpr e.symm] at this
  exact this

/-- Every vertex other than the root has a neighbour one layer closer. -/
theorem exists_parent (hG : G.Connected) (r : V) {v : V} (hv : v ≠ r) :
    ∃ p, G.Adj v p ∧ G.dist r p + 1 = G.dist r v := by
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v r
  cases w with
  | nil => exact absurd rfl hv
  | cons h q =>
    rename_i p
    refine ⟨p, h, ?_⟩
    have le1 : G.dist p r ≤ q.length := dist_le q
    have le2 : G.dist v r ≤ G.dist p r + 1 := by
      have := hG.dist_triangle (u := v) (v := p) (w := r)
      rw [dist_eq_one_iff_adj.mpr h] at this
      omega
    simp only [Walk.length_cons] at hw
    rw [dist_comm (u := r), dist_comm (u := r)]
    omega

end Q33.PhaseC
