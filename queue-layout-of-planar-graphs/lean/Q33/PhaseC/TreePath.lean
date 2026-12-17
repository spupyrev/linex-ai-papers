import Q33.PhaseC.CycleList
import Q33.PhaseC.Tripod

/-!
# Tree paths as lists of darts

For the BFS parent function `par`, `upDarts v n` lists the darts
`par^[i] v → par^[i+1] v` for `i < n`, provided none of these vertices is the
root. The list is a walk (`upDarts_chain`), its start vertices are distinct
(layers decrease, `upDarts_nodup`), and its chain has boundary at the two ends
(`D1_upDarts`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {lay : V → ℕ}
  (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- The dart from `par^[i] v` to its parent. -/
def upDart (v : V) (i : ℕ) (h : par^[i] v ≠ r) : G.Dart :=
  ⟨(par^[i] v, par^[i + 1] v), by rw [Function.iterate_succ_apply']; exact (hpar _ h).1⟩

/-- The tree path from `v` of length `n`. -/
def upDarts (v : V) (n : ℕ) (h : ∀ i < n, par^[i] v ≠ r) : List G.Dart :=
  List.ofFn fun i : Fin n => upDart hpar v i (h i i.isLt)

theorem upDarts_length (v : V) (n : ℕ) (h) : (upDarts hpar v n h).length = n := by
  simp [upDarts]

theorem upDarts_get (v : V) (n : ℕ) (h) (i : ℕ) (hi : i < (upDarts hpar v n h).length) :
    ((upDarts hpar v n h)[i]).fst = par^[i] v ∧ ((upDarts hpar v n h)[i]).snd = par^[i + 1] v := by
  simp [upDarts, upDart]

theorem upDarts_chain (v : V) (n : ℕ) (h) :
    (upDarts hpar v n h).Chain' fun d e => d.snd = e.fst := by
  rw [List.chain'_iff_get]
  intro i hi
  have := upDarts_get hpar v n h i (by omega)
  have h2 := upDarts_get hpar v n h (i + 1) (by omega)
  simp only [List.get_eq_getElem]
  rw [this.2, h2.1]

include hpar in
theorem lay_iter (v : V) (i : ℕ) (h : ∀ j < i, par^[j] v ≠ r) : lay (par^[i] v) + i = lay v := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := (hpar _ (h i (by omega))).2
    rw [Function.iterate_succ_apply']
    have := ih (fun j hj => h j (by omega))
    omega

theorem upDarts_nodup (v : V) (n : ℕ) (h) :
    ((upDarts hpar v n h).map fun d => d.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j e
  simp only [List.getElem_map] at e
  rw [(upDarts_get hpar v n h i.val (by simpa using i.isLt)).1,
    (upDarts_get hpar v n h j.val (by simpa using j.isLt)).1] at e
  have hi : i.val < n := by simpa [upDarts_length] using i.isLt
  have hj : j.val < n := by simpa [upDarts_length] using j.isLt
  have a := lay_iter hpar v i.val (fun k hk => h k (by omega))
  have b := lay_iter hpar v j.val (fun k hk => h k (by omega))
  rw [e] at a
  exact Fin.ext (by omega)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {lay : V → ℕ}
  (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

theorem upDarts_snd_nodup (v : V) (n : ℕ) (h) :
    ((upDarts hpar v n h).map fun d => d.snd).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j e
  simp only [List.getElem_map] at e
  rw [(upDarts_get hpar v n h i.val (by simpa using i.isLt)).2,
    (upDarts_get hpar v n h j.val (by simpa using j.isLt)).2] at e
  have hi : i.val < n := by simpa [upDarts_length] using i.isLt
  have hj : j.val < n := by simpa [upDarts_length] using j.isLt
  have a := lay_iter hpar v (i.val + 1) (fun k hk => h k (by omega))
  have b := lay_iter hpar v (j.val + 1) (fun k hk => h k (by omega))
  rw [e] at a
  exact Fin.ext (by omega)

theorem upDarts_mem {v : V} {n : ℕ} {h} {e : G.Dart} (he : e ∈ upDarts hpar v n h) :
    ∃ i < n, e.fst = par^[i] v ∧ e.snd = par^[i + 1] v := by
  unfold upDarts at he
  rw [List.mem_ofFn] at he
  obtain ⟨i, rfl⟩ := he
  exact ⟨i, i.isLt, rfl, rfl⟩

end Q33.PhaseC
