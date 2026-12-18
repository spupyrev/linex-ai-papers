import Q33.PhaseC.Homology

/-!
# Even subsets of a simple cycle

A simple cycle of length `m ≥ 3` is a family of darts `c : Fin m → G.Dart`
with `(c i).snd = (c (i+1)).fst` and pairwise distinct start vertices. An
edge chain without boundary that lives on the cycle is constant along it:
it is empty or the whole cycle. This is the graph-theoretic step of the
Jordan arguments in Phase C (a cycle has no proper nonempty even subset).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}

/-- A simple closed walk of length `m+3`. -/
structure SimpleCycle (G : SimpleGraph V) (m : ℕ) where
  c : Fin (m + 3) → G.Dart
  next : ∀ i, (c i).snd = (c (i + 1)).fst
  inj : Function.Injective fun i => (c i).fst

namespace SimpleCycle
variable {m : ℕ} (C : SimpleCycle G m)

theorem fst_eq_iff {i j : Fin (m + 3)} : (C.c i).fst = (C.c j).fst ↔ i = j :=
  ⟨fun h => C.inj h, fun h => h ▸ rfl⟩

theorem snd_eq_fst_iff {i j : Fin (m + 3)} : (C.c i).snd = (C.c j).fst ↔ j = i + 1 := by
  rw [C.next]; exact ⟨fun h => (C.inj h).symm, fun h => h ▸ rfl⟩

/-- The two darts of the cycle at the vertex `(c (i+1)).fst`. -/
theorem two_darts_ne (i : Fin (m + 3)) : C.c (i + 1) ≠ (C.c i).symm := by
  intro h
  have := congrArg (fun d : G.Dart => d.snd) h
  simp only [Dart.symm_toProd, Prod.snd_swap] at this
  rw [C.next] at this
  have e := C.inj this
  have h3 : (1 + 1 : Fin (m + 3)) = 0 := by
    have e' : i + (1 + 1) = i + 0 := by rw [← add_assoc, add_zero]; exact e
    exact add_left_cancel e'
  have h4 := congrArg Fin.val h3
  rw [Fin.val_add, Fin.val_zero] at h4
  have : (1 : Fin (m + 3)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)] at h4
  omega

variable [Fintype V]

/-- **An even edge chain on a simple cycle is constant along it.** -/
theorem even_constant {g : G.Dart → F2} (hs : g ∈ Sym G) (hb : D1 g = 0)
    (supp : ∀ d, g d ≠ 0 → ∃ i, d = C.c i ∨ d = (C.c i).symm) :
    ∀ i, g (C.c i) = g (C.c 0) := by
  have step : ∀ i, g (C.c (i + 1)) = g (C.c i) := by
    intro i
    set v := (C.c (i + 1)).fst
    have hv := congrFun hb v
    change (∑ d : G.Dart, if d.fst = v then g d else 0) = 0 at hv
    have ne := C.two_darts_ne i
    rw [Finset.sum_eq_add_of_mem (C.c (i + 1)) (C.c i).symm (Finset.mem_univ _)
      (Finset.mem_univ _) ne] at hv
    · have h2 : ((C.c i).symm).fst = v := by
        simp only [Dart.symm_toProd, Prod.fst_swap]; exact C.next i
      rw [if_pos rfl, if_pos h2, hs] at hv
      exact add_eq_zero_F2 _ _ hv |>.symm
    · intro d _ hd
      by_cases hdv : d.fst = v
      · rw [if_pos hdv]
        by_contra hne
        obtain ⟨j, hj|hj⟩ := supp d hne
        · subst hj
          have := (C.fst_eq_iff).mp hdv
          exact hd.1 (by rw [this])
        · subst hj
          have : (C.c j).snd = (C.c (i + 1)).fst := hdv
          have := (C.snd_eq_fst_iff).mp this
          have : j = i := by
            have h' := congrArg (· - 1) this; simpa using h'.symm
          exact hd.2 (by rw [this])
      · rw [if_neg hdv]
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have := step k.castSucc
    rw [← ih, ← this]
    congr 2
    ext
    simp [Fin.val_add, Fin.val_succ]

end SimpleCycle
end Q33.PhaseC
