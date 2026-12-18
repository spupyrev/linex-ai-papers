import Q33.PhaseC.Cycle
import Q33.PhaseC.Sperner
import Mathlib.Logic.Relation

/-!
# The Jordan curve theorem for simple cycles (two connected sides)

Let `G` be a connected graph with a rotation system satisfying Euler's
inequality and let `C` be a simple cycle. Walking along faces (`d ↦ φ d`) and
across edges not on `C` (`d ↦ d.symm`), the darts reachable from a dart `d₀`
are exactly the darts on the side of `d₀`, for a face chain `x` with
boundary `C` (`jordan_sides`). Hence `C` has exactly two sides, each of them
connected.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (R : Rotation G)

/-- A step along a face, or across an unblocked edge. -/
def Step (b : G.Dart → F2) (d e : G.Dart) : Prop := e = R.face d ∨ (e = d.symm ∧ b d = 0)

namespace SimpleCycle
variable {m : ℕ} (C : SimpleCycle G m)

/-- The edge chain of the cycle. -/
noncomputable def chain : G.Dart → F2 :=
  ∑ i, (Pi.single (C.c i) 1 + Pi.single (C.c i).symm 1)

theorem chain_mem : C.chain ∈ Sym G := by
  unfold chain
  exact Submodule.sum_mem _ (fun i _ => single_add_mem_sym _)

variable [Fintype V] in
theorem D1_chain : D1 C.chain = 0 := by
  unfold chain
  rw [map_sum]
  simp only [map_add, D1_single]
  funext v
  simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply, Dart.symm_toProd, Prod.fst_swap]
  rw [Finset.sum_add_distrib]
  have : (∑ i, (Pi.single (C.c i).snd (1 : F2) : V → F2) v) =
      ∑ i, (Pi.single (C.c i).fst (1 : F2) : V → F2) v := by
    refine (Finset.sum_congr rfl (fun i _ => by rw [C.next i])).trans ?_
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 3)))
      (fun j => (Pi.single (C.c j).fst (1 : F2) : V → F2) v)
  rw [this, ← two_mul, show (2 : F2) = 0 from rfl, zero_mul]

theorem chain_supp {d : G.Dart} (h : C.chain d ≠ 0) : ∃ i, d = C.c i ∨ d = (C.c i).symm := by
  by_contra hn
  push_neg at hn
  apply h
  unfold chain
  simp only [Finset.sum_apply, Pi.add_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [Pi.single_apply, (hn i).1, (hn i).2]

theorem c_ne_symm (i j : Fin (m + 3)) : C.c i ≠ (C.c j).symm := by
  intro h
  have h1 : (C.c i).fst = (C.c (j + 1)).fst := by
    rw [h]; simp only [Dart.symm_toProd, Prod.fst_swap]; exact C.next j
  have := C.inj h1
  subst this
  exact C.two_darts_ne j h

theorem chain_c (i : Fin (m + 3)) : C.chain (C.c i) = 1 := by
  unfold chain
  simp only [Finset.sum_apply, Pi.add_apply]
  rw [Finset.sum_eq_single i]
  · have : C.c i ≠ (C.c i).symm := C.c_ne_symm i i
    simp [this]
  · intro j _ hj
    have h1 : C.c i ≠ C.c j := fun e => hj (C.inj (congrArg (fun d : G.Dart => d.fst) e)).symm
    have h2 : C.c i ≠ (C.c j).symm := C.c_ne_symm i j
    simp [Pi.single_apply, h1, h2]
  · simp

/-- Reachable darts lie on the same side. -/
theorem reach_side {x : G.Dart → F2} (hx : x ∈ Inv R) (hxb : ∀ d, x d + x d.symm = C.chain d)
    {d₀ d : G.Dart} (h : Relation.ReflTransGen (Step R C.chain) d₀ d) : x d = x d₀ := by
  induction h with
  | refl => rfl
  | @tail b c _ st ih =>
    rcases st with e|⟨e, hb⟩
    · rw [e, hx, ih]
    · have := hxb b
      rw [hb] at this
      rw [e, ← ih]
      exact add_eq_zero_F2 _ _ this

variable [Fintype V] (hG : G.Connected) (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
include hG euler

/-- **Jordan's theorem for a simple cycle.** -/
theorem jordan_sides (d₀ : G.Dart) :
    ∃ x ∈ Inv R, D2 x = C.chain ∧
      ∀ d, Relation.ReflTransGen (Step R C.chain) d₀ d ↔ x d = x d₀ := by
  obtain ⟨x, hx, hxb⟩ := exists_sides hG R euler C.chain_mem C.D1_chain
  have hD : D2 x = C.chain := funext hxb
  refine ⟨x, hx, hD, fun d => ⟨fun h => C.reach_side R hx hxb h, fun h => ?_⟩⟩
  let k : G.Dart → F2 := fun d => if Relation.ReflTransGen (Step R C.chain) d₀ d then 1 else 0
  have hk : k ∈ Inv R := by
    intro d
    simp only [k]
    have fwd : Relation.ReflTransGen (Step R C.chain) d₀ d →
        Relation.ReflTransGen (Step R C.chain) d₀ (R.face d) := fun h => h.tail (.inl rfl)
    have bwd : Relation.ReflTransGen (Step R C.chain) d₀ (R.face d) →
        Relation.ReflTransGen (Step R C.chain) d₀ d := by
      intro h
      obtain ⟨n, hn⟩ := sameFace_symm R (sameFace_face R d)
      rw [← hn]
      clear hn
      induction n with
      | zero => exact h
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.tail (.inl rfl)
    by_cases h1 : Relation.ReflTransGen (Step R C.chain) d₀ d
    · rw [if_pos (fwd h1), if_pos h1]
    · rw [if_neg (fun h => h1 (bwd h)), if_neg h1]
  have supp : ∀ d, D2 k d ≠ 0 → C.chain d = 1 := by
    intro d hd
    rcases F2_cases (C.chain d) with hc0|hc1
    · exfalso
      apply hd
      change k d + k d.symm = 0
      have s1 : Step R C.chain d d.symm := .inr ⟨rfl, hc0⟩
      have hc1 : C.chain d.symm = 0 := by rw [C.chain_mem d]; exact hc0
      have s2 : Step R C.chain d.symm d := .inr ⟨(Dart.symm_symm d).symm, hc1⟩
      simp only [k]
      by_cases h1 : Relation.ReflTransGen (Step R C.chain) d₀ d
      · rw [if_pos h1, if_pos (h1.tail s1)]; rfl
      · have : ¬ Relation.ReflTransGen (Step R C.chain) d₀ d.symm := fun h => h1 (h.tail s2)
        rw [if_neg h1, if_neg this]; rfl
    · exact hc1
  have const := C.even_constant (D2_mem_sym k) (D1_D2 R hk) (fun d hd => C.chain_supp (by
    rw [supp d hd]; exact one_ne_zero))
  have k0 : k d₀ = 1 := by simp only [k]; rw [if_pos Relation.ReflTransGen.refl]
  -- the class cannot be everything: its boundary is the whole cycle
  have one : D2 k (C.c 0) = 1 := by
    rcases F2_cases (D2 k (C.c 0)) with e|e
    · exfalso
      have zero : D2 k = 0 := by
        funext d
        rcases F2_cases (D2 k d) with e'|e'
        · exact e'
        · have hc := supp d (by rw [e']; exact one_ne_zero)
          obtain ⟨i, hi|hi⟩ := C.chain_supp (by rw [hc]; exact one_ne_zero)
          · rw [hi, const i, e]; rfl
          · rw [hi, D2_mem_sym k, const i, e]; rfl
      have kc := inv_ker_const R hG hk (LinearMap.mem_ker.mpr zero)
      have all : ∀ d, Relation.ReflTransGen (Step R C.chain) d₀ d := by
        intro d
        have : k d = 1 := by rw [kc d d₀, k0]
        simp only [k] at this
        by_cases hn : Relation.ReflTransGen (Step R C.chain) d₀ d
        · exact hn
        · rw [if_neg hn] at this; exact absurd this (by decide)
      have xc : ∀ d, x d = x d₀ := fun d => C.reach_side R hx hxb (all d)
      have := hxb (C.c 0)
      rw [xc (C.c 0), xc (C.c 0).symm, C.chain_c] at this
      have t : ∀ a : F2, a + a ≠ 1 := by decide
      exact t _ this
    · exact e
  have full : D2 k = C.chain := by
    funext d
    rcases F2_cases (C.chain d) with hd|hd
    · rw [hd]
      rcases F2_cases (D2 k d) with e|e
      · exact e
      · have := supp d (by rw [e]; exact one_ne_zero)
        rw [hd] at this; exact absurd this (by decide)
    · rw [hd]
      obtain ⟨i, hi|hi⟩ := C.chain_supp (by rw [hd]; exact one_ne_zero)
      · rw [hi, const i, one]
      · rw [hi, D2_mem_sym k, const i, one]
  have sum0 : D2 (k + x) = 0 := by
    rw [map_add, full, hD]; funext d
    simp only [Pi.add_apply, Pi.zero_apply]
    exact (by decide : ∀ a : F2, a + a = 0) _
  have kx := inv_ker_const R hG ((Inv R).add_mem hk hx) (LinearMap.mem_ker.mpr sum0) d d₀
  simp only [Pi.add_apply, h, k0] at kx
  have : k d = 1 := by
    have t : ∀ a b : F2, a + b = 1 + b → a = 1 := by decide
    exact t _ _ kx
  simp only [k] at this
  by_cases hn : Relation.ReflTransGen (Step R C.chain) d₀ d
  · exact hn
  · rw [if_neg hn] at this; exact absurd this (by decide)

end SimpleCycle
end Q33.PhaseC
