import Q33.PhaseC.Connected

/-!
# A separating edge in a chord walk (`lem:new-structure`)

A symmetric edge chain may use the edges of the chord. If it uses just
one other edge in the interior of the successive wedges along the chord,
the two sides of its face colouring occur in two consecutive intervals.
-/

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rotation G}

omit [Fintype V] in
theorem rd_pred {a b : G.Dart} (h : a.fst = b.fst) (pos : 0 < rd R a b) :
    rd R (R.next a) b + 1 = rd R a b := by
  have up : rd R a b ≤ rd R (R.next a) b + 1 := by
    apply rd_min
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact rd_spec R ((R.fst_next _).trans h)
  have down : rd R (R.next a) b ≤ rd R a b - 1 := by
    apply rd_min
    rw [show R.next a = (R.next ^ 1) a by rw [pow_one]]
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel pos]
    exact rd_spec R h
  omega

/-- A chord along an excluding region, with distinct successive vertices. -/
structure Sweep (R : Rotation G) (C : List G.Dart) (D : G.Dart → F2) : Prop where
  chain : C.Chain' fun a b => a.snd = b.fst
  inj : ChordInj C
  no_reverse : ∀ i (h : i+1 < C.length), C[i+1] ≠ C[i].symm
  excl : ∀ e ∈ C, D e = 0
  wedge : ∀ i (h : i+1 < C.length) (e : G.Dart), e.fst = C[i].snd →
    (D e = 1 ↔ rd R e C[i].symm < rd R C[i+1] C[i].symm)

namespace Sweep
variable {C : List G.Dart} {D : G.Dart → F2} (W : Sweep R C D)
include W

omit [Fintype V] in
theorem cons (i : ℕ) (h : i+1 < C.length) : C[i].snd = C[i+1].fst := by
  simpa using List.chain'_iff_get.mp W.chain i (by omega)

omit [Fintype V] in
theorem inside (i : ℕ) (h : i+1 < C.length) (e : G.Dart) (he : e.fst = C[i].snd)
    (de : D e = 1) (ne : e ≠ C[i].symm) : e ∉ C ∧ e.symm ∉ C := by
  constructor
  · intro mem
    rw [W.excl _ mem] at de
    exact absurd de (by decide)
  · intro mem
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
    have same : C[j].snd = C[i].snd := by rw [eq]; exact he
    have := W.inj j i hj (by omega) same
    subst j
    exact ne (by rw [eq]; rfl)

omit [Fintype V] in
/-- Propagate a side equality around successive wedges. The value changes
on entering the marked dart, in order of increasing rotation distance. -/
theorem color {m : G.Dart} (hm : OnC C D m)
    (notIncoming : ∀ i (h : i+1 < C.length), m ≠ C[i].symm)
    (pos : klex (0,0) (keyC R C m))
    {F : G.Dart → F2} (hf : F ∈ Inv R)
    (step : ∀ e : G.Dart, OnC C D e → e ∉ C → e.symm ∉ C →
      (F e = F e.symm ↔ e ≠ m))
    {e : G.Dart} (he : OnC C D e) (h0 : 0 < C.length) :
    F e = F C[0].symm ↔ klex (keyC R C e) (keyC R C m) := by
  obtain ⟨⟨j, hj, mj⟩, dm⟩ := hm
  rw [keyC_eq R W.inj (by omega : j < C.length) mj] at pos ⊢
  have bound := (W.wedge j hj m mj).mp dm
  obtain ⟨⟨i, hi, ei⟩, de⟩ := he
  rw [keyC_eq R W.inj (by omega : i < C.length) ei]
  simp only [klex] at pos ⊢
  suffices aux : ∀ i (hi : i+1 < C.length), ∀ e : G.Dart, e.fst = C[i].snd → D e = 1 →
      (F e = F C[0].symm ↔ i < j ∨ (i = j ∧ rd R e C[i].symm < rd R m C[j].symm)) from
    aux i hi e ei de
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have start : F C[i].symm = F C[0].symm ↔ i < j ∨ (i = j ∧ 0 < rd R m C[j].symm) := by
      cases i with
      | zero => exact iff_of_true rfl pos
      | succ k =>
        have hk : k+1 < C.length := by omega
        have link := (W.cons k hk).symm
        have nz : 0 < rd R C[k+1] C[k].symm := by
          apply Nat.pos_of_ne_zero
          intro z
          have eq := rd_eq_zero R link z
          exact W.no_reverse k hk eq
        have dec := rd_pred (R := R) link nz
        have next := (R.fst_next C[k+1]).trans link
        have inn := (W.wedge k hk _ next).mpr (by omega)
        rw [← next_mem_eq R hf, ih k (by omega) hk _ next inn]
        by_cases eq : k = j
        · subst k; omega
        by_cases eq' : k+1 = j
        · subst j
          have nz' : 0 < rd R m C[k+1].symm := by
            apply Nat.pos_of_ne_zero
            intro z
            exact notIncoming (k+1) hi (rd_eq_zero R mj z)
          omega
        omega
    intro a ha da
    suffices run : ∀ n, ∀ b : G.Dart, b.fst = C[i].snd → D b = 1 → rd R b C[i].symm = n →
        (F b = F C[0].symm ↔ i < j ∨ (i = j ∧ n < rd R m C[j].symm)) from
      run _ a ha da rfl
    intro n
    induction n with
    | zero =>
      intro b hb _ z
      rw [rd_eq_zero R hb z]
      exact start
    | succ n prev =>
      intro b hb db eq
      have dec := rd_pred (R := R) (b := C[i].symm) hb (by omega)
      have next := (R.fst_next b).trans hb
      have inn := (W.wedge i hi _ next).mpr (by have := (W.wedge i hi _ hb).mp db; omega)
      have last := prev _ next inn (by omega)
      rw [next_mem_eq R hf] at last
      have ne : b ≠ C[i].symm := fun h => by rw [h, rd_self] at eq; omega
      obtain ⟨nc, nr⟩ := W.inside i hi b hb db ne
      have cross := step b ⟨⟨i, hi, hb⟩, db⟩ nc nr
      by_cases ij : i = j
      · subst i
        by_cases same : b = m
        · subst b
          have before := last.mpr (by omega)
          rw [before] at cross
          simp only [ne_eq, not_true_eq_false, iff_false] at cross
          exact iff_of_false cross (by omega)
        · rw [cross.mpr same, last]
          have diff : rd R b C[j].symm ≠ rd R m C[j].symm := fun he => same (rd_inj R hb mj he)
          omega
      · have neq : b ≠ m := fun h => ij (W.inj _ _ (by omega) (by omega) (hb.symm.trans (h ▸ mj)))
        rw [cross.mpr neq, last]; omega

end Sweep
end Q33.PhaseC
