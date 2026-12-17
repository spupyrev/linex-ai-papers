import Q33.PhaseC.Noncross

/-!
# Orientation of a boundary cycle and wedges at its vertices

Let `Z` be a region (an `F₂` face chain) bounded by a simple cycle `B`. Along
the rotation at a vertex, `Z (next c) = Z c.symm`, so `Z` is constant on the
darts between two consecutive boundary darts. Hence

* `Z` contains all darts of `B` or none (`orient_coherent`), and
* at a vertex of `B` with incoming dart `b` and outgoing dart `b'`, if
  `Z b = 1` then the darts of `Z` are `next^k b.symm` for `1 ≤ k ≤ N`, where
  `next^N b.symm = b'` (`wedge_mem`, `wedge_out`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

omit [Fintype V] in
/-- Membership propagates around a vertex: `Z (next c) = Z c.symm`. -/
theorem next_mem_eq {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (c : G.Dart) : Z (R.next c) = Z c.symm := by
  have := hZ c.symm
  rw [R.face_apply, Dart.symm_symm] at this
  exact this

omit [Fintype V] in
theorem next_pow_fst (c : G.Dart) (n : ℕ) : ((R.next ^ n) c).fst = c.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_next, ih]

omit [Fintype V] in
/-- The first time the rotation reaches `c'` from `c`. -/
theorem exists_reach (c c' : G.Dart) (h : c.fst = c'.fst) : ∃ n, (R.next ^ n) c = c' :=
  R.cyclic c c' h

/-- Boundary darts of `Z` at the end of a dart `b` of `B`: the reverse of `b`
and the next dart `b'` of `B`. -/
theorem boundary_at {Z : G.Dart → F2} (B : Bdry G) (hZB : D2 Z = listChain B.L)
    {b b' : G.Dart} (hb : b ∈ B.L) (hb' : b' ∈ B.L) (hcon : b.snd = b'.fst) {c : G.Dart}
    (hc : c.fst = b'.fst) (h : D2 Z c ≠ 0) : c = b' ∨ c = b.symm := by
  rw [hZB] at h
  have hne : b' ≠ b.symm := B.ne_symm_of hb' hb
  have fs : b.symm.fst = b'.fst := hcon
  obtain ⟨e, he, rfl|rfl⟩ := listChain_supp h
  · exact B.cycle_two rfl fs hc (.inl hb') (.inr (by rw [Dart.symm_symm]; exact hb)) (.inl he) hne
  · exact B.cycle_two rfl fs hc (.inl hb') (.inr (by rw [Dart.symm_symm]; exact hb))
      (.inr (by rw [Dart.symm_symm]; exact he)) hne

/-- **Orientation step.** If `Z` contains a dart `b` of its boundary cycle, it
contains the next dart `b'`, and every dart strictly between `b.symm` and
`b'` in the rotation. -/
theorem orient_step {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G)
    (hZB : D2 Z = listChain B.L) {b b' : G.Dart} (hb : b ∈ B.L) (hb' : b' ∈ B.L)
    (hcon : b.snd = b'.fst) (h1 : Z b = 1) :
    ∀ k, 1 ≤ k → k ≤ Nat.find (exists_reach R b.symm b' hcon) →
      Z ((R.next ^ k) b.symm) = 1 := by
  set N := Nat.find (exists_reach R b.symm b' hcon)
  have hN : (R.next ^ N) b.symm = b' := Nat.find_spec (exists_reach R b.symm b' hcon)
  intro k hk1 hkN
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp only [zero_add, pow_one]
      rw [next_mem_eq R hZ, Dart.symm_symm]; exact h1
    · have hc := ih hk (by omega)
      set c := (R.next ^ k) b.symm
      have cf : c.fst = b'.fst := (next_pow_fst R _ k).trans hcon
      -- `c` is not a boundary dart
      have nb' : c ≠ b' := fun e => by
        have := Nat.find_min (exists_reach R b.symm b' hcon) (m := k) (by omega)
        exact this e
      have nbs : c ≠ b.symm := fun e => by
        have hp : (R.next ^ (N - k)) b.symm = b' := by
          conv_lhs => rw [← e]
          rw [← Equiv.Perm.mul_apply, ← pow_add, show N - k + k = N by omega]; exact hN
        exact Nat.find_min (exists_reach R b.symm b' hcon) (m := N - k) (by omega) hp
      have d0 : D2 Z c = 0 := by
        by_contra hne
        rcases boundary_at B hZB hb hb' hcon cf hne with e|e
        · exact nb' e
        · exact nbs e
      have cs : Z c.symm = 1 := by
        change Z c + Z c.symm = 0 at d0
        rw [hc] at d0
        rcases F2_cases (Z c.symm) with q|q
        · rw [q] at d0; exact absurd d0 (by decide)
        · exact q
      rw [pow_succ', Equiv.Perm.mul_apply, next_mem_eq R hZ]
      exact cs

/-- The next dart of the cycle is in `Z` if the current one is. -/
theorem orient_next {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G)
    (hZB : D2 Z = listChain B.L) {b b' : G.Dart} (hb : b ∈ B.L) (hb' : b' ∈ B.L)
    (hcon : b.snd = b'.fst) (h1 : Z b = 1) : Z b' = 1 := by
  have hN : (R.next ^ Nat.find (exists_reach R b.symm b' hcon)) b.symm = b' :=
    Nat.find_spec (exists_reach R b.symm b' hcon)
  have pos : 1 ≤ Nat.find (exists_reach R b.symm b' hcon) := by
    by_contra h0
    push_neg at h0
    have : Nat.find (exists_reach R b.symm b' hcon) = 0 := by omega
    rw [this, pow_zero, Equiv.Perm.one_apply] at hN
    exact B.ne_symm_of hb' hb hN.symm
  have := orient_step R hZ B hZB hb hb' hcon h1 _ pos le_rfl
  rwa [hN] at this

/-- **Orientation coherence.** A region contains every dart of its boundary
cycle as soon as it contains one. -/
theorem orient_coherent {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G)
    (hZB : D2 Z = listChain B.L) {b₀ : G.Dart} (hb₀ : b₀ ∈ B.L) (h1 : Z b₀ = 1) :
    ∀ b ∈ B.L, Z b = 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb₀
  have hm := B.hm
  have idx : ∀ a b (ha : a < B.L.length) (hb : b < B.L.length), a = b → Z (B.L[a]'ha) = Z (B.L[b]'hb) := by
    intro a b ha hb e; subst e; rfl
  have step : ∀ j (hj : j + 1 < B.L.length), Z (B.L[j]'(by omega)) = 1 → Z (B.L[j + 1]'hj) = 1 := by
    intro j hj hz
    apply orient_next R hZ B hZB (List.getElem_mem _) (List.getElem_mem _) _ hz
    have := List.chain'_iff_get.mp B.chain j (by omega)
    simpa using this
  have hne : B.L ≠ [] := by intro h; simp [h] at hm
  have wrap : Z (B.L[B.L.length - 1]'(by omega)) = 1 → Z (B.L[0]'(by omega)) = 1 := by
    intro hz
    apply orient_next R hZ B hZB (List.getElem_mem _) (List.getElem_mem _) _ hz
    have := B.wrap
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at this
    exact this
  have up : ∀ a, ∀ n (h : a + n < B.L.length), Z (B.L[a]'(by omega)) = 1 → Z (B.L[a + n]'h) = 1 := by
    intro a n
    induction n with
    | zero => intro h hz; exact hz
    | succ n ih => intro h hz; exact step (a + n) h (ih (by omega) hz)
  have last : Z (B.L[B.L.length - 1]'(by omega)) = 1 := by
    have := up i (B.L.length - 1 - i) (by omega) h1
    rwa [idx _ _ _ (by omega) (show i + (B.L.length - 1 - i) = B.L.length - 1 by omega)] at this
  have z0 := wrap last
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := up 0 j (by omega) z0
  rwa [idx _ _ _ hj (show 0 + j = j by omega)] at this

/-- The rotation at a vertex returns: some positive power fixes a dart. -/
theorem exists_period (c : G.Dart) : ∃ n, 0 < n ∧ (R.next ^ n) c = c := by
  obtain ⟨n, hn⟩ := R.cyclic (R.next c) c (R.fst_next c)
  exact ⟨n + 1, by omega, by rw [pow_succ, Equiv.Perm.mul_apply]; exact hn⟩

/-- **Wedges.** At the end of a dart `b` of the boundary cycle, with next
dart `b'`, the darts of `Z ∋ b` are exactly `next^k b.symm`, `1 ≤ k ≤ N`. -/
theorem wedge_mem {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G)
    (hZB : D2 Z = listChain B.L) {b b' : G.Dart} (hb : b ∈ B.L) (hb' : b' ∈ B.L)
    (hcon : b.snd = b'.fst) (h1 : Z b = 1) {c : G.Dart} (hc : c.fst = b'.fst) (hZc : Z c = 1) :
    ∃ k, 1 ≤ k ∧ k ≤ Nat.find (exists_reach R b.symm b' hcon) ∧ (R.next ^ k) b.symm = c := by
  set N := Nat.find (exists_reach R b.symm b' hcon)
  have hN : (R.next ^ N) b.symm = b' := Nat.find_spec (exists_reach R b.symm b' hcon)
  have hP := exists_period R b.symm
  set P := Nat.find hP
  have hPpos : 0 < P := (Nat.find_spec hP).1
  have hPfix : (R.next ^ P) b.symm = b.symm := (Nat.find_spec hP).2
  have hc' : b.symm.fst = c.fst := hcon.trans hc.symm
  have hm := exists_reach R b.symm c hc'
  set m := Nat.find hm
  have hmc : (R.next ^ m) b.symm = c := Nat.find_spec hm
  have red : ∀ {k : ℕ} {e : G.Dart}, (R.next ^ k) b.symm = e → P ≤ k →
      (R.next ^ (k - P)) b.symm = e := by
    intro k e hk hle
    rw [← hk, show k = k - P + P by omega, pow_add, Equiv.Perm.mul_apply, hPfix]
    congr 2; omega
  have mP : m < P := by
    by_contra hle; push_neg at hle
    exact Nat.find_min hm (m := m - P) (by omega) (red hmc hle)
  have NP : N < P := by
    by_contra hle; push_neg at hle
    exact Nat.find_min (exists_reach R b.symm b' hcon) (m := N - P) (by omega) (red hN hle)
  have Npos : 1 ≤ N := by
    by_contra h0; push_neg at h0
    have : N = 0 := by omega
    rw [this, pow_zero, Equiv.Perm.one_apply] at hN
    exact B.ne_symm_of hb' hb hN.symm
  have bsym : Z b.symm = 0 := by
    have := congrFun hZB b
    change Z b + Z b.symm = _ at this
    rw [B.chain_one hb, h1] at this
    rcases F2_cases (Z b.symm) with q|q
    · exact q
    · rw [q] at this; exact absurd this (by decide)
  by_cases m0 : m = 0
  · exfalso; rw [m0, pow_zero, Equiv.Perm.one_apply] at hmc; rw [← hmc, bsym] at hZc
    exact absurd hZc (by decide)
  by_cases mN : m ≤ N
  · exact ⟨m, by omega, mN, hmc⟩
  exfalso
  -- the darts after `b'` and before `b.symm` are outside `Z`
  have b'1 : Z b' = 1 := orient_next R hZ B hZB hb hb' hcon h1
  have out : ∀ k, N < k → k < P → Z ((R.next ^ k) b.symm) = 0 := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases (show k = N ∨ N < k by omega) with e|e
      · subst e
        rw [pow_succ', Equiv.Perm.mul_apply, hN, next_mem_eq R hZ]
        have := congrFun hZB b'
        change Z b' + Z b'.symm = _ at this
        rw [B.chain_one hb', b'1] at this
        rcases F2_cases (Z b'.symm) with q|q
        · exact q
        · rw [q] at this; exact absurd this (by decide)
      · have hz := ih e (by omega)
        set c := (R.next ^ k) b.symm
        have cf : c.fst = b'.fst := (next_pow_fst R _ k).trans hcon
        have nb' : c ≠ b' := fun h => by
          have hk : (R.next ^ k) b.symm = b' := h
          -- `N < k < P`: the rotation would return to `b.symm` after `k - N` steps
          have hkN : (R.next ^ (k - N)) b' = b' := by
            conv_lhs => rw [← hN]
            rw [← Equiv.Perm.mul_apply, ← pow_add, show k - N + N = k by omega]; exact hk
          have hfix : (R.next ^ (k - N)) b.symm = b.symm := by
            have e1 : (R.next ^ (k - N)) ((R.next ^ N) b.symm) = (R.next ^ N) b.symm := by rw [hN]; exact hkN
            rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply] at e1
            exact (R.next ^ N).injective e1
          exact Nat.find_min hP (m := k - N) (by omega) ⟨by omega, hfix⟩
        have nbs : c ≠ b.symm := fun h =>
          Nat.find_min hP (m := k) (by omega) ⟨by omega, h⟩
        have d0 : D2 Z c = 0 := by
          by_cases hne : D2 Z c = 0
          · exact hne
          · rcases boundary_at B hZB hb hb' hcon cf hne with e|e
            · exact absurd e nb'
            · exact absurd e nbs
        have cs : Z c.symm = 0 := by
          change Z c + Z c.symm = 0 at d0
          rw [hz, zero_add] at d0; exact d0
        rw [pow_succ', Equiv.Perm.mul_apply, next_mem_eq R hZ]
        exact cs
  rw [← hmc, out m (by omega) mP] at hZc
  exact absurd hZc (by decide)

end Q33.PhaseC
