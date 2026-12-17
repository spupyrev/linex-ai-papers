import Q33.PhaseC.Walk

/-!
# Rotation distances and wedges of excluding regions

`rd c c'` is the number of rotation steps from `c` to `c'` at their common
start vertex. For a region that excludes the darts of its boundary cycle, its
darts at a boundary vertex with incoming dart `b` and outgoing dart `b'` are
exactly the darts closer (in rotation steps) to `b.symm` than `b'` is
(`wedge_iff`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Rotation steps from `c` to `c'`. -/
noncomputable def rd (c c' : G.Dart) : ℕ :=
  if h : c.fst = c'.fst then Nat.find (exists_reach R c c' h) else 0

omit [Fintype V] in
theorem rd_spec {c c' : G.Dart} (h : c.fst = c'.fst) : (R.next ^ rd R c c') c = c' := by
  unfold rd; rw [dif_pos h]; exact Nat.find_spec (exists_reach R c c' h)

omit [Fintype V] in
theorem rd_min {c c' : G.Dart} {k : ℕ} (hk : (R.next ^ k) c = c') : rd R c c' ≤ k := by
  have h : c.fst = c'.fst := by rw [← hk, next_pow_fst]
  unfold rd; rw [dif_pos h]; exact Nat.find_min' _ hk

omit [Fintype V] in
theorem rd_self (c : G.Dart) : rd R c c = 0 :=
  Nat.le_zero.mp (rd_min R (k := 0) rfl)

omit [Fintype V] in
theorem rd_eq_zero {c c' : G.Dart} (h : c.fst = c'.fst) (h0 : rd R c c' = 0) : c = c' := by
  have := rd_spec R h; rw [h0, pow_zero] at this; exact this

omit [Fintype V] in
theorem pow_inj {k : ℕ} {c c' : G.Dart} (h : (R.next ^ k) c = (R.next ^ k) c') : c = c' :=
  (R.next ^ k).injective h

omit [Fintype V] in
/-- Additivity of rotation steps along the rotation. -/
theorem rd_add {c c' c'' : G.Dart} (h1 : c.fst = c'.fst) (h2 : c'.fst = c''.fst)
    (hle : rd R c c' ≤ rd R c c'') : rd R c c'' = rd R c c' + rd R c' c'' := by
  set m := rd R c c'
  set n := rd R c c''
  have hm := rd_spec R h1
  have hn := rd_spec R (h1.trans h2)
  have e : (R.next ^ (n - m)) c' = c'' := by
    rw [← hm, ← Equiv.Perm.mul_apply, ← pow_add, show n - m + m = n by omega]; exact hn
  have le := rd_min R e
  suffices ge : n - m ≤ rd R c' c'' by omega
  by_contra hlt
  push_neg at hlt
  have := rd_spec R h2
  have e2 : (R.next ^ (rd R c' c'' + m)) c = c'' := by
    rw [pow_add, Equiv.Perm.mul_apply, hm, this]
  have := rd_min R e2
  omega

omit [Fintype V] in
/-- Darts with the same distance to a dart coincide. -/
theorem rd_inj {c₁ c₂ c' : G.Dart} (h1 : c₁.fst = c'.fst) (h2 : c₂.fst = c'.fst)
    (e : rd R c₁ c' = rd R c₂ c') : c₁ = c₂ := by
  have a := rd_spec R h1
  have b := rd_spec R h2
  rw [e] at a
  exact pow_inj R (a.trans b.symm)

omit [Fintype V] in
theorem rd_pow {c c' : G.Dart} {k : ℕ} (hk : (R.next ^ k) c = c') (hmin : ∀ j < k, (R.next ^ j) c ≠ c') :
    rd R c c' = k := by
  have h : c.fst = c'.fst := by rw [← hk, next_pow_fst]
  have := rd_min R hk
  by_contra hne
  exact hmin _ (by omega) (rd_spec R h)


/-- The period of the rotation at the start of a dart. -/
noncomputable def per (o : G.Dart) : ℕ := Nat.find (exists_period R o)

theorem per_pos (o : G.Dart) : 0 < per R o := (Nat.find_spec (exists_period R o)).1

theorem per_fix (o : G.Dart) : (R.next ^ per R o) o = o := (Nat.find_spec (exists_period R o)).2

theorem per_le {o : G.Dart} {n : ℕ} (hn : 0 < n) (h : (R.next ^ n) o = o) : per R o ≤ n :=
  Nat.find_min' (exists_period R o) ⟨hn, h⟩

theorem rd_lt_per (o c : G.Dart) : rd R o c < per R o := by
  by_cases h : o.fst = c.fst
  · by_contra hge
    push_neg at hge
    have e : (R.next ^ (rd R o c - per R o)) o = c := by
      have := rd_spec R h
      have sp : rd R o c = rd R o c - per R o + per R o := by omega
      calc (R.next ^ (rd R o c - per R o)) o = (R.next ^ (rd R o c - per R o)) ((R.next ^ per R o) o) := by
            rw [per_fix]
        _ = (R.next ^ rd R o c) o := by rw [← Equiv.Perm.mul_apply, ← pow_add, ← sp]
        _ = c := this
    have := rd_min R e
    have := per_pos R o
    omega
  · unfold rd; rw [dif_neg h]; exact per_pos R o

/-- **Arcs of the rotation.** `c` lies strictly after `o` and at most at `ι`
going around from `o` iff it is closer to `ι` than `o` is. -/
theorem arc_iff {o ι c : G.Dart} (h1 : o.fst = c.fst) (h2 : c.fst = ι.fst) :
    rd R c ι < rd R o ι ↔ (rd R o c ≠ 0 ∧ rd R o c ≤ rd R o ι) := by
  constructor
  · intro hlt
    have k0 : rd R o c ≠ 0 := by
      intro h0
      have := rd_eq_zero R h1 h0
      rw [this] at hlt; exact lt_irrefl _ hlt
    refine ⟨k0, ?_⟩
    by_contra hgt
    push_neg at hgt
    set k := rd R o c
    set m := rd R c ι
    set N := rd R o ι
    have ek := rd_spec R h1
    have em := rd_spec R h2
    have eN := rd_spec R (h1.trans h2)
    have ekm : (R.next ^ (k + m)) o = ι := by rw [add_comm, pow_add, Equiv.Perm.mul_apply, ek, em]
    have back : (R.next ^ (k + m - N)) o = o := by
      apply pow_inj R (k := N)
      rw [← Equiv.Perm.mul_apply, ← pow_add, show N + (k + m - N) = k + m by omega, ekm, eN]
    have := per_le R (by omega) back
    have := rd_lt_per R o c
    omega
  · rintro ⟨k0, kN⟩
    have := rd_add R h1 h2 kN
    omega


theorem pow_eq_of_lt {o : G.Dart} {a b : ℕ} (ha : a < per R o) (hb : b < per R o)
    (h : (R.next ^ a) o = (R.next ^ b) o) : a = b := by
  rcases lt_trichotomy a b with hab|rfl|hab
  · exfalso
    have : (R.next ^ (b - a)) o = o := by
      apply pow_inj R (k := a)
      rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]; exact h.symm
    have := per_le R (by omega) this; omega
  · rfl
  · exfalso
    have : (R.next ^ (a - b)) o = o := by
      apply pow_inj R (k := b)
      rw [← Equiv.Perm.mul_apply, ← pow_add, show b + (a - b) = a by omega]; exact h
    have := per_le R (by omega) this; omega

theorem rd_pow_of_lt {o : G.Dart} {k : ℕ} (hk : k < per R o) : rd R o ((R.next ^ k) o) = k := by
  have h : o.fst = ((R.next ^ k) o).fst := by rw [next_pow_fst]
  exact pow_eq_of_lt R (rd_lt_per R _ _) hk (rd_spec R h)

/-- **Sub-wedges.** A wedge `E` inside a wedge `D` at the same vertex is an
interval of the distances to the end `ι` of `D`. -/
theorem sub_wedge {o ι o' ι' : G.Dart} {D E : G.Dart → Prop}
    (f1 : o.fst = ι.fst) (f2 : o'.fst = o.fst) (f3 : ι'.fst = o.fst)
    (hD : ∀ c, c.fst = o.fst → (D c ↔ rd R c ι < rd R o ι))
    (hE : ∀ c, c.fst = o.fst → (E c ↔ rd R c ι' < rd R o' ι'))
    (sub : ∀ c, c.fst = o.fst → E c → D c) (ho' : o' = o ∨ D o') :
    ∀ c, c.fst = o.fst → (E c ↔ D c ∧ rd R ι' ι ≤ rd R c ι ∧ rd R c ι < rd R o' ι) := by
  set N := rd R o ι
  -- positions from `o`
  have Dpos : ∀ c, c.fst = o.fst → (D c ↔ rd R o c ≠ 0 ∧ rd R o c ≤ N) := by
    intro c hc; rw [hD c hc]; exact arc_iff R hc.symm (hc.trans f1)
  have Epos : ∀ c, c.fst = o.fst → (E c ↔ rd R o' c ≠ 0 ∧ rd R o' c ≤ rd R o' ι') := by
    intro c hc; rw [hE c hc]; exact arc_iff R (f2.trans hc.symm) (hc.trans f3.symm)
  set p₀ := rd R o o'
  set M := rd R o' ι'
  have hp₀ : p₀ ≤ N := by
    rcases ho' with h|h
    · have : p₀ = 0 := by show rd R o o' = 0; rw [h, rd_self]
      omega
    · exact ((Dpos o' f2).mp h).2
  have Np : N < per R o := rd_lt_per R o ι
  have eo' : (R.next ^ p₀) o = o' := rd_spec R f2.symm
  -- the arc of `E` does not pass `o`
  have nowrap : p₀ + M < per R o := by
    by_contra hge
    push_neg at hge
    have hp : p₀ < per R o := rd_lt_per R o o'
    set k := per R o - p₀
    have ek : (R.next ^ k) o' = o := by
      rw [← eo', ← Equiv.Perm.mul_apply, ← pow_add, show k + p₀ = per R o by omega, per_fix]
    have k1 : rd R o' o ≤ k := rd_min R ek
    have k0 : rd R o' o ≠ 0 := by
      intro h0
      have eq := rd_eq_zero R f2 h0
      have hp0 : p₀ = 0 := by show rd R o o' = 0; rw [eq, rd_self]
      have hM : M < per R o := by show rd R o' ι' < per R o; rw [← eq]; exact rd_lt_per R o' ι'
      omega
    have hEo : E o := (Epos o rfl).mpr ⟨k0, by omega⟩
    have := (Dpos o rfl).mp (sub o rfl hEo)
    exact this.1 (rd_self R o)
  -- positions of the darts of `E`
  have posE : ∀ c, c.fst = o.fst → E c → rd R o c = p₀ + rd R o' c := by
    intro c hc hEc
    have q := (Epos c hc).mp hEc
    have e : (R.next ^ (p₀ + rd R o' c)) o = c := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, eo', rd_spec R (f2.trans hc.symm)]
    exact pow_eq_of_lt R (rd_lt_per R o c) (by omega) ((rd_spec R hc.symm).trans e.symm)
  have hι'E : E ι' ∨ o' = ι' := by
    by_cases h : o' = ι'
    · exact .inr h
    · left; rw [hE ι' f3, rd_self]
      exact Nat.pos_of_ne_zero (fun h0 => h (rd_eq_zero R (f2.trans f3.symm) h0))
  have pι' : rd R o ι' = p₀ + M := by
    have e : (R.next ^ (p₀ + M)) o = ι' := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, eo', rd_spec R (f2.trans f3.symm)]
    exact pow_eq_of_lt R (rd_lt_per R o ι') nowrap ((rd_spec R f3.symm).trans e.symm)
  have pMN : p₀ + M ≤ N := by
    rcases hι'E with h|h
    · have := ((Dpos ι' f3).mp (sub ι' f3 h)).2; omega
    · have : M = 0 := by rw [show M = rd R o' ι' by rfl, ← h, rd_self]
      omega
  -- distances to `ι` from positions
  have dist : ∀ c, c.fst = o.fst → rd R o c ≤ N → rd R c ι = N - rd R o c := by
    intro c hc hle
    have := rd_add R hc.symm (hc.trans f1) hle
    omega
  intro c hc
  constructor
  · intro hEc
    have hDc := sub c hc hEc
    have pc := posE c hc hEc
    have q := (Epos c hc).mp hEc
    have pcN := ((Dpos c hc).mp hDc).2
    rw [dist c hc pcN, dist ι' f3 (by omega), dist o' f2 hp₀, pc, pι']
    refine ⟨hDc, ?_, ?_⟩ <;> omega
  · rintro ⟨hDc, lo, hi⟩
    have pc := (Dpos c hc).mp hDc
    have d1 := dist c hc pc.2
    have d2 := dist ι' f3 (by omega)
    have d3 := dist o' f2 hp₀
    rw [pι'] at d2
    have c1 : rd R o c ≤ p₀ + M := by omega
    have c2 : p₀ < rd R o c := by omega
    have e : (R.next ^ (rd R o c - p₀)) o' = c := by
      rw [← eo', ← Equiv.Perm.mul_apply, ← pow_add, show rd R o c - p₀ + p₀ = rd R o c by omega,
        rd_spec R hc.symm]
    have r1 := rd_min R e
    have r0 : rd R o' c ≠ 0 := by
      intro h0
      have eq := rd_eq_zero R (f2.trans hc.symm) h0
      have : rd R o c = p₀ := by show rd R o c = rd R o o'; rw [eq]
      omega
    have : rd R o' c ≤ M := by omega
    exact (Epos c hc).mpr ⟨r0, this⟩

/-- The reversed boundary cycle. -/
def Bdry.rev (B : Bdry G) : Bdry G where
  L := revWalk B.L
  m := B.m
  hm := by simp [revWalk, B.hm]
  chain := revWalk_chain B.chain
  wrap := by
    have hne : B.L ≠ [] := by intro h; have := B.hm; simp [h] at this
    simp only [revWalk, List.getLast_map, List.head_map, List.getLast_reverse, List.head_reverse,
      Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
    exact B.wrap.symm
  nd := by
    rw [revWalk_fsts]
    exact (List.nodup_reverse).mpr (B.snds_nodup)

theorem Bdry.rev_L (B : Bdry G) : B.rev.L = revWalk B.L := rfl

/-- **Wedges of excluding regions.** -/
theorem wedge_iff {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G) (hZB : D2 Z = listChain B.L)
    (hx : ∀ b ∈ B.L, Z b = 0) {b b' : G.Dart} (hb : b ∈ B.L) (hb' : b' ∈ B.L) (hcon : b.snd = b'.fst)
    {c : G.Dart} (hc : c.fst = b'.fst) :
    Z c = 1 ↔ rd R c b.symm < rd R b' b.symm := by
  -- the reversed cycle
  have hZB' : D2 Z = listChain B.rev.L := by rw [Bdry.rev_L, listChain_rev]; exact hZB
  have mem_rev : ∀ {e : G.Dart}, e ∈ B.L → e.symm ∈ B.rev.L := by
    intro e he; simp only [Bdry.rev_L, revWalk, List.mem_map, List.mem_reverse]; exact ⟨e, he, rfl⟩
  have one : ∀ {e : G.Dart}, e ∈ B.L → Z e.symm = 1 := by
    intro e he
    have := congrFun hZB e
    rw [B.chain_one he] at this
    change Z e + Z e.symm = 1 at this
    rw [hx e he, zero_add] at this; exact this
  have hcon' : b'.symm.snd = b.symm.fst := by simpa using hcon.symm
  have z1 : Z b'.symm = 1 := one hb'
  have fs : b'.fst = b.symm.fst := by simpa using hcon.symm
  set N := Nat.find (exists_reach R b'.symm.symm b.symm hcon')
  have hN : (R.next ^ N) b' = b.symm := by
    have := Nat.find_spec (exists_reach R b'.symm.symm b.symm hcon'); simpa using this
  have rdN : rd R b' b.symm = N := by
    apply le_antisymm (rd_min R hN)
    have := rd_spec R fs
    have := Nat.find_min' (exists_reach R b'.symm.symm b.symm hcon') (m := rd R b' b.symm) (by simpa using this)
    exact this
  rw [rdN]
  have fc : c.fst = b.symm.fst := hc.trans fs
  constructor
  · intro hZc
    obtain ⟨k, k1, kN, hk⟩ := wedge_mem R hZ B.rev hZB' (mem_rev hb') (mem_rev hb) hcon' z1
      (c := c) (by simpa using fc) hZc
    simp only [Dart.symm_symm] at hk
    have r1 : rd R b' c ≤ k := rd_min R hk
    have r0 : rd R b' c ≠ 0 := by
      intro h0
      have := rd_eq_zero R (hc.symm) h0
      rw [← this, hx b' hb'] at hZc; exact absurd hZc (by decide)
    have add := rd_add R (c := b') (c' := c) (c'' := b.symm) hc.symm fc (by rw [rdN]; omega)
    rw [rdN] at add
    omega
  · intro hlt
    set m := rd R c b.symm
    have hm := rd_spec R fc
    have e : (R.next ^ (N - m)) b' = c := by
      apply pow_inj R (k := m)
      rw [← Equiv.Perm.mul_apply, ← pow_add, show m + (N - m) = N by omega, hN, hm]
    have := orient_step R hZ B.rev hZB' (mem_rev hb') (mem_rev hb) hcon' z1 (N - m) (by omega) (by omega)
    simp only [Dart.symm_symm] at this
    rw [e] at this; exact this

end Q33.PhaseC
