import Q33.PhaseC.Block

/-!
# Pieces of a tripod on nested boundaries

For a closed list of darts (a boundary cycle), positions are read modulo its
length. If the vertices of a tripod on a cycle form one interval of chord
positions and an arc of the cycle avoids some other vertex, the tripod
vertices on the arc again form one interval, unless the arc and the tripod
interval together cover the cycle (`arc_inter`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}

section Cyc
variable {L : List G.Dart} (cl : Closed L)

/-- The vertex at cyclic position `i`. -/
def cvtx (L : List G.Dart) (hne : L ≠ []) (i : ℕ) : V :=
  (L[i % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).fst

theorem succ_mod (n i : ℕ) (hn : 0 < n) : (i + 1) % n = if i % n + 1 < n then i % n + 1 else 0 := by
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 n with h1|h1
  · rw [Nat.mod_eq_of_lt h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : i % n + 1 = n := by have := Nat.mod_lt i hn; omega
      rw [this, Nat.mod_self]
  · have : n = 1 := by omega
    subst this; simp [Nat.mod_one]

include cl in
theorem cvtx_succ (i : ℕ) :
    (L[i % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil cl.1))).snd = cvtx L cl.1 (i + 1) := by
  obtain ⟨hne, ch, wr, -⟩ := cl
  have hn := List.length_pos_of_ne_nil hne
  unfold cvtx
  have sm := succ_mod L.length i hn
  by_cases h : i % L.length + 1 < L.length
  · rw [if_pos h] at sm
    have := List.chain'_iff_get.mp ch (i % L.length) (by omega)
    simp only [List.get_eq_getElem] at this
    rw [this]; simp only [sm]
  · rw [if_neg h] at sm
    have hlast : i % L.length = L.length - 1 := by have := Nat.mod_lt i hn; omega
    have e1 : L[i % L.length]'(Nat.mod_lt _ hn) = L.getLast hne := by
      rw [List.getLast_eq_getElem]; simp only [hlast]
    rw [e1]
    calc (L.getLast hne).snd = (L.head hne).fst := wr
      _ = (L[0]'hn).fst := by simp [List.head_eq_getElem]
      _ = _ := by simp only [sm]

include cl in
theorem cvtx_mem (i : ℕ) : cvtx L cl.1 i ∈ L.map fun e => e.fst :=
  List.mem_map_of_mem (List.getElem_mem _)

include cl in
theorem cvtx_of_mem {v : V} (hv : v ∈ L.map fun e => e.fst) : ∃ i < L.length, cvtx L cl.1 i = v := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ⟨i, hi, by unfold cvtx; simp only [Nat.mod_eq_of_lt hi]⟩

include cl in
theorem cvtx_inj {i i' : ℕ} (h : cvtx L cl.1 i = cvtx L cl.1 i') : i % L.length = i' % L.length := by
  have nd := cl.2.2.2
  unfold cvtx at h
  have hn := List.length_pos_of_ne_nil cl.1
  have := (List.Nodup.getElem_inj_iff nd (i := i % L.length) (j := i' % L.length)
    (hi := by simp; exact Nat.mod_lt _ hn) (hj := by simp; exact Nat.mod_lt _ hn)).mp (by simpa using h)
  exact this

include cl in
/-- The dart of the cycle leaving a position. -/
theorem out_eq {b : G.Dart} (hb : b ∈ L) {i : ℕ} (h : b.fst = cvtx L cl.1 i) :
    b = L[i % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil cl.1)) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  have nd := cl.2.2.2
  unfold cvtx at h
  have := (List.Nodup.getElem_inj_iff nd (i := k) (j := i % L.length) (hi := by simpa using hk)
    (hj := by simp; exact Nat.mod_lt _ (List.length_pos_of_ne_nil cl.1))).mp (by simpa using h)
  simp only [this]

end Cyc

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}

section Arc
variable {L : List G.Dart} (cl : Closed L)

theorem cvtx_congr {i j : ℕ} (h : i % L.length = j % L.length) : cvtx L cl.1 i = cvtx L cl.1 j := by
  unfold cvtx; simp only [h]

include cl in
/-- Positions along a chain of cycle darts. -/
theorem chain_pos {A : List G.Dart} (hA : A ≠ []) (sub : ∀ b ∈ A, b ∈ L)
    (chA : A.Chain' fun a b : G.Dart => a.snd = b.fst) {q : ℕ} (hq : cvtx L cl.1 q = (A.head hA).fst) :
    ∀ u (hu : u < A.length), A[u] = L[(q + u) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil cl.1)) := by
  intro u
  induction u with
  | zero =>
    intro hu
    apply out_eq cl (sub _ (List.getElem_mem _))
    rw [Nat.add_zero, hq, List.head_eq_getElem]
  | succ u ih =>
    intro hu
    have hprev := ih (by omega)
    apply out_eq cl (sub _ (List.getElem_mem _))
    have c := List.chain'_iff_get.mp chA u (by omega)
    simp only [List.get_eq_getElem] at c
    rw [← c, hprev, cvtx_succ cl, add_assoc]

end Arc

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}

theorem cvtx_add_len {L : List G.Dart} (cl : Closed L) (x : ℕ) : cvtx L cl.1 (x + L.length) = cvtx L cl.1 x :=
  cvtx_congr cl (by rw [Nat.add_mod_right])

/-- Offsets from a base position `p` are determined by their vertex. -/
theorem cvtx_off_inj {L : List G.Dart} (cl : Closed L) {p t t' : ℕ} (hp : p < L.length) (ht : t < L.length)
    (ht' : t' < L.length) (h : cvtx L cl.1 (p + t) = cvtx L cl.1 (p + t')) : t = t' := by
  have := cvtx_inj cl h
  set n := L.length
  rcases Nat.lt_or_ge (p + t) n with a1|a1 <;> rcases Nat.lt_or_ge (p + t') n with a2|a2
  · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at this; omega
  · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_sub_mod a2, Nat.mod_eq_of_lt (by omega)] at this; omega
  · rw [Nat.mod_eq_sub_mod a1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt a2] at this; omega
  · rw [Nat.mod_eq_sub_mod a1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod a2,
      Nat.mod_eq_of_lt (by omega)] at this; omega

/-- Every vertex of the cycle is at an offset from `p`. -/
theorem cvtx_off {L : List G.Dart} (cl : Closed L) {p : ℕ} (hp : p < L.length) {v : V}
    (hv : v ∈ L.map fun e => e.fst) : ∃ t < L.length, cvtx L cl.1 (p + t) = v := by
  obtain ⟨i, hi, rfl⟩ := cvtx_of_mem cl hv
  by_cases h : p ≤ i
  · exact ⟨i - p, by omega, by rw [show p + (i - p) = i by omega]⟩
  · refine ⟨i + L.length - p, by omega, ?_⟩
    rw [show p + (i + L.length - p) = i + L.length by omega, cvtx_add_len cl]

/-- **Arcs meet tripod intervals in intervals.** -/
theorem arc_inter {L : List G.Dart} (cl : Closed L) (X : V → Prop) (xs : ℕ → V) {lo hi : ℕ} (hlh : lo ≤ hi)
    (hxs : ∀ i, lo ≤ i → i ≤ hi → X (xs i))
    (hinj : ∀ i i', lo ≤ i → i ≤ hi → lo ≤ i' → i' ≤ hi → xs i = xs i' → i = i')
    (hC : ∀ i, lo ≤ i → i < hi → ∃ b ∈ L, b.fst = xs i ∧ b.snd = xs (i + 1))
    (hX : ∀ v ∈ L.map (fun e => e.fst), X v → ∃ i, lo ≤ i ∧ i ≤ hi ∧ xs i = v)
    (hlo : xs lo ∈ L.map fun e => e.fst)
    {A : List G.Dart} (hA : A ≠ []) (sub : ∀ b ∈ A, b ∈ L)
    (chA : A.Chain' fun a b : G.Dart => a.snd = b.fst)
    (ndW : (A.map (fun e => e.fst) ++ [(A.getLast hA).snd]).Nodup)
    {h3 : V} (h3L : h3 ∈ L.map fun e => e.fst) (h3W : h3 ∉ A.map (fun e => e.fst) ++ [(A.getLast hA).snd])
    (mono : X h3 → X (A.head hA).fst → X (A.getLast hA).snd → ∀ v ∈ L.map (fun e => e.fst), X v)
    (nonmono : ∃ v ∈ L.map (fun e => e.fst), ¬ X v) :
    (∀ i, lo ≤ i → i ≤ hi → xs i ∉ A.map (fun e => e.fst) ++ [(A.getLast hA).snd]) ∨
    ∃ lo' hi', lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧
      (∀ i, lo ≤ i → i ≤ hi → (xs i ∈ A.map (fun e => e.fst) ++ [(A.getLast hA).snd] ↔ lo' ≤ i ∧ i ≤ hi')) ∧
      (∀ i, lo' ≤ i → i < hi' → ∃ b ∈ A, b.fst = xs i ∧ b.snd = xs (i + 1)) := by
  set n := L.length
  have hn : 0 < n := List.length_pos_of_ne_nil cl.1
  obtain ⟨p, hp, ep⟩ := cvtx_of_mem cl hlo
  have P1 : ∀ t, t ≤ hi - lo → cvtx L cl.1 (p + t) = xs (lo + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using ep
    | succ t ih =>
      intro ht
      have e := ih (by omega)
      obtain ⟨b, hb, b1, b2⟩ := hC (lo + t) (by omega) (by omega)
      have := out_eq cl hb (i := p + t) (by rw [b1, e])
      rw [← add_assoc, ← cvtx_succ cl, ← this, b2, add_assoc]
  have hlt : hi - lo < n := by
    by_contra hge; push_neg at hge
    have e2 := P1 n hge
    rw [add_comm p n, add_comm n p, cvtx_add_len cl, ep] at e2
    have := hinj _ _ (by omega) (by omega) (by omega) (by omega) e2
    omega
  have P2 : ∀ t, hi - lo < t → t < n → ¬ X (cvtx L cl.1 (p + t)) := by
    intro t h1 h2 hX'
    obtain ⟨i, i1, i2, ei⟩ := hX _ (cvtx_mem cl _) hX'
    have := P1 (i - lo) (by omega)
    rw [show lo + (i - lo) = i by omega, ei] at this
    have := cvtx_off_inj cl hp h2 (by omega) this.symm
    omega
  -- the arc, at offset `a`
  obtain ⟨a, ha, eq⟩ := cvtx_off cl hp (v := (A.head hA).fst)
    (List.mem_map_of_mem (sub _ (List.head_mem hA)))
  have posA := chain_pos cl hA sub chA eq
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hA
  have W : ∀ u (hu : u ≤ A.length), (A.map (fun e => e.fst) ++ [(A.getLast hA).snd])[u]'(by
      rw [List.length_append, List.length_map, List.length_singleton]; omega) =
      cvtx L cl.1 (p + a + u) := by
    intro u hu
    rcases Nat.lt_or_ge u A.length with h|h
    · rw [List.getElem_append_left (by simpa using h)]
      simp only [List.getElem_map]; rw [posA u h]; rfl
    · have hu' : u = A.length := by omega
      simp only [hu']
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, Nat.sub_self, List.getElem_singleton]
      rw [List.getLast_eq_getElem, posA _ (by omega), cvtx_succ cl]
      congr 1; omega
  have memW : ∀ v, v ∈ A.map (fun e => e.fst) ++ [(A.getLast hA).snd] ↔ ∃ u ≤ A.length, cvtx L cl.1 (p + a + u) = v := by
    intro v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
      simp at hu
      exact ⟨u, by omega, (W u (by omega)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← W u hu]; exact List.getElem_mem _
  have hlenn : A.length < n := by
    rcases Nat.lt_or_ge A.length n with hlt'|hge
    · exact hlt'
    exfalso
    have e1 := W 0 (by omega)
    have e2 := W n (by omega)
    rw [show p + a + n = p + a + 0 + n by omega, cvtx_add_len cl, ← e1] at e2
    have := (List.Nodup.getElem_inj_iff ndW).mp e2.symm
    omega
  -- reduced offsets along the arc
  have red : ∀ u, u ≤ A.length → cvtx L cl.1 (p + a + u) =
      cvtx L cl.1 (p + (if a + u < n then a + u else a + u - n)) := by
    intro u hu
    split_ifs with h
    · rw [add_assoc]
    · rw [show p + a + u = p + (a + u - n) + n by omega, cvtx_add_len cl]
  have onW : ∀ i, lo ≤ i → i ≤ hi → (xs i ∈ A.map (fun e => e.fst) ++ [(A.getLast hA).snd] ↔
      ∃ u ≤ A.length, (if a + u < n then a + u else a + u - n) = i - lo) := by
    intro i h1 h2
    rw [memW]
    have ei := P1 (i - lo) (by omega)
    rw [show lo + (i - lo) = i by omega] at ei
    constructor
    · rintro ⟨u, hu, e⟩
      refine ⟨u, hu, ?_⟩
      rw [red u hu, ← ei] at e
      exact cvtx_off_inj cl hp (by split_ifs <;> omega) (by omega) e
    · rintro ⟨u, hu, e⟩
      exact ⟨u, hu, by rw [red u hu, e, ei]⟩
  have darts : ∀ i u, lo ≤ i → i < hi → u < A.length → (if a + u < n then a + u else a + u - n) = i - lo →
      ∃ b ∈ A, b.fst = xs i ∧ b.snd = xs (i + 1) := by
    intro i u h1 h2 hu e
    refine ⟨A[u], List.getElem_mem _, ?_, ?_⟩
    · rw [posA u hu]
      change cvtx L cl.1 (p + a + u) = _
      rw [red u hu.le, e, P1 _ (by omega), show lo + (i - lo) = i by omega]
    · have e2 := (onW (i + 1) (by omega) (by omega)).mpr
      have e1 := P1 (i + 1 - lo) (by omega)
      rw [show lo + (i + 1 - lo) = i + 1 by omega] at e1
      rw [posA u hu, cvtx_succ cl, show p + a + u + 1 = p + a + (u + 1) by omega, red (u + 1) hu, ← e1]
      congr 1
      split_ifs at e ⊢ with c1 c2 c2 <;> omega
  by_cases C1 : a + A.length < n
  · by_cases C1a : hi - lo < a
    · left
      intro i h1 h2 hm
      obtain ⟨u, hu, e⟩ := (onW i h1 h2).mp hm
      rw [if_pos (by omega)] at e; omega
    · right
      refine ⟨lo + a, lo + min (a + A.length) (hi - lo), by omega, by omega, by omega, ?_, ?_⟩
      · intro i h1 h2
        rw [onW i h1 h2]
        constructor
        · rintro ⟨u, hu, e⟩; rw [if_pos (by omega)] at e; omega
        · rintro ⟨i1, i2⟩; exact ⟨i - lo - a, by omega, by rw [if_pos (by omega)]; omega⟩
      · intro i h1 h2
        exact darts i (i - lo - a) (by omega) (by omega) (by omega) (by rw [if_pos (by omega)]; omega)
  · push_neg at C1
    by_cases C2 : hi - lo < a
    · right
      refine ⟨lo, lo + min (a + A.length - n) (hi - lo), le_rfl, by omega, by omega, ?_, ?_⟩
      · intro i h1 h2
        rw [onW i h1 h2]
        constructor
        · rintro ⟨u, hu, e⟩
          split_ifs at e with h <;> omega
        · rintro ⟨i1, i2⟩
          exact ⟨i - lo + n - a, by omega, by rw [if_neg (by omega)]; omega⟩
      · intro i h1 h2
        exact darts i (i - lo + n - a) (by omega) (by omega) (by omega) (by rw [if_neg (by omega)]; omega)
    · exfalso
      push_neg at C2
      obtain ⟨t3, ht3, e3⟩ := cvtx_off cl hp h3L
      have nW : ∀ u ≤ A.length, (if a + u < n then a + u else a + u - n) ≠ t3 := by
        intro u hu e
        apply h3W
        rw [memW, ← e3]
        exact ⟨u, hu, by rw [red u hu, e]⟩
      have t3a : t3 < a := by
        rcases Nat.lt_or_ge t3 a with h|h
        · exact h
        · exact absurd (by rw [if_pos (by omega)]; omega) (nW (t3 - a) (by omega))
      have t3b : a + A.length - n < t3 := by
        rcases Nat.lt_or_ge (a + A.length - n) t3 with h|h
        · exact h
        · exact absurd (by rw [if_neg (by omega)]; omega) (nW (t3 + n - a) (by omega))
      have X3 : X h3 := by rw [← e3, P1 t3 (by omega)]; exact hxs _ (by omega) (by omega)
      have Xa : X (A.head hA).fst := by
        rw [← eq, P1 a C2]; exact hxs _ (by omega) (by omega)
      have Xf : X (A.getLast hA).snd := by
        have e := W A.length le_rfl
        simp only [List.getElem_append_right (by simp : (A.map (fun e => e.fst)).length ≤ A.length),
          List.length_map, Nat.sub_self, List.getElem_singleton] at e
        rw [e, red A.length le_rfl, if_neg (by omega), P1 _ (by omega)]
        exact hxs _ (by omega) (by omega)
      obtain ⟨v, hv, nv⟩ := nonmono
      exact nv (mono X3 Xa Xf v hv)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}

theorem closed_eq_fst {L : List G.Dart} (cl : Closed L) {a b : G.Dart} (ha : a ∈ L) (hb : b ∈ L)
    (h : a.fst = b.fst) : a = b :=
  List.inj_on_of_nodup_map cl.2.2.2 ha hb h

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **Tripod intervals pass to children.** -/
theorem ts_child (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch))
    (X : V → Prop) (xs : ℕ → V) {lo hi : ℕ} (hlh : lo ≤ hi)
    (hxs : ∀ i, lo ≤ i → i ≤ hi → X (xs i))
    (hinj : ∀ i i', lo ≤ i → i ≤ hi → lo ≤ i' → i' ≤ hi → xs i = xs i' → i = i')
    (hC : ∀ i, lo ≤ i → i < hi → ∃ b ∈ (DTree.node s P d ch).bdry, b.fst = xs i ∧ b.snd = xs (i + 1))
    (hX : ∀ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), X v → ∃ i, lo ≤ i ∧ i ≤ hi ∧ xs i = v)
    (hlo : xs lo ∈ (DTree.node s P d ch).bdry.map fun e => e.fst)
    (hseg : ∀ i : Fin 3, ∀ e ∈ P i, ∀ e' ∈ P i, X e.fst → X e'.fst)
    (htrip : ∀ c, ∀ e ∈ (ch c).seg 2, ¬ X e.fst)
    (nonmono : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ X v) (c : Fin 3) :
    (∀ v ∈ (ch c).bdry.map (fun e => e.fst), ¬ X v) ∨
    ∃ lo' hi', lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧
      (∀ i, lo' ≤ i → i < hi' → ∃ b ∈ (ch c).bdry, b ∈ (DTree.node s P d ch).bdry ∧
        b.fst = xs i ∧ b.snd = xs (i + 1)) ∧
      (∀ v ∈ (ch c).bdry.map (fun e => e.fst), X v → ∃ i, lo' ≤ i ∧ i ≤ hi' ∧ xs i = v) ∧
      xs lo' ∈ (ch c).bdry.map fun e => e.fst := by
  obtain ⟨hrs, A₀, B₀, C₀, k, Y₁, k₀, eR, -, -, -, hin, -, hrun, hk, hs1, hs2, hP, hhead, clc⟩ :=
    node_cyc R hr0 hpar d_out tri3 g hx
  set L := (DTree.node s P d ch).bdry
  obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g ⟨_, (node_parts R hr0 hpar d_out g).2.2.2 d
    (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩
  have cl : Closed L := by
    have e' : B.L = L := eB
    rw [← e']; exact ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩
  have runL : ∀ k' : Fin 3, ∀ e ∈ ![A₀, B₀, C₀] k', e ∈ L := by
    intro k' e he
    rw [eR]
    fin_cases k'
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he
  have ofL : ∀ e ∈ L, ∃ k' : Fin 3, e ∈ ![A₀, B₀, C₀] k' := by
    intro e he
    rw [eR] at he
    simp only [List.mem_append] at he
    rcases he with (h|h)|h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have run_disj : ∀ k₁ k₂ : Fin 3, ∀ e, e ∈ ![A₀, B₀, C₀] k₁ → e ∈ ![A₀, B₀, C₀] k₂ → k₁ = k₂ := by
    have nd := cl.2.2.2
    rw [eR, List.map_append, List.map_append, List.nodup_append, List.nodup_append] at nd
    obtain ⟨⟨-, -, d01⟩, -, d2⟩ := nd
    intro k₁ k₂ e h1 h2
    have m1 := List.mem_map_of_mem (f := fun e : G.Dart => e.fst) h1
    have m2 := List.mem_map_of_mem (f := fun e : G.Dart => e.fst) h2
    fin_cases k₁ <;> fin_cases k₂
    all_goals first
      | rfl
      | (exfalso; simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.reduceFinMk] at m1 m2
         first
          | exact d01 m1 m2
          | exact d01 m2 m1
          | exact d2 (List.mem_append_left _ m1) m2
          | exact d2 (List.mem_append_left _ m2) m1
          | exact d2 (List.mem_append_right _ m1) m2
          | exact d2 (List.mem_append_right _ m2) m1)
  have kc1 : k (c - 1) = k c + 1 := by have := hk (c - 1); simp at this; rw [← this]
  have kc2 : k (c + 1) = k c - 1 := by have := hk c; rw [← this]; ring
  have n1 : ∀ q : Fin 3, q - 1 ≠ q := by decide
  have n2 : ∀ q : Fin 3, q - 1 ≠ q + 1 := by decide
  -- the arc of child `c`
  set A := (ch c).seg 0 ++ Y₁ c
  have hA : A ≠ [] := by simp [A, hP c]
  have seg0L : ∀ c', ∀ e ∈ (ch c').seg 0, e ∈ ![A₀, B₀, C₀] (k c') := by
    intro c' e he; rw [hrun c']; exact List.mem_append_right _ he
  have Y1L : ∀ c', ∀ e ∈ Y₁ c', e ∈ ![A₀, B₀, C₀] (k (c' - 1)) := by
    intro c' e he; rw [hrun (c' - 1), sub_add_cancel]; exact List.mem_append_left _ he
  have sub : ∀ b ∈ A, b ∈ L := by
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact runL _ _ (seg0L c b h)
    · exact runL _ _ (Y1L c b h)
  have bc : (ch c).bdry = A ++ [k₀ c] ++ (ch c).seg 2 := by
    simp only [DTree.bdry, A, hs1, List.append_assoc]
  have clC := clc c
  rw [bc] at clC
  have chA : A.Chain' fun a b : G.Dart => a.snd = b.fst :=
    (List.chain'_append.mp (List.chain'_append.mp clC.2.1).1).1
  have lastA : (A.getLast hA).snd = (k₀ c).fst := by
    have := (List.chain'_append.mp (List.chain'_append.mp clC.2.1).1).2.2
    exact this (A.getLast hA) (by simp [List.getLast?_eq_getLast hA]) (k₀ c) (by simp)
  have ndW : (A.map (fun e => e.fst) ++ [(A.getLast hA).snd]).Nodup := by
    have nd := clC.2.2.2
    rw [List.map_append, List.map_append] at nd
    rw [lastA]
    exact (List.nodup_append.mp nd).1
  -- the hits
  have k0hit : (k₀ c).fst = (((ch (c - 1)).seg 0).head (hP (c - 1))).fst := by
    have h1 : (k₀ c).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst := by
      have hh : ∀ (l : List G.Dart) (h : l ≠ []), k₀ c :: (ch c).seg 2 = l → l.head h = k₀ c := by
        intro l h e; subst e; rfl
      have := chordOf_head hr0 hpar hrs ((R.face ^ (c : ℕ)) d)
      rw [hh _ _ (hs2 c)] at this; exact this
    rw [h1, hhead (c - 1)]
    congr 1
    fin_cases c
    · show d.fst = (R.face (R.face d)).snd
      have := face_fst' R (R.face (R.face d))
      rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this; exact this
    · show (R.face d).fst = d.snd; exact face_fst' R d
    · show (R.face (R.face d)).fst = (R.face d).snd; exact face_fst' R _
  set h3 := (((ch (c + 1)).seg 0).head (hP (c + 1))).fst
  have h3L : h3 ∈ L.map fun e => e.fst :=
    List.mem_map_of_mem (runL _ _ (seg0L _ _ (List.head_mem _)))
  have h3W : h3 ∉ A.map (fun e => e.fst) ++ [(A.getLast hA).snd] := by
    intro hm
    rcases List.mem_append.mp hm with h|h
    · obtain ⟨e, he, ee⟩ := List.mem_map.mp h
      have := closed_eq_fst cl (sub e he) (runL _ _ (seg0L _ _ (List.head_mem (hP (c + 1))))) ee
      have m3 := seg0L _ _ (List.head_mem (hP (c + 1)))
      rw [← this] at m3
      rcases List.mem_append.mp he with h'|h'
      · have := run_disj _ _ _ (seg0L c e h') m3
        rw [kc2] at this
        exact n1 _ this.symm
      · have := run_disj _ _ _ (Y1L c e h') m3
        rw [kc2, kc1] at this
        exact n2 _ this.symm
    · rw [List.mem_singleton, lastA, k0hit] at h
      have := closed_eq_fst cl (runL _ _ (seg0L _ _ (List.head_mem (hP (c + 1)))))
        (runL _ _ (seg0L _ _ (List.head_mem (hP (c - 1))))) h
      have m := seg0L _ _ (List.head_mem (hP (c + 1)))
      rw [this] at m
      have := run_disj _ _ _ m (seg0L _ _ (List.head_mem (hP (c - 1))))
      rw [kc1, kc2] at this
      exact n2 _ this
  -- all three hits on the tripod make the whole boundary a tripod piece
  have mono : X h3 → X (A.head hA).fst → X (A.getLast hA).snd → ∀ v ∈ L.map (fun e => e.fst), X v := by
    intro x3 xa xf v hv
    have runX : ∀ k' : Fin 3, ∃ e ∈ ![A₀, B₀, C₀] k', X e.fst := by
      have ha : (A.head hA) = ((ch c).seg 0).head (hP c) := by simp [A, List.head_append_of_ne_nil (hP c)]
      intro k'
      have cases : k' = k c ∨ k' = k (c - 1) ∨ k' = k (c + 1) := by
        rw [kc1, kc2]; generalize k c = q; fin_cases q <;> fin_cases k' <;> decide
      rcases cases with rfl|rfl|rfl
      · exact ⟨_, seg0L c _ (List.head_mem _), by rw [← ha]; exact xa⟩
      · exact ⟨_, seg0L _ _ (List.head_mem _), by rw [← k0hit, ← lastA]; exact xf⟩
      · exact ⟨_, seg0L _ _ (List.head_mem _), x3⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k', hk'⟩ := ofL e he
    obtain ⟨e', he', xe'⟩ := runX k'
    obtain ⟨i, hi⟩ := hin k'
    exact hseg i _ (hi _ he') _ (hi _ hk') xe'
  rcases arc_inter cl X xs hlh hxs hinj hC hX hlo hA sub chA ndW h3L h3W mono nonmono with H|H
  · left
    intro v hv xv
    rw [bc] at hv
    simp only [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hv
    rcases hv with (h|h)|h
    · obtain ⟨i, i1, i2, rfl⟩ := hX v (List.mem_map.mpr (by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h; exact ⟨e, sub e he, rfl⟩)) xv
      exact H i i1 i2 (List.mem_append_left _ h)
    · have hv' : v = (A.getLast hA).snd := by rw [h, lastA]
      have : v ∈ L.map (fun e => e.fst) := by
        rw [hv', lastA, k0hit]; exact List.mem_map_of_mem (runL _ _ (seg0L _ _ (List.head_mem _)))
      obtain ⟨i, i1, i2, rfl⟩ := hX v this xv
      exact H i i1 i2 (List.mem_append_right _ (by rw [hv']; simp))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact htrip c e he xv
  · right
    obtain ⟨lo', hi', l1, l2, l3, iff, dar⟩ := H
    refine ⟨lo', hi', l1, l2, l3, ?_, ?_, ?_⟩
    · intro i i1 i2
      obtain ⟨b, hb, b1, b2⟩ := dar i i1 i2
      exact ⟨b, by rw [bc]; exact List.mem_append_left _ (List.mem_append_left _ hb), sub b hb, b1, b2⟩
    · intro v hv xv
      rw [bc] at hv
      simp only [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hv
      rcases hv with (h|h)|h
      · obtain ⟨i, i1, i2, rfl⟩ := hX v (List.mem_map.mpr (by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp h; exact ⟨e, sub e he, rfl⟩)) xv
        exact ⟨i, ((iff i i1 i2).mp (List.mem_append_left _ h)).1, ((iff i i1 i2).mp
          (List.mem_append_left _ h)).2, rfl⟩
      · have hv' : v = (A.getLast hA).snd := by rw [h, lastA]
        have : v ∈ L.map (fun e => e.fst) := by
          rw [hv', lastA, k0hit]; exact List.mem_map_of_mem (runL _ _ (seg0L _ _ (List.head_mem _)))
        obtain ⟨i, i1, i2, rfl⟩ := hX v this xv
        have := (iff i i1 i2).mp (List.mem_append_right _ (by rw [hv']; simp))
        exact ⟨i, this.1, this.2, rfl⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact absurd xv (htrip c e he)
    · have := (iff lo' l1 (by omega)).mpr ⟨le_rfl, l2⟩
      rw [bc, List.map_append, List.map_append]
      rcases List.mem_append.mp this with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · rw [List.mem_singleton, lastA] at h
        rw [h]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))

end Q33.PhaseC
