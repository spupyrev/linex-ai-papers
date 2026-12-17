import Q33.PhaseC.LevelNeighbors

/-!
# Kinds of tripod nodes

The children of the node of a tripod, in the cyclic order of the walk: for a
stack node, the left slot, the right slot, then the face.
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- The run index of each child, as a function of the child. -/
theorem k_surj {k : Fin 3 → Fin 3} (hk : ∀ c, k (c + 1) + 1 = k c) (q : Fin 3) : ∃ c, k c = q := by
  have kf : ∀ c, k c = k 0 - c := by
    intro c
    have h0 := hk 0; have h1 := hk 1
    fin_cases c
    · simp
    · show k 1 = k 0 - 1; rw [← h0]; simp
    · show k 2 = k 0 - 2
      have h1' : k (1 + 1) + 1 = k 1 := h1
      have h0' : k (0 + 1) + 1 = k 0 := h0
      simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl] at h1' h0'
      rw [← h0', ← h1']; ring
  exact ⟨k 0 - q, by rw [kf]; ring⟩

/-- **Stack nodes**: left slot, right slot and face are consecutive children. -/
theorem stack_blocks {c₀ N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N p eL eR iL iR) (hii : iL ≠ iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) :
    ∃ c, ctype S.L (minLev S.L N) (ch c) = 0 ∧ ctype S.L (minLev S.L N) (ch (c + 1)) = 2 ∧
      ctype S.L (minLev S.L N) (ch (c + 2)) = 3 := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
  subst hN
  obtain ⟨hsub, hrange, -, hnL, hnR, h1, hSL, hSR, hst, hmin⟩ := I
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have xN := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hsub
  obtain ⟨hrs, A, B', C', k, Y₁, k₀, eR', hA, hB, hC, hin, hall, hrun, hk, hs1, hs2, hP, hhead, clc⟩ :=
    node_cyc S.R S.hr0 S.hpar S.o S.tri3 gN xN
  have ND : NodeData S.R S.hr0 S.hpar s P d ch hrs A B' C' k Y₁ k₀ :=
    ⟨eR', hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩
  obtain ⟨allne, ℓ, hℓL, hℓR, hℓ⟩ := hst hii
  obtain ⟨eA, eB, eC⟩ := hall (allne 0) (allne 1) (allne 2)
  have hv : ![A, B', C'] = P := by rw [eA, eB, eC]; exact vec3 P
  set m := minLev S.L (DTree.node s P d ch)
  -- levels of the segments
  have lv : ∀ q : Fin 3, ∀ e ∈ P q, S.L e.fst = (if q = ℓ then m else m + 1) := by
    intro q e he
    have fe : e.fst ∈ ((DTree.node s P d ch).seg q).map (fun e => e.fst) := List.mem_map_of_mem he
    split_ifs with hq
    · subst hq; exact hℓ _ fe
    · have : q = iL ∨ q = iR := by
        rw [hℓL, hℓR]; exact (by decide : ∀ q a : Fin 3, q ≠ a → q = a + 1 ∨ q = a + 2) q ℓ hq
      rcases this with rfl|rfl
      · exact (hSL _ fe).1
      · exact (hSR _ fe).1
  have ct : ∀ j, ctype S.L m (ch j) =
      if (if k j = ℓ then m else m + 1) = m then (if (if k j + 1 = ℓ then m else m + 1) = m then 1 else 0)
      else (if (if k j + 1 = ℓ then m else m + 1) = m then 2 else 3) := by
    intro j
    obtain ⟨⟨e, he, e0⟩, ⟨e', he', e1⟩⟩ := seg_heads S.R S.hr0 S.hpar S.tri3 ND S.L j
    rw [hv] at he he'
    unfold ctype; rw [e0, e1, lv _ e he, lv _ e' he']
  obtain ⟨c, hc⟩ := k_surj hk ℓ
  have k1 : k (c + 1) = ℓ + 2 := by
    have := hk c; rw [hc] at this
    have : k (c + 1) = ℓ - 1 := by rw [← this]; ring
    rw [this]; exact (by decide : ∀ a : Fin 3, a - 1 = a + 2) ℓ
  have k2 : k (c + 2) = ℓ + 1 := by
    have := hk (c + 1); rw [k1] at this
    have e : c + 1 + 1 = c + 2 := by ring
    rw [e] at this
    have : k (c + 2) = ℓ + 2 - 1 := by rw [← this]; ring
    rw [this]; ring
  have nn : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 2 + 1 = a ∧ a + 1 + 1 ≠ a := by decide
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [ct c, hc]; simp [(nn ℓ).1]
  · rw [ct (c + 1), k1]; simp [(nn ℓ).2.1, (nn ℓ).2.2.1]
  · rw [ct (c + 2), k2]; simp [(nn ℓ).1, (nn ℓ).2.2.2]

/-- **Slot nodes**: the children in walk order are left, right, face (two upper
runs) or left, top, right (one upper run). -/
theorem slot_blocks {c₀ N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N p eL eR iL iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) :
    ∃ c, ctype S.L (minLev S.L N) (ch c) = 0 ∧
      ((ctype S.L (minLev S.L N) (ch (c + 1)) = 2 ∧ ctype S.L (minLev S.L N) (ch (c + 2)) = 3) ∨
       (ctype S.L (minLev S.L N) (ch (c + 1)) = 1 ∧ ctype S.L (minLev S.L N) (ch (c + 2)) = 2)) := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
  subst hN
  obtain ⟨hsub, hrange, ⟨y, hy, hly⟩, hnL, -, h1, hSL, hSR, -, hmin⟩ := I
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have xN := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hsub
  obtain ⟨hrs, A, B', C', k, Y₁, k₀, eR', hA, hB, hC, hin, hall, hrun, hk, hs1, hs2, hP, hhead, clc⟩ :=
    node_cyc S.R S.hr0 S.hpar S.o S.tri3 gN xN
  have ND : NodeData S.R S.hr0 S.hpar s P d ch hrs A B' C' k Y₁ k₀ :=
    ⟨eR', hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩
  set m := minLev S.L (DTree.node s P d ch)
  have segL := lev_seg S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hsub
  have inB : ∀ q : Fin 3, ∀ e ∈ ![A, B', C'] q, e.fst ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) := by
    intro q e he; rw [eR']; apply List.mem_map_of_mem
    fin_cases q
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he
  have ne : ∀ q : Fin 3, ∃ z, z ∈ ![A, B', C'] q := by
    intro q
    obtain ⟨c', hc'⟩ := k_surj hk q
    exact ⟨_, by rw [← hc', hrun c']; exact List.mem_append_right _ (List.head_mem (hP c'))⟩
  -- the level of each run
  choose zr hzr using ne
  set lv : Fin 3 → ℕ := fun q => S.L (zr q).fst
  have lvU : ∀ q : Fin 3, ∀ e ∈ ![A, B', C'] q, S.L e.fst = lv q := by
    intro q e he
    obtain ⟨i, hi⟩ := hin q
    exact segL i e (hi e he) _ (hi _ (hzr q))
  have lvr : ∀ q, lv q = m ∨ lv q = m + 1 := by
    intro q
    have := hrange _ (inB q _ (hzr q))
    have : S.L (zr q).fst ≤ m + 1 := this.2
    have : m ≤ S.L (zr q).fst := (hrange _ (inB q _ (hzr q))).1
    show S.L (zr q).fst = m ∨ S.L (zr q).fst = m + 1
    omega
  have lo : ∃ q, lv q = m := by
    have hb : y ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) := hy
    rw [eR'] at hb
    simp only [List.map_append, List.mem_append, List.mem_map] at hb
    rcases hb with (⟨e, he, rfl⟩|⟨e, he, rfl⟩)|⟨e, he, rfl⟩
    · exact ⟨0, by rw [← lvU 0 e he]; exact hly⟩
    · exact ⟨1, by rw [← lvU 1 e he]; exact hly⟩
    · exact ⟨2, by rw [← lvU 2 e he]; exact hly⟩
  have hi : ∃ q, lv q = m + 1 := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnL
    have hx := (hSL _ (List.mem_map_of_mem he)).1
    have hb : e.fst ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) := by
      unfold DTree.bdry; simp only [List.map_append, List.mem_append]
      have : e.fst ∈ ((DTree.node s P d ch).seg iL).map (fun e => e.fst) := List.mem_map_of_mem he
      fin_cases iL
      · exact .inl (.inl this)
      · exact .inl (.inr this)
      · exact .inr this
    rw [eR'] at hb
    simp only [List.map_append, List.mem_append, List.mem_map] at hb
    rcases hb with (⟨e', he', ee⟩|⟨e', he', ee⟩)|⟨e', he', ee⟩
    · exact ⟨0, by rw [← lvU 0 e' he', ee]; exact hx⟩
    · exact ⟨1, by rw [← lvU 1 e' he', ee]; exact hx⟩
    · exact ⟨2, by rw [← lvU 2 e' he', ee]; exact hx⟩
  have ct : ∀ j, ctype S.L m (ch j) =
      if lv (k j) = m then (if lv (k j + 1) = m then 1 else 0)
      else (if lv (k j + 1) = m then 2 else 3) := by
    intro j
    obtain ⟨⟨e, he, e0⟩, ⟨e', he', e1⟩⟩ := seg_heads S.R S.hr0 S.hpar S.tri3 ND S.L j
    unfold ctype; rw [e0, e1, lvU _ e he, lvU _ e' he']
  have kf : ∀ c, k (c + 1) = k c - 1 := fun c => by have := hk c; rw [← this]; ring
  have kf2 : ∀ c, k (c + 2) = k c - 2 := fun c => by
    have e : c + 2 = c + 1 + 1 := by ring
    rw [e, kf, kf]; ring
  -- a lower run followed by an upper run
  have step : ∃ a, lv a = m ∧ lv (a + 1) = m + 1 := by
    obtain ⟨a, ha⟩ := lo
    obtain ⟨b, hb⟩ := hi
    by_cases h : lv (a + 1) = m + 1
    · exact ⟨a, ha, h⟩
    · have h' : lv (a + 1) = m := (lvr _).resolve_right h
      by_cases h2 : lv (a + 2) = m + 1
      · exact ⟨a + 1, h', by rw [show a + 1 + 1 = a + 2 by ring]; exact h2⟩
      · exfalso
        have h2' : lv (a + 2) = m := (lvr _).resolve_right h2
        rcases (by decide : ∀ x y : Fin 3, x = y ∨ x = y + 1 ∨ x = y + 2) b a with e|e|e <;>
          rw [e] at hb <;> omega
  obtain ⟨a, ha, ha1⟩ := step
  obtain ⟨c, hc⟩ := k_surj hk a
  refine ⟨c, ?_, ?_⟩
  · rw [ct c, hc, ha, ha1]; simp
  · rcases lvr (a + 2) with h|h
    · right
      constructor
      · rw [ct (c + 1), kf, hc, show a - 1 = a + 2 from (by decide : ∀ x : Fin 3, x - 1 = x + 2) a, h,
          show a + 2 + 1 = a from (by decide : ∀ x : Fin 3, x + 2 + 1 = x) a, ha]; simp
      · rw [ct (c + 2), kf2, hc, show a - 2 = a + 1 from (by decide : ∀ x : Fin 3, x - 2 = x + 1) a, ha1,
          show a + 1 + 1 = a + 2 by ring, h]; simp
    · left
      constructor
      · rw [ct (c + 1), kf, hc, show a - 1 = a + 2 from (by decide : ∀ x : Fin 3, x - 1 = x + 2) a, h,
          show a + 2 + 1 = a from (by decide : ∀ x : Fin 3, x + 2 + 1 = x) a, ha]; simp
      · rw [ct (c + 2), kf2, hc, show a - 2 = a + 1 from (by decide : ∀ x : Fin 3, x - 2 = x + 1) a, ha1,
          show a + 1 + 1 = a + 2 by ring, h]; simp

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- A slot is strictly smaller than its component. -/
theorem slot_lt {c₀ N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N p eL eR iL iR) : size N.reg < size c₀.reg := by
  have h0c := (slot_root S.R S.hr0 S.hpar hrel).1
  have gc := good_sub S.R S.hr0 S.hpar S.o S.g h0c
  rcases slot_cases S.R S.hr0 S.hpar hrel with ⟨s, P, d, ch, j, rfl, rfl, -⟩|
    ⟨q, eL₀, eR₀, iL₀, iR₀, s, P, d, ch, hrs, hq, H⟩
  · exact child_size S.R S.hr0 S.hpar S.o gc j
  · have gN := good_sub S.R S.hr0 S.hpar S.o S.g (h0c.trans (slot_sub S.R S.hr0 S.hpar hq))
    have z := size_sub S.R S.hr0 S.hpar S.o gc (slot_sub S.R S.hr0 S.hpar hq)
    have e : size (DTree.node s P d ch).reg = size s := rfl
    rcases H with ⟨rfl, -⟩|⟨rfl, -⟩|⟨rfl, -⟩
    · have := child_size S.R S.hr0 S.hpar S.o gN (pick S.L (minLev S.L (DTree.node s P d ch)) ch 0); omega
    · have := child_size S.R S.hr0 S.hpar S.o gN (pick S.L (minLev S.L (DTree.node s P d ch)) ch 2); omega
    · have := child_size S.R S.hr0 S.hpar S.o gN (pick S.L (minLev S.L (DTree.node s P d ch)) ch 1); omega

/-- **Addresses of level neighbours inside a slot.** A vertex of the slot
region (on its boundary or inside) on the level of the slot's tripods, in the
slot's component, is at an end of the slot or in its subtree. -/
theorem slot_addr {c₀ N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N p eL eR iL iR) {b : V}
    (hb : b ∈ N.bdry.map (fun e => e.fst) ∨ Interior N.reg b)
    (hl : S.L b = minLev S.L c₀ + 1) {a : E3} (ha : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ b a) :
    a = eL ∨ a = eR ∨ ∃ q, a = .inr (p ++ q) := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
  obtain ⟨hsub, -, -, -, -, h1, hSL, hSR, -, hmin⟩ := I
  rcases hb with hb|hb
  · have hl' : S.L b = minLev S.L N + 1 := by rw [hl]; exact congrArg (· + 1) hmin.symm
    rcases h1 b hb hl' with h|h
    · exact .inl (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 ha (hSL b h).2).2
    · exact .inr (.inl (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 ha (hSR b h).2).2)
  · right; right
    obtain ⟨q, rfl, hq⟩ := atE_place S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 ha
    have e1 : place S.R S.hr0 S.hpar S.L S.t₀ none b = place S.R S.hr0 S.hpar S.L N (some (c₀, p)) b :=
      place_slot S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel b hb
    have hq' : place S.R S.hr0 S.hpar S.L N (some (c₀, p)) b = some (c₀, q) := e1 ▸ hq
    rcases place_ext S.R S.hr0 S.hpar S.L N (some (c₀, p)) b with H|⟨c, p', q', hcx, H⟩|⟨c', q', H, hs⟩
    · rw [H] at hq'; cases hq'
    · cases hcx; rw [H] at hq'; cases hq'; exact ⟨q', rfl⟩
    · rw [H] at hq'; cases hq'
      exfalso
      have h0c := (slot_root S.R S.hr0 S.hpar hrel).1
      have gN := good_sub S.R S.hr0 S.hpar S.o S.g (h0c.trans (slot_sub S.R S.hr0 S.hpar hrel))
      have z1 := size_sub S.R S.hr0 S.hpar S.o gN hs
      have z2 := S.slot_lt hrel
      omega

end Setup
end Q33.PhaseC
