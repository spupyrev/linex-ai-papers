import Q33.PhaseC.ChordList
import Q33.PhaseC.Split
import Q33.PhaseC.Region

/-!
# Regions bounded by closed lists of darts

`Bdry G` is a closed list of at least three darts with distinct start
vertices. A region `s` is bounded by `B` if `D₂ s = listChain B`.

* `Bdry.chain_one`: the chain of `B` is `1` on the darts of `B`;
* `Bdry.snd_mem`: the end of a dart of `B` is the start of another;
* `Bdry.not_interior`: vertices of `B` are not interior;
* `Bdry.mem_of_onBoundary`: every vertex incident to the boundary is a
  vertex of `B`.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem pairf_supp {b d : G.Dart} (h : pairf b d ≠ 0) : d = b ∨ d = b.symm := by
  by_contra hn
  push_neg at hn
  apply h
  simp [pairf, Pi.single_apply, hn.1, hn.2]

omit [Fintype V] in
theorem listChain_supp {L : List G.Dart} {d : G.Dart} (h : listChain L d ≠ 0) :
    ∃ b ∈ L, d = b ∨ d = b.symm := by
  induction L with
  | nil => exact absurd rfl h
  | cons b t ih =>
    simp only [listChain, List.map_cons, List.sum_cons, Pi.add_apply] at h
    by_cases hb : pairf b d = 0
    · rw [hb, zero_add] at h
      obtain ⟨b', hb', e⟩ := ih h
      exact ⟨b', List.mem_cons_of_mem _ hb', e⟩
    · exact ⟨b, List.mem_cons_self, pairf_supp hb⟩

/-- A closed list of darts with distinct start vertices. -/
structure Bdry (G : SimpleGraph V) where
  L : List G.Dart
  m : ℕ
  hm : L.length = m + 3
  chain : L.Chain' fun d e : G.Dart => d.snd = e.fst
  wrap : (L.getLast (by intro h; simp [h] at hm)).snd = (L.head (by intro h; simp [h] at hm)).fst
  nd : (L.map fun d => d.fst).Nodup

namespace Bdry
variable (B : Bdry G)

/-- The simple cycle of the boundary. -/
def cyc : SimpleCycle G B.m := SimpleCycle.ofList B.L B.m B.hm B.chain B.wrap B.nd

theorem cyc_chain : B.cyc.chain = listChain B.L := SimpleCycle.ofList_chain _ _ _ _ _ _

/-- The vertices of the boundary. -/
def verts : List V := B.L.map fun d => d.fst

theorem chain_one {b : G.Dart} (hb : b ∈ B.L) : listChain B.L b = 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [← B.cyc_chain]
  have := B.cyc.chain_c ⟨i, by have := B.hm; omega⟩
  simpa [cyc, SimpleCycle.ofList] using this

theorem chain_one_symm {b : G.Dart} (hb : b ∈ B.L) : listChain B.L b.symm = 1 := by
  rw [← B.cyc_chain, B.cyc.chain_mem b, B.cyc_chain]; exact B.chain_one hb

theorem snd_mem {b : G.Dart} (hb : b ∈ B.L) : b.snd ∈ B.verts := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := B.cyc.next ⟨i, by have := B.hm; omega⟩
  simp only [cyc, SimpleCycle.ofList] at this
  rw [this]
  exact List.mem_map_of_mem (List.getElem_mem _)

theorem fst_mem {b : G.Dart} (hb : b ∈ B.L) : b.fst ∈ B.verts := List.mem_map_of_mem hb

/-- Every dart with nonzero boundary chain has both ends on `B`. -/
theorem ends_of_chain {d : G.Dart} (h : listChain B.L d ≠ 0) :
    d.fst ∈ B.verts ∧ d.snd ∈ B.verts := by
  obtain ⟨b, hb, e|e⟩ := listChain_supp h
  · subst e; exact ⟨B.fst_mem hb, B.snd_mem hb⟩
  · subst e
    simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
    exact ⟨B.snd_mem hb, B.fst_mem hb⟩

variable (R : Rotation G) {s : G.Dart → F2} (hs : s ∈ Inv R) (hsB : D2 s = listChain B.L)
include hs hsB

theorem mem_of_onBoundary {v : V} (h : ¬ OffBoundary s v) : v ∈ B.verts := by
  unfold OffBoundary at h
  push_neg at h
  obtain ⟨d, hd, h0⟩ := h
  rw [hsB] at h0
  rw [← hd]; exact (B.ends_of_chain h0).1

theorem not_interior {v : V} (hv : v ∈ B.verts) : ¬ Interior s v := by
  intro hi
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
  have h1 := hi b rfl
  have h2 := interior_nbr R hs hi b.adj.symm
  have := congrFun hsB b
  change s b + s b.symm = listChain B.L b at this
  rw [B.chain_one hb, h1] at this
  have e : s b.symm = 1 := h2
  rw [e] at this
  exact absurd this (by decide)

end Bdry

/-- A vertex of a boundary list is incident to the boundary. -/
theorem onBoundary_of_mem (B : Bdry G) {Y : G.Dart → F2} (hYB : D2 Y = listChain B.L) {u : V}
    (hu : u ∈ B.verts) : ¬ OffBoundary Y u := by
  intro off
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
  have := off b rfl
  rw [hYB, B.chain_one hb] at this
  exact absurd this (by decide)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem pairf_mem (d : G.Dart) : pairf d ∈ Sym G := single_add_mem_sym d

omit [Fintype V] in
theorem listChain_mem (L : List G.Dart) : listChain L ∈ Sym G := by
  unfold listChain
  induction L with
  | nil => exact (Sym G).zero_mem
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact (Sym G).add_mem (pairf_mem a) ih

theorem D1_listChain (L : List G.Dart) :
    D1 (listChain L) = ((L.map fun d => (Pi.single d.fst (1 : F2) : V → F2)).sum) +
      (L.map fun d => (Pi.single d.snd (1 : F2) : V → F2)).sum := by
  unfold listChain
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, pairf, D1_single, Dart.symm_toProd,
      Prod.fst_swap]
    abel

/-- A closed list has an even edge chain. -/
theorem D1_listChain_closed {L : List G.Dart} (hne : L ≠ [])
    (chain : L.Chain' fun d e : G.Dart => d.snd = e.fst)
    (wrap : (L.getLast hne).snd = (L.head hne).fst) : D1 (listChain L) = 0 := by
  rw [D1_listChain]
  have e : (L.map fun d => d.snd) = (L.map fun d => d.fst).tail ++ [(L.head hne).fst] := by
    rw [chain_snds_eq chain hne, wrap]
  have p : ((L.map fun d => d.snd).map fun v => (Pi.single v (1 : F2) : V → F2)).sum =
      ((L.map fun d => d.fst).map fun v => (Pi.single v (1 : F2) : V → F2)).sum := by
    apply List.Perm.sum_eq
    apply List.Perm.map
    rw [e, fsts_cons' L hne]
    exact List.perm_append_comm.trans (by simp)
  simp only [List.map_map, Function.comp_def] at p
  rw [p]
  funext v
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [← two_mul, show (2 : F2) = 0 from rfl, zero_mul]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

variable (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
include hG euler

/-- **Region cut**, without length conditions on the two parts (a part may be
degenerate). -/
theorem region_cut {arc₁ arc₂ chord : List G.Dart} (ne1 : arc₁ ≠ []) (ne2 : arc₂ ≠ [])
    (nec : chord ≠ []) {mB : ℕ} (lB : (arc₂ ++ arc₁).length = mB + 3)
    (hB : (arc₂ ++ arc₁).Chain' fun d e : G.Dart => d.snd = e.fst)
    (wrapB : (arc₁.getLast ne1).snd = (arc₂.head ne2).fst)
    (ndB : ((arc₂ ++ arc₁).map fun d => d.fst).Nodup)
    (hc : chord.Chain' fun d e : G.Dart => d.snd = e.fst)
    (c0 : (chord.head nec).fst = (arc₂.head ne2).fst)
    (c1 : (chord.getLast nec).snd = (arc₁.head ne1).fst)
    (ndc : (chord.map fun d => d.fst).Nodup)
    (avoid : ∀ x ∈ (chord.map fun d => d.fst).tail, x ∉ (arc₂ ++ arc₁).map fun d => d.fst)
    {s : G.Dart → F2} (hs : s ∈ Inv R) (hsB : D2 s = listChain (arc₂ ++ arc₁))
    {d_out : G.Dart} (hout : s d_out = 0)
    (touch : ∀ e ∈ chord, s e = 1 ∨ s e.symm = 1) :
    ∃ x₁ ∈ Inv R, ∃ x₂ ∈ Inv R, D2 x₁ = listChain (chord ++ arc₁) ∧
      D2 x₂ = listChain (arc₂ ++ revWalk chord) ∧ x₁ + x₂ = s ∧
      (∀ d, ¬ (x₁ d = 1 ∧ x₂ d = 1)) ∧ (∀ d, x₁ d = 1 → s d = 1) ∧ (∀ d, x₂ d = 1 → s d = 1) := by
  -- the three cycles
  have wB : ((arc₂ ++ arc₁).getLast (List.append_ne_nil_of_right_ne_nil _ ne1)).snd =
      ((arc₂ ++ arc₁).head (List.append_ne_nil_of_left_ne_nil ne2 _)).fst := by
    rw [List.getLast_append_of_ne_nil _ ne1, List.head_append_of_ne_nil ne2]; exact wrapB
  obtain ⟨ch1, nd1, w1⟩ := cut_one ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid
  obtain ⟨ch2, nd2, w2⟩ := cut_two ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid
  let CB := SimpleCycle.ofList (arc₂ ++ arc₁) mB lB hB (by convert wB) ndB
  have D₁ : D1 (listChain (chord ++ arc₁)) = 0 := D1_listChain_closed
    (List.append_ne_nil_of_left_ne_nil nec _) ch1 (by
      rw [List.getLast_append_of_ne_nil _ ne1, List.head_append_of_ne_nil nec]; exact w1)
  have D₂ : D1 (listChain (arc₂ ++ revWalk chord)) = 0 := D1_listChain_closed
    (List.append_ne_nil_of_left_ne_nil ne2 _) ch2 (by
      rw [List.getLast_append_of_ne_nil _ (revWalk_ne nec), List.head_append_of_ne_nil ne2]
      exact w2)
  have eB : CB.chain = listChain (arc₂ ++ arc₁) := SimpleCycle.ofList_chain _ _ _ _ _ _
  -- value of a cycle chain on its own darts
  have onB : ∀ b ∈ arc₂ ++ arc₁, listChain (arc₂ ++ arc₁) b = 1 := by
    intro b hb
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hb
    rw [← eB]
    have := CB.chain_c ⟨i, by omega⟩
    subst hie
    simpa [CB, SimpleCycle.ofList] using this
  apply chord_split R hG euler CB hs (hsB.trans eB.symm) hout
    (listChain_mem _) (listChain_mem _) D₁ D₂
    (by rw [eB]; exact cut_chains arc₁ arc₂ chord)
  intro d hd
  have hne : listChain (chord ++ arc₁) d ≠ 0 ∨ listChain (arc₂ ++ revWalk chord) d ≠ 0 := by
    rcases hd with h|h
    · left; rw [h]; exact one_ne_zero
    · right; rw [h]; exact one_ne_zero
  have mem : (∃ b ∈ chord, d = b ∨ d = b.symm) ∨ (∃ b ∈ arc₂ ++ arc₁, d = b ∨ d = b.symm) := by
    rcases hne with h|h
    · obtain ⟨b, hb, e⟩ := listChain_supp h
      rcases List.mem_append.mp hb with h'|h'
      · exact .inl ⟨b, h', e⟩
      · exact .inr ⟨b, List.mem_append_right _ h', e⟩
    · obtain ⟨b, hb, e⟩ := listChain_supp h
      rcases List.mem_append.mp hb with h'|h'
      · exact .inr ⟨b, List.mem_append_left _ h', e⟩
      · simp only [revWalk, List.mem_map, List.mem_reverse] at h'
        obtain ⟨b', hb', rfl⟩ := h'
        refine .inl ⟨b', hb', ?_⟩
        rcases e with rfl|rfl
        · exact .inr rfl
        · exact .inl (Dart.symm_symm _)
  rcases mem with ⟨b, hb, e|e⟩|⟨b, hb, e|e⟩ <;> subst e
  · rcases touch d hb with h|h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases touch b hb with h|h
    · exact .inr (.inr (by rw [Dart.symm_symm]; exact h))
    · exact .inr (.inl h)
  · exact .inl (by rw [eB]; exact onB d hb)
  · refine .inl ?_
    have := CB.chain_mem b
    rw [this, eB]; exact onB b hb


end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Bdry
variable (B : Bdry G)

theorem snds_nodup : (B.L.map fun d => d.snd).Nodup := by
  have hne : B.L ≠ [] := by intro h; have := B.hm; simp [h] at this
  rw [chain_snds_eq B.chain hne, B.wrap]
  have := B.nd
  rw [fsts_cons' B.L hne] at this
  exact List.perm_append_comm.nodup_iff.mpr (by simpa using this)

theorem eq_of_fst {a b : G.Dart} (ha : a ∈ B.L) (hb : b ∈ B.L) (h : a.fst = b.fst) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := List.nodup_iff_injective_getElem.mp B.nd (a₁ := ⟨i, by simpa using hi⟩)
    (a₂ := ⟨j, by simpa using hj⟩) (by simpa using h)
  simp only [Fin.mk.injEq] at this
  subst this; rfl

theorem eq_of_snd {a b : G.Dart} (ha : a ∈ B.L) (hb : b ∈ B.L) (h : a.snd = b.snd) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := List.nodup_iff_injective_getElem.mp B.snds_nodup (a₁ := ⟨i, by simpa using hi⟩)
    (a₂ := ⟨j, by simpa using hj⟩) (by simpa using h)
  simp only [Fin.mk.injEq] at this
  subst this; rfl

/-- Darts of the cycle (in either direction) leaving a vertex: at most two. -/
theorem cycle_two {u : V} {a b c : G.Dart} (fa : a.fst = u) (fb : b.fst = u) (fc : c.fst = u)
    (ha : a ∈ B.L ∨ a.symm ∈ B.L) (hb : b ∈ B.L ∨ b.symm ∈ B.L) (hc : c ∈ B.L ∨ c.symm ∈ B.L)
    (hab : a ≠ b) : c = a ∨ c = b := by
  have key : ∀ {x y : G.Dart}, x.fst = u → y.fst = u → (x ∈ B.L ∨ x.symm ∈ B.L) →
      (y ∈ B.L ∨ y.symm ∈ B.L) → (x ∈ B.L ↔ y ∈ B.L) → x = y := by
    intro x y fx fy hx hy hxy
    by_cases hxL : x ∈ B.L
    · exact B.eq_of_fst hxL (hxy.mp hxL) (fx.trans fy.symm)
    · have hx' : x.symm ∈ B.L := hx.resolve_left hxL
      have hy' : y.symm ∈ B.L := hy.resolve_left (fun h => hxL (hxy.mpr h))
      have := B.eq_of_snd hx' hy' (by simp only [Dart.symm_toProd, Prod.snd_swap]; exact fx.trans fy.symm)
      rw [← Dart.symm_symm x, ← Dart.symm_symm y, this]
  by_cases h1 : (c ∈ B.L ↔ a ∈ B.L)
  · exact .inl (key fc fa hc ha h1)
  · by_cases h2 : (c ∈ B.L ↔ b ∈ B.L)
    · exact .inr (key fc fb hc hb h2)
    · exfalso; apply hab
      exact key fa fb ha hb (by tauto)

end Bdry
end Q33.PhaseC
