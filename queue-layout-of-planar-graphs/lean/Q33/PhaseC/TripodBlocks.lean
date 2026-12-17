import Q33.PhaseC.RegionOrder

/-!
# The blocks of a tripod

For the tripod of a node and a child `j`, the chord `bch j` of the child is a
chain whose ends are hits; its inner vertices are the tripod vertices on the
child's boundary, and they form one interval (`block_tsc`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v)
  (hG : G.Connected)

section
variable {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}

include tri3 in
/-- Tripod vertices on the boundary of a child lie on its chord. -/
theorem tv_on_child (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch))
    (hrs : ¬ Interior s r) (j : Fin 3) {v : V} (hv : v ∈ (ch j).bdry.map fun e => e.fst)
    (htv : TV R hr0 hpar hrs d v) : v ∈ bxs R hr0 hpar hrs d j := by
  have hint : Interior s v := by obtain ⟨i, hi⟩ := htv; exact onPath_interior hr0 hpar hrs hi
  obtain ⟨s0, s1, -⟩ := child_segs R hr0 hpar d_out tri3 g hrs j
  obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g ⟨_, (node_parts R hr0 hpar d_out g).2.2.2 _
    (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩
  have notP : ∀ w ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ Interior s w := by
    intro w hw
    have : w ∈ B.verts := by unfold Bdry.verts; rw [eB]; exact hw
    exact B.not_interior R g.1.1 (by rw [eB]; exact g.1.2.1) this
  simp only [DTree.bdry, List.map_append, List.mem_append] at hv
  rcases hv with (h0|h1)|h2
  · obtain ⟨e', he', ee⟩ := List.mem_map.mp h0
    exact absurd hint (ee ▸ notP _ (s0 e' he'))
  · obtain ⟨e', he', ee⟩ := List.mem_map.mp h1
    exact absurd hint (ee ▸ notP _ (s1 e' he'))
  · obtain ⟨_, A, B', C, k, X₁, Y₁, Y₂, k₀, hP, hY, -, -, -, -, hc, -⟩ :=
      chord_fwd R hr0 hpar d_out g hx j
    unfold bxs bch
    rw [← hc]
    simpa using h2

end
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v)
  (hG : G.Connected)

section
variable {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}

include tri3 in
theorem corner_face (j : Fin 3) :
    ((R.face ^ (j : ℕ)) d).fst = corner R d j ∧ ((R.face ^ (j : ℕ)) d).snd = corner R d (j + 1) := by
  have f1 : (R.face d).fst = d.snd := face_fst' R d
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have s3 : (R.face (R.face d)).snd = d.fst := by
    have := face_fst' R (R.face (R.face d))
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
    exact this.symm
  fin_cases j
  · exact ⟨rfl, rfl⟩
  · exact ⟨by simp [f1, corner], by simp [corner]⟩
  · exact ⟨by simp [pow_two, f2, corner], by simp [pow_two, s3, corner]⟩

theorem bch_chain (hrs : ¬ Interior s r) (j : Fin 3) :
    (bch R hr0 hpar hrs d j).Chain' fun a b : G.Dart => a.snd = b.fst := chordOf_chain hr0 hpar hrs _

include tri3 in
theorem bch_in (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch))
    (hrs : ¬ Interior s r) (j : Fin 3) :
    ∀ i (h : i < (bch R hr0 hpar hrs d j).length), (bch R hr0 hpar hrs d j)[i] ∈ (ch j).bdry := by
  obtain ⟨_, A, B', C, k, X₁, Y₁, Y₂, k₀, hP, hY, -, -, -, hs1, hc, -⟩ := chord_fwd R hr0 hpar d_out g hx j
  intro i h
  have hc' : bch R hr0 hpar hrs d j = k₀ :: (ch j).seg 2 := hc.symm
  have m : (bch R hr0 hpar hrs d j)[i] ∈ k₀ :: (ch j).seg 2 := by rw [← hc']; exact List.getElem_mem _
  rcases List.mem_cons.mp m with e|e
  · rw [e]; exact List.mem_append_left _ (List.mem_append_right _ (by rw [hs1]; simp))
  · exact List.mem_append_right _ e

include tri3 in
theorem bch_tv (hrs : ¬ Interior s r) (j : Fin 3) :
    ∀ i (h : i + 1 < (bch R hr0 hpar hrs d j).length), TV R hr0 hpar hrs d (bch R hr0 hpar hrs d j)[i].snd := by
  intro i h
  have c := List.chain'_iff_get.mp (bch_chain R hr0 hpar (d := d) hrs j) i (by omega)
  simp only [List.get_eq_getElem] at c
  rw [c]
  apply chord_tail_corner R hr0 hpar hrs tri3 j
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp only [List.length_tail, List.length_map]; unfold bch at h; omega, ?_⟩
  simp only [List.getElem_tail, List.getElem_map]
  rfl

end
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v)
  (hG : G.Connected)

section
variable {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}

include tri3 in
theorem bch_inj (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r) (j : Fin 3) :
    ChordInj (bch R hr0 hpar hrs d j) := by
  have hne : bch R hr0 hpar hrs d j ≠ [] := chordOf_ne hr0 hpar hrs _
  have disj : ∀ u, ¬ (OnPath hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst u ∧
      OnPath hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd u) := by
    intro u ⟨h1, h2⟩
    rw [(corner_face R tri3 j).1] at h1
    rw [(corner_face R tri3 j).2] at h2
    have : j ≠ j + 1 := by fin_cases j <;> decide
    exact corner_disj R hr0 hpar d_out g hrs this h1 h2
  have nd := chordOf_nodup hr0 hpar hrs disj
  have snds : ((bch R hr0 hpar hrs d j).map fun e => e.snd).Nodup := by
    rw [chain_snds_eq (bch_chain R hr0 hpar (d := d) hrs j) hne]
    rw [List.nodup_append]
    refine ⟨nd.sublist (List.tail_sublist _), List.nodup_singleton _, ?_⟩
    intro v hv hv'
    rw [List.mem_singleton] at hv'
    have := chordOf_inner hr0 hpar hrs v hv
    rw [hv'] at this
    unfold bch at this
    rw [chordOf_last] at this
    exact hit_not_interior hr0 hpar hrs _ this
  intro i i' h h' e
  have := (List.Nodup.getElem_inj_iff snds (i := i) (j := i') (hi := by simpa using h)
    (hj := by simpa using h')).mp (by simpa using e)
  exact this

include tri3 hdeg hG in
/-- **The interval of a block.** -/
theorem block_tsc (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch))
    (hrs : ¬ Interior s r) (j : Fin 3) (h2 : 2 ≤ (bch R hr0 hpar hrs d j).length) :
    TSC (bch R hr0 hpar hrs d j) (ch j).bdry (TV R hr0 hpar hrs d) 0 ((bch R hr0 hpar hrs d j).length - 2) := by
  have cons : ∀ i (h : i + 1 < (bch R hr0 hpar hrs d j).length),
      (bch R hr0 hpar hrs d j)[i].snd = (bch R hr0 hpar hrs d j)[i + 1].fst := by
    intro i h; have := List.chain'_iff_get.mp (bch_chain R hr0 hpar (d := d) hrs j) i (by omega); simpa using this
  have hin := bch_in R hr0 hpar d_out tri3 g hx hrs j
  refine ⟨Nat.zero_le _, by omega, fun i h _ _ => hin (i + 1) h, ?_, ⟨by omega, ?_⟩⟩
  · intro v hv htv
    have := tv_on_child R hr0 hpar d_out tri3 g hx hrs j hv htv
    unfold bxs at this
    rw [List.mem_iff_getElem] at this
    obtain ⟨m, hm, e⟩ := this
    simp only [List.length_tail, List.length_map] at hm
    simp only [List.getElem_tail, List.getElem_map] at e
    refine ⟨m, by omega, Nat.zero_le _, by omega, ?_⟩
    rw [cons m (by omega)]; exact e
  · rw [cons 0 (by omega)]; exact List.mem_map_of_mem (hin 1 (by omega))

end
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e)

include tri3 in
/-- **Runs of a tripod piece.** On a node whose boundary has tripod and non-tripod
vertices, with the tripod uniform on segments, the tripod owns the run `k c`
and not the run before it, for some child `c`; the run after it is owned or not. -/
theorem x_runs {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (X : V → Prop)
    (hseg : ∀ i : Fin 3, ∀ e ∈ P i, ∀ e' ∈ P i, X e.fst → X e'.fst)
    (touch : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), X v)
    (nonmono : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ X v) :
    ∃ hrs : ¬ Interior s r, ∃ (A B' C : List G.Dart) (k : Fin 3 → Fin 3) (Y₁ : Fin 3 → List G.Dart)
      (k₀ : Fin 3 → G.Dart),
      (DTree.node s P d ch).bdry = A ++ B' ++ C ∧
      (∀ c, ![A, B', C] (k c) = Y₁ (c + 1) ++ (ch c).seg 0) ∧ (∀ c, k (c + 1) + 1 = k c) ∧
      (∀ c, (ch c).seg 1 = Y₁ c ++ [k₀ c]) ∧
      (∀ c, k₀ c :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)) ∧
      (∀ c, (ch c).seg 0 ≠ []) ∧ (∀ c, Closed (ch c).bdry) ∧
      (∀ c (h : (ch c).seg 0 ≠ []), (((ch c).seg 0).head h).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).snd) ∧
      (∀ k : Fin 3, ∃ i : Fin 3, ∀ x ∈ ![A, B', C] k, x ∈ P i) ∧
      (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → A = P 0 ∧ B' = P 1 ∧ C = P 2) ∧
      (∀ k' : Fin 3, (∀ e ∈ ![A, B', C] k', X e.fst) ∨ (∀ e ∈ ![A, B', C] k', ¬ X e.fst)) ∧
      ∃ c, (∀ e ∈ ![A, B', C] (k c), X e.fst) ∧ (∀ e ∈ ![A, B', C] (k c - 1), ¬ X e.fst) := by
  obtain ⟨hrs, A, B', C, k, Y₁, k₀, eR, hA, hB, hC, hin, hall, hrun, hk, hs1, hs2, hP, hhead, clc⟩ :=
    node_cyc R hr0 hpar d_out tri3 g hx
  have ne : ∀ k' : Fin 3, ![A, B', C] k' ≠ [] := by
    intro k'; fin_cases k' <;> simpa
  have unif : ∀ k' : Fin 3, (∀ e ∈ ![A, B', C] k', X e.fst) ∨ (∀ e ∈ ![A, B', C] k', ¬ X e.fst) := by
    intro k'
    obtain ⟨i, hi⟩ := hin k'
    by_cases h : ∃ e ∈ ![A, B', C] k', X e.fst
    · obtain ⟨e₀, he₀, x₀⟩ := h
      exact .inl fun e he => hseg i _ (hi _ he₀) _ (hi _ he) x₀
    · push_neg at h; exact .inr h
  have ofL : ∀ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ∃ k' : Fin 3, ∃ e ∈ ![A, B', C] k', e.fst = v := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    rw [eR] at he
    simp only [List.mem_append] at he
    rcases he with (h|h)|h
    · exact ⟨0, e, h, rfl⟩
    · exact ⟨1, e, h, rfl⟩
    · exact ⟨2, e, h, rfl⟩
  have xrun : ∃ k', ∀ e ∈ ![A, B', C] k', X e.fst := by
    obtain ⟨v, hv, xv⟩ := touch
    obtain ⟨k', e, he, rfl⟩ := ofL v hv
    rcases unif k' with h|h
    · exact ⟨k', h⟩
    · exact absurd xv (h e he)
  have nrun : ∃ k', ∀ e ∈ ![A, B', C] k', ¬ X e.fst := by
    obtain ⟨v, hv, xv⟩ := nonmono
    obtain ⟨k', e, he, rfl⟩ := ofL v hv
    rcases unif k' with h|h
    · exact absurd (h e he) xv
    · exact ⟨k', h⟩
  -- a tripod run preceded by a non-tripod run
  have step : ∃ k', (∀ e ∈ ![A, B', C] k', X e.fst) ∧ ∀ e ∈ ![A, B', C] (k' - 1), ¬ X e.fst := by
    obtain ⟨k₁, h₁⟩ := xrun
    by_cases hp : ∀ e ∈ ![A, B', C] (k₁ - 1), ¬ X e.fst
    · exact ⟨k₁, h₁, hp⟩
    · have h2 : ∀ e ∈ ![A, B', C] (k₁ - 1), X e.fst := (unif _).resolve_right hp
      by_cases hp2 : ∀ e ∈ ![A, B', C] (k₁ - 1 - 1), ¬ X e.fst
      · exact ⟨k₁ - 1, h2, hp2⟩
      · exfalso
        have h3 : ∀ e ∈ ![A, B', C] (k₁ - 1 - 1), X e.fst := (unif _).resolve_right hp2
        obtain ⟨k₂, hk₂⟩ := nrun
        have cover : k₂ = k₁ ∨ k₂ = k₁ - 1 ∨ k₂ = k₁ - 1 - 1 := by
          generalize k₁ = q at *; fin_cases q <;> fin_cases k₂ <;> decide
        obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ (ne k₂)
        rcases cover with rfl|rfl|rfl
        · exact hk₂ e₀ he₀ (h₁ e₀ he₀)
        · exact hk₂ e₀ he₀ (h2 e₀ he₀)
        · exact hk₂ e₀ he₀ (h3 e₀ he₀)
  obtain ⟨k', hk1, hk2⟩ := step
  -- every run index is some `k c`
  have surj : ∃ c, k c = k' := by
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
    exact ⟨k 0 - k', by rw [kf]; ring⟩
  obtain ⟨c, hc⟩ := surj
  exact ⟨hrs, A, B', C, k, Y₁, k₀, eR, hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall, unif, c, by rw [hc]; exact hk1,
    by rw [hc]; exact hk2⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Chord index of a vertex. -/
noncomputable def cidx (C : List G.Dart) (v : V) : ℕ := (C.map fun e => e.snd).idxOf v

/-- The walk key of a dart starting on the chord. -/
noncomputable def keyC (C : List G.Dart) (e : G.Dart) : ℕ × ℕ :=
  (cidx C e.fst, rd R e ((C.getD (cidx C e.fst) e)).symm)

omit [Fintype V] in
theorem cidx_eq {C : List G.Dart} (cinj : ChordInj C) {i : ℕ} (h : i < C.length) : cidx C C[i].snd = i := by
  unfold cidx
  have nd : (C.map fun e => e.snd).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b e
    apply Fin.ext
    simpa using cinj a b (by simpa using a.2) (by simpa using b.2) (by simpa using e)
  have : (C.map fun e => e.snd)[i]'(by simpa using h) = C[i].snd := by simp
  rw [← this, List.idxOf_getElem nd]

omit [Fintype V] in
theorem keyC_eq {C : List G.Dart} (cinj : ChordInj C) {i : ℕ} (h : i < C.length) {e : G.Dart}
    (f : e.fst = C[i].snd) : keyC R C e = (i, rd R e C[i].symm) := by
  unfold keyC
  rw [f, cidx_eq cinj h, List.getD_eq_getElem _ _ h]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **A convex set before a dart.** If a convex set has an element before a dart
outside it, all its elements are before that dart. -/
theorem convex_before {α : Type} (key : α → ℕ × ℕ) (U S : α → Prop)
    (inj : ∀ a b, U a → U b → key a = key b → a = b) (hS : ∀ a, S a → U a)
    (cS : ∀ a b c, S a → U b → S c → klex (key a) (key b) → klex (key b) (key c) → S b)
    {w t : α} (hw : S w) (ht : U t) (nt : ¬ S t) (hwt : klex (key w) (key t)) :
    ∀ e, S e → klex (key e) (key t) := by
  intro e he
  have ne : key e ≠ key t := fun h => nt (by rw [← inj _ _ (hS _ he) ht h]; exact he)
  rcases klex_total ne with h|h
  · exact h
  · exact absurd (cS _ _ _ hw ht he hwt h) nt

theorem convex_after {α : Type} (key : α → ℕ × ℕ) (U S : α → Prop)
    (inj : ∀ a b, U a → U b → key a = key b → a = b) (hS : ∀ a, S a → U a)
    (cS : ∀ a b c, S a → U b → S c → klex (key a) (key b) → klex (key b) (key c) → S b)
    {w t : α} (hw : S w) (ht : U t) (nt : ¬ S t) (hwt : klex (key t) (key w)) :
    ∀ e, S e → klex (key t) (key e) := by
  intro e he
  have ne : key t ≠ key e := fun h => nt (by rw [inj _ _ ht (hS _ he) h]; exact he)
  rcases klex_total ne with h|h
  · exact h
  · exact absurd (cS _ _ _ he ht hw h hwt) nt

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Darts at tripod vertices of the chord, inside the block region. -/
def OnC (C : List G.Dart) (Dt : G.Dart → F2) (e : G.Dart) : Prop :=
  (∃ i, ∃ h : i + 1 < C.length, e.fst = C[i].snd) ∧ Dt e = 1

/-- **Convexity of a region along the walk**, in walk keys. -/
theorem region_convex {E Dt : G.Dart → F2} (hE : E ∈ Inv R) (hDt : Dt ∈ Inv R) (Bt BE : Bdry G)
    (hDtB : D2 Dt = listChain Bt.L) (hEB : D2 E = listChain BE.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (xE : ∀ b ∈ BE.L, E b = 0) (subE : ∀ e, E e = 1 → Dt e = 1)
    (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
    (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)
    {lo hi : ℕ} (T : TSC C BE.L X lo hi) :
    ∀ a b c, OnC C Dt a → E a = 1 → OnC C Dt b → OnC C Dt c → E c = 1 →
      klex (keyC R C a) (keyC R C b) → klex (keyC R C b) (keyC R C c) → E b = 1 := by
  obtain ⟨la1, la2, la3, la4, -⟩ := T
  have vE : ∀ i (h : i + 1 < C.length), C[i].snd ∈ BE.verts → lo ≤ i ∧ i ≤ hi := by
    intro i h hv'
    obtain ⟨i₀, h₀, l1, l2, e₀⟩ := la4 _ hv' (hX i h)
    have := cinj i₀ i h₀ (by omega) e₀
    subst this; exact ⟨l1, l2⟩
  rintro a b c ⟨⟨ia, ha, fa⟩, -⟩ Ea ⟨⟨ib, hb, fb⟩, Db⟩ ⟨⟨ic, hc, fc⟩, -⟩ Ec l1 l2
  rw [keyC_eq R cinj (by omega) fa, keyC_eq R cinj (by omega) fb] at l1
  rw [keyC_eq R cinj (by omega) fb, keyC_eq R cinj (by omega) fc] at l2
  exact inc_convex R hDt hE Bt BE hDtB hEB xDt xE subE C chC CDt la1 la2
    (fun i h h1 h2 => la3 i h h1 h2) vE ha hb hc fa fb fc Ea Db Ec l1 l2

theorem keyC_inj {C : List G.Dart} {Dt : G.Dart → F2} (cinj : ChordInj C) :
    ∀ a b, OnC C Dt a → OnC C Dt b → keyC R C a = keyC R C b → a = b := by
  rintro a b ⟨⟨ia, ha, fa⟩, -⟩ ⟨⟨ib, hb, fb⟩, -⟩ e
  rw [keyC_eq R cinj (by omega) fa, keyC_eq R cinj (by omega) fb] at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  exact rd_inj R (by rw [fa]; simp) (by rw [fb]; simp) e2

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **The face dart at an empty corner** lies between the darts of the two
children meeting there. -/
theorem t0_order (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart}
    {d : G.Dart} {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch))
    (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    {Dt : G.Dart → F2} (hDt : Dt ∈ Inv R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (subD : ∀ e, s e = 1 → Dt e = 1)
    (X : V → Prop) (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
    (hX : ∀ i (h : i + 1 < C.length), X C[i].snd)
    (c : Fin 3) {k : ℕ} (hk : k + 1 < C.length) (hh : C[k].snd = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst)
    (hp : pathTo hr0 hpar hrs ((R.face ^ (c : ℕ)) d).fst = []) :
    (∀ {loa hia}, TSC C (ch c).bdry X loa hia →
      ∀ e, OnC C Dt e → (ch c).reg e = 1 → klex (keyC R C e) (keyC R C ((R.face ^ (c : ℕ)) d))) ∧
    (∀ {lob hib}, TSC C (ch (c - 1)).bdry X lob hib →
      ∀ e, OnC C Dt e → (ch (c - 1)).reg e = 1 → klex (keyC R C ((R.face ^ (c : ℕ)) d)) (keyC R C e)) := by
  have cons : ∀ i (h : i + 1 < C.length), C[i].snd = C[i + 1].fst := by
    intro i h; have := List.chain'_iff_get.mp chC i (by omega); simpa using this
  obtain ⟨kf, ha, hb, hc⟩ := hit_rd R hr0 hpar d_out tri3 g hx hrs hDt Bt hDtB xDt subD
    (CDt k (by omega)) (CDt (k + 1) hk) (cons k hk) c (by rw [← cons k hk, hh])
  obtain ⟨k0e, hb'⟩ := hc hp
  set τ := (R.face ^ (c : ℕ)) d
  have parts := node_parts R hr0 hpar d_out g
  have gch := g.2.2.2
  have xch := excl_child R hr0 hpar d_out g hx
  have τT : ind (orbit R d) τ = 1 := by simp only [ind, mem_orbit]; rw [if_pos]; exact ⟨_, rfl⟩
  have τfst : τ.fst = C[k].snd := by rw [← k0e, kf, ← cons k hk]
  have τU : OnC C Dt τ := ⟨⟨k, hk, τfst⟩, subD _ (parts.2.2.2 τ τT)⟩
  have kτ : keyC R C τ = (k, rd R τ C[k].symm) := keyC_eq R cinj (by omega) τfst
  constructor
  · intro loa hia Ta e he Ee
    obtain ⟨BA, eBA⟩ := good_bdry R hr0 hpar d_out (gch c) ⟨e, Ee⟩
    have DA : D2 (ch c).reg = listChain BA.L := by rw [eBA]; exact good_D2 R hr0 hpar d_out (gch c)
    have xA : ∀ b ∈ BA.L, (ch c).reg b = 0 := by rw [eBA]; exact xch c
    have subA : ∀ e, (ch c).reg e = 1 → Dt e = 1 := fun e h => subD _ (child_reg_sub R hr0 hpar d_out g c e h)
    -- a witness at the hit
    have hv : C[k].snd ∈ BA.verts := by
      obtain ⟨_, A, B', C', k', X₁, Y₁, Y₂, k₀, hP, hY, -, -, -, hs1, hc2, -⟩ := chord_fwd R hr0 hpar d_out g hx c
      have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ :: (ch c).seg 2 = l → l.head h = k₀ := by
        intro l h e; subst e; rfl
      have : k₀.fst = C[k].snd := by
        have := chordOf_head hr0 hpar hrs ((R.face ^ (c : ℕ)) d)
        rw [hh' _ _ hc2] at this; rw [this, hh]
      unfold Bdry.verts; rw [eBA, ← this]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ (by rw [hs1]; simp)))
    obtain ⟨iA, hiA, siA⟩ := BA.snd_of_vert hv
    have wA : (ch c).reg iA.symm = 1 := excl_rev_mem BA DA xA hiA
    have fA : iA.symm.fst = C[k].snd := by simpa using siA
    have wU : OnC C Dt iA.symm := ⟨⟨k, hk, fA⟩, subA _ wA⟩
    have lt := ha iA.symm (by rw [fA, cons k hk]) wA
    rw [k0e] at lt
    have Ta' : TSC C BA.L X loa hia := by rw [eBA]; exact Ta
    exact convex_before (keyC R C) (OnC C Dt) (fun a => OnC C Dt a ∧ (ch c).reg a = 1)
      (keyC_inj R cinj) (fun a h => h.1)
      (fun a b c' ha hb hc l1 l2 => ⟨hb, region_convex R (good_inv R hr0 hpar d_out (gch c)) hDt Bt BA hDtB DA
        xDt xA subA X C chC CDt cinj hX Ta' a b c' ha.1 ha.2 hb hc.1 hc.2 l1 l2⟩)
      ⟨wU, wA⟩ τU (fun h => by have := parts.2.1 c τ h.2; rw [τT] at this; exact absurd this (by decide))
      (by rw [keyC_eq R cinj (by omega) fA, kτ]; exact .inr ⟨rfl, lt⟩) e ⟨he, Ee⟩
  · intro lob hib Tb e he Ee
    obtain ⟨BB, eBB⟩ := good_bdry R hr0 hpar d_out (gch (c - 1)) ⟨e, Ee⟩
    have DB : D2 (ch (c - 1)).reg = listChain BB.L := by
      rw [eBB]; exact good_D2 R hr0 hpar d_out (gch (c - 1))
    have xB : ∀ b ∈ BB.L, (ch (c - 1)).reg b = 0 := by rw [eBB]; exact xch (c - 1)
    have subB : ∀ e, (ch (c - 1)).reg e = 1 → Dt e = 1 :=
      fun e h => subD _ (child_reg_sub R hr0 hpar d_out g (c - 1) e h)
    -- a witness at the hit: the reversed last dart of the chord of child `c - 1`
    have hv : C[k].snd ∈ BB.verts := by
      obtain ⟨_, A, B', C', k', X₁, Y₁, Y₂, k₀, hP, hY, -, -, -, -, -, h5, -⟩ := chord_fwd R hr0 hpar d_out g hx (c - 1)
      have : (((ch (c - 1)).seg 0).head hP).fst = C[k].snd := by
        rw [h5, hh]; congr 1
        have := face_fst' R ((R.face ^ ((c - 1 : Fin 3) : ℕ)) d)
        rw [face_pred R tri3 d c] at this; exact this.symm
      unfold Bdry.verts; rw [eBB, ← this]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.head_mem _)))
    obtain ⟨iB, hiB, siB⟩ := BB.snd_of_vert hv
    have wB : (ch (c - 1)).reg iB.symm = 1 := excl_rev_mem BB DB xB hiB
    have fB : iB.symm.fst = C[k].snd := by simpa using siB
    have wU : OnC C Dt iB.symm := ⟨⟨k, hk, fB⟩, subB _ wB⟩
    have lt := hb' iB.symm (by rw [fB, cons k hk]) wB
    rw [k0e] at lt
    have Tb' : TSC C BB.L X lob hib := by rw [eBB]; exact Tb
    exact convex_after (keyC R C) (OnC C Dt) (fun a => OnC C Dt a ∧ (ch (c - 1)).reg a = 1)
      (keyC_inj R cinj) (fun a h => h.1)
      (fun a b c' ha hb hc l1 l2 => ⟨hb, region_convex R (good_inv R hr0 hpar d_out (gch (c - 1))) hDt Bt BB
        hDtB DB xDt xB subB X C chC CDt cinj hX Tb' a b c' ha.1 ha.2 hb hc.1 hc.2 l1 l2⟩)
      ⟨wU, wB⟩ τU (fun h => by have := parts.2.1 (c - 1) τ h.2; rw [τT] at this; exact absurd this (by decide))
      (by rw [keyC_eq R cinj (by omega) fB, kτ]; exact .inr ⟨rfl, lt⟩) e ⟨he, Ee⟩

end Q33.PhaseC
