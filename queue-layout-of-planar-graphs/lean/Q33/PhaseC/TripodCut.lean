import Q33.PhaseC.ChordTree
import Q33.PhaseC.Boundary

/-!
# Locating the chord ends on the boundary

* `hit_mem`: the first boundary vertex on the tree path of a vertex with a
  dart in the region lies on the boundary list.
* `split3`: a list containing two distinct start vertices `w₁, w₂` splits as
  `X ++ Y ++ Z` with `Y` starting at one of them and `Z` at the other.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem split_at {L : List G.Dart} {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    L = L.take i ++ (L.drop i).take (j - i) ++ L.drop j ∧
    ∃ hY : (L.drop i).take (j - i) ≠ [], ∃ hZ : L.drop j ≠ [],
      ((L.drop i).take (j - i)).head hY = L[i]'(by omega) ∧ (L.drop j).head hZ = L[j] := by
  have hY : (L.drop i).take (j - i) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hZ : L.drop j ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  refine ⟨?_, hY, hZ, ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop i L]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop (j - i) (L.drop i)]
    rw [List.drop_drop]
    congr 2; omega
  · rw [List.head_eq_getElem]; simp
  · rw [List.head_eq_getElem]; simp

omit [Fintype V] in
theorem split3 {L : List G.Dart} {w₁ w₂ : V} (h₁ : w₁ ∈ L.map fun d => d.fst)
    (h₂ : w₂ ∈ L.map fun d => d.fst) (ne : w₁ ≠ w₂) :
    ∃ X Y Z : List G.Dart, L = X ++ Y ++ Z ∧ ∃ hY : Y ≠ [], ∃ hZ : Z ≠ [],
      ((Y.head hY).fst = w₁ ∧ (Z.head hZ).fst = w₂) ∨
      ((Y.head hY).fst = w₂ ∧ (Z.head hZ).fst = w₁) := by
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem h₂
  simp only [List.length_map, List.getElem_map] at hi hj ei ej
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨e, hY, hZ, eY, eZ⟩ := split_at (L := L) h hj
    exact ⟨_, _, _, e, hY, hZ, .inl ⟨by rw [eY, ei], by rw [eZ, ej]⟩⟩
  · subst h; exact absurd (ei.symm.trans ej) ne
  · obtain ⟨e, hY, hZ, eY, eZ⟩ := split_at (L := L) h hi
    exact ⟨_, _, _, e, hY, hZ, .inr ⟨by rw [eY, ej], by rw [eZ, ei]⟩⟩

variable (R : Rotation G) {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r) (hs : s ∈ Inv R) (B : Bdry G)
  (hsB : D2 s = listChain B.L)
include hs hsB

theorem hit_mem {v : V} {e : G.Dart} (he : e.fst = v) (hse : s e = 1) :
    hit hr0 hpar hrs v ∈ B.verts := by
  apply B.mem_of_onBoundary R hs hsB
  rcases Nat.eq_zero_or_pos (hitN hr0 hpar hrs v) with h|h
  · have hv : hit hr0 hpar hrs v = v := by unfold hit; rw [h]; rfl
    have ni := hit_not_interior hr0 hpar hrs v
    rw [hv] at ni ⊢
    have : ∃ d : G.Dart, d.fst = v ∧ s d = 0 := by
      by_contra hn
      push_neg at hn
      apply ni
      intro d hd
      rcases F2_cases (s d) with x|x
      · exact absurd x (hn d hd)
      · exact x
    obtain ⟨d₀, h₀, e₀⟩ := this
    exact mixed_on_boundary R hs he hse h₀ e₀
  · obtain ⟨k, hk⟩ : ∃ k, hitN hr0 hpar hrs v = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have hu := interior_before hr0 hpar hrs v (k := k) (by omega)
    have ne : par^[k] v ≠ r := fun e => hrs (e ▸ hu)
    have eq : hit hr0 hpar hrs v = par (par^[k] v) := by
      unfold hit; rw [hk, Function.iterate_succ_apply']
    rw [eq]
    exact hit_on_boundary R hs hu (hpar _ ne).1.symm (eq ▸ hit_not_interior hr0 hpar hrs v)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A chord of the region `s` from `a` to `b`. -/
structure ChordOK (s : G.Dart → F2) (chord : List G.Dart) (a b : V) : Prop where
  ne : chord ≠ []
  chain : chord.Chain' fun d e : G.Dart => d.snd = e.fst
  head : (chord.head ne).fst = a
  last : (chord.getLast ne).snd = b
  nd : (chord.map fun d => d.fst).Nodup
  inner : ∀ x ∈ (chord.map fun d => d.fst).tail, Interior s x
  touch : ∀ e ∈ chord, s e = 1 ∨ s e.symm = 1

omit [Fintype V] in
theorem ChordOK.rev {s : G.Dart → F2} {chord : List G.Dart} {a b : V} (h : ChordOK s chord a b)
    (hb : ¬ Interior s b) : ChordOK s (revWalk chord) b a where
  ne := revWalk_ne h.ne
  chain := revWalk_chain h.chain
  head := by
    rw [revWalk_head h.ne]; simp only [Dart.symm_toProd, Prod.fst_swap]; exact h.last
  last := by
    rw [revWalk_getLast h.ne]; simp only [Dart.symm_toProd, Prod.snd_swap]; exact h.head
  nd := by
    rw [revWalk_fsts, List.nodup_reverse, chain_snds_eq h.chain h.ne, h.last]
    have t : ((chord.map fun d => d.fst).tail).Nodup := by
      have := h.nd; rw [fsts_cons' chord h.ne] at this; exact (List.nodup_cons.mp this).2
    refine List.nodup_append.mpr ⟨t, List.nodup_singleton _, ?_⟩
    intro x hx hy
    rw [List.mem_singleton] at hy
    subst hy
    exact hb (h.inner _ hx)
  inner := by
    intro x hx
    rw [revWalk_fsts, chain_snds_eq h.chain h.ne, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.tail_cons, List.mem_reverse] at hx
    exact h.inner x hx
  touch := by
    intro e he
    simp only [revWalk, List.mem_map, List.mem_reverse] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [Dart.symm_symm]
    exact (h.touch e' he').symm

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V}

theorem verts_cut_one {X Y Z chord : List G.Dart} {Bv : List V}
    (hB : ∀ x ∈ (X ++ Y ++ Z).map (fun d => d.fst), x ∈ Bv) :
    ∀ x ∈ (chord ++ (Z ++ X)).map (fun d => d.fst), x ∈ Bv ∨ x ∈ chord.map fun d => d.fst := by
  intro x hx
  simp only [List.map_append, List.mem_append] at hx hB
  rcases hx with h|h|h
  · exact .inr h
  · exact .inl (hB x (.inr h))
  · exact .inl (hB x (.inl (.inl h)))

theorem verts_cut_two {X Y Z chord : List G.Dart} {Bv : List V} {b : V}
    (hc : chord.Chain' fun d e : G.Dart => d.snd = e.fst) (hne : chord ≠ [])
    (hlast : (chord.getLast hne).snd = b) (hb : b ∈ Bv)
    (hB : ∀ x ∈ (X ++ Y ++ Z).map (fun d => d.fst), x ∈ Bv) :
    ∀ x ∈ (Y ++ revWalk chord).map (fun d => d.fst), x ∈ Bv ∨ x ∈ chord.map fun d => d.fst := by
  intro x hx
  rw [List.map_append, List.mem_append, revWalk_fsts, List.mem_reverse,
    chain_snds_eq hc hne, List.mem_append, List.mem_singleton, hlast] at hx
  rcases hx with h|h|h
  · exact .inl (hB x (by simp only [List.map_append, List.mem_append]; exact .inl (.inr h)))
  · exact .inr (List.mem_of_mem_tail h)
  · exact .inl (h ▸ hb)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A closed list of darts with distinct start vertices. -/
def Closed (L : List G.Dart) : Prop :=
  ∃ hne : L ≠ [], L.Chain' (fun d e : G.Dart => d.snd = e.fst) ∧
    (L.getLast hne).snd = (L.head hne).fst ∧ (L.map fun d => d.fst).Nodup

variable (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
include hG euler

/-- Cutting a region along a chord between two distinct boundary vertices,
in the orientation where the chord starts at the start of `arc₂`. -/
theorem chord_cut_oriented {s : G.Dart → F2} (hs : s ∈ Inv R) (B : Bdry G)
    (hsB : D2 s = listChain B.L) {d_out : G.Dart} (hout : s d_out = 0)
    {chord : List G.Dart} {a b : V} (hc : ChordOK s chord a b)
    {X Y Z : List G.Dart} (eB : B.L = X ++ Y ++ Z) (hY : Y ≠ []) (hZ : Z ≠ [])
    (ha : (Y.head hY).fst = a) (hb : (Z.head hZ).fst = b) :
    ∃ x₁ ∈ Inv R, ∃ x₂ ∈ Inv R, D2 x₁ = listChain (chord ++ (Z ++ X)) ∧
      D2 x₂ = listChain (Y ++ revWalk chord) ∧ x₁ + x₂ = s ∧
      (∀ d, ¬ (x₁ d = 1 ∧ x₂ d = 1)) ∧ (∀ d, x₁ d = 1 → s d = 1) ∧ (∀ d, x₂ d = 1 → s d = 1) ∧
      Closed (chord ++ (Z ++ X)) ∧ Closed (Y ++ revWalk chord) ∧
      (∀ x ∈ (chord ++ (Z ++ X)).map (fun d => d.fst), x ∈ B.verts ∨ x ∈ chord.map fun d => d.fst) ∧
      (∀ x ∈ (Y ++ revWalk chord).map (fun d => d.fst), x ∈ B.verts ∨
        x ∈ chord.map fun d => d.fst) ∧ (∀ c ∈ chord ++ (Z ++ X), c ∈ B.L ∨ c ∈ chord ∨ c ∈ revWalk chord) ∧ (∀ c ∈ Y ++ revWalk chord, c ∈ B.L ∨ c ∈ chord ∨ c ∈ revWalk chord) := by
  have hBc := B.chain; have hBw := B.wrap; have hBn := B.nd
  simp only [eB] at hBc hBn
  have hBw' : ((X ++ Y ++ Z).getLast (by simp [hZ])).snd = ((X ++ Y ++ Z).head (by simp [hY])).fst := by
    have := B.wrap; simp only [eB] at this; exact this
  obtain ⟨ch, wr, nd, lc⟩ := arcs_of_split hY hZ hBc hBw' hBn
  have hZX : Z ++ X ≠ [] := List.append_ne_nil_of_left_ne_nil hZ _
  have lB : (Y ++ (Z ++ X)).length = B.m + 3 := by
    rw [← B.hm, eB]; simp; omega
  have avoid : ∀ x ∈ (chord.map fun d => d.fst).tail, x ∉ (Y ++ (Z ++ X)).map fun d => d.fst := by
    intro x hx hm
    apply B.not_interior R hs hsB (v := x) _ (hc.inner x hx)
    have : (Y ++ (Z ++ X)).Perm B.L := by
      rw [eB]
      have : Y ++ (Z ++ X) = (Y ++ Z) ++ X := by simp
      rw [this, List.append_assoc X]; exact List.perm_append_comm
    exact (this.map _).subset hm
  have c1 : (chord.getLast hc.ne).snd = ((Z ++ X).head hZX).fst := by
    rw [List.head_append_of_ne_nil hZ, hb]; exact hc.last
  have c0 : (chord.head hc.ne).fst = (Y.head hY).fst := by rw [ha]; exact hc.head
  obtain ⟨x₁, hx₁, x₂, hx₂, d₁, d₂, sum, dis, s₁, s₂⟩ := region_cut R hG euler hZX hY hc.ne lB ch wr nd
    hc.chain c0 c1 hc.nd avoid hs (by rw [hsB, eB, lc]) hout hc.touch
  obtain ⟨k1, n1, w1⟩ := cut_one hZX hY hc.ne ch wr nd hc.chain c0 c1 hc.nd avoid
  obtain ⟨k2, n2, w2⟩ := cut_two hZX hY hc.ne ch wr nd hc.chain c0 c1 hc.nd avoid
  have hBv : ∀ x ∈ (X ++ Y ++ Z).map (fun d => d.fst), x ∈ B.verts := by
    intro x hx; unfold Bdry.verts; rw [eB]; exact hx
  have hbB : b ∈ B.verts := by
    rw [← hb]; unfold Bdry.verts; rw [eB]
    exact List.mem_map_of_mem (List.mem_append_right _ (List.head_mem hZ))
  refine ⟨x₁, hx₁, x₂, hx₂, d₁, d₂, sum, dis, s₁, s₂, ⟨List.append_ne_nil_of_left_ne_nil hc.ne _,
    k1, ?_, n1⟩, ⟨List.append_ne_nil_of_left_ne_nil hY _, k2, ?_, n2⟩, verts_cut_one hBv,
    verts_cut_two hc.chain hc.ne hc.last hbB hBv, ?_, ?_⟩
  · rw [List.getLast_append_of_ne_nil _ hZX, List.head_append_of_ne_nil hc.ne]; exact w1
  · rw [List.getLast_append_of_ne_nil _ (revWalk_ne hc.ne), List.head_append_of_ne_nil hY]; exact w2
  · intro c hc'
    rcases List.mem_append.mp hc' with h|h
    · exact .inr (.inl h)
    · left; rw [eB]; rcases List.mem_append.mp h with h|h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
  · intro c hc'
    rcases List.mem_append.mp hc' with h|h
    · left; rw [eB]; exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact .inr (.inr h)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem revWalk_revWalk (L : List G.Dart) : revWalk (revWalk L) = L := by
  simp [revWalk, List.map_reverse, List.map_map, Function.comp_def, Dart.symm_symm]

omit [Fintype V] in
theorem mem_revWalk {L : List G.Dart} {e : G.Dart} : e ∈ revWalk L ↔ e.symm ∈ L := by
  simp only [revWalk, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨e', h, rfl⟩; rw [Dart.symm_symm]; exact h
  · intro h; exact ⟨e.symm, h, Dart.symm_symm e⟩

variable (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
include hG euler

/-- **Chord cut.** A region bounded by `B` is cut along a chord between two
distinct vertices of `B` into two disjoint regions bounded by closed lists;
each dart of the chord lies on one of them and its reverse on the other. -/
theorem chord_cut {s : G.Dart → F2} (hs : s ∈ Inv R) (B : Bdry G)
    (hsB : D2 s = listChain B.L) {d_out : G.Dart} (hout : s d_out = 0)
    {chord : List G.Dart} {a b : V} (hc : ChordOK s chord a b)
    (ha : a ∈ B.verts) (hb : b ∈ B.verts) (hab : a ≠ b) :
    ∃ L₁ L₂ : List G.Dart, ∃ x₁ ∈ Inv R, ∃ x₂ ∈ Inv R, D2 x₁ = listChain L₁ ∧
      D2 x₂ = listChain L₂ ∧ x₁ + x₂ = s ∧
      (∀ d, ¬ (x₁ d = 1 ∧ x₂ d = 1)) ∧ (∀ d, x₁ d = 1 → s d = 1) ∧ (∀ d, x₂ d = 1 → s d = 1) ∧
      Closed L₁ ∧ Closed L₂ ∧ (∀ e ∈ chord, (e ∈ L₁ ∧ e.symm ∈ L₂) ∨ (e.symm ∈ L₁ ∧ e ∈ L₂)) ∧
      (∀ x ∈ L₁.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ chord.map fun d => d.fst) ∧
      (∀ x ∈ L₂.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ chord.map fun d => d.fst) ∧
      (∀ c ∈ L₁, c ∈ B.L ∨ c ∈ chord ∨ c ∈ revWalk chord) ∧
      (∀ c ∈ L₂, c ∈ B.L ∨ c ∈ chord ∨ c ∈ revWalk chord) := by
  have revv : ∀ x ∈ (revWalk chord).map (fun d => d.fst), x ∈ B.verts ∨
      x ∈ chord.map fun d => d.fst := by
    intro x hx
    rw [revWalk_fsts, List.mem_reverse, chain_snds_eq hc.chain hc.ne, List.mem_append,
      List.mem_singleton, hc.last] at hx
    rcases hx with h|h
    · exact .inr (List.mem_of_mem_tail h)
    · exact .inl (h ▸ hb)
  have conv : ∀ {L : List G.Dart}, (∀ x ∈ L.map (fun d => d.fst), x ∈ B.verts ∨
      x ∈ (revWalk chord).map fun d => d.fst) →
      ∀ x ∈ L.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ chord.map fun d => d.fst := by
    intro L h x hx
    rcases h x hx with h'|h'
    · exact .inl h'
    · exact revv x h'
  obtain ⟨X, Y, Z, eB, hY, hZ, ⟨e1, e2⟩|⟨e1, e2⟩⟩ := split3 ha hb hab
  · obtain ⟨x₁, hx₁, x₂, hx₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂, v₁, v₂, k₁, k₂⟩ :=
      chord_cut_oriented R hG euler hs B hsB hout hc eB hY hZ e1 e2
    refine ⟨_, _, x₁, hx₁, x₂, hx₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂, fun e he => .inl ⟨?_, ?_⟩,
      v₁, v₂, k₁, k₂⟩
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (mem_revWalk.mpr (by rw [Dart.symm_symm]; exact he))
  · have hc' := hc.rev (B.not_interior R hs hsB hb)
    obtain ⟨x₁, hx₁, x₂, hx₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂, v₁, v₂, k₁, k₂⟩ :=
      chord_cut_oriented R hG euler hs B hsB hout hc' eB hY hZ e1 e2
    have flip : ∀ {L : List G.Dart}, (∀ c ∈ L, c ∈ B.L ∨ c ∈ revWalk chord ∨
        c ∈ revWalk (revWalk chord)) → ∀ c ∈ L, c ∈ B.L ∨ c ∈ chord ∨ c ∈ revWalk chord := by
      intro L h c hc
      rcases h c hc with h'|h'|h'
      · exact .inl h'
      · exact .inr (.inr h')
      · rw [revWalk_revWalk] at h'; exact .inr (.inl h')
    refine ⟨_, _, x₁, hx₁, x₂, hx₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂, fun e he => .inr ⟨?_, ?_⟩,
      conv v₁, conv v₂, flip k₁, flip k₂⟩
    · exact List.mem_append_left _ (mem_revWalk.mpr he)
    · rw [revWalk_revWalk]; exact List.mem_append_right _ he

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- The chord through a face dart whose two tree paths are disjoint is a chord
of the region between the two boundary vertices `hit d.fst`, `hit d.snd`. -/
theorem chordOf_ok {d : G.Dart} (hd : s d = 1)
    (disj : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) :
    ChordOK s (chordOf hr0 hpar hrs d) (hit hr0 hpar hrs d.fst) (hit hr0 hpar hrs d.snd) where
  ne := chordOf_ne hr0 hpar hrs d
  chain := chordOf_chain hr0 hpar hrs d
  head := chordOf_head hr0 hpar hrs d
  last := chordOf_last hr0 hpar hrs d
  nd := chordOf_nodup hr0 hpar hrs disj
  inner := chordOf_inner hr0 hpar hrs
  touch := chordOf_touch hr0 hpar hrs hd

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- A tree path avoiding the boundary of a region `X` and starting at a
vertex with a dart in `X` stays interior to `X`. -/
theorem path_interior_side {X : G.Dart → F2} (hX : X ∈ Inv R) {v : V}
    (off : ∀ u, OnPath hr0 hpar hrs v u → OffBoundary X u)
    {e : G.Dart} (he : e.fst = v) (hXe : X e = 1) :
    ∀ u, OnPath hr0 hpar hrs v u → Interior X u := by
  rintro u ⟨k, hk, rfl⟩
  induction k with
  | zero =>
    rcases interior_or_exterior R hX (off v ⟨0, hk, rfl⟩) with h|h
    · exact h
    · rw [h e he] at hXe; exact absurd hXe (by decide)
  | succ k ih =>
    have hi := ih (by omega)
    have ne : par^[k] v ≠ r := fun e' => hrs (e' ▸ interior_before hr0 hpar hrs v (by omega))
    have adj := (hpar _ ne).1
    rw [Function.iterate_succ_apply']
    rcases nbr_closure R hX hi adj.symm with h|h
    · exact h
    · exact absurd (off _ ⟨k + 1, hk, by rw [Function.iterate_succ_apply']⟩) h

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A closed list of length at least three is a boundary. -/
def Bdry.ofClosed {L : List G.Dart} (h : Closed L) (h3 : 3 ≤ L.length) : Bdry G where
  L := L
  m := L.length - 3
  hm := by omega
  chain := h.2.1
  wrap := h.2.2.1
  nd := h.2.2.2

omit [Fintype V] in
theorem Bdry.ofClosed_L {L : List G.Dart} (h : Closed L) (h3 : 3 ≤ L.length) :
    (Bdry.ofClosed h h3).L = L := rfl

variable (R : Rotation G) (hG : G.Connected)
include hG

/-- A nonempty region vanishing somewhere has a boundary of length at least three. -/
theorem closed_length {L : List G.Dart} (hL : Closed L) {x : G.Dart → F2} (hx : x ∈ Inv R)
    (hxL : D2 x = listChain L) {d₀ d₁ : G.Dart} (h0 : x d₀ = 0) (h1 : x d₁ = 1) :
    3 ≤ L.length := by
  obtain ⟨hne, ch, wr, nd⟩ := hL
  by_contra hl
  push_neg at hl
  have zero : listChain L = 0 := by
    match L, hne, hl, ch, wr, nd with
    | [a], _, _, _, wr, _ =>
      exfalso; simp only [List.getLast_singleton, List.head_cons] at wr; exact a.adj.ne wr.symm
    | [a, b], _, _, ch, wr, nd =>
      simp only [List.chain'_cons, List.chain'_singleton, and_true] at ch
      simp only [List.getLast_cons, List.getLast_singleton, List.head_cons] at wr
      have hb : b = a.symm := (Dart.ext_iff _ _).mpr (Prod.ext ch.symm wr)
      subst hb
      simp only [listChain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pairf_symm]
      funext e; simp only [Pi.add_apply, Pi.zero_apply]
      exact (by decide : ∀ t : F2, t + t = 0) _
  rw [zero] at hxL
  have := inv_ker_const R hG hx (LinearMap.mem_ker.mpr hxL) d₀ d₁
  rw [h0, h1] at this
  exact absurd this (by decide)

end Q33.PhaseC

