import Q33.PhaseC.Orient

/-!
# Explicit boundaries of the regions of a tripod step

The cut lemmas only record which darts can occur in the boundary lists of
the parts. Here the boundary of each part is identified with an explicit
closed walk `arc ++ revWalk chord`, made of an arc of the parent boundary
between two hits and the chord of a rotated face dart.

The tool is `explicit_bdry`: a region `Z` inside `s` has boundary chain equal
to the chain of a closed walk `M` once the two agree off `∂s` and at one dart
of `∂s`, since their difference is an even chain supported on the cycle `∂s`
(`SimpleCycle.even_constant`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

omit [Fintype V] in
/-- The chain of a list vanishes off the edges of its darts. -/
theorem listChain_zero {L : List G.Dart} {e : G.Dart} (h1 : e ∉ L) (h2 : e.symm ∉ L) :
    listChain L e = 0 := by
  by_contra h
  obtain ⟨b, hb, rfl|rfl⟩ := listChain_supp h
  · exact h1 hb
  · exact h2 (by rw [Dart.symm_symm]; exact hb)

omit [Fintype V] in
/-- The chain of a list counts the darts on an edge. -/
theorem listChain_count (L : List G.Dart) (e : G.Dart) :
    listChain L e = ((L.count e + L.count e.symm : ℕ) : F2) := by
  induction L with
  | nil => simp [listChain]
  | cons a t ih =>
    unfold listChain at ih ⊢
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    simp only [pairf, Pi.add_apply, Pi.single_apply, List.count_cons, beq_iff_eq]
    by_cases h1 : e = a
    · subst h1
      have h2 : ¬ e = e.symm := fun h => e.symm_ne h.symm
      have h3 : ¬ e = e.symm.symm.symm := by rw [Dart.symm_symm]; exact h2
      simp only [if_true, h2, if_false, Dart.symm_symm]
      push_cast; ring
    · by_cases h2 : e = a.symm
      · subst h2
        have h3 : ¬ a = a.symm := fun h => a.symm_ne h.symm
        simp only [h1, if_false, if_true, Dart.symm_symm, h3]
        push_cast; ring
      · have h3 : ¬ a = e := fun h => h1 h.symm
        have h4 : ¬ a = e.symm := fun h => h2 (by rw [h, Dart.symm_symm])
        simp only [h1, h2, h3, h4, if_false]
        push_cast; ring

omit [Fintype V] in
/-- On a path (a walk with distinct vertices), the chain is `1` on every dart. -/
theorem listChain_path {L : List G.Dart} (hc : L.Chain' fun d e : G.Dart => d.snd = e.fst)
    (hne : L ≠ []) (nd : (L.map fun d => d.fst).Nodup) (hl : (L.getLast hne).snd ∉ L.map fun d => d.fst)
    {e : G.Dart} (he : e ∈ L) : listChain L e = 1 := by
  have ndL : L.Nodup := List.Nodup.of_map _ nd
  have c1 : L.count e = 1 := List.count_eq_one_of_mem ndL he
  have c0 : L.count e.symm = 0 := by
    rw [List.count_eq_zero]
    intro hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hs
    have inj := List.nodup_iff_injective_getElem.mp nd
    have fj : (L[j]).fst = (L[i]).snd := by rw [hje]; rfl
    have sj : (L[j]).snd = (L[i]).fst := by rw [hje]; rfl
    by_cases hi1 : i + 1 < L.length
    · have ch := List.chain'_iff_get.mp hc i (by omega)
      simp only [List.get_eq_getElem] at ch
      have : j = i + 1 := by
        have := inj (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨i + 1, by simpa using hi1⟩)
          (by simp only [List.getElem_map]; rw [fj, ch])
        simpa using this
      subst this
      by_cases hi2 : i + 2 < L.length
      · have ch2 := List.chain'_iff_get.mp hc (i + 1) (by omega)
        simp only [List.get_eq_getElem] at ch2
        have := inj (a₁ := ⟨i + 2, by simpa using hi2⟩) (a₂ := ⟨i, by simpa using hi⟩)
          (by simp only [List.getElem_map]; rw [← ch2, sj])
        simp at this
      · apply hl
        rw [List.getLast_eq_getElem]
        have : L.length - 1 = i + 1 := by omega
        simp only [this]
        rw [sj]; exact List.mem_map_of_mem (List.getElem_mem _)
    · apply hl
      rw [List.getLast_eq_getElem]
      have : L.length - 1 = i := by omega
      simp only [this]
      rw [← fj]; exact List.mem_map_of_mem (List.getElem_mem _)
  rw [listChain_count, c1, c0]; rfl

omit [Fintype V] in
theorem listChain_symm_eq (L : List G.Dart) (e : G.Dart) : listChain L e.symm = listChain L e :=
  (listChain_mem L) e

/-- **Explicit boundaries.** Let `B` bound `s`. If the boundary chain of a
region agrees with the chain of a closed walk `M` off `∂s` and at one dart of
`B`, they are equal. -/
theorem explicit_bdry {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (B : Bdry G) {M : List G.Dart}
    (hM : M ≠ []) (cM : M.Chain' fun d e : G.Dart => d.snd = e.fst)
    (wM : (M.getLast hM).snd = (M.head hM).fst)
    (off : ∀ e, listChain B.L e = 0 → D2 Z e = listChain M e)
    {b : G.Dart} (hb : b ∈ B.L) (hZb : D2 Z b = listChain M b) : D2 Z = listChain M := by
  set E := D2 Z + listChain M
  have hE : E ∈ Sym G := (Sym G).add_mem (D2_mem_sym Z) (listChain_mem M)
  have dE : D1 E = 0 := by
    simp only [E, map_add, D1_D2 R hZ, D1_listChain_closed hM cM wM, add_zero]
  have supp : ∀ d, E d ≠ 0 → ∃ i, d = B.cyc.c i ∨ d = (B.cyc.c i).symm := by
    intro d hd
    have hB : listChain B.L d ≠ 0 := by
      intro h0; apply hd
      change D2 Z d + listChain M d = 0
      rw [off d h0]; exact F2_self _
    obtain ⟨e, he, rfl|rfl⟩ := listChain_supp hB
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨⟨i, by have := B.hm; omega⟩, .inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨⟨i, by have := B.hm; omega⟩, .inr rfl⟩
  have const := B.cyc.even_constant hE dE supp
  have Eb : E b = 0 := by
    change D2 Z b + listChain M b = 0
    rw [hZb]; exact F2_self _
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hm := B.hm
  have E0 : E (B.cyc.c 0) = 0 := by
    rw [← const ⟨i, by omega⟩]; exact Eb
  have Eall : ∀ d, E d = 0 := by
    intro d
    by_cases hd : E d = 0
    · exact hd
    · obtain ⟨j, rfl|rfl⟩ := supp d hd
      · rw [const j]; exact E0
      · rw [hE, const j]; exact E0
  funext d
  have := Eall d
  change D2 Z d + listChain M d = 0 at this
  rcases F2_cases (D2 Z d) with q|q <;> rcases F2_cases (listChain M d) with q'|q' <;>
    rw [q, q'] at this ⊢ <;> first | rfl | exact absurd this (by decide)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V}

/-- A rotation of a closed list is closed, with the same chain and darts. -/
theorem closed_rotate {A C : List G.Dart} (hA : A ≠ []) (hC : C ≠ []) (h : Closed (A ++ C)) :
    Closed (C ++ A) ∧ listChain (C ++ A) = listChain (A ++ C) ∧ ∀ e, e ∈ C ++ A ↔ e ∈ A ++ C := by
  obtain ⟨hne, ch, wr, nd⟩ := h
  rw [List.chain'_append] at ch
  obtain ⟨cA, cC, j⟩ := ch
  have perm : (C ++ A).Perm (A ++ C) := List.perm_append_comm
  refine ⟨⟨List.append_ne_nil_of_left_ne_nil hC _, List.chain'_append.mpr ⟨cC, cA, ?_⟩, ?_,
    (perm.map _).nodup_iff.mpr nd⟩, (perm.map _).sum_eq, fun e => perm.mem_iff⟩
  · intro x hx y hy
    rw [List.getLast?_eq_getLast hC, Option.mem_some_iff] at hx
    rw [List.head?_eq_head hA, Option.mem_some_iff] at hy
    subst hx hy
    rw [List.getLast_append_of_ne_nil _ hC, List.head_append_of_ne_nil hA] at wr
    exact wr
  · rw [List.getLast_append_of_ne_nil _ hA, List.head_append_of_ne_nil hC]
    exact j _ (by rw [List.getLast?_eq_getLast hA]; rfl) _ (by rw [List.head?_eq_head hC]; rfl)

/-- Two vertices of a boundary cycle split it into two arcs. -/
theorem two_arcs (B : Bdry G) {x y : V} (hx : x ∈ B.verts) (hy : y ∈ B.verts) (hxy : x ≠ y) :
    ∃ P Q : List G.Dart, ∃ hP : P ≠ [], ∃ hQ : Q ≠ [], Closed (P ++ Q) ∧
      listChain (P ++ Q) = listChain B.L ∧ (∀ e, e ∈ P ++ Q ↔ e ∈ B.L) ∧
      (P.head hP).fst = x ∧ (Q.head hQ).fst = y := by
  have cB : Closed B.L := ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩
  obtain ⟨X, Y, Z, eB, hY, hZ, ⟨e1, e2⟩|⟨e1, e2⟩⟩ := split3 hx hy hxy
  · by_cases hX : X = []
    · subst hX
      simp only [List.nil_append] at eB
      exact ⟨Y, Z, hY, hZ, eB ▸ cB, by rw [eB], fun e => by rw [eB], e1, e2⟩
    · have c' : Closed (X ++ (Y ++ Z)) := by rw [← List.append_assoc, ← eB]; exact cB
      obtain ⟨cl, lc, mem⟩ := closed_rotate hX (List.append_ne_nil_of_left_ne_nil hY _) c'
      refine ⟨Y, Z ++ X, hY, List.append_ne_nil_of_left_ne_nil hZ _, ?_, ?_, ?_, e1, ?_⟩
      · rw [← List.append_assoc]; exact cl
      · rw [← List.append_assoc, lc, eB, List.append_assoc]
      · intro e; rw [← List.append_assoc, mem, eB, List.append_assoc]
      · rw [List.head_append_of_ne_nil hZ]; exact e2
  · have c' : Closed ((X ++ Y) ++ Z) := eB ▸ cB
    obtain ⟨cl, lc, mem⟩ := closed_rotate (List.append_ne_nil_of_right_ne_nil _ hY) hZ c'
    refine ⟨Z ++ X, Y, List.append_ne_nil_of_left_ne_nil hZ _, hY, ?_, ?_, ?_, ?_, e1⟩
    · rw [List.append_assoc]; exact cl
    · rw [List.append_assoc, lc, eB]
    · intro e; rw [List.append_assoc, mem, eB]
    · rw [List.head_append_of_ne_nil hZ]; exact e2

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V}

/-- The reverse of a closed list is closed. -/
theorem closed_revWalk {L : List G.Dart} (h : Closed L) : Closed (revWalk L) := by
  obtain ⟨hne, ch, wr, nd⟩ := h
  refine ⟨revWalk_ne hne, revWalk_chain ch, ?_, ?_⟩
  · rw [revWalk_getLast hne, revWalk_head hne]
    simp only [Dart.symm_toProd, Prod.snd_swap, Prod.fst_swap]
    exact wr.symm
  · rw [revWalk_fsts, List.nodup_reverse, chain_snds_eq ch hne, wr]
    rw [fsts_cons' L hne] at nd
    exact List.perm_append_comm.nodup_iff.mpr (by simpa using nd)

/-- Splitting a list at a vertex. -/
theorem split_at_vert {L : List G.Dart} {x : V} (hx : x ∈ L.map fun d => d.fst) :
    ∃ L₁ L₂ : List G.Dart, ∃ h₂ : L₂ ≠ [], L = L₁ ++ L₂ ∧ (L₂.head h₂).fst = x := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hd
  exact ⟨s, d :: t, List.cons_ne_nil _ _, rfl, rfl⟩

theorem fst_mem_of_mem {L : List G.Dart} {e : G.Dart} (h : e ∈ L) : e.fst ∈ L.map fun d => d.fst :=
  List.mem_map_of_mem h

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- **Three arcs.** Three vertices `w₁, w₂, w₃` of a boundary cycle split it
into arcs `A₃ : w₁ → w₂`, `A₁ : w₂ → w₃`, `A₂ : w₃ → w₁` (each avoiding the
third vertex), in the orientation of the cycle or the reverse one. -/
theorem three_arcs (B : Bdry G) {w₁ w₂ w₃ : V} (h₁ : w₁ ∈ B.verts) (h₂ : w₂ ∈ B.verts)
    (h₃ : w₃ ∈ B.verts) (n12 : w₁ ≠ w₂) (n23 : w₂ ≠ w₃) (n13 : w₁ ≠ w₃) :
    ∃ A₃ A₁ A₂ : List G.Dart, ∃ k₃ : A₃ ≠ [], ∃ k₁ : A₁ ≠ [], ∃ k₂ : A₂ ≠ [],
      Closed (A₃ ++ A₁ ++ A₂) ∧ listChain (A₃ ++ A₁ ++ A₂) = listChain B.L ∧
      (∀ e ∈ A₃ ++ A₁ ++ A₂, e ∈ B.L ∨ e.symm ∈ B.L) ∧
      (A₃.head k₃).fst = w₁ ∧ (A₁.head k₁).fst = w₂ ∧ (A₂.head k₂).fst = w₃ := by
  obtain ⟨P, Q, hP, hQ, cl, lc, mem, eP, eQ⟩ := two_arcs B h₁ h₂ n12
  have w3m : w₃ ∈ (P ++ Q).map fun d => d.fst := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h₃
    exact List.mem_map_of_mem ((mem e).mpr he)
  rw [List.map_append, List.mem_append] at w3m
  rcases w3m with hw|hw
  · -- `w₃` on `P`: use the reversed orientation
    obtain ⟨P₁, P₂, hP₂, rfl, eP₂⟩ := split_at_vert hw
    have hP₁ : P₁ ≠ [] := by
      rintro rfl; simp only [List.nil_append] at eP; exact n13 (eP.symm.trans eP₂)
    have cr := closed_revWalk cl
    refine ⟨revWalk Q, revWalk P₂, revWalk P₁, revWalk_ne hQ, revWalk_ne hP₂, revWalk_ne hP₁, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · have : revWalk (P₁ ++ P₂ ++ Q) = revWalk Q ++ revWalk P₂ ++ revWalk P₁ := by
        simp [revWalk, List.reverse_append]
      rw [← this]; exact cr
    · have : listChain (revWalk Q ++ revWalk P₂ ++ revWalk P₁) = listChain (P₁ ++ P₂ ++ Q) := by
        rw [← listChain_rev (P₁ ++ P₂ ++ Q)]; simp [revWalk, List.reverse_append]
      rw [this, lc]
    · intro e he
      right
      apply (mem e.symm).mp
      simp only [List.mem_append, mem_revWalk] at he ⊢
      tauto
    · rw [revWalk_head hQ]
      simp only [Dart.symm_toProd, Prod.fst_swap]
      -- the last dart of `Q` ends at `w₁`
      obtain ⟨_, ch, wr, _⟩ := cl
      rw [List.getLast_append_of_ne_nil _ hQ, List.head_append_of_ne_nil
        (List.append_ne_nil_of_left_ne_nil hP₁ _), List.head_append_of_ne_nil hP₁] at wr
      rw [wr]; rw [List.head_append_of_ne_nil hP₁] at eP; exact eP
    · rw [revWalk_head hP₂]
      simp only [Dart.symm_toProd, Prod.fst_swap]
      obtain ⟨_, ch, _, _⟩ := cl
      rw [List.append_assoc, List.chain'_append] at ch
      have := (List.chain'_append.mp ch.2.1).2.2 _ (by rw [List.getLast?_eq_getLast hP₂]; rfl) _
        (by rw [List.head?_eq_head hQ]; rfl)
      rw [this]; exact eQ
    · rw [revWalk_head hP₁]
      simp only [Dart.symm_toProd, Prod.fst_swap]
      obtain ⟨_, ch, _, _⟩ := cl
      rw [List.append_assoc, List.chain'_append] at ch
      have := ch.2.2 _ (by rw [List.getLast?_eq_getLast hP₁]; rfl) _
        (by rw [List.head?_append, List.head?_eq_head hP₂]; rfl)
      rw [this]; exact eP₂
  · obtain ⟨Q₁, Q₂, hQ₂, rfl, eQ₂⟩ := split_at_vert hw
    have hQ₁ : Q₁ ≠ [] := by
      rintro rfl; simp only [List.nil_append] at eQ; exact n23 (eQ.symm.trans eQ₂)
    refine ⟨P, Q₁, Q₂, hP, hQ₁, hQ₂, by rw [List.append_assoc]; exact cl,
      by rw [List.append_assoc]; exact lc, fun e he => .inl ((mem e).mp (by
        rw [← List.append_assoc]; exact he)), eP, ?_, eQ₂⟩
    rw [List.head_append_of_ne_nil hQ₁] at eQ; exact eQ

end Q33.PhaseC
