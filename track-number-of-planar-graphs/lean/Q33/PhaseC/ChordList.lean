import Q33.PhaseC.CycleList

/-!
# Cutting a cycle list along a chord

`B = arc₂ ++ arc₁` is the boundary of a region, read as a closed list of
darts starting at `w₁` (`arc₂` runs from `w₁` to `w₂`, `arc₁` from `w₂` back
to `w₁`). A chord is a walk from `w₁` to `w₂` with distinct vertices whose
inner vertices avoid `B`. Then `chord ++ arc₁` and `arc₂ ++ reverse chord`
are closed lists with distinct start vertices, and their chains add up to
the chain of `B` (`chord_lists`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}

/-- The reversed walk. -/
def revWalk (L : List G.Dart) : List G.Dart := L.reverse.map Dart.symm

theorem revWalk_chain {L : List G.Dart} (h : L.Chain' fun d e => d.snd = e.fst) :
    (revWalk L).Chain' fun d e => d.snd = e.fst := by
  unfold revWalk
  rw [List.chain'_map, List.chain'_reverse]
  refine h.imp fun a b hab => ?_
  simp only [flip, Dart.symm_toProd, Prod.snd_swap, Prod.fst_swap]
  exact hab.symm

theorem revWalk_fsts (L : List G.Dart) :
    (revWalk L).map (fun d => d.fst) = (L.map fun d => d.snd).reverse := by
  simp [revWalk, List.map_reverse, Function.comp_def]

theorem chain_snds_eq {L : List G.Dart} (h : L.Chain' fun d e => d.snd = e.fst) (hne : L ≠ []) :
    L.map (fun d => d.snd) = (L.map fun d => d.fst).tail ++ [(L.getLast hne).snd] := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.chain'_cons] at h
      have := ih h.2 (by simp)
      simp only [List.map_cons, List.tail_cons, List.cons_append] at this ⊢
      rw [h.1, this]
      simp

theorem listChain_rev (L : List G.Dart) : listChain (revWalk L) = listChain L := by
  unfold revWalk; exact listChain_reverse_symm L

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V}


section
variable {arc₁ arc₂ chord : List G.Dart} (ne1 : arc₁ ≠ []) (ne2 : arc₂ ≠ []) (nec : chord ≠ [])
  (hB : (arc₂ ++ arc₁).Chain' (fun d e : G.Dart => d.snd = e.fst))
  (wrapB : (arc₁.getLast ne1).snd = (arc₂.head ne2).fst)
  (ndB : ((arc₂ ++ arc₁).map fun d => d.fst).Nodup)
  (hc : chord.Chain' (fun d e : G.Dart => d.snd = e.fst)) (c0 : (chord.head nec).fst = (arc₂.head ne2).fst)
  (c1 : (chord.getLast nec).snd = (arc₁.head ne1).fst)
  (ndc : (chord.map fun d => d.fst).Nodup)
  (avoid : ∀ x ∈ (chord.map fun d => d.fst).tail, x ∉ (arc₂ ++ arc₁).map fun d => d.fst)
include ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid

omit ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid in
theorem fsts_cons' (L : List G.Dart) (h : L ≠ []) :
    L.map (fun d => d.fst) = (L.head h).fst :: (L.map fun d => d.fst).tail := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- The first cycle `chord ++ arc₁`. -/
theorem cut_one :
    (chord ++ arc₁).Chain' (fun d e : G.Dart => d.snd = e.fst) ∧
    ((chord ++ arc₁).map fun d => d.fst).Nodup ∧
    (arc₁.getLast ne1).snd = (chord.head nec).fst := by
  rw [List.chain'_append] at hB
  refine ⟨List.chain'_append.mpr ⟨hc, hB.2.1, ?_⟩, ?_, wrapB.trans c0.symm⟩
  · intro x hx y hy
    rw [List.getLast?_eq_getLast nec, Option.mem_some_iff] at hx
    rw [List.head?_eq_head ne1, Option.mem_some_iff] at hy
    subst hx hy; exact c1
  · rw [List.map_append]
    rw [List.map_append, List.nodup_append] at ndB
    refine List.nodup_append.mpr ⟨ndc, ndB.2.1, ?_⟩
    intro x hx hy
    rw [fsts_cons' chord nec] at hx
    rcases List.mem_cons.mp hx with h|h
    · exact ndB.2.2 (by rw [h, c0, fsts_cons' arc₂ ne2]; exact List.mem_cons_self) hy
    · exact avoid x h (by rw [List.map_append]; exact List.mem_append_right _ hy)

omit ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid in
theorem revWalk_ne {L : List G.Dart} (h : L ≠ []) : revWalk L ≠ [] := by
  simp [revWalk, h]

omit ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid in
theorem revWalk_head {L : List G.Dart} (h : L ≠ []) :
    (revWalk L).head (revWalk_ne h) = (L.getLast h).symm := by
  simp [revWalk, List.head_reverse]

omit ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid in
theorem revWalk_getLast {L : List G.Dart} (h : L ≠ []) :
    (revWalk L).getLast (revWalk_ne h) = (L.head h).symm := by
  simp [revWalk, List.getLast_reverse]

omit wrapB in
/-- The second cycle `arc₂ ++ reverse chord`. -/
theorem cut_two :
    (arc₂ ++ revWalk chord).Chain' (fun d e : G.Dart => d.snd = e.fst) ∧
    ((arc₂ ++ revWalk chord).map fun d => d.fst).Nodup ∧
    ((revWalk chord).getLast (revWalk_ne nec)).snd = (arc₂.head ne2).fst := by
  rw [List.chain'_append] at hB
  have j : (arc₂.getLast ne2).snd = (arc₁.head ne1).fst := by
    apply hB.2.2
    · rw [List.getLast?_eq_getLast ne2]; rfl
    · rw [List.head?_eq_head ne1]; rfl
  refine ⟨List.chain'_append.mpr ⟨hB.1, revWalk_chain hc, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    rw [List.getLast?_eq_getLast ne2, Option.mem_some_iff] at hx
    rw [List.head?_eq_head (revWalk_ne nec), Option.mem_some_iff, revWalk_head nec] at hy
    subst hx hy
    simp only [Dart.symm_toProd, Prod.fst_swap]
    rw [j, c1]
  · rw [List.map_append, revWalk_fsts, chain_snds_eq hc nec]
    rw [List.map_append, List.nodup_append] at ndB
    have w2 : (arc₁.head ne1).fst ∈ arc₁.map fun d => d.fst := by
      rw [fsts_cons' arc₁ ne1]; exact List.mem_cons_self
    have tl : ((chord.map fun d => d.fst).tail).Nodup := by
      rw [fsts_cons' chord nec] at ndc; exact (List.nodup_cons.mp ndc).2
    refine List.nodup_append.mpr ⟨ndB.1, ?_, ?_⟩
    · rw [List.nodup_reverse, c1]
      refine List.nodup_append.mpr ⟨tl, List.nodup_singleton _, ?_⟩
      intro x hx hy
      rw [List.mem_singleton] at hy
      subst hy
      exact avoid _ hx (by rw [List.map_append]; exact List.mem_append_right _ w2)
    · intro x hx hy
      rw [List.mem_reverse, List.mem_append, List.mem_singleton, c1] at hy
      rcases hy with h|h
      · exact avoid x h (by rw [List.map_append]; exact List.mem_append_left _ hx)
      · subst h; exact ndB.2.2 hx w2
  · rw [revWalk_getLast nec]
    simp only [Dart.symm_toProd, Prod.snd_swap]
    exact c0

omit ne1 ne2 nec hB wrapB ndB hc c0 c1 ndc avoid in
theorem cut_chains (arc₁ arc₂ chord : List G.Dart) :
    listChain (chord ++ arc₁) + listChain (arc₂ ++ revWalk chord) = listChain (arc₂ ++ arc₁) := by
  rw [listChain_append, listChain_append, listChain_append, listChain_rev]
  funext d
  simp only [Pi.add_apply]
  have : ∀ a b c : F2, a + b + (c + a) = c + b := by decide
  exact this _ _ _

end

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V}

/-- Splitting a closed list `X ++ Y ++ Z` into the arcs `Y` and `Z ++ X`. -/
theorem arcs_of_split {X Y Z : List G.Dart} (hY : Y ≠ []) (hZ : Z ≠ [])
    (hB : (X ++ Y ++ Z).Chain' fun d e : G.Dart => d.snd = e.fst)
    (wrap : ((X ++ Y ++ Z).getLast (by simp [hZ])).snd = ((X ++ Y ++ Z).head (by simp [hY])).fst)
    (nd : ((X ++ Y ++ Z).map fun d => d.fst).Nodup) :
    (Y ++ (Z ++ X)).Chain' (fun d e : G.Dart => d.snd = e.fst) ∧
    ((Z ++ X).getLast (by simp [hZ])).snd = (Y.head hY).fst ∧
    ((Y ++ (Z ++ X)).map fun d => d.fst).Nodup ∧
    listChain (Y ++ (Z ++ X)) = listChain (X ++ Y ++ Z) := by
  rw [List.append_assoc] at hB
  rw [List.chain'_append] at hB
  obtain ⟨cX, cYZ, jX⟩ := hB
  rw [List.chain'_append] at cYZ
  obtain ⟨cY, cZ, jY⟩ := cYZ
  have hlast : (X ++ Y ++ Z).getLast (by simp [hZ]) = Z.getLast hZ :=
    List.getLast_append_of_ne_nil _ hZ
  have perm : (Y ++ (Z ++ X)).Perm (X ++ Y ++ Z) := by
    have : Y ++ (Z ++ X) = (Y ++ Z) ++ X := by simp
    rw [this, List.append_assoc X]; exact List.perm_append_comm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.chain'_append.mpr ⟨cY, List.chain'_append.mpr ⟨cZ, cX, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [List.getLast?_eq_getLast hZ, Option.mem_some_iff] at hx
      subst hx
      rw [hlast] at wrap
      cases X with
      | nil => simp at hy
      | cons a t =>
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hy
        rw [wrap]; rfl
    · intro x hx y hy
      rw [List.head?_eq_head (List.append_ne_nil_of_left_ne_nil hZ X),
        List.head_append_of_ne_nil hZ] at hy
      exact jY x hx y (by rw [List.head?_eq_head hZ]; exact hy)
  · by_cases hX : X = []
    · subst hX
      simp only [List.append_nil]
      rw [hlast] at wrap
      convert wrap using 2
      simp [List.head_append_of_ne_nil hY]
    · rw [List.getLast_append_of_ne_nil _ hX]
      apply jX
      · rw [List.getLast?_eq_getLast hX]; rfl
      · rw [List.head?_append, List.head?_eq_head hY]; rfl
  · exact (perm.map _).nodup_iff.mpr nd
  · unfold listChain
    exact (perm.map _).sum_eq

end Q33.PhaseC
