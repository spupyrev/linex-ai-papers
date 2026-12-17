import Q33.PhaseC.TreePath
import Q33.PhaseC.ChordList

/-!
# The chord through a face of the region (`sec:tripod-decomposition`)

For a dart `d` of a face of the region, the chord runs from the boundary
vertex `hit d.fst` down the tree path to `d.fst`, along `d`, and up the tree
path of `d.snd` to `hit d.snd`. When the two tree paths are disjoint (as for
two vertices of the tricoloured face, `tripod_step_arcs`), the chord is a walk
with distinct vertices whose inner vertices are interior and whose darts
touch the region (`chordOf_props`). These are the hypotheses of `region_cut`.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

theorem iter_ne_root (v : V) : ∀ i < hitN hr0 hpar hrs v, par^[i] v ≠ r :=
  fun i hi e => hrs (e ▸ interior_before hr0 hpar hrs v hi)

/-- The tree path from `v` to the boundary. -/
noncomputable def pathTo (v : V) : List G.Dart :=
  upDarts hpar v (hitN hr0 hpar hrs v) (iter_ne_root hr0 hpar hrs v)

theorem pathTo_length (v : V) : (pathTo hr0 hpar hrs v).length = hitN hr0 hpar hrs v :=
  upDarts_length _ _ _ _

theorem pathTo_mem {v : V} {e : G.Dart} (h : e ∈ pathTo hr0 hpar hrs v) :
    OnPath hr0 hpar hrs v e.fst ∧ (OnPath hr0 hpar hrs v e.snd ∨ e.snd = hit hr0 hpar hrs v) := by
  obtain ⟨i, hi, h1, h2⟩ := upDarts_mem hpar h
  refine ⟨⟨i, hi, h1.symm⟩, ?_⟩
  by_cases hl : i + 1 < hitN hr0 hpar hrs v
  · exact .inl ⟨i + 1, hl, h2.symm⟩
  · right; rw [h2]; unfold hit; congr 1; omega

theorem pathTo_touch {v : V} {e : G.Dart} (h : e ∈ pathTo hr0 hpar hrs v) : s e = 1 :=
  onPath_interior hr0 hpar hrs (pathTo_mem hr0 hpar hrs h).1 e rfl

theorem pathTo_head {v : V} (h : pathTo hr0 hpar hrs v ≠ []) :
    ((pathTo hr0 hpar hrs v).head h).fst = v := by
  rw [List.head_eq_getElem]
  exact (upDarts_get hpar v _ _ 0 _).1

theorem pathTo_last {v : V} (h : pathTo hr0 hpar hrs v ≠ []) :
    ((pathTo hr0 hpar hrs v).getLast h).snd = hit hr0 hpar hrs v := by
  rw [List.getLast_eq_getElem]
  have hl := pathTo_length hr0 hpar hrs v
  have hpos : 0 < hitN hr0 hpar hrs v := by
    rw [← hl]; exact List.length_pos_iff.mpr h
  have := (upDarts_get hpar v (hitN hr0 hpar hrs v) (iter_ne_root hr0 hpar hrs v)
    ((pathTo hr0 hpar hrs v).length - 1) (by unfold pathTo at *; omega)).2
  unfold pathTo at *
  rw [this]
  unfold hit; congr 1
  rw [upDarts_length]
  omega

theorem pathTo_nil_hit {v : V} (h : pathTo hr0 hpar hrs v = []) : hit hr0 hpar hrs v = v := by
  have := pathTo_length hr0 hpar hrs v
  rw [h] at this
  unfold hit; rw [← this]; rfl

/-- The chord through the dart `d`. -/
noncomputable def chordOf (d : G.Dart) : List G.Dart :=
  revWalk (pathTo hr0 hpar hrs d.fst) ++ d :: pathTo hr0 hpar hrs d.snd

theorem chordOf_ne (d : G.Dart) : chordOf hr0 hpar hrs d ≠ [] := by simp [chordOf]

theorem chordOf_chain (d : G.Dart) :
    (chordOf hr0 hpar hrs d).Chain' fun a b : G.Dart => a.snd = b.fst := by
  unfold chordOf
  refine List.chain'_append.mpr ⟨revWalk_chain (upDarts_chain _ _ _ _), ?_, ?_⟩
  · refine List.chain'_cons'.mpr ⟨?_, upDarts_chain _ _ _ _⟩
    intro y hy
    by_cases h : pathTo hr0 hpar hrs d.snd = []
    · rw [h] at hy; simp at hy
    · change y ∈ (pathTo hr0 hpar hrs d.snd).head? at hy
      rw [List.head?_eq_head h, Option.mem_some_iff] at hy
      subst hy
      exact (pathTo_head hr0 hpar hrs h).symm
  · intro x hx y hy
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hy
    by_cases h : pathTo hr0 hpar hrs d.fst = []
    · simp [h, revWalk] at hx
    · rw [List.getLast?_eq_getLast (revWalk_ne h), Option.mem_some_iff, revWalk_getLast h] at hx
      subst hx
      simp only [Dart.symm_toProd, Prod.snd_swap]
      exact pathTo_head hr0 hpar hrs h

theorem chordOf_head (d : G.Dart) :
    ((chordOf hr0 hpar hrs d).head (chordOf_ne hr0 hpar hrs d)).fst = hit hr0 hpar hrs d.fst := by
  unfold chordOf
  by_cases h : pathTo hr0 hpar hrs d.fst = []
  · simp only [h, revWalk, List.reverse_nil, List.map_nil, List.nil_append, List.head_cons]
    exact (pathTo_nil_hit hr0 hpar hrs h).symm
  · rw [List.head_append_of_ne_nil (revWalk_ne h), revWalk_head h]
    simp only [Dart.symm_toProd, Prod.fst_swap]
    exact pathTo_last hr0 hpar hrs h

theorem chordOf_last (d : G.Dart) :
    ((chordOf hr0 hpar hrs d).getLast (chordOf_ne hr0 hpar hrs d)).snd = hit hr0 hpar hrs d.snd := by
  unfold chordOf
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  by_cases h : pathTo hr0 hpar hrs d.snd = []
  · simp only [h, List.getLast_singleton]
    exact (pathTo_nil_hit hr0 hpar hrs h).symm
  · rw [List.getLast_cons h]
    exact pathTo_last hr0 hpar hrs h

theorem chordOf_touch {d : G.Dart} (hd : s d = 1) :
    ∀ e ∈ chordOf hr0 hpar hrs d, s e = 1 ∨ s e.symm = 1 := by
  intro e he
  unfold chordOf at he
  rcases List.mem_append.mp he with h|h
  · simp only [revWalk, List.mem_map, List.mem_reverse] at h
    obtain ⟨e', he', rfl⟩ := h
    exact .inr (by rw [Dart.symm_symm]; exact pathTo_touch hr0 hpar hrs he')
  · rcases List.mem_cons.mp h with h|h
    · subst h; exact .inl hd
    · exact .inl (pathTo_touch hr0 hpar hrs h)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

theorem chordOf_fsts (d : G.Dart) :
    (chordOf hr0 hpar hrs d).map (fun e => e.fst) =
      ((pathTo hr0 hpar hrs d.fst).map fun e => e.snd).reverse ++
        d.fst :: (pathTo hr0 hpar hrs d.snd).map fun e => e.fst := by
  simp [chordOf, revWalk_fsts]

theorem self_onPath_or {v : V} :
    OnPath hr0 hpar hrs v v ∨ (hitN hr0 hpar hrs v = 0 ∧ ¬ Interior s v) := by
  by_cases h : hitN hr0 hpar hrs v = 0
  · right; refine ⟨h, ?_⟩
    have := hit_not_interior hr0 hpar hrs v
    unfold hit at this; rw [h] at this; exact this
  · left; exact ⟨0, by omega, rfl⟩

theorem snd_mem {v : V} {y : V} (h : y ∈ (pathTo hr0 hpar hrs v).map fun e => e.snd) :
    (OnPath hr0 hpar hrs v y ∨ y = hit hr0 hpar hrs v) ∧ lay y < lay v := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  refine ⟨(pathTo_mem hr0 hpar hrs he).2, ?_⟩
  obtain ⟨i, hi, -, h2⟩ := upDarts_mem hpar he
  rw [h2]
  have := lay_iter hpar v (i + 1) (fun k hk => iter_ne_root hr0 hpar hrs v k (by
    unfold pathTo at he; omega))
  omega

theorem chordOf_nodup {d : G.Dart}
    (disj : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) :
    ((chordOf hr0 hpar hrs d).map fun e => e.fst).Nodup := by
  rw [chordOf_fsts]
  have n2 : ((pathTo hr0 hpar hrs d.snd).map fun e => e.fst).Nodup := upDarts_nodup _ _ _ _
  have n1 : ((pathTo hr0 hpar hrs d.fst).map fun e => e.snd).Nodup := upDarts_snd_nodup _ _ _ _
  have fst2 : ∀ x ∈ (pathTo hr0 hpar hrs d.snd).map (fun e => e.fst), OnPath hr0 hpar hrs d.snd x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (pathTo_mem hr0 hpar hrs he).1
  refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr n1, List.nodup_cons.mpr ⟨?_, n2⟩, ?_⟩
  · intro hx
    have o2 := fst2 _ hx
    rcases self_onPath_or hr0 hpar hrs (v := d.fst) with o1|⟨_, ni⟩
    · exact disj _ ⟨o1, o2⟩
    · exact ni (onPath_interior hr0 hpar hrs o2)
  · intro y hy hy'
    rw [List.mem_reverse] at hy
    obtain ⟨hy1, hlay⟩ := snd_mem hr0 hpar hrs hy
    rcases List.mem_cons.mp hy' with e|e
    · subst e; omega
    · have o2 := fst2 _ e
      rcases hy1 with o1|o1
      · exact disj _ ⟨o1, o2⟩
      · subst o1
        exact hit_not_interior hr0 hpar hrs d.fst (onPath_interior hr0 hpar hrs o2)

theorem chordOf_inner {d : G.Dart} :
    ∀ x ∈ ((chordOf hr0 hpar hrs d).map fun e => e.fst).tail, Interior s x := by
  intro x hx
  rw [chordOf_fsts] at hx
  have fst2 : ∀ x ∈ (pathTo hr0 hpar hrs d.snd).map (fun e => e.fst), Interior s x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact onPath_interior hr0 hpar hrs (pathTo_mem hr0 hpar hrs he).1
  by_cases h : pathTo hr0 hpar hrs d.fst = []
  · rw [h] at hx
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.tail_cons] at hx
    exact fst2 x hx
  · have hne : ((pathTo hr0 hpar hrs d.fst).map fun e => e.snd).reverse ≠ [] := by simp [h]
    rw [List.tail_append_of_ne_nil hne] at hx
    rcases List.mem_append.mp hx with hx|hx
    · rw [List.tail_reverse, List.mem_reverse, ← List.map_dropLast] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
      have hl := pathTo_length hr0 hpar hrs d.fst
      have hi' : i < hitN hr0 hpar hrs d.fst - 1 := by simp at hi; omega
      rw [List.getElem_dropLast] at hie
      have := (upDarts_get hpar d.fst (hitN hr0 hpar hrs d.fst) (iter_ne_root hr0 hpar hrs d.fst) i
        (by rw [upDarts_length]; omega)).2
      rw [← hie]
      unfold pathTo
      rw [this]
      exact interior_before hr0 hpar hrs d.fst (by omega)
    · rcases List.mem_cons.mp hx with e|e
      · subst e
        rcases self_onPath_or hr0 hpar hrs (v := d.fst) with o|⟨z, _⟩
        · exact onPath_interior hr0 hpar hrs o
        · exfalso; apply h
          have := pathTo_length hr0 hpar hrs d.fst
          rw [z] at this
          exact List.length_eq_zero_iff.mp this
      · exact fst2 x e

end Q33.PhaseC
