import Q33.PhaseC.Sperner
import Q33.PhaseC.Layers

/-!
# The tricoloured face of the tripod recursion (`sec:tripod-decomposition`)

A *region* is a set of faces `s` (a face chain, `s ∈ Inv R`). A vertex is
*interior* if all of its darts lie in faces of the region.

* `interior_nbr`: a neighbour of an interior vertex has a dart in the
  region (no Jordan argument is needed: this follows from invariance under
  the face permutation).
* Following the BFS tree from any vertex, the first non-interior vertex
  (`hit`) is reached before the root, which is not interior.
* Colour every vertex by the colour of the boundary vertex `hit v`.
  Sperner's lemma gives a trichromatic face of the region; the tree paths
  from its three vertices to the boundary consist of interior vertices and
  are pairwise disjoint (`tripod_step`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- All darts of `v` lie in the region `s`. -/
def Interior (s : G.Dart → F2) (v : V) : Prop := ∀ d : G.Dart, d.fst = v → s d = 1

omit [Fintype V] in
theorem next_symm_face (d : G.Dart) : R.next d.symm.symm = R.face d.symm := by
  rw [R.face_apply]

omit [Fintype V] in
/-- A neighbour of an interior vertex has a dart in the region. -/
theorem interior_nbr {s : G.Dart → F2} (hs : s ∈ Inv R) {v w : V} (hv : Interior s v)
    (e : G.Adj w v) : s ⟨(w, v), e⟩ = 1 := by
  rw [← hs ⟨(w, v), e⟩, R.face_apply]
  exact hv _ (by rw [R.fst_next]; rfl)

omit [Fintype V] in
/-- Both endpoints of a boundary dart are not interior. -/
theorem boundary_not_interior {s : G.Dart → F2} (hs : s ∈ Inv R) {d : G.Dart} (h0 : s d.symm = 0) :
    ¬ Interior s d.fst ∧ ¬ Interior s d.snd := by
  constructor
  · intro hi
    have := hi (R.next d) (R.fst_next d)
    rw [← Dart.symm_symm d, next_symm_face, hs] at this
    rw [this] at h0; exact absurd h0 (by decide)
  · intro hi
    have := hi d.symm rfl
    rw [this] at h0; exact absurd h0 (by decide)

section Tree
variable {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
include hr0 hpar

omit [Fintype V] in
/-- The BFS tree reaches the root. -/
theorem iter_root (v : V) : par^[lay v] v = r := by
  suffices h : ∀ n v, lay v = n → par^[n] v = r from h _ v rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    by_contra ne
    have := (hpar v ne).2
    omega
  | succ n ih =>
    intro v hv
    have ne : v ≠ r := fun e => by subst e; omega
    rw [Function.iterate_succ_apply]
    exact ih _ (by have := (hpar v ne).2; omega)

variable {s : G.Dart → F2} (hrs : ¬ Interior s r)
include hrs

omit [Fintype V] in
theorem exists_hit (v : V) : ∃ n, ¬ Interior s (par^[n] v) :=
  ⟨lay v, by rw [iter_root hr0 hpar v]; exact hrs⟩

/-- Number of tree steps from `v` to the first non-interior vertex. -/
noncomputable def hitN (v : V) : ℕ := Nat.find (exists_hit hr0 hpar hrs v)

/-- The first non-interior vertex on the tree path of `v`. -/
noncomputable def hit (v : V) : V := par^[hitN hr0 hpar hrs v] v

omit [Fintype V] in
theorem hit_not_interior (v : V) : ¬ Interior s (hit hr0 hpar hrs v) :=
  Nat.find_spec (exists_hit hr0 hpar hrs v)

omit [Fintype V] in
theorem interior_before (v : V) {k : ℕ} (hk : k < hitN hr0 hpar hrs v) :
    Interior s (par^[k] v) := by
  have := Nat.find_min (exists_hit hr0 hpar hrs v) hk
  push_neg at this
  exact this

omit [Fintype V] in
/-- Vertices of the tree path of `v` before the boundary have the same `hit`. -/
theorem hit_iter (v : V) {k : ℕ} (hk : k < hitN hr0 hpar hrs v) :
    hit hr0 hpar hrs (par^[k] v) = hit hr0 hpar hrs v := by
  have key : hitN hr0 hpar hrs (par^[k] v) = hitN hr0 hpar hrs v - k := by
    apply le_antisymm
    · apply Nat.find_min' (exists_hit hr0 hpar hrs _)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
      exact hit_not_interior hr0 hpar hrs v
    · by_contra h
      push_neg at h
      have := hit_not_interior hr0 hpar hrs (par^[k] v)
      unfold hit at this
      rw [← Function.iterate_add_apply] at this
      exact this (interior_before hr0 hpar hrs v (by omega))
  unfold hit
  rw [key, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]

omit [Fintype V] in
theorem hit_self {v : V} (hv : ¬ Interior s v) : hit hr0 hpar hrs v = v := by
  have : hitN hr0 hpar hrs v = 0 := Nat.find_eq_zero (exists_hit hr0 hpar hrs v) |>.mpr hv
  unfold hit; rw [this]; rfl

/-- The tree path of `v` up to, but excluding, the boundary. -/
def OnPath (v u : V) : Prop := ∃ k < hitN hr0 hpar hrs v, par^[k] v = u

omit [Fintype V] in
theorem onPath_interior {v u : V} (h : OnPath hr0 hpar hrs v u) : Interior s u := by
  obtain ⟨k, hk, rfl⟩ := h
  exact interior_before hr0 hpar hrs v hk

omit [Fintype V] in
theorem onPath_hit {v u : V} (h : OnPath hr0 hpar hrs v u) :
    hit hr0 hpar hrs u = hit hr0 hpar hrs v := by
  obtain ⟨k, hk, rfl⟩ := h
  exact hit_iter hr0 hpar hrs v hk

variable (tri : ∀ d, (R.face ^ 3) d = d) (hs : s ∈ Inv R) (arc : V → Fin 3)
include tri hs

/-- **The tricoloured face** (`sec:tripod-decomposition`). Colour each vertex
by the colour of the first boundary vertex on its tree path. If the
boundary of the region has an odd number of darts joining colours `0`
and `1`, some face of the region has three colours, and the tree paths from
its vertices to the boundary consist of interior vertices and are pairwise
disjoint. -/
theorem tripod_step
    (hb : (∑ d : G.Dart, if s d = 1 ∧ Is01 (arc ∘ hit hr0 hpar hrs) d ∧ s d.symm = 0
      then (1 : F2) else 0) = 1) :
    ∃ d, s d = 1 ∧ Trichromatic R (arc ∘ hit hr0 hpar hrs) d ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) := by
  obtain ⟨d, hd, ht⟩ := sperner R tri hs (arc ∘ hit hr0 hpar hrs) hb
  refine ⟨d, hd, ht, ?_, ?_, ?_⟩
  · rintro u ⟨h1, h2⟩
    apply ht.1
    simp only [Function.comp]
    rw [← onPath_hit hr0 hpar hrs h1, ← onPath_hit hr0 hpar hrs h2]
  · rintro u ⟨h1, h2⟩
    apply ht.2.1
    simp only [Function.comp]
    rw [← onPath_hit hr0 hpar hrs h1, ← onPath_hit hr0 hpar hrs h2]
  · rintro u ⟨h1, h2⟩
    apply ht.2.2
    simp only [Function.comp]
    rw [← onPath_hit hr0 hpar hrs h1, ← onPath_hit hr0 hpar hrs h2]

/-- **The tricoloured face, boundary form.** If the boundary of the region
has an odd number of darts whose endpoints lie in different coloured arcs
(three for a boundary split into three arcs), the conclusion of
`tripod_step` holds. -/
theorem tripod_step_arcs
    (hb : (∑ d : G.Dart, if s d = 1 ∧ s d.symm = 0 ∧ arc d.fst ≠ arc d.snd
      then (1 : F2) else 0) = 1) :
    ∃ d, s d = 1 ∧ Trichromatic R (arc ∘ hit hr0 hpar hrs) d ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) := by
  have key : (∑ d : G.Dart, if s d = 1 ∧ s d.symm = 0 ∧
      (arc ∘ hit hr0 hpar hrs) d.fst ≠ (arc ∘ hit hr0 hpar hrs) d.snd then (1 : F2) else 0) =
      ∑ d : G.Dart, if s d = 1 ∧ s d.symm = 0 ∧ arc d.fst ≠ arc d.snd then (1 : F2) else 0 := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h : s d = 1 ∧ s d.symm = 0
    · obtain ⟨n1, n2⟩ := boundary_not_interior R hs h.2
      simp only [Function.comp, hit_self hr0 hpar hrs n1, hit_self hr0 hpar hrs n2]
    · have : ¬ (s d = 1 ∧ s d.symm = 0 ∧ (arc ∘ hit hr0 hpar hrs) d.fst ≠
          (arc ∘ hit hr0 hpar hrs) d.snd) := fun h' => h ⟨h'.1, h'.2.1⟩
      have h'' : ¬ (s d = 1 ∧ s d.symm = 0 ∧ arc d.fst ≠ arc d.snd) := fun h' => h ⟨h'.1, h'.2.1⟩
      rw [if_neg this, if_neg h'']
  obtain ⟨d, hd, ht⟩ := sperner_bichromatic R tri hs (arc ∘ hit hr0 hpar hrs) (key.trans hb)
  refine ⟨d, hd, ht, ?_, ?_, ?_⟩
  · rintro u ⟨h1, h2⟩
    apply ht.1
    simp only [Function.comp]
    rw [← onPath_hit hr0 hpar hrs h1, ← onPath_hit hr0 hpar hrs h2]
  · rintro u ⟨h1, h2⟩
    apply ht.2.1
    simp only [Function.comp]
    rw [← onPath_hit hr0 hpar hrs h1, ← onPath_hit hr0 hpar hrs h2]
  · rintro u ⟨h1, h2⟩
    apply ht.2.2
    simp only [Function.comp]
    rw [← onPath_hit hr0 hpar hrs h1, ← onPath_hit hr0 hpar hrs h2]

end Tree

end Q33.PhaseC
