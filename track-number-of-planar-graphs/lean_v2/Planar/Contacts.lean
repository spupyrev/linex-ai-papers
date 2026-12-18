import Planar.Labels

/-!
# Corners and boundary contacts of a tripod

Each inner vertex of a cutting chord belongs to a path of the tripod.
An edge leaving the interior of a disk must meet its boundary list.
-/
namespace Planar
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (R : Rotation G)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- The corners of the face of `d`, naming the three paths of its tripod. -/
def corner (d : G.Dart) : Fin 3 → V := ![d.fst, d.snd, (R.face d).snd]

/-- A vertex with a boundary dart of a region is not interior to it. -/
theorem not_int_of_bdry {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {c : G.Dart} (h : D2 Z c ≠ 0) :
    ¬ Interior Z c.fst := by
  intro hi
  have z1 : Z c = 1 := hi c rfl
  have z2 : Z (R.next c) = 1 := hi _ (R.fst_next c)
  rw [next_mem_eq R hZ] at z2
  apply h; change Z c + Z c.symm = 0; rw [z1, z2]; rfl

/-- A vertex with a boundary dart of a region has a dart in it. -/
theorem dart_of_bdry {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {c : G.Dart} (h : D2 Z c ≠ 0) :
    ∃ e : G.Dart, e.fst = c.fst ∧ Z e = 1 := by
  change Z c + Z c.symm ≠ 0 at h
  rcases F2_cases (Z c) with q|q
  · refine ⟨R.next c, R.fst_next c, ?_⟩
    rw [next_mem_eq R hZ]
    rcases F2_cases (Z c.symm) with q'|q'
    · rw [q, q'] at h; exact absurd rfl h
    · exact q'
  · exact ⟨c, rfl, q⟩

/-- Inner vertices of a chord lie on its two tree paths. -/
theorem chord_tail_onPath {d : G.Dart} {x : V}
    (hx : x ∈ ((chordOf hr0 hpar hrs d).map fun e => e.fst).tail) :
    OnPath hr0 hpar hrs d.fst x ∨ OnPath hr0 hpar hrs d.snd x := by
  have hi := chordOf_inner hr0 hpar hrs x hx
  rcases chordOf_vert hr0 hpar hrs (List.mem_of_mem_tail hx) with h|h|h|h
  · exact .inl h
  · exact absurd (h ▸ hi) (hit_not_interior hr0 hpar hrs d.fst)
  · subst h
    rcases self_onPath_or hr0 hpar hrs (v := d.fst) with o|⟨_, ni⟩
    · exact .inl o
    · exact absurd hi ni
  · exact .inr h

/-- Inner vertices of the three chords of a tripod lie on its paths. -/
theorem chord_tail_corner (tri3 : ∀ e, (R.face ^ 3) e = e) {d : G.Dart} (j : Fin 3) {x : V}
    (hx : x ∈ ((chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d)).map fun e => e.fst).tail) :
    ∃ i, OnPath hr0 hpar hrs (corner R d i) x := by
  have c0 : corner R d 0 = d.fst := rfl
  have c1 : corner R d 1 = d.snd := rfl
  have c2 : corner R d 2 = (R.face d).snd := rfl
  rcases chord_tail_onPath hr0 hpar hrs hx with h|h <;> fin_cases j
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    have : ((R.face ^ 1) d).fst = d.snd := by rw [pow_one]; exact face_fst' R d
    rw [this] at h; exact h
  · refine ⟨2, ?_⟩
    have : ((R.face ^ 2) d).fst = (R.face d).snd := by
      rw [pow_two, Equiv.Perm.mul_apply]; exact face_fst' R _
    rw [this] at h; exact h
  · exact ⟨1, h⟩
  · refine ⟨2, ?_⟩
    have : ((R.face ^ 1) d).snd = (R.face d).snd := by rw [pow_one]
    rw [this] at h; exact h
  · refine ⟨0, ?_⟩
    have : ((R.face ^ 2) d).snd = d.fst := by
      rw [← face_fst' R, ← Equiv.Perm.mul_apply, ← pow_succ']; exact congrArg (fun e : G.Dart => e.fst) (tri3 d)
    rw [this] at h; exact h

theorem closed_snd_mem {L : List G.Dart} (h : Closed L) {e : G.Dart} (he : e ∈ L) :
    e.snd ∈ L.map fun d => d.fst := by
  obtain ⟨hne, ch, wr, -⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  by_cases hl : i + 1 < L.length
  · have := List.chain'_iff_get.mp ch i (by omega)
    simp only [List.get_eq_getElem] at this
    rw [this]; exact List.mem_map_of_mem (List.getElem_mem hl)
  · have : L[i] = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
    rw [this, wr]; exact List.mem_map_of_mem (List.head_mem hne)

/-- A non-interior neighbour of an interior vertex is on the boundary list. -/
theorem nbr_on_bdry {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {L : List G.Dart} (hZL : D2 Z = listChain L)
    (cl : Closed L) {a b : V} (hb : Interior Z b) (hab : G.Adj a b) (ha : ¬ Interior Z a) :
    a ∈ L.map fun d => d.fst := by
  by_contra hn
  have z1 : Z ⟨(a, b), hab⟩ = 1 := interior_nbr R hZ hb hab
  have all0 : ∀ c : G.Dart, c.fst = a → D2 Z c = 0 := by
    intro c hc
    by_contra h
    rw [hZL] at h
    obtain ⟨e, he, rfl|rfl⟩ := listChain_supp h
    · rw [← hc] at hn; exact hn (List.mem_map_of_mem he)
    · rw [← hc] at hn; exact hn (closed_snd_mem cl he)
  have := side_vertex R hZ (g := D2 Z) (fun d => rfl) all0
  exact ha fun c hc => (this c ⟨(a, b), hab⟩ hc rfl).trans z1

/-- A non-interior vertex with a dart in a region is on its boundary list. -/
theorem on_bdry_of_dart {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {L : List G.Dart}
    (hZL : D2 Z = listChain L) (cl : Closed L) {e : G.Dart} (he : Z e = 1)
    (ha : ¬ Interior Z e.fst) : e.fst ∈ L.map fun d => d.fst := by
  by_contra hn
  have all0 : ∀ c : G.Dart, c.fst = e.fst → D2 Z c = 0 := by
    intro c hc
    by_contra h
    rw [hZL] at h
    obtain ⟨e', he', rfl|rfl⟩ := listChain_supp h
    · rw [← hc] at hn; exact hn (List.mem_map_of_mem he')
    · rw [← hc] at hn; exact hn (closed_snd_mem cl he')
  have := side_vertex R hZ (g := D2 Z) (fun d => rfl) all0
  exact ha fun c hc => (this c e hc rfl).trans he

variable (tri3 : ∀ e, (R.face ^ 3) e = e)
include tri3 in
theorem face2_snd (d : G.Dart) : ((R.face ^ 2) d).snd = d.fst := by
  rw [← face_fst' R, ← Equiv.Perm.mul_apply, ← pow_succ']
  exact congrArg (fun e : G.Dart => e.fst) (tri3 d)

end Planar
