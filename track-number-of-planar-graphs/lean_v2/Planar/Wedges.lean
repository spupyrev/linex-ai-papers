import Planar.Separation

/-!
# Boundary darts at a vertex

These lemmas track membership in two nested regions around a vertex of
their common boundary. They also identify the two incident boundary edges.
-/
namespace Planar
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (R : Rotation G)

theorem F2_self : ∀ t : F2, t + t = 0 := by decide

/-- A vertex on the boundary of a region has a dart inside it. -/
theorem in_dart {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {u : V} (hu : ¬ OffBoundary Z u) :
    ∃ c : G.Dart, c.fst = u ∧ Z c = 1 := by
  unfold OffBoundary at hu; push_neg at hu
  obtain ⟨c, hc, h⟩ := hu
  change Z c + Z c.symm ≠ 0 at h
  rcases F2_cases (Z c) with q|q
  · refine ⟨R.next c, by rw [R.fst_next]; exact hc, ?_⟩
    have e : Z (R.face c.symm) = Z c.symm := hZ c.symm
    rw [R.face_apply, Dart.symm_symm] at e
    rw [e]
    rcases F2_cases (Z c.symm) with q'|q'
    · rw [q, q'] at h; exact absurd rfl h
    · exact q'
  · exact ⟨c, hc, q⟩

/-- **Wedges.** If `Z ⊆ W` have the same boundary darts at `u` and `Z` has a
dart at `u`, then `Z` contains every dart of `W` at `u`. -/
theorem wedge {Z W : G.Dart → F2} (hZ : Z ∈ Inv R) (hW : W ∈ Inv R)
    (sub : ∀ e, Z e = 1 → W e = 1) {u : V} (agree : ∀ c : G.Dart, c.fst = u → D2 Z c = D2 W c)
    (hin : ∃ c : G.Dart, c.fst = u ∧ Z c = 1) {c : G.Dart} (hc : c.fst = u) (hWc : W c = 1) :
    Z c = 1 := by
  have hU : W + Z ∈ Inv R := (Inv R).add_mem hW hZ
  have off : OffBoundary (W + Z) u := by
    intro e he
    rw [map_add]
    change D2 W e + D2 Z e = 0
    rw [agree e he]; exact F2_self _
  rcases interior_or_exterior R hU off with hi|he
  · obtain ⟨c0, hc0, z1⟩ := hin
    have := hi c0 hc0
    simp only [Pi.add_apply, z1, sub c0 z1] at this
    exact absurd this (by decide)
  · have := he c hc
    simp only [Pi.add_apply, hWc] at this
    rcases F2_cases (Z c) with q|q
    · rw [q] at this; exact absurd this (by decide)
    · exact q

/-- Every vertex of a boundary cycle is the end of one of its darts. -/
theorem Bdry.snd_of_vert (B : Bdry G) {v : V} (hv : v ∈ B.verts) : ∃ b ∈ B.L, b.snd = v := by
  have hne : B.L ≠ [] := by intro h; have := B.hm; simp [h] at this
  have hs := chain_snds_eq B.chain hne
  rw [B.wrap] at hs
  have hv' : v ∈ B.L.map fun d => d.snd := by
    rw [hs]
    unfold Bdry.verts at hv
    rw [fsts_cons' B.L hne] at hv
    rcases List.mem_cons.mp hv with h|h
    · exact List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _)
    · exact List.mem_append_left _ h
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hv'
  exact ⟨b, hb, e⟩

/-- No dart of a boundary cycle is the reverse of another. -/
theorem Bdry.ne_symm_of (B : Bdry G) {a b : G.Dart} (ha : a ∈ B.L) (hb : b ∈ B.L) :
    a ≠ b.symm := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hm := B.hm
  exact B.cyc.c_ne_symm ⟨i, by omega⟩ ⟨j, by omega⟩

/-- The darts of a boundary cycle at one of its vertices: the outgoing dart
and the reverse of the incoming one. -/
theorem Bdry.at_vert (B : Bdry G) {v : V} (hv : v ∈ B.verts) :
    ∃ a ∈ B.L, ∃ b ∈ B.L, a.fst = v ∧ b.snd = v ∧ a ≠ b.symm := by
  obtain ⟨a, ha, fa⟩ := List.mem_map.mp hv
  obtain ⟨b, hb, sb⟩ := B.snd_of_vert hv
  exact ⟨a, ha, b, hb, fa, sb, B.ne_symm_of ha hb⟩

/-- Membership propagates around a vertex: `Z (next c) = Z c.symm`. -/
theorem next_mem_eq {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (c : G.Dart) : Z (R.next c) = Z c.symm := by
  have := hZ c.symm
  rw [R.face_apply, Dart.symm_symm] at this
  exact this

end Planar
