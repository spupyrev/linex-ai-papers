import Q33.PhaseC.LowerCompare

/-!
# First binding edges at the middle and top (`lem:multi-p3t`, part ii)
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)
    {D : DTree G} {p : Address} {l r : E3} {i k b z : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N.node p l r i k) (cy : N.Cycle b)

theorem bind_mem {e : G.Dart} (te : S.tri e.fst = u) (up : S.L e.snd = S.L e.fst + 1) :
    (N.ch (N.block e)).reg e = 1 :=
  N.binding_mem te (by rw [up,← te,S.tlev_tri]; omega)

theorem outside_child {v : V} (tv : S.tri v = u) (j : Fin 3) :
    ¬ Interior (N.ch j).reg v :=
  path_not_child S.R S.hr0 S.hpar S.o S.hdeg S.hG
    (good_sub S.R S.hr0 S.hpar S.o S.g N.sub) N.hrs j v ((N.vertices v).mpr tv)

include h cy
theorem lower_owner {e : G.Dart} {f : Triangle} (te : S.tri e.fst = u)
    (a : S.OwnedAt D (point p) z e f) (nz : z ≠ 0) :
    (N.kind (N.block e) = 0 → SideOwner (S.tracks D) p l 0 2 z f) ∧
    (N.kind (N.block e) = 3 → CenterOwner (S.tracks D) p l r z f) ∧
    (N.kind (N.block e) = 2 → SideOwner (S.tracks D) p r 2 0 z f) := by
  have me := N.bind_mem te a.up
  have out := N.outside_child te (N.block e)
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · have bound := S.slot_bounds (N.left_block h cy t te rfl) a me out
    exact (bound.2 rfl).resolve_left (fun b => nz b.1)
  · have opt := S.face_options h N.hrs t a me
    have o := slot_ends_out S.R S.hr0 S.hpar h
    exact opt.center N.real o.1 o.2 a.role nz
  · have bound := S.slot_bounds (N.right_block h cy t te rfl) a me out
    exact (bound.1 rfl).resolve_left (fun b => nz b.1)

theorem lower_advances {e d : G.Dart} {f g : Triangle}
    (te : S.tri e.fst = u) (td : S.tri d.fst = u)
    (a : S.OwnedAt D (point p) z e f) (a' : S.OwnedAt D (point p) z d g) (nz : z ≠ 0)
    (me : Mark S .mb e) (md : Mark S .mb d)
    (shape : N.kind (b+1) = 2 ∧ N.kind (b+2) = 3 ∨ l = r ∧ N.kind (b+1) = 1 ∧ N.kind (b+2) = 2)
    (read : N.Reads (N.startBlock D l r) .mb e d) : Advances f g := by
  obtain ⟨le,ce,re⟩ := N.lower_owner h cy te a nz
  obtain ⟨ld,cd,rd⟩ := N.lower_owner h cy td a' nz
  rcases N.lower_read me md read with ⟨eq,_⟩|diff
  · rw [eq] at le ce re
    have no : N.kind (N.block d) ≠ 1 := fun t => N.top_upper h cy t td rfl md
    have cases' : N.kind (N.block d) = 0 ∨ N.kind (N.block d) = 3 ∨ N.kind (N.block d) = 2 := by omega
    rcases cases' with t|t|t
    · exact .inl ((le t).unique (ld t))
    · exact .inl ((ce t).unique (cd t))
    · exact .inl ((re t).unique (rd t))
  have ht : S.tracks D (point p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl N.hrs
  obtain ⟨hl,hr⟩ := S.higher_end h
  rcases N.lower_blocks h cy shape te td me md diff with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact left_face_owner ht hr (le x) (cd y)
  · exact left_right_owner hl hr (le x) (rd y)
  · exact face_right_owner ht hl (ce x) (rd y)

end Q33.PhaseC.Setup.Creator
