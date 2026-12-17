import Q33.PhaseC.BottomBlock

/-!
# The order of owners at their bottom vertex (`lem:multi-p3t`, part ii)
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB

theorem BottomPos.pair {H : E3 → ℕ} {p : Address} {l r : E3} {real : Prop} {a b : Fin 4}
    {f g : Triangle} (fr : FrameOrder H p l r real) (u : BottomPos H p l r a f)
    (v : BottomPos H p l r b g) (base : f.1 = g.1)
    (read : (a = 3 ∧ H r + 2 = H l ∧ (b = 0 ∨ b = 2)) ∨
      (b = 3 ∧ H r + 2 ≠ H l ∧ (a = 0 ∨ a = 2)) ∨ (a < b ∧ b ≠ 3)) : BottomLE H f g := by
  have ht := u.1.symm.trans v.1
  rcases u.2 with ⟨e,t,_,_⟩|⟨e,t,_,_⟩|⟨z,hz,q,e⟩ <;>
    rcases v.2 with ⟨e',t',_,_⟩|⟨e',t',_,_⟩|⟨w,hw,q',e'⟩
  · exact .inl (Prod.ext base (Prod.ext (e.trans e'.symm) (t.trans t'.symm)))
  · omega
  · apply middle_before base ht; rw [e,e',List.append_assoc]; exact fr.left (by omega) _
  · omega
  · exact .inl (Prod.ext base (Prod.ext (e.trans e'.symm) (t.trans t'.symm)))
  · omega
  · omega
  · apply middle_before base ht; rw [e,e',List.append_assoc]; exact fr.right (by omega) _
  · have lt : z < w := by omega
    apply middle_before base ht
    rw [e,e',List.append_assoc,List.append_assoc]
    exact (in3_prefix p (z :: q) (w :: q')).mpr (by rw [in3,if_neg lt.ne]; exact lt)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)
    {D : DTree G} {p : Address} {l r : E3} {i k : Fin 3}
    {e d : G.Dart} {f g : Triangle}

theorem slot_bottom_order (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N.node p l r i k)
    (te : S.tri e.fst = u) (td : S.tri d.fst = u)
    (a : S.OwnedAt D (point p) 0 e f) (a' : S.OwnedAt D (point p) 0 d g)
    (me : Mark S .t e) (md : Mark S .t d) (read : N.Reads (N.startBlock D l r) .t e d) :
    BottomLE (S.tracks D) f g := by
  obtain ⟨b,cy,shape⟩ := N.cycle_cases h
  have base : f.1 = point p := a.role
  have eq : f.1 = g.1 := base.trans a'.role.symm
  have fr := S.frame_order h N.hrs
  rcases N.upper_read me md read with ⟨same,lt⟩|diff
  · generalize hj : N.kind (N.block e) = t
    fin_cases t
    · exact N.bottom_block (N.slot_address h) (N.left_block h cy hj te rfl)
        te td rfl same.symm a a' lt
    · exact N.bottom_block (N.slot_address h) (N.top_block h cy hj te rfl)
        te td rfl same.symm a a' lt
    · exact N.bottom_block (N.slot_address h) (N.right_block h cy hj te rfl)
        te td rfl same.symm a a' lt
    · have mem := N.bind_mem td a'.up
      rw [← same] at mem
      exact .inl ((S.face_options h N.hrs hj a (N.bind_mem te a.up)).bottom_unique
        (S.face_options h N.hrs hj a' mem) eq fr.nl fr.nr)
  exact BottomPos.pair fr (N.bottom_pos h cy te a) (N.bottom_pos h cy td a') eq
    (N.upper_blocks cy shape diff)

end Q33.PhaseC.Setup.Creator
