import Q33.PhaseC.ZoneBinding

/-!
# Upper contacts of the apex in the face block

An upper dart here can only go along the side of an end two tracks
above the opposite end. This includes the binding darts whose owner
has moved across that side.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

theorem Corners.peer {S : Setup V G} {F : DTree G} {X Y : V → Prop} (H : S.Corners F X Y)
    {e : G.Dart} (a : Beside F X Y e) (nx : ¬ X e.snd) (l : S.L e.snd = minLev S.L F) :
    Y e.snd := by
  rcases a with y|⟨Z,sub,dig,mem⟩
  · exact y
  have g := good_sub S.R S.hr0 S.hpar S.o S.g (H.sub.trans sub)
  have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
    (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,mem⟩) mem
  have bd := far.resolve_right (fun hi => l.symm.not_lt (S.interior_above (H.sub.trans sub) (H.lower sub) hi))
  exact (dig.1 _ bd).resolve_left nx

theorem apex_owner {N D c : DTree G} {p : List (Fin 3)} {l r : E3}
    (pf : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p l r c) :
    (S.ownerOf c D N p l r).1.1 = .inr p ↔
      (S.tracks D r + 2 = S.tracks D l ∧ S.Zone D N p l r l c) ∨
      (S.tracks D l + 2 = S.tracks D r ∧ S.Zone D N p l r r c) := by
  obtain ⟨_,hf,_⟩ := id pf
  obtain ⟨_,_,rel,_⟩ := faceRel_slot hf
  have out := slot_ends_out S.R S.hr0 S.hpar rel
  have nl : l ≠ .inr p := by simpa using out.1 []
  have nr : r ≠ .inr p := by simpa using out.2 []
  rw [S.owner_base pf]
  by_cases a : S.Zone D N p l r l c <;> by_cases b : S.Zone D N p l r r c <;>
    simp only [a,b,and_true,and_false,or_false,false_or] <;> split_ifs <;>
      simp [nl,nr] <;> first | contradiction | omega

namespace Creator
variable {S} {u : S.T} (N : S.Creator u)
    {D : DTree G} {p : List (Fin 3)} {l r : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N.node p l r i k) (face : N.kind j = 3)
include h face

theorem apex_beside {e : G.Dart} (a : Active S u e) (mem : (N.ch j).reg e = 1) :
    S.IsT e.fst e.snd ↔
    (S.tracks D r + 2 = S.tracks D l ∧ Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D l) e) ∨
    (S.tracks D l + 2 = S.tracks D r ∧ Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D r) e) := by
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have nl : l ≠ .inr p := by simpa using out.1 []
  have nr : r ≠ .inr p := by simpa using out.2 []
  have lev := (S.face_root (FaceRel.mid h rfl N.hrs j face)).2.2
  have ax := N.slot_address h a.1
  have ae := N.level a.1
  rcases active_cases a with nb|high
  · have lp : S.L e.snd = minLev S.L (N.ch j) := by rw [nb.2.2,N.tlev_eq,lev]
    have nx : ¬ S.AtAddr D (.inr p) e.snd := by
      intro atb
      exact S.tri_ne (a.1.trans_ne nb.2.1.symm) ((S.atE_X ax atb).mp rfl).symm
    have side {x : E3} (ne : x ≠ .inr p) :
        Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) e ↔ Addr S e = x := by
      constructor
      · intro g
        have b := (S.face_corners h N.hrs face ne.symm).peer g nx lp
        obtain ⟨_,v⟩ := S.vtx_atE b
        unfold Addr; rw [v]
      · intro eq
        have b : S.AtAddr D (Addr S e) e.snd := (slot_neighbor nb ax).1
        rw [eq] at b; exact .inl b
    rw [side nl,side nr]
    have pos : S.IsT e.fst e.snd ↔ apex (S.tracks D l) (S.tracks D r) < S.tracks D (Addr S e) := by
      have ht : S.hx (S.tv u) = apex (S.tracks D l) (S.tracks D r) := by
        obtain ⟨_,v⟩ := S.vtx_atE ax
        rw [← a.1,S.tv_tri,v]; exact S.slot_apex_hgt h rfl N.hrs
      rw [← ht,← N.nbr_height h nb]; exact neighbor_sign nb .t
    rw [pos]
    have be : N.block e = j := blk_eq S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g N.sub) mem
    have ends : Addr S e = l ∨ Addr S e = r := N.face_neighbor h face nb be
    rcases ends with eq|eq <;> rw [eq] <;> by_cases same : l = r
    all_goals try subst r
    all_goals try have rev := Ne.symm same
    all_goals (simp only [eq_self_iff_true, and_true, and_false, or_false, false_or, ne_eq, *]; unfold apex; split_ifs <;> omega)
  · have le : S.tlev u = S.L e.fst := by rw [← a.1,S.tlev_tri]
    have up : S.L e.snd = S.L e.fst + 1 := by
      rcases a.2 with (⟨-,q,-⟩|⟨q,-⟩)|(⟨-,q,-⟩|⟨q,-⟩) <;> omega
    obtain ⟨c,hc,vb,pf,cls⟩ := S.face_binding (FaceRel.mid h rfl N.hrs j face) ax mem ae up
    have side {x : E3} (ne : x ≠ .inr p) :
        S.Zone D N.node p l r x c ↔ Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) e := by
      have H := S.face_corners h N.hrs face ne
      exact (S.zone_iff h N.hrs face ne vb (by rw [← lev]; omega)).trans
        (beside_flip (fun q => (H.level _ (.inl q)).symm.not_lt (by omega))
          (fun q => (H.level _ (.inr q)).symm.not_lt (by omega)))
    have iffT : S.IsT e.fst e.snd ↔ (S.tcls (S.tri e.fst) (S.tri e.snd)).val = 2 :=
      ⟨fun z => (z.resolve_left (fun g => by have := g.2.1; omega)).2, fun z => .inr ⟨up,z⟩⟩
    rw [iffT,cls,S.apex_owner pf,side nl,side nr]

end Creator
end Q33.PhaseC.Setup
