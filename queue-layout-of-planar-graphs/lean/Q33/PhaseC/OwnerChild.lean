import Q33.PhaseC.OwnerEnd

/-!
# Locating a binding contact after a split

At a slot end the central face cannot contain a dart to the next
level. The top child also has no such dart from either old end.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D : DTree G} {x l r : E3} {p : Address} {i k j z : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst)

include h hrs
theorem binding_child {e : G.Dart} (gt : minLev S.L D + 1 < S.L e.snd) (me : s e = 1) :
    ∃ j, (ch j).reg e = 1 := by
  have sub := S.slot_node h
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  have mn : minLev S.L (.node s P d ch) = minLev S.L D :=
    slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
    (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,me⟩) me
  have inn : Interior s e.snd := far.resolve_left fun b =>
    (not_le.mpr gt) (mn ▸ (bdry_range S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g sub _ b).2)
  apply ((node_parts S.R S.hr0 S.hpar S.o g).1 e me).resolve_right
  intro bad
  have on : e ∈ [d,S.R.face d,S.R.face (S.R.face d)] := by
    simp only [ind,mem_orbit] at bad
    split_ifs at bad with h'
    · exact (sameFace_tri S.R S.tri3).mp h'
    · exact absurd bad (by decide)
  obtain ⟨b,eb⟩ : ∃ b : Fin 3, e = (S.R.face ^ (b : ℕ)) d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at on
    rcases on with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,by simp [pow_two]⟩
  have path := (self_onPath_or S.hr0 S.hpar hrs (v := e.snd)).resolve_right (fun q => q.2 inn)
  rw [eb,(corner_face S.R S.tri3 b).2] at gt path
  have eq : S.L (corner S.R d (b+1)) = minLev S.L (.node s P d ch) + 1 :=
    lev_tri S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g sub hrs path
  omega

theorem no_top {e : G.Dart} (lev : S.L e.fst = minLev S.L D + 1) (out : ¬ Interior s e.fst)
    (me : (ch j).reg e = 1) : ctype S.L (minLev S.L (.node s P d ch)) (ch j) ≠ 1 := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have g := good_sub S.R S.hr0 S.hpar S.o S.g I.1
  have gj := g.2.2.2 j
  have bd := on_bdry_of_dart S.R (good_inv S.R S.hr0 S.hpar S.o gj) (good_D2 S.R S.hr0 S.hpar S.o gj)
    (closed_of_good S.R S.hr0 S.hpar S.o gj ⟨_,me⟩) me (fun inn =>
      out (fun q hq => reg_sub S.R S.hr0 S.hpar S.o g (.child j .refl) q (inn q hq)))
  obtain ⟨κ,v,_,s0,s1,l0,l1,_⟩ := slot_runs S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs
  have mn : minLev S.L (.node s P d ch) = minLev S.L D := I.2.2.2.2.2.2.2.2.2
  intro top
  have eq : segLev S.L ((ch j).seg 0) = minLev S.L D ∧ segLev S.L ((ch j).seg 1) = minLev S.L D := by
    unfold ctype at top
    split_ifs at top <;> first | exact absurd top (by decide) | exact ⟨Eq.trans (by assumption) mn,Eq.trans (by assumption) mn⟩
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp bd
  simp only [DTree.bdry,List.mem_append] at ha
  rcases ha with (ha|ha)|ha
  · exact (Nat.succ_ne_self _) (lev.symm.trans ((congrArg S.L ea.symm).trans
      ((l0 j a ha).trans ((s0 j).symm.trans eq.1))))
  · exact (Nat.succ_ne_self _) (lev.symm.trans ((congrArg S.L ea.symm).trans
      ((l1 j a ha).trans ((s1 j).symm.trans eq.2))))
  · obtain ⟨_,hp⟩ := (child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs j).2.2.1 a ha
    exact out (ea ▸ onPath_interior S.hr0 S.hpar hrs hp)

end Q33.PhaseC.Setup
