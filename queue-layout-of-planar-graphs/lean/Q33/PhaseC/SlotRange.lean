import Q33.PhaseC.SlotRead

/-!
# Addresses encountered at a slot apex
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

noncomputable abbrev Addr (S : Setup V G) (e : G.Dart) := (S.vtx e.snd).2

variable {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k b : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k)
    (cy : N.Cycle b)
include h

theorem nbr_diff {e f : G.Dart} (a : Neighbor S u e) (d : Neighbor S u f)
    (ne : S.tri e.snd ≠ S.tri f.snd) : Addr S e ≠ Addr S f := by
  have ae := (slot_neighbor a (N.slot_address h a.1)).1
  have af := (slot_neighbor d (N.slot_address h d.1)).1
  exact fun eq => S.tri_ne ne ((S.atE_X af ae).mp eq)

theorem nbr_height {e : G.Dart} (a : Neighbor S u e) :
    S.hx (S.vtx e.snd) = S.tracks c (Addr S e) := by
  have ae := (slot_neighbor a (N.slot_address h a.1)).1
  obtain ⟨_,v⟩ := S.vtx_atE ae
  unfold hx
  rw [show (S.vtx e.snd).1 = _ from congrArg Prod.fst v]; rfl

theorem nbr_side {e : G.Dart} (a : Neighbor S u e) (X : Side) (m : Mark S X e) :
    match X with
    | .t => apex (S.tracks c l) (S.tracks c r) < S.tracks c (Addr S e)
    | .mb => S.tracks c (Addr S e) < apex (S.tracks c l) (S.tracks c r) := by
  have height : S.hx (S.tv u) = apex (S.tracks c l) (S.tracks c r) := by
    obtain ⟨_,v⟩ := S.vtx_atE (N.slot_address h a.1)
    rw [← a.1, S.tv_tri, v]
    exact S.slot_apex_hgt h rfl N.hrs
  have s := (neighbor_sign a X).mp m
  rw [height, N.nbr_height h a] at s
  cases X <;> exact s

include cy

theorem nbr_cases {e : G.Dart} (a : Neighbor S u e) :
    (Addr S e = l ∧ (N.kind (N.block e) = 0 ∨ N.kind (N.block e) = 3)) ∨
    (Addr S e = r ∧ (N.kind (N.block e) = 2 ∨ N.kind (N.block e) = 3)) ∨
    ∃ (j : Fin 3), ∃ q, (N.kind (N.block e)).val = j.val ∧ Addr S e = .inr (p ++ j :: q) := by
  have atx := N.slot_address h a.1
  have na := (slot_neighbor a atx).2
  generalize ht : N.kind (N.block e) = t
  fin_cases t
  · have rel := N.left_block h cy ht a.1 rfl
    rcases N.slot_range rel a rfl atx with eq|eq|⟨q,eq⟩
    · exact .inl ⟨eq,.inl rfl⟩
    · exact (na eq).elim
    · exact .inr (.inr ⟨0,q,rfl,by simpa using eq⟩)
  · have rel := N.top_block h cy ht a.1 rfl
    rcases N.slot_range rel a rfl atx with eq|eq|⟨q,eq⟩
    · exact (na eq).elim
    · exact (na eq).elim
    · exact .inr (.inr ⟨1,q,rfl,by simpa using eq⟩)
  · have rel := N.right_block h cy ht a.1 rfl
    rcases N.slot_range rel a rfl atx with eq|eq|⟨q,eq⟩
    · exact (na eq).elim
    · exact .inr (.inl ⟨eq,.inl rfl⟩)
    · exact .inr (.inr ⟨2,q,rfl,by simpa using eq⟩)
  · exact (N.face_neighbor h ht a rfl).elim (fun eq => .inl ⟨eq,.inr rfl⟩)
      (fun eq => .inr (.inl ⟨eq,.inr rfl⟩))

theorem inside_cmp {e f : G.Dart} (a : Neighbor S u e) (d : Neighbor S u f)
    (ne : S.tri e.snd ≠ S.tri f.snd) (be : N.block e = N.block f) (lt : N.raw e < N.raw f)
    {z : Fin 3} (hz : (N.kind (N.block e)).val = z.val) :
    (z = 0 ∧ Addr S e = l) ∨ (z = 2 ∧ Addr S f = r) ∨
      ∃ q q', Addr S e = .inr (p ++ z :: q) ∧ Addr S f = .inr (p ++ z :: q') ∧ in3 q q' := by
  have atx := N.slot_address h a.1
  have atf := N.slot_address h d.1
  have na := (slot_neighbor a atx).2
  have nd := (slot_neighbor d atf).2
  have hz : N.kind (N.block e) = (⟨z.val,by omega⟩ : Fin 4) := Fin.ext hz
  fin_cases z
  · have rel := N.left_block h cy hz a.1 rfl
    have out := slot_ends_out S.R S.hr0 S.hpar rel
    have lt' := N.slot_inorder rel (.inr rfl) (.inl hz) a d rfl be.symm atx ne lt
    rcases N.slot_range rel a rfl atx with eq|eq|⟨q,eq⟩
    · exact .inl ⟨rfl,eq⟩
    · exact (na eq).elim
    rw [eq,lc_sub out] at lt'
    rcases N.slot_range rel d be.symm atf with eq'|eq'|⟨q',eq'⟩
    · rw [eq',lc_L] at lt'; exact (show False from lt').elim
    · exact (nd eq').elim
    rw [eq',lc_sub out] at lt'
    exact .inr (.inr ⟨q,q',by simpa using eq,by simpa using eq',lt'⟩)
  · have rel := N.top_block h cy hz a.1 rfl
    have out := slot_ends_out S.R S.hr0 S.hpar rel
    have lt' := N.slot_inorder rel (.inr rfl) (.inr (.inl hz)) a d rfl be.symm atx ne lt
    obtain ⟨q,eq⟩ := ((N.slot_range rel a rfl atx).resolve_left na).resolve_left na
    obtain ⟨q',eq'⟩ := ((N.slot_range rel d be.symm atf).resolve_left nd).resolve_left nd
    rw [eq,eq',lc_sub out,lc_sub out] at lt'
    exact .inr (.inr ⟨q,q',by simpa using eq,by simpa using eq',lt'⟩)
  · have rel := N.right_block h cy hz a.1 rfl
    have out := slot_ends_out S.R S.hr0 S.hpar rel
    have lt' := N.slot_inorder rel (.inl rfl) (.inr (.inr rfl)) a d rfl be.symm atx ne lt
    rcases N.slot_range rel d be.symm atf with eq'|eq'|⟨q',eq'⟩
    · exact (nd eq').elim
    · exact .inr (.inl ⟨rfl,eq'⟩)
    rw [eq',lc_sub out] at lt'
    rcases N.slot_range rel a rfl atx with eq|eq|⟨q,eq⟩
    · exact (na eq).elim
    · have nr : r ≠ .inr p := fun eq => (slot_ends_out S.R S.hr0 S.hpar h).2 [] (by simpa)
      rw [eq,lc_R nr] at lt'; exact (show False from lt').elim
    rw [eq,lc_sub out] at lt'
    exact .inr (.inr ⟨q,q',by simpa using eq,by simpa using eq',lt'⟩)

end Q33.PhaseC.Setup.Creator
