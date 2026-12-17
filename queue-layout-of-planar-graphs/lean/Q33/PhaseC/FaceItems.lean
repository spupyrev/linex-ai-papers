import Q33.PhaseC.SlotTracks

/-!
# The face block of a slot (`lem:multi-p3t`)

The face lies one level below its interior. In the unshifted rotation
the right end precedes the left end, including a possible final contact
along the chord itself.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

theorem interior_above {B : DTree G} (hs : S.t₀.Sub B) {m : ℕ}
    (bd : ∀ v ∈ B.bdry.map (fun d => d.fst), m ≤ S.L v)
    {v : V} (hv : Interior B.reg v) : m < S.L v := by
  obtain ⟨s,P,d,ch,sub,hrs,path,-⟩ := node_of S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3
    (good_sub S.R S.hr0 S.hpar S.o S.g hs) hv
  have g := good_sub S.R S.hr0 S.hpar S.o S.g (hs.trans sub)
  have low := (low_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hs bd sub).1
  have hn : (DTree.node s P d ch).bdry ≠ [] := (node_closed S.R S.hr0 S.hpar S.o S.hdeg S.hG g).1.1
  have hn' : (DTree.node s P d ch).bdry.map (fun e => S.L e.fst) ≠ [] := by simpa using hn
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (lmin_mem hn')
  have l : m ≤ S.L e.fst := low e.fst (List.mem_map_of_mem he)
  have h : S.L v = minLev S.L (.node s P d ch) + 1 :=
    lev_tri S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g (hs.trans sub) hrs path
  rw [h, minLev, ← eq]
  exact Nat.lt_succ_of_le l

abbrev AtAddr (D : DTree G) (x : E3) (v : V) : Prop := AtE S.R S.hr0 S.hpar S.L S.t₀ D v x

theorem face_ends {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst)
    (face : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3) (ne : l ≠ r) :
    (∀ e ∈ (ch j).seg 0, S.AtAddr c l e.fst) ∧ (∀ e ∈ (ch j).seg 1, S.AtAddr c r e.fst) := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  obtain ⟨κ,lv,_,s0,s1,_,_,_,_,_,seg,mem⟩ :=
    slot_runs S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs
  obtain ⟨_,_,_,nl,_,_,al,ar,st,_⟩ := I
  have ik : i ≠ k := by
    rintro rfl
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nl
    have m := List.mem_map_of_mem (f := fun d : G.Dart => d.fst) hz
    exact ne (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 (al _ m).2 (ar _ m).2).2
  obtain ⟨ns,q,li,ri,low⟩ := st ik
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (ns q)
  have L := low z.fst (List.mem_map_of_mem hz)
  have ll := seg (ns 0) (ns 1) (ns 2) q z hz
  have zero := ll.symm.trans L
  unfold ctype Setup.L at face
  rw [s0 j, s1 j] at face
  have a : κ j ≠ q := by
    rintro eq; rw [eq, if_pos zero] at face
    split at face <;> exact absurd face (by decide)
  have b : κ j + 1 ≠ q := by
    rintro eq; rw [eq, if_pos zero] at face
    split at face <;> exact absurd face (by decide)
  have kj : κ j = i := by
    rw [li]
    exact (by decide : ∀ a b : Fin 3, a ≠ b → a+1 ≠ b → a = b+1) _ _ a b
  have kr : κ j + 1 = k := by rw [kj,li,ri]; ring
  obtain ⟨m0,m1⟩ := mem (ns 0) (ns 1) (ns 2)
  constructor
  · intro e he
    have m := m0 j e he
    rw [kj] at m
    exact (al _ m).2
  · intro e he
    have m := m1 j e he
    rw [kr] at m
    exact (ar _ m).2

namespace Creator
variable {S} {u : S.T} (N : S.Creator u) {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k) (face : N.kind j = 3)
include h face

theorem face_high {v : V} (hv : Interior (N.ch j).reg v) : S.tlev u < S.L v := by
  have I := face_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0
    (FaceRel.mid h rfl N.hrs j face)
  apply S.interior_above I.1 _ hv
  intro x hx; rw [N.tlev_eq]; exact (I.2.2 _ hx).1.ge

theorem face_neighbor {e : G.Dart} (a : Neighbor S u e) (be : N.block e = j) :
    (S.vtx e.snd).2 = l ∨ (S.vtx e.snd).2 = r := by
  have I := face_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0
    (FaceRel.mid h rfl N.hrs j face)
  have bd : e.snd ∈ (N.ch j).bdry.map (fun z => z.fst) := by
    by_cases m : (N.ch j).reg e = 1
    · have g := good_sub S.R S.hr0 S.hpar S.o S.g I.1
      have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
        (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_, m⟩) m
      exact far.resolve_right (fun hi => a.2.2.symm.not_lt (N.face_high h face hi))
    obtain ⟨d,hd,eq,-⟩ := N.central_end a.1 a.2.1 be m
    rw [eq]; exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hd))
  rcases (I.2.2 _ bd).2 with al|ar|ax
  · obtain ⟨_,v⟩ := S.vtx_atE al; rw [v]; exact .inl rfl
  · obtain ⟨_,v⟩ := S.vtx_atE ar; rw [v]; exact .inr rfl
  · have own := (S.atE_X (N.slot_address h a.1) ax).mp rfl
    exact (a.2.1 ((show S.tri e.snd = S.tri e.fst from Subtype.ext own).trans a.1)).elim

theorem face_left (ne : l ≠ r) : ∀ e ∈ (N.ch j).seg 0, (S.vtx e.fst).2 = l := by
  intro e he
  obtain ⟨_,v⟩ := S.vtx_atE ((S.face_ends h N.hrs face ne).1 e he)
  rw [v]

theorem face_order {e f : G.Dart} (a : Neighbor S u e) (b : Neighbor S u f)
    (be : N.block e = j) (bf : N.block f = j) (ne : S.tri e.snd ≠ S.tri f.snd)
    (lt : N.raw e < N.raw f) : (S.vtx e.snd).2 = r ∧ (S.vtx f.snd).2 = l := by
  have ae := (slot_neighbor a (N.slot_address h a.1)).1
  have af := (slot_neighbor b (N.slot_address h b.1)).1
  have diff : (S.vtx e.snd).2 ≠ (S.vtx f.snd).2 := fun eq => S.tri_ne ne ((S.atE_X af ae).mp eq)
  rcases N.face_neighbor h face a be with el|er
  swap
  · exact ⟨er, (N.face_neighbor h face b bf).resolve_right (fun fr => diff (er.trans fr.symm))⟩
  exfalso
  have fr := (N.face_neighbor h face b bf).resolve_left (fun fl => diff (el.trans fl.symm))
  have lr : l ≠ r := fun eq => diff (el.trans (eq.trans fr.symm))
  have notF : ∀ z ∈ (N.ch j).seg 0, S.tri z.fst ≠ S.tri f.snd := by
    intro z hz eq
    have e' := S.vtx_tri (S.tri_eq eq)
    have L := N.face_left h face lr z hz
    rw [e',fr] at L; exact lr L.symm
  have mf : (N.ch j).reg f = 1 := by
    by_contra out
    obtain ⟨z,hz,eq,-⟩ := N.central_end b.1 b.2.1 bf out
    exact notF z hz (congrArg S.tri eq.symm)
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  have gj := g.2.2.2 j
  have xj := excl_child S.R S.hr0 S.hpar S.o g x j
  obtain ⟨B,eb⟩ := good_bdry S.R S.hr0 S.hpar S.o gj ⟨_, mf⟩
  have of' := S.onC_block N.sub N.hrs j mf ((N.vertices _).mpr b.1)
  have ord := N.block_order a.1 b.1 be bf lt
  have oe := N.before_inside a.1 a.2.1 be of' ord
  have h2 : 2 ≤ (N.chord j).length := by
    obtain ⟨⟨i,hi,-⟩,-⟩ := oe; omega
  have T := block_tsc S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG g x N.hrs j h2
  have te : TV S.R S.hr0 S.hpar N.hrs N.d = fun v => S.tri v = u :=
    funext fun v => propext (N.vertices v)
  rw [te] at T
  have own : ∀ F, (N.ch j).Sub F → SegOwned S.tri F := by
    intro F sub i z hz y hy
    exact Subtype.ext (owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g
      (segOwned_root S.R S.o _ S.hseg) ((DTree.Sub.child j N.sub).trans sub) i z hz y hy)
  have fi : FI (fun v => S.tri v = u) S.tri (S.tri f.snd) (S.tri e.snd) (N.ch j) := by
    obtain ⟨p0,p1,-⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j
    rintro i ⟨z,hz,xz⟩ ⟨⟨y,hy,fy⟩,-⟩
    fin_cases i
    · exact (N.low_bdry (p0 _ hz)).1 xz
    · exact (N.low_bdry (p1 _ hz)).1 xz
    · exact notF y hy fy
  have no : ∀ v, Interior (N.ch j).reg v → S.tri v ≠ S.tri f.snd ∧ S.tri v ≠ S.tri e.snd := by
    intro v hi
    have gt := N.face_high h face hi
    exact ⟨fun eq => gt.ne ((S.same_level eq).trans b.2.2).symm,
      fun eq => gt.ne ((S.same_level eq).trans a.2.2).symm⟩
  have rs := rs_face S.R S.hr0 S.hpar S.o S.tri3 (fun d => S.tri d.snd)
    (fun t => t = S.tri f.snd ∨ t = S.tri e.snd) (fun v _ => v = S.tri f.snd)
    (good_inv S.R S.hr0 S.hpar S.o gj) B (by rw [eb]; exact good_D2 S.R S.hr0 S.hpar S.o gj)
    (by rw [eb]; exact xj) (fun v => S.tri v = u) (N.chord j)
    (bch_chain S.R S.hr0 S.hpar N.hrs j)
    (by rw [eb]; exact bch_in S.R S.hr0 S.hpar S.o S.tri3 g x N.hrs j)
    (bch_inj S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j) (N.chord_tv j)
    S.tri (S.tri f.snd) (S.tri e.snd) rfl ne.symm (fun _ => rfl)
    (fun _ hx h' => h'.elim (fun eq => b.2.1 (eq.symm.trans hx)) (fun eq => a.2.1 (eq.symm.trans hx)))
    gj xj (fun _ hz => hz) (fun _ hx hi => (N.face_high h face hi).ne (by rw [← S.tlev_tri,hx]))
    (fun F sub i z hz y hy hz' => (own F sub i z hz y hy).symm.trans hz')
    own (fun _ _ _ h' => h') no _ .refl fi _ _ T
  exact ne (rs e f oe of' oe.2 mf ord (.inr rfl) (.inl rfl) ne)

end Creator
end Q33.PhaseC.Setup
