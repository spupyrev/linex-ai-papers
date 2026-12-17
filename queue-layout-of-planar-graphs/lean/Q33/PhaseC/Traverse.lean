import Q33.PhaseC.DistinctOwners

/-!
# Reading a subregion at a corner (`sec:new-assignment`)

If the subregion still touches a different tripod of the same or a lower level,
none of its ancestors in the block has monochromatic boundary. The
contiguous chord segment therefore restricts all the way down.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

def AtT (u : S.T) (v : V) := S.tri v = u
def Touch (u : S.T) (F : DTree G) := ∃ v ∈ F.bdry.map (fun e => e.fst), S.tri v = u
def Outside (u : S.T) (F : DTree G) := ∀ v, S.tri v = u → ¬ Interior F.reg v
def Segment (u : S.T) (F : DTree G) (j : Fin 3) := Label F j (S.AtT u)

variable {u v : S.T} {F A B : DTree G} {e : G.Dart}

theorem segment_own (sub : S.t₀.Sub F) {i : Fin 3} {a : G.Dart} (m : a ∈ F.seg i)
    (ta : S.tri a.fst = u) : S.Segment u F i := by
  intro b mb
  have eq := owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g
    (segOwned_root S.R S.o _ S.hseg) sub i b mb a m
  exact (show S.tri b.fst = S.tri a.fst from Subtype.ext eq).trans ta

theorem outside_sub (sub : S.t₀.Sub F) (out : S.Outside u F) (fa : F.Sub A) : S.Outside u A :=
  fun v tv inn => out v tv (fun d h => reg_sub S.R S.hr0 S.hpar S.o
    (good_sub S.R S.hr0 S.hpar S.o S.g sub) fa d (inn _ h))

theorem contact_touch (sub : S.t₀.Sub F) (out : S.Outside u F) (te : S.tri e.fst = u)
    (me : F.reg e = 1) : S.Touch u F := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  exact ⟨_,on_bdry_of_dart S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
    (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,me⟩) me (out _ te),te⟩

theorem not_mono (sub : S.t₀.Sub F) (ne : u ≠ v) (lev : S.tlev v ≤ S.tlev u)
    (other : S.Touch v A) (fa : F.Sub A) :
    ∃ w ∈ F.bdry.map (fun e => e.fst), ¬ S.AtT u w := by
  by_contra! all'
  obtain ⟨w,hw,tw⟩ := other
  have bd : ∀ z ∈ F.bdry.map (fun e => e.fst), S.tlev u ≤ S.L z := by
    intro z hz
    rw [← S.tlev_tri,show S.tri z = u from all' z hz]
  have lower := low_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g sub bd fa
  have h : S.tlev u ≤ S.L w := lower.1 _ hw
  rw [← S.tlev_tri,tw] at h
  have wF := lower.2 w hw
    (by change S.L w = S.tlev u; rw [← S.tlev_tri,tw,le_antisymm lev h])
  exact ne ((show S.tri w = u from all' w wF).symm.trans tw)

namespace Creator
variable {S} (N : S.Creator u) {j : Fin 3}

theorem chord_tsc (te : S.tri e.fst = u) (me : (N.ch j).reg e = 1) :
    ∃ lo hi, TSC (N.chord j) (N.ch j).bdry (S.AtT u) lo hi := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have ex := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  have oe := S.onC_block N.sub N.hrs j me ((N.vertices _).mpr te)
  have len : 2 ≤ (N.chord j).length := by
    obtain ⟨⟨i,hi,-⟩,-⟩ := oe; unfold chord; omega
  have ts := block_tsc S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG g ex N.hrs j len
  have eq : TV S.R S.hr0 S.hpar N.hrs N.d = S.AtT u := funext fun v => propext (N.vertices v)
  rw [eq] at ts
  exact ⟨_,_,ts⟩

theorem descend_tsc (ne : u ≠ v) (lev : S.tlev v ≤ S.tlev u)
    (te : S.tri e.fst = u) (me : A.reg e = 1) (other : S.Touch v A)
    (fa : (N.ch j).Sub A) : ∃ lo hi, TSC (N.chord j) A.bdry (S.AtT u) lo hi := by
  have sub : S.t₀.Sub (N.ch j) := .child j N.sub
  have out : S.Outside u (N.ch j) := fun _ tv => N.outside_child tv j
  have reach {F : DTree G} (f : (N.ch j).Sub F) (a : F.Sub A) : F.reg e = 1 :=
    reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g (sub.trans f)) a e me
  suffices ind : ∀ {F : DTree G}, (N.ch j).Sub F → F.Sub A →
      ∃ lo hi, TSC (N.chord j) F.bdry (S.AtT u) lo hi from ind fa .refl
  intro F f
  induction f with
  | refl => exact fun h => N.chord_tsc te (reach .refl h)
  | @child s P d ch k f ih =>
    intro a
    have below : (DTree.node s P d ch).Sub A := (DTree.Sub.child k .refl).trans a
    obtain ⟨lo,hi,ts⟩ := ih below
    have sub' := sub.trans f
    have g := good_sub S.R S.hr0 S.hpar S.o S.g sub'
    have ex := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root sub'
    obtain ⟨hrs,-⟩ := g.2.2.1
    have ext' := S.outside_sub sub out f
    have trip : ∀ c, ∀ b ∈ (ch c).seg 2, ¬ S.AtT u b.fst := by
      intro c b hb tv
      obtain ⟨_,path⟩ := (child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs c).2.2.1 b hb
      exact ext' _ tv (onPath_interior S.hr0 S.hpar hrs path)
    have seg : ∀ i, ∀ b ∈ P i, ∀ d ∈ P i, S.AtT u b.fst → S.AtT u d.fst :=
      fun i b hb d hd tv => S.segment_own sub' (i := i) hb tv d hd
    have split := tsc_child S.R S.hr0 S.hpar S.o S.tri3 g ex (S.AtT u) (N.chord j)
      (bch_chain S.R S.hr0 S.hpar N.hrs j) ts
      (fun i _ _ ih => N.chord_tv j i (by have := ts.2.1; omega))
      (fun _ _ h h' _ _ _ _ eq => bch_inj S.R S.hr0 S.hpar S.o S.tri3
        (good_sub S.R S.hr0 S.hpar S.o S.g N.sub) N.hrs j _ _ h h' eq)
      seg trip (S.not_mono sub' ne lev other below) k
    rcases split with no|⟨_,_,_,_,t⟩
    · have fk := DTree.Sub.child k f
      obtain ⟨w,m,t⟩ := S.contact_touch (sub.trans fk) (S.outside_sub sub out fk) te (reach fk a)
      exact (no w m t).elim
    · exact ⟨_,_,t⟩

end Creator
end Q33.PhaseC.Setup
