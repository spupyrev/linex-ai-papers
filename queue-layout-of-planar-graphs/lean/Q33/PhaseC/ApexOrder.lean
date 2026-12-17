import Q33.PhaseC.ApexSide

/-!
# The order at the face block of a slot (`lem:multi-p3t`)

Transfer a comparison from a chord to the unshifted order at the creator.
The two possible upper sides of the face use opposite ends of the chord.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V}
    {S : Setup V G} {u : S.T} (N : S.Creator u)
    {D : DTree G} {p : List (Fin 3)} {l r : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N.node p l r i k)

theorem block_compare (addr : ∀ {v}, S.tri v = u → S.AtAddr D (.inr p) v) {sl : G.Dart → Prop} {ord : G.Dart → G.Dart → Prop}
    (cmp : ∀ B : Bdry G, D2 (N.ch j).reg = listChain B.L → (∀ e ∈ B.L, (N.ch j).reg e = 0) →
      (∀ i (hi : i < (N.chord j).length), (N.chord j)[i] ∈ B.L) →
      (∀ i (hi : i+1 < (N.chord j).length), S.AtAddr D (.inr p) (N.chord j)[i].snd) →
      ∀ lo hi, TSC (N.chord j) (N.ch j).bdry (S.AtAddr D (.inr p)) lo hi →
        RS S.R (N.chord j) (N.ch j).reg id sl ord (N.ch j).reg)
    {e f : G.Dart} (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (me : (N.ch j).reg e = 1) (mf : (N.ch j).reg f = 1)
    (se : sl e) (sf : sl f) (lt : N.raw e < N.raw f) : ord e f := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  have gj := g.2.2.2 j
  have xj := excl_child S.R S.hr0 S.hpar S.o g x j
  obtain ⟨B,eb⟩ := good_bdry S.R S.hr0 S.hpar S.o gj ⟨_, mf⟩
  have oe := S.onC_block N.sub N.hrs j me ((N.vertices _).mpr te)
  have of' := S.onC_block N.sub N.hrs j mf ((N.vertices _).mpr tf)
  have h2 : 2 ≤ (N.chord j).length := by
    obtain ⟨⟨i,hi,-⟩,-⟩ := oe; unfold chord; omega
  have T := block_tsc S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG g x N.hrs j h2
  have eq : TV S.R S.hr0 S.hpar N.hrs N.d = S.AtAddr D (.inr p) := by
    ext v
    exact ⟨fun a => addr ((N.vertices _).mp a),
      fun a => (N.vertices _).mpr ((show S.tri v = S.tri e.fst from
        Subtype.ext ((S.atE_X (addr te) a).mp rfl)).trans te)⟩
  rw [eq] at T
  have rs := cmp B (by rw [eb]; exact good_D2 S.R S.hr0 S.hpar S.o gj)
    (by rw [eb]; exact xj) (by rw [eb]; exact bch_in S.R S.hr0 S.hpar S.o S.tri3 g x N.hrs j)
    (fun i hi => addr (N.chord_tv j i hi)) _ _ T
  have key := N.block_order te tf (blk_eq S.R S.hr0 S.hpar S.o g me)
    (blk_eq S.R S.hr0 S.hpar S.o g mf) lt
  exact rs e f oe of' me mf key se sf (fun eq => lt.ne (congrArg N.raw eq))

variable (face : N.kind j = 3)
include h face
theorem apex_order (t : G.Dart) (tt : S.tri t.fst = u) (mt : (N.ch j).reg t = 1)
    (ht : S.IsT t.fst t.snd) : (S.tlev u < S.L t.snd → S.tracks D r + 2 = S.tracks D l ∨
      S.tracks D l + 2 = S.tracks D r) ∧
    ∀ m : G.Dart, S.tri m.fst = u → (N.ch j).reg m = 1 → S.IsM m.fst m.snd →
      (S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd) →
      (S.tracks D r + 2 = S.tracks D l → ¬ N.raw t < N.raw m) ∧
      (S.tracks D l + 2 = S.tracks D r → ¬ N.raw m < N.raw t) := by
  have side := (N.apex_beside h face ⟨tt,.inl ht⟩ mt).mp ht
  have span := side.imp And.left And.left
  refine ⟨fun _ => span,?_⟩
  intro m tm mm hm _
  have no := _root_.mt (N.apex_beside h face ⟨tm,.inr hm⟩ mm).mpr (fun z => S.not_TM z hm)
  have ne : l ≠ r := by rintro rfl; omega
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have nl : l ≠ .inr p := by simpa using out.1 []
  have nr : r ≠ .inr p := by simpa using out.2 []
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  obtain ⟨_,_,xs,a,b⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j
  obtain ⟨ls,rs⟩ := S.face_ends h N.hrs face ne
  have full : ∀ i, (N.ch j).seg i ≠ [] := by
    intro i; fin_cases i
    · exact a
    · exact b
    · have bt : N.block t = j := blk_eq S.R S.hr0 S.hpar S.o g mt
      rw [← bt]; exact N.block_seg tt
  have ax : Label (N.ch j) 2 (S.AtAddr D (.inr p)) :=
    fun e he => N.slot_address h ((N.vertices _).mp (xs e he))
  have move {x : E3} {first : Bool} (nx : x ≠ .inr p)
      (runs : Runs (S.AtAddr D (.inr p)) (S.AtAddr D x) first (N.ch j))
      {e f : G.Dart} (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
      (me : (N.ch j).reg e = 1) (mf : (N.ch j).reg f = 1) (lt : N.raw e < N.raw f) :
      if first then Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) f →
        Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) e
      else Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) e →
        Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) f := by
    have H := S.face_corners h N.hrs face nx.symm
    exact N.block_compare (N.slot_address h) (sl := fun _ => True)
      (ord := fun e f => if first then Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) f →
        Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) e
      else Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) e →
        Beside (N.ch j) (S.AtAddr D (.inr p)) (S.AtAddr D x) f)
      (fun B bd z mem xv _ _ ts => H.rs_beside runs
        (good_inv S.R S.hr0 S.hpar S.o (g.2.2.2 j)) B bd z (fun _ => id) _
        (bch_chain S.R S.hr0 S.hpar N.hrs j) mem
        (bch_inj S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j) xv ts)
      te tf me mf trivial trivial lt
  constructor
  · intro a lt
    have run := runs_of_labels (first := false) (S.addr_ne nl.symm) full 2 ax ls
      (fun z hz => ⟨S.addr_ne nr _ (rs z hz),S.addr_ne ne.symm _ (rs z hz)⟩)
    exact no (.inl ⟨a,move nl run tt tm mt mm lt (side.resolve_right (fun z => by have := z.1; omega)).2⟩)
  · intro a lt
    have run := runs_of_labels (first := true) (S.addr_ne nr.symm) full 2 ax rs
      (fun z hz => ⟨S.addr_ne nl _ (ls z hz),S.addr_ne ne _ (ls z hz)⟩)
    exact no (.inr ⟨a,move nr run tm tt mm mt lt (side.resolve_left (fun z => by have := z.1; omega)).2⟩)

end Q33.PhaseC.Setup.Creator
