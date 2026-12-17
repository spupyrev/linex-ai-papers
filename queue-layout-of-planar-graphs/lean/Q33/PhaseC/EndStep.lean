import Q33.PhaseC.EndRuns

/-!
# Following the higher end through a split (`lem:multi-p3t`)

Exactly one of the child slots can continue the comparison. If the
new apex is higher, even that slot has only upper incidences.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

def HighSlot (D B : DTree G) (x : E3) (first : Bool) (F : DTree G) : Prop :=
  B.Sub F ∧ ∃ p l r i k, SlotRel S.R S.hr0 S.hpar S.L S.t₀ D F p l r i k ∧
    S.HighEnd D x first l r

variable {D B : DTree G} {x l r : E3} {first : Bool} {p : List (Fin 3)} {i k j : Fin 3}

theorem addr_inside {a : V} (ax : S.AtAddr D x a) : Interior S.t₀.reg a :=
  fun d hd => reg_sub S.R S.hr0 S.hpar S.o S.g (S.atE_root ax).1 d (S.atE_int ax d hd)

theorem up_all {F : DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D F p l r i k)
    (up : UpAt (S.tracks D) x l r) : S.AllUpper D x F := by
  intro e me a
  have g := good_sub S.R S.hr0 S.hpar S.o S.g
    ((slot_root S.R S.hr0 S.hpar h).1.trans (slot_sub S.R S.hr0 S.hpar h))
  cases F with
  | leaf => exact (g.2 ⟨_,me⟩).elim
  | node =>
    obtain ⟨hrs,-⟩ := g.2.2.1
    exact a.2.resolve_right (S.up_noM h rfl hrs a.1 (S.addr_inside a.1) up e.adj rfl me)

theorem all_sorted {F : DTree G} (a : S.AllUpper D x F) (C : List G.Dart) (Dt : G.Dart → F2) :
    S.EndSorted D x first C Dt F := by
  intro _ _ _ e f _ _ me mf _ ae af _
  cases first
  · exact fun _ => a f mf af
  · exact fun _ => a e me ae

variable {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst) (sub : B.Sub (.node s P d ch))
include h hrs sub

theorem end_left (pk : pick S.L (minLev S.L (.node s P d ch)) ch 0 = j) :
    (S.HighSlot D B l true (ch j) ∨ S.AllUpper D l (ch j)) ∧
    (S.tracks D l < S.tracks D (.inr p) → S.AllUpper D l (ch j)) := by
  have a := SlotRel.left h rfl hrs
  rw [pk] at a
  have same {q : List (Fin 3)} {i k : Fin 3}
      (h' : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (ch j) q l l i k) :=
    S.up_all h' (.inr (.inr ⟨rfl,rfl⟩))
  have ht : S.tracks D (.inr p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl hrs
  have ne := (apex_bs (slot_ends S.R S.hr0 S.hpar h).1).2.2.2.1
  by_cases z : (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 ≠ []
  · simp only [if_pos z] at a
    by_cases gt : S.tracks D l < S.tracks D (.inr p)
    · have all' := S.up_all a (x := l) (.inr (.inl ⟨rfl,fun eq => gt.ne (congrArg (S.tracks D) eq),gt⟩))
      exact ⟨.inr all',fun _ => all'⟩
    have lt : S.tracks D (.inr p) < S.tracks D l :=
      lt_of_le_of_ne (le_of_not_gt gt) (ht.trans_ne ne)
    exact ⟨.inl ⟨.child _ sub,_,_,_,_,_,a,.inl ⟨rfl,rfl,lt⟩⟩,fun e => (gt e).elim⟩
  · simp only [if_neg z] at a
    exact ⟨.inr (same a),fun _ => same a⟩

theorem end_right (pk : pick S.L (minLev S.L (.node s P d ch)) ch 2 = j) :
    (S.HighSlot D B r false (ch j) ∨ S.AllUpper D r (ch j)) ∧
    (S.tracks D r < S.tracks D (.inr p) → S.AllUpper D r (ch j)) := by
  have a := SlotRel.right h rfl hrs
  rw [pk] at a
  have same {q : List (Fin 3)} {i k : Fin 3}
      (h' : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (ch j) q r r i k) :=
    S.up_all h' (.inr (.inr ⟨rfl,rfl⟩))
  have ht : S.tracks D (.inr p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl hrs
  have ne := (apex_bs (slot_ends S.R S.hr0 S.hpar h).1).2.2.2.2
  by_cases z : (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 ≠ []
  · simp only [if_pos z] at a
    by_cases gt : S.tracks D r < S.tracks D (.inr p)
    · have all' := S.up_all a (x := r) (.inl ⟨rfl,fun eq => gt.ne (congrArg (S.tracks D) eq.symm),gt⟩)
      exact ⟨.inr all',fun _ => all'⟩
    have lt : S.tracks D (.inr p) < S.tracks D r :=
      lt_of_le_of_ne (le_of_not_gt gt) (ht.trans_ne ne)
    exact ⟨.inl ⟨.child _ sub,_,_,_,_,_,a,.inr ⟨rfl,rfl,lt⟩⟩,fun e => (gt e).elim⟩
  · simp only [if_neg z] at a
    exact ⟨.inr (same a),fun _ => same a⟩

end Q33.PhaseC.Setup
