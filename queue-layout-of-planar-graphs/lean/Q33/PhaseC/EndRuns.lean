import Q33.PhaseC.EndFace

/-!
# Order within the face at an end of a slot

An upper contact forces the third run to be nonempty, including for
a contact with a component assigned through an intervening digon.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

def EndSorted (D : DTree G) (x : E3) (first : Bool) (C : List G.Dart)
    (Dt : G.Dart → F2) (F : DTree G) : Prop :=
  ∀ lo hi, TSC C F.bdry (S.AtAddr D x) lo hi →
    RS S.R C Dt id (S.Live D x) (S.OrderedAt first) F.reg

def AllUpper (D : DTree G) (x : E3) (F : DTree G) : Prop :=
  ∀ e, F.reg e = 1 → S.Live D x e → S.Upper e

variable {D : DTree G} {x l r : E3} {first : Bool} {p : List (Fin 3)} {i k j : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst) (face : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3)
    (hi : S.HighEnd D x first l r)
include h hrs face hi

theorem end_runs {e : G.Dart} (a : S.Live D x e) (me : (ch j).reg e = 1) (t : S.Upper e) :
    S.tracks D x < S.tracks D (.inr p) ∧ (ch j).seg 2 ≠ [] ∧
      Runs (S.AtAddr D x) (S.AtAddr D (.inr p)) first (ch j) := by
  have ne := S.high_ne h hi
  have H := S.face_corners h hrs face ne.2
  obtain ⟨gt,side⟩ := (S.end_beside h hrs face hi a me).mp t
  have g := good_sub S.R S.hr0 S.hpar S.o S.g H.sub
  have has : ∃ v ∈ (ch j).bdry.map (fun e => e.fst), S.AtAddr D (.inr p) v := by
    rcases side with b|⟨Z,sub,dig,_⟩
    · have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
        (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,me⟩) me
      exact ⟨_,far.resolve_right (fun v => (H.outside .refl v).2 b),b⟩
    · exact H.carry .refl sub dig
  obtain ⟨ls,rs⟩ := S.face_ends h hrs face ne.1
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have nl : l ≠ .inr p := by simpa using out.1 []
  have nr : r ≠ .inr p := by simpa using out.2 []
  have nz : (ch j).seg 2 ≠ [] := by
    obtain ⟨v,hv,y⟩ := has
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    intro nil
    simp only [DTree.bdry,nil,List.append_nil,List.mem_append] at hf
    exact hf.elim (fun z => S.addr_ne nl _ (ls f z) y) (fun z => S.addr_ne nr _ (rs f z) y)
  have sub := (slot_root S.R S.hr0 S.hpar h).1.trans (slot_sub S.R S.hr0 S.hpar h)
  obtain ⟨_,_,path,n0,n1⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3
    (good_sub S.R S.hr0 S.hpar S.o S.g sub) hrs j
  have apexRun : Label (ch j) 2 (S.AtAddr D (.inr p)) := by
    intro f hf
    obtain ⟨q,hq⟩ := path f hf
    exact .inr ⟨_,_,_,_,_,_,h,⟨_,_,_,_,hrs,q,rfl,hq⟩,rfl⟩
  have full : ∀ i, (ch j).seg i ≠ [] := by
    intro i; fin_cases i
    · exact n0
    · exact n1
    · exact nz
  refine ⟨gt,nz,?_⟩
  rcases hi with ⟨rfl,eq,_⟩|⟨rfl,eq,_⟩ <;> subst x
  · exact runs_of_labels H.dis full 0 ls apexRun
      (fun f hf => ⟨S.addr_ne ne.1.symm _ (rs f hf),S.addr_ne nr _ (rs f hf)⟩)
  · exact runs_of_labels H.dis full 1 rs apexRun
      (fun f hf => ⟨S.addr_ne ne.1 _ (ls f hf),S.addr_ne nl _ (ls f hf)⟩)

theorem end_sorted {Dt : G.Dart → F2} (inv : Dt ∈ Inv S.R) (B : Bdry G)
    (bd : D2 Dt = listChain B.L) (out : ∀ e ∈ B.L, Dt e = 0)
    (sub : ∀ e, (ch j).reg e = 1 → Dt e = 1)
    (C : List G.Dart) (chain : C.Chain' fun e f => e.snd = f.fst)
    (mem : ∀ i (h : i < C.length), C[i] ∈ B.L) (inj : ChordInj C)
    (xv : ∀ i (h : i + 1 < C.length), S.AtAddr D x C[i].snd) :
    S.EndSorted D x first C Dt (ch j) := by
  have H := S.face_corners h hrs face (S.high_ne h hi).2
  intro lo high ts e f oe of' me mf lt ae af ne
  have move := fun runs => H.rs_beside (first := first) runs inv B bd out sub C chain mem inj xv ts
    e f oe of' me mf lt trivial trivial ne
  change S.Live D x e at ae
  change S.Live D x f at af
  change S.OrderedAt first e f
  cases first
  · intro t
    obtain ⟨gt,_,runs⟩ := S.end_runs h hrs face hi ae me t
    exact (S.end_beside h hrs face hi af mf).mpr
      ⟨gt,move runs ((S.end_beside h hrs face hi ae me).mp t).2⟩
  · intro t
    obtain ⟨gt,_,runs⟩ := S.end_runs h hrs face hi af mf t
    exact (S.end_beside h hrs face hi ae me).mpr
      ⟨gt,move runs ((S.end_beside h hrs face hi af mf).mp t).2⟩

end Q33.PhaseC.Setup
