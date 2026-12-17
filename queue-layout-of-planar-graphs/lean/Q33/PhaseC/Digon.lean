import Q33.PhaseC.FaceBinding

/-!
# Regions between parallel edges (`sec:new-assignment`)

A digon has two distinct boundary labels. The region includes all its
descendants, even those with just one of the two labels. We use the
boundary labels directly to compare the darts at one corner of a face.
-/
namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def Digon (X Y : V → Prop) (Z : DTree G) : Prop :=
  (∀ v ∈ Z.bdry.map (fun e => e.fst), X v ∨ Y v) ∧
  (∃ v ∈ Z.bdry.map (fun e => e.fst), X v) ∧
  (∃ v ∈ Z.bdry.map (fun e => e.fst), Y v)

omit [Fintype V] in
theorem Digon.flip {X Y : V → Prop} {Z : DTree G} (h : Digon X Y Z) : Digon Y X Z :=
  ⟨fun v hv => (h.1 v hv).symm,h.2.2,h.2.1⟩

/-- Contact on the side shared with the peer, including all digons on it. -/
def Beside (F : DTree G) (X Y : V → Prop) (e : G.Dart) : Prop :=
  Y e.snd ∨ ∃ Z, F.Sub Z ∧ Digon X Y Z ∧ Z.reg e = 1

def Label (F : DTree G) (i : Fin 3) (X : V → Prop) : Prop :=
  ∀ e ∈ F.seg i, X e.fst

/-- A triangular region with three nonempty runs. The peer is encountered
first if it immediately precedes the current corner on the boundary. -/
structure Runs (X Y : V → Prop) (first : Bool) (F : DTree G) : Prop where
  full : ∀ i, F.seg i ≠ []
  order : ∃ i : Fin 3, ∀ j, ∀ e ∈ F.seg j, (X e.fst ↔ j = i) ∧
    (Y e.fst ↔ j = if first then i-1 else i+1)

omit [Fintype V] in
theorem runs_of_labels {X Y : V → Prop} {first : Bool} {F : DTree G}
    (dis : ∀ v, X v → ¬ Y v)
    (full : ∀ i, F.seg i ≠ []) (i : Fin 3)
    (hx : Label F i X) (hy : Label F (if first then i-1 else i+1) Y)
    (no : Label F (if first then i+1 else i-1) (fun v => ¬ X v ∧ ¬ Y v)) :
    Runs X Y first F := by
  refine ⟨full,i,?_⟩
  intro j e he
  have sub : ∀ i j : Fin 3, ∀ f : Bool,
      (j = i ∧ j ≠ (if f then i-1 else i+1)) ∨
      (j ≠ i ∧ j = (if f then i-1 else i+1)) ∨
      (j ≠ i ∧ j ≠ (if f then i-1 else i+1) ∧ j = (if f then i+1 else i-1)) := by decide
  rcases sub i j first with ⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩
  · have h := hx e (a ▸ he)
    exact ⟨iff_of_true h a,iff_of_false (dis _ h) b⟩
  · have h := hy e (b ▸ he)
    exact ⟨iff_of_false (fun g => dis _ g h) a,iff_of_true h b⟩
  · have h := no e (c ▸ he)
    exact ⟨iff_of_false h.1 a,iff_of_false h.2 b⟩

omit [Fintype V] in
theorem digon_of_labels {X Y : V → Prop} {Z : DTree G}
    (x : Label Z 0 X) (y : Label Z 1 Y) (x0 : Z.seg 0 ≠ []) (y1 : Z.seg 1 ≠ [])
    (empty : Z.seg 2 = []) : Digon X Y Z := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ x0
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ y1
  refine ⟨?_,⟨e.fst,List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ he)),x _ he⟩,
    f.fst,List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hf)),y _ hf⟩
  intro v hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  simp only [DTree.bdry,empty,List.append_nil,List.mem_append] at hz
  exact hz.imp (x _) (y _)

namespace Setup
variable (S : Setup V G)

/-- Two disjoint corner classes of a face on a single level. -/
structure Corners (F : DTree G) (X Y : V → Prop) : Prop where
  sub : S.t₀.Sub F
  root : RootT S.L F
  dis : ∀ v, X v → ¬ Y v
  level : ∀ v, X v ∨ Y v → S.L v = minLev S.L F

namespace Corners
variable {S} {F A Z : DTree G} {X Y : V → Prop} (H : S.Corners F X Y)
include H

theorem lower (sub : F.Sub A) : ∀ v ∈ A.bdry.map (fun e => e.fst), minLev S.L F ≤ S.L v :=
  (low_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g H.sub
    (fun _ hv => (H.root _ hv).ge) sub).1

theorem outside (sub : F.Sub A) {v : V} (hi : Interior A.reg v) : ¬ X v ∧ ¬ Y v := by
  have gt := S.interior_above (H.sub.trans sub) (H.lower sub) hi
  exact ⟨fun x => gt.ne (H.level _ (.inl x)).symm,fun y => gt.ne (H.level _ (.inr y)).symm⟩

theorem carry (sub : F.Sub A) (az : A.Sub Z) (hz : Digon X Y Z) :
    ∃ v ∈ A.bdry.map (fun e => e.fst), Y v := by
  obtain ⟨v,hv,y⟩ := hz.2.2
  exact ⟨v,(low_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g
    (H.sub.trans sub) (H.lower sub) az).2 _ hv (H.level _ (.inr y)),y⟩

theorem digon_level (_sub : F.Sub Z) (hz : Digon X Y Z) :
    RootT S.L Z ∧ minLev S.L Z = minLev S.L F := by
  have l : ∀ v ∈ Z.bdry.map (fun e => e.fst), S.L v = minLev S.L F :=
    fun v hv => H.level _ (hz.1 _ hv)
  obtain ⟨v,hv,_⟩ := hz.2.1
  have eq := minLev_eq (fun x hx => (l x hx).ge) ⟨v,hv,l _ hv⟩
  exact ⟨fun v h => (l _ h).trans eq.symm,eq⟩

def Free (F : DTree G) (X Y : V → Prop) (A : DTree G) :=
  ¬ ∃ Z, F.Sub Z ∧ Digon X Y Z ∧ Z.Sub A

theorem no_peer (sub : F.Sub A) (free : Free F X Y A)
    (ny : ∀ v ∈ A.bdry.map (fun e => e.fst), ¬ Y v) :
    ∀ e, A.reg e = 1 → ¬ Beside F X Y e := by
  rintro e he (y|⟨Z,hz,pair,mz⟩)
  · have g := good_sub S.R S.hr0 S.hpar S.o S.g (H.sub.trans sub)
    have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
      (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,he⟩) he
    exact far.elim (fun b => ny _ b y) (fun i => (H.outside sub i).2 y)
  · rcases laminar S.R S.hr0 S.hpar S.o S.g (H.sub.trans sub) (H.sub.trans hz) ⟨_,he,mz⟩ with az|za
    · obtain ⟨v,hv,y⟩ := H.carry sub az pair
      exact ny _ hv y
    · exact free ⟨_,hz,pair,za⟩

theorem free_child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (sub : F.Sub (.node s P d ch)) (free : Free F X Y (.node s P d ch)) {j : Fin 3}
    (no : ¬ Digon X Y (ch j)) (ne : ∃ e, (ch j).reg e = 1) : Free F X Y (ch j) := by
  rintro ⟨Z,hz,pair,za⟩
  rcases S.sub_child_inv (H.sub.trans hz) (H.sub.trans sub) ne za with eq|up
  · exact no (eq ▸ pair)
  · exact free ⟨_,hz,pair,up⟩

theorem center {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (sub : F.Sub (.node s P d ch)) (free : Free F X Y (.node s P d ch))
    {e : G.Dart} (he : ind (orbit S.R d) e = 1) (near : Beside F X Y e) : Y e.snd := by
  rcases near with y|⟨Z,hz,pair,mz⟩
  · exact y
  have g := good_sub S.R S.hr0 S.hpar S.o S.g (H.sub.trans sub)
  have parts := node_parts S.R S.hr0 S.hpar S.o g
  have m : (DTree.node s P d ch).reg e = 1 := parts.2.2.2 _ he
  rcases laminar S.R S.hr0 S.hpar S.o S.g (H.sub.trans sub) (H.sub.trans hz) ⟨_,m,mz⟩ with az|za
  · rcases sub_top az with rfl|⟨j,hj⟩
    · exact (free ⟨_,hz,pair,.refl⟩).elim
    · have mem := reg_sub S.R S.hr0 S.hpar S.o (g.2.2.2 j) hj e mz
      exact (zero_ne_one ((parts.2.1 j _ mem).symm.trans he)).elim
  · exact (free ⟨_,hz,pair,za⟩).elim

end Corners
end Setup
end Q33.PhaseC
