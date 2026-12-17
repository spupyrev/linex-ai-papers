import Q33.PhaseC.Digon

/-!
# Following the upper side through one face split

Exactly one of the two children at the selected corner can still
contain the peer. If the chord of that child has no internal vertices,
the child itself is a digon.
-/
namespace Q33.PhaseC.Setup.Corners
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G}
    {F : DTree G} {X Y : V → Prop} {first : Bool} (H : S.Corners F X Y)

def Follow (F : DTree G) (X Y : V → Prop) (first : Bool) (A : DTree G) : Prop :=
  F.Sub A ∧ Free F X Y A ∧ Runs X Y first A

def Uniform (F : DTree G) (X Y : V → Prop) (A : DTree G) : Prop :=
  ∀ e f, A.reg e = 1 → A.reg f = 1 → (Beside F X Y e ↔ Beside F X Y f)

variable {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : Follow F X Y first (.node s P d ch))
include H h

theorem away (j : Fin 3) (no0 : Label (ch j) 0 (fun v => ¬ Y v))
    (no1 : Label (ch j) 1 (fun v => ¬ Y v)) (no2 : Label (ch j) 2 (fun v => ¬ Y v)) :
    Uniform F X Y (ch j) ∧ ∀ e, (ch j).reg e = 1 → ¬ Beside F X Y e := by
  have ny : ∀ v ∈ (ch j).bdry.map (fun e => e.fst), ¬ Y v := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    simp only [DTree.bdry,List.mem_append] at he
    exact he.elim (fun g => g.elim (no0 _) (no1 _)) (no2 _)
  have no : ¬ Digon X Y (ch j) := fun g => g.2.2.elim fun _ z => ny _ z.1 z.2
  have none : ∀ e, (ch j).reg e = 1 → ¬ Beside F X Y e :=
    fun e he => H.no_peer (.child j h.1) (H.free_child h.1 h.2.1 no ⟨e,he⟩) ny e he
  exact ⟨fun e f he hf => iff_of_false (none e he) (none f hf),none⟩

theorem toward (j : Fin 3)
    (lab : if first then Label (ch j) 0 Y ∧ Label (ch j) 1 X
      else Label (ch j) 0 X ∧ Label (ch j) 1 Y)
    (no2 : Label (ch j) 2 (fun v => ¬ X v ∧ ¬ Y v)) :
    (Follow F X Y first (ch j) ∨ Uniform F X Y (ch j)) ∧
    ((ch j).seg 2 = [] → ∀ e, (ch j).reg e = 1 → Beside F X Y e) := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g (H.sub.trans h.1)
  obtain ⟨hrs,_⟩ := g.2.2.1
  obtain ⟨_,_,_,n0,n1⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs j
  have all' : (ch j).seg 2 = [] → ∀ e, (ch j).reg e = 1 → Beside F X Y e := by
    intro empty e he
    refine .inr ⟨_,.child j h.1,?_,he⟩
    split at lab
    · exact (digon_of_labels lab.1 lab.2 n0 n1 empty).flip
    · exact digon_of_labels lab.1 lab.2 n0 n1 empty
  refine ⟨?_,all'⟩
  by_cases emp : (ch j).seg 2 = []
  · exact .inr fun e f he hf => iff_of_true (all' emp e he) (all' emp f hf)
  by_cases ne : ∃ e, (ch j).reg e = 1
  swap
  · exact .inr fun e _ he _ => (ne ⟨e,he⟩).elim
  have no : ¬ Digon X Y (ch j) := by
    intro pair
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ emp
    exact (pair.1 z.fst (List.mem_map_of_mem (List.mem_append_right _ hz))).elim
      (no2 z hz).1 (no2 z hz).2
  refine .inl ⟨.child j h.1,H.free_child h.1 h.2.1 no ne,?_⟩
  have full : ∀ t, (ch j).seg t ≠ [] := by
    intro t; fin_cases t
    · exact n0
    · exact n1
    · exact emp
  cases first
  · exact runs_of_labels H.dis full 0 lab.1 lab.2 no2
  · exact runs_of_labels H.dis full 1 lab.2 lab.1 no2

variable {hrs : ¬ Interior s S.o.fst} {A B C : List G.Dart}
    {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (nd : NodeData S.R S.hr0 S.hpar s P d ch hrs A B C k Y₁ k₀)
    {j : Fin 3} (own : ∀ e ∈ ![A,B,C] (k j), X e.fst)
include nd own

omit H in
theorem run_at :
    (∀ i, ∀ e ∈ ![A,B,C] i, (X e.fst ↔ i = k j) ∧
      (Y e.fst ↔ i = if first then k j - 1 else k j + 1)) := by
  obtain ⟨_,hr,_,_,_,nz,_,_,_,all'⟩ := nd
  obtain ⟨i,lab⟩ := h.2.2.order
  obtain ⟨a,b,c⟩ := all' (h.2.2.full 0) (h.2.2.full 1) (h.2.2.full 2)
  have vec : ![A,B,C] = P := by rw [a,b,c]; exact vec3 P
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (nz j)
  have hm : z ∈ ![A,B,C] (k j) := by rw [hr]; exact List.mem_append_right _ hz
  have x := own z hm
  rw [vec] at hm ⊢
  have ki := (lab (k j) z hm).1.mp x
  rw [ki]; exact lab

theorem side_split :
    (Follow F X Y first (ch (j+1)) ∨ Uniform F X Y (ch (j+1))) ∧
    (Follow F X Y first (ch j) ∨ Uniform F X Y (ch j)) ∧
    (if first then (∀ e, (ch j).reg e = 1 → ¬ Beside F X Y e) ∧
        ((ch (j+1)).seg 2 = [] → ∀ e, (ch (j+1)).reg e = 1 → Beside F X Y e)
      else ∀ e, (ch (j+1)).reg e = 1 → ¬ Beside F X Y e) := by
  have ord := run_at h nd own
  obtain ⟨_,hr,hk,hs1,hs2,hp,_,head,_⟩ := nd
  have kj : k (j+1) = k j - 1 := by rw [← hk j]; ring
  have pieces := seg_in_runs S.R S.hr0 S.hpar S.tri3 hrs hr hk hs1 hs2 hp head
  have L0 (t : Fin 3) (e : G.Dart) (he : e ∈ (ch t).seg 0) := ord _ e ((pieces t).1 e he)
  have L1 (t : Fin 3) (e : G.Dart) (he : e ∈ (ch t).seg 1) :
      (X e.fst ↔ k t + 1 = k j) ∧ (Y e.fst ↔ k t + 1 = if first then k j - 1 else k j + 1) := by
    obtain ⟨z,hz,eq⟩ := (pieces t).2 e he
    rw [← eq]; exact ord _ _ hz
  have L2 (t : Fin 3) : Label (ch t) 2 (fun v => ¬ X v ∧ ¬ Y v) := by
    intro e he
    obtain ⟨_,p⟩ := seg2_onPath S.R S.hr0 S.hpar S.tri3 hrs t (hs2 t) he
    exact H.outside h.1 (onPath_interior S.hr0 S.hpar hrs p)
  have neq : ∀ a : Fin 3, a ≠ a-1 ∧ a+1 ≠ a-1 ∧ a-1 ≠ a+1 ∧ a ≠ a+1 := by decide
  cases first
  · have a := H.away h (j+1)
      (fun e he y => (neq _).2.2.1 (kj.symm.trans ((L0 _ _ he).2.mp y)))
      (fun e he y => (neq _).2.2.2 ((hk j).symm.trans ((L1 _ _ he).2.mp y)))
      (fun e he => (L2 _ _ he).2)
    have t := H.toward h j ⟨fun e he => (L0 _ _ he).1.mpr rfl, fun e he => (L1 _ _ he).2.mpr rfl⟩ (L2 j)
    exact ⟨.inr a.1,t.1,a.2⟩
  · have t := H.toward h (j+1)
      ⟨fun e he => (L0 _ _ he).2.mpr kj, fun e he => (L1 _ _ he).1.mpr (hk j)⟩ (L2 _)
    have a := H.away h j
      (fun e he y => (neq _).1 ((L0 _ _ he).2.mp y))
      (fun e he y => (neq _).2.1 ((L1 _ _ he).2.mp y))
      (fun e he => (L2 _ _ he).2)
    exact ⟨t.1,.inr a.1,a.2,t.2⟩

end Q33.PhaseC.Setup.Corners
