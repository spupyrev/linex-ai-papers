import Q33.PhaseC.EndStep

/-!
# Children touching the higher end of a slot

The higher end fills exactly one run. Its two adjacent children are
a face and the slot that retains that end.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D : DTree G} {x l r : E3} {first : Bool} {p : List (Fin 3)} {i z : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i z)
    {hrs : ¬ Interior s S.o.fst} {A B C : List G.Dart} {k : Fin 3 → Fin 3}
    {Y : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (nd : NodeData S.R S.hr0 S.hpar s P d ch hrs A B C k Y k₀)
    {c : Fin 3} (hi : S.HighEnd D x first l r)
    (own : ∀ e ∈ ![A,B,C] (k c), S.AtAddr D x e.fst)
    (prev : ∀ e ∈ ![A,B,C] (k c - 1), ¬ S.AtAddr D x e.fst)
include h nd hi own prev

theorem end_config :
    (∀ e ∈ ![A,B,C] (k c + 1), ¬ S.AtAddr D x e.fst) ∧
    ((first = true ∧ x = l ∧
      pick S.L (minLev S.L (.node s P d ch)) ch 0 = c+1 ∧
      ctype S.L (minLev S.L (.node s P d ch)) (ch c) = 3 ∧
      ∀ e ∈ ![A,B,C] (k (c+1)), S.L e.fst = minLev S.L (.node s P d ch)) ∨
     (first = false ∧ x = r ∧
      pick S.L (minLev S.L (.node s P d ch)) ch 2 = c ∧
      ctype S.L (minLev S.L (.node s P d ch)) (ch (c+1)) = 3 ∧
      ∀ e ∈ ![A,B,C] (k (c+1)), S.AtAddr D l e.fst)) := by
  let m := minLev S.L (.node s P d ch)
  have mn : m = minLev S.L D := slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have lev {v : V} (b : S.AtAddr D x v) : S.L v = m+1 := (S.X_lev b rfl).trans (by rw [mn])
  obtain ⟨_,hr,hk,_,_,nz,_⟩ := id nd
  have kc : k (c+1) = k c - 1 := by rw [← hk c]; ring
  have hcm : ∀ e ∈ ![A,B,C] (k c), S.L e.fst = m+1 := fun e he => lev (own e he)
  have ne := (S.high_ne h hi).1
  have member (j : Fin 3) : ∃ e, e ∈ ![A,B,C] (k j) :=
    ⟨_,by rw [hr]; exact List.mem_append_right _ (List.head_mem (nz j))⟩
  obtain ⟨a,ha⟩ := member c
  have ax := own a ha
  have ends : x = l ∨ x = r := hi.imp (fun q => q.2.1) (fun q => q.2.1)
  have conf := S.slot_config h rfl hrs nd ax ends c
    (fun e he => (S.atE_X ax (own e he)).mp rfl)
    (fun e he eq => prev e he (S.atE_tri ax (S.addr_inside ax) eq))
  obtain ⟨⟨_,he,ea⟩,⟨_,hf,eb⟩⟩ := seg_heads S.R S.hr0 S.hpar S.tri3 nd S.L (c+1)
  obtain ⟨⟨_,hg,ec⟩,⟨_,hh,ed⟩⟩ := seg_heads S.R S.hr0 S.hpar S.tri3 nd S.L c
  rw [hk] at hf
  rw [kc] at he
  rw [hcm _ hf] at eb
  rw [hcm _ hg] at ec
  obtain ⟨p0,p2,-⟩ := slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0
    (slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h) hrs
  rcases conf with ⟨xl,_,low,right⟩|⟨xr,_,left,low⟩|⟨a,b,_⟩
  · have ct : ctype S.L m (ch (c+1)) = 0 := by
      unfold ctype; rw [ea,low _ he,eb]; simp [m]
    have cf : ctype S.L m (ch c) = 3 := by
      unfold ctype; rw [ec,ed,(right _ hh).1]; simp [m]
    have fst := (hi.resolve_right (fun b => ne (xl.symm.trans b.2.1))).1
    exact ⟨fun e he q => S.addr_ne (ne.symm.trans_eq xl.symm : r ≠ x) _ (right e he).2 q,
      .inl ⟨fst,xl,S.kind_inj h (p0.trans ct.symm),cf,by rw [kc]; exact low⟩⟩
  · have ct : ctype S.L m (ch c) = 2 := by
      unfold ctype; rw [ec,ed,low _ hh]; simp [m]
    have cf : ctype S.L m (ch (c+1)) = 3 := by
      unfold ctype; rw [ea,(left _ he).1,eb]; simp [m]
    have snd := (hi.resolve_left (fun b => ne (b.2.1.symm.trans xr))).1
    refine ⟨fun e he q => ?_,.inr ⟨snd,xr,S.kind_inj h (p2.trans ct.symm),cf,by rw [kc]; exact fun e he => (left e he).2⟩⟩
    have a := lev q
    have b : S.L e.fst = m := low _ he
    omega
  · exact (ne (a.trans b.symm)).elim

end Q33.PhaseC.Setup
