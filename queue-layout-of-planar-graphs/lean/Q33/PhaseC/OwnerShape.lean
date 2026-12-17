import Q33.PhaseC.CornerRotation

/-!
# Owner triangles visible at a slot end (`sec:new-assignment`)

For a bottom contact, the middle corner either belongs to the slot
or is the other end. In the latter case the top is the apex. For the
other two roles, only a bounded number of triangles can occur.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T

abbrev Address := List (Fin 3)
abbrev point (p : Address) : E3 := .inr p

def Under (p : Address) (y : E3) : Prop := ∃ q, y = point (p ++ q)

def EndShape (H : E3 → ℕ) (p : Address) (x y : E3) (z i : Fin 3) (f : Triangle) : Prop :=
  (i = 0 ∧ f.1 = x ∧ H x + 1 = H f.2.1 ∧
    (Under p f.2.1 ∨ (f.2.1 = y ∧ f.2.2 = point p))) ∨
  (i = 1 ∧ H y + 1 = H x ∧ f = (y,x,point p)) ∨
  (i = 1 ∧ H y + 2 = H x ∧ f = (point p,x,point (p ++ [z]))) ∨
  (i = 2 ∧ H y + 2 = H x ∧ f = (y,point p,x))

theorem EndShape.extend {H : E3 → ℕ} {p q : Address} {x y : E3} {z i : Fin 3} {f : Triangle}
    (a : H (point p) = apex (H x) (H y))
    (path : q = p ++ [z] ∨ q = p ++ [z,z])
    {b : E3} (endpt : b = x ∨ (b = point p ∧ q = p ++ [z]))
    (sh : EndShape H q x b z i f) : EndShape H p x y z i f := by
  rcases sh with ⟨rfl,eq,ht,sub⟩|⟨rfl,ht,rfl⟩|⟨rfl,ht,rfl⟩|⟨rfl,ht,rfl⟩
  · refine .inl ⟨rfl,eq,ht,.inl ?_⟩
    rcases sub with ⟨t,e⟩|⟨e,-⟩
    · rcases path with rfl|rfl <;> exact ⟨_,by rw [e,List.append_assoc]⟩
    rcases endpt with rfl|⟨rfl,-⟩
    · rw [e] at ht; omega
    · exact ⟨[],by simpa using e⟩
  · rcases endpt with rfl|⟨rfl,rfl⟩
    · omega
    exact .inr (.inr (.inl ⟨rfl,by unfold apex at a; split_ifs at a <;> omega,rfl⟩))
  all_goals rcases endpt with rfl|⟨rfl,_⟩ <;> unfold apex at a <;> split_ifs at a <;> omega

theorem apex_swap (a b : ℕ) : apex a b = apex b a := by
  unfold apex; split_ifs <;> omega

variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

/-- Darts with a given owner and a given parent corner. -/
structure OwnedAt (D : DTree G) (x : E3) (i : Fin 3) (e : G.Dart) (f : Triangle) : Prop where
  src : S.AtAddr D x e.fst
  up : S.L e.snd = S.L e.fst + 1
  par : ∃ b, S.cpar (S.vtx e.snd).1 = some ((S.vtx e.fst).1,(f,b))
  role : corner3 f i = x

variable {S} {D : DTree G} {x y l r : E3} {p : Address} {i k j z : Fin 3}
    {e : G.Dart} {f : Triangle}

theorem OwnedAt.level (a : S.OwnedAt D x i e f) : S.L e.fst = minLev S.L D + 1 :=
  S.X_lev a.src rfl

theorem OwnedAt.boundary {B : DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D B p l r j k)
    (a : S.OwnedAt D x i e f) (me : B.reg e = 1) (out : ¬ Interior B.reg e.fst) :
    x = l ∨ x = r := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have g := good_sub S.R S.hr0 S.hpar S.o S.g I.1
  have bd := (on_bdry_of_dart S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
    (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,me⟩) me out)
  obtain ⟨_,_,_,_,_,high,al,ar,_,mn⟩ := I
  have lev : S.L e.fst = minLev S.L B + 1 := a.level.trans (congrArg Nat.succ mn.symm)
  exact (high _ bd lev).imp
    (fun b => (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 a.src (al _ b).2).2)
    (fun b => (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 a.src (ar _ b).2).2)

end Q33.PhaseC.Setup
