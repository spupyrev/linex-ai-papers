import QueueProof.Defs
import Mathlib.Data.Finset.Max

/-!
# Finite face insertion and a criterion for a valid stacking order
-/
namespace QueueProof

/- One side of an initial triangle is available for stacking. The other
   remains the outer face. A face is named by its creator and the corner
   it replaces, with none reserved for the initial face. -/
namespace Stacking

variable {V : Type}
abbrev Corner (V : Type) := Fin 3 ⊕ V
abbrev Slot (V : Type) := Option (V × Fin 3)

structure Face (V : Type) where
  a : Corner V
  b : Corner V
  c : Corner V

def initial : Face V := ⟨.inl 0,.inl 1,.inl 2⟩

/-- The three new faces after inserting v in f. -/
def Face.child (f : Face V) (v : V) (k : Fin 3) : Face V :=
  if k = 0 then ⟨f.c,.inr v,f.b⟩
  else if k = 1 then ⟨f.c,.inr v,f.a⟩
  else ⟨f.a,f.b,.inr v⟩

def Face.has (f : Face V) (z : Corner V) := z = f.a ∨ z = f.b ∨ z = f.c

def corners (F : V → Face V) : Slot V → Face V
  | none => initial
  | some (u,k) => (F u).child u k

def created (D : Finset V) : Slot V → Prop
  | none => True
  | some (u,_) => u ∈ D

/-- D contains the vertices already added to the triangle. At each step
    the chosen face must have been created and must still be unused. -/
inductive Built [DecidableEq V] (F : V → Face V) (slot : V → Slot V) : Finset V → Prop
  | triangle : Built F slot ∅
  | stack {D v} : Built F slot D → v ∉ D → created D (slot v) →
      (∀ u ∈ D, slot u ≠ slot v) → F v = corners F (slot v) → Built F slot (insert v D)

/-- The final graph joins the triangle vertices and adds exactly the
    three incident edges prescribed at each insertion. -/
def joins (F : V → Face V) : Corner V → Corner V → Prop
  | .inl _, .inl _ => True
  | .inl _, .inr _ => False
  | .inr v, z => (F v).has z

def graph (F : V → Face V) := SimpleGraph.fromRel (joins F)

def Stacked [Fintype V] [DecidableEq V] (H : SimpleGraph (Corner V)) :=
  ∃ F slot, Built F slot Finset.univ ∧ H = graph F

/-- A rank that increases from each face creator to its user supplies an
    insertion order. Independence of sibling faces permits arbitrary ties. -/
theorem build [Fintype V] [DecidableEq V] (F : V → Face V) (slot : V → Slot V)
    (rank : V → ℕ) (unique : Function.Injective slot)
    (prior : ∀ v u k, slot v = some (u,k) → rank u < rank v)
    (fits : ∀ v, F v = corners F (slot v)) : Stacked (graph F) := by
  refine ⟨F,slot,?_,rfl⟩
  suffices aux : ∀ D : Finset V, (∀ v ∈ D, ∀ u k, slot v = some (u,k) → u ∈ D) →
      Built F slot D from aux _ (by simp)
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro closed
    rcases D.eq_empty_or_nonempty with rfl|hne
    · exact .triangle
    obtain ⟨v,hv,top⟩ := D.exists_max_image rank hne
    have earlier (w) (hw : w ∈ D) (u k) (eq : slot w = some (u,k)) : u ∈ D.erase v := by
      have lt := lt_of_lt_of_le (prior w u k eq) (top w hw)
      exact Finset.mem_erase.mpr ⟨fun e => lt.ne (congrArg rank e),closed w hw u k eq⟩
    have prev := ih _ (Finset.erase_ssubset hv)
      (fun w hw => earlier w (Finset.mem_erase.mp hw).2)
    have ok : created (D.erase v) (slot v) := by
      cases e : slot v with
      | none => trivial
      | some uk => exact earlier v hv _ _ e
    have done := Built.stack prev (by simp : v ∉ D.erase v) ok
      (fun u hu eq => (Finset.mem_erase.mp hu).1 (unique eq)) (fits v)
    rwa [Finset.insert_erase hv] at done
end Stacking

end QueueProof
