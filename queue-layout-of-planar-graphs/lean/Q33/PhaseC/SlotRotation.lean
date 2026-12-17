import Q33.PhaseC.Intervals
import Q33.PhaseC.OuterLink

/-!
# Local order comparisons for `thm:main`

Start at block zero at component roots. At a slot apex start in the
left block, except when the left end is above the apex, in which case
start in the face block. Once the order of the three blocks is verified,
the construction supplies the cut, the sector condition, and the arcs.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
namespace Creator
variable {S : Setup V G} {u : S.T} (N : S.Creator u)

noncomputable def startBlock (c : DTree G) (eL eR : E3) : Fin 3 :=
  let H := (toGC S.R S.hr0 S.hpar S.L c).aug.H
  pick S.L (minLev S.L N.node) N.ch (if H eR + 2 = H eL then 3 else 0)

def InSlot (j : Fin 3) : Prop :=
  ∃ c p eL eR iL iR, SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p eL eR iL iR ∧
    j = N.startBlock c eL eR

theorem root_or_slot : RootT S.L N.node ∨ ∃ j, N.InSlot j := by
  rcases classify S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT N.sub with
    h|⟨c,p,l,r,i,k,h⟩
  · exact .inl h
  · exact .inr ⟨_, c,p,l,r,i,k,h,rfl⟩

/-- Permitted numberings of the incidences at this node. -/
def Numbering (k : V → V → ℕ) : Prop :=
  (RootT S.L N.node ∧ k = N.key 0) ∨
    ∃ j st, N.InSlot j ∧ N.Realizes j st ∧ k = N.key st

end Creator

variable (S : Setup V G)

/-- Use the outer rotation at level zero and the chosen numbering elsewhere. -/
noncomputable def completeKey (k : S.T → V → V → ℕ) (u : S.T) : V → V → ℕ :=
  if S.tlev u = 0 then S.outerKey else k u

/-- The local claims about slot blocks of `lem:multi-p3t`. -/
def SlotOrders : Prop :=
  ∀ u (N : S.Creator u) j, N.InSlot j → N.Pattern j ∧ N.LevelOrder j

/-- The corner comparisons for `sec:new-assignment`, relative to the
walk of each positive-level tripod. -/
def CornerOrders : Prop :=
  ∀ k : S.T → V → V → ℕ,
    (∀ u, 0 < S.tlev u → ∃ N : S.Creator u, N.Numbering (k u)) →
      S.Comparisons (fun a b => S.completeKey k (S.tri a) a b)

theorem walk_of_orders (localOrder : S.SlotOrders) (corners : S.CornerOrders) :
    ∃ r : S.K → ℕ, Nonempty (PhaseB.WalkData (S.reorder r).base ℕ) := by
  have per (u : S.T) : ∃ k : V → V → ℕ, ∃ cut : ℕ, 0 < S.tlev u →
      (∃ N : S.Creator u, N.Numbering k) ∧ S.Link u k cut := by
    by_cases pos : 0 < S.tlev u
    · obtain ⟨N⟩ := S.creator_exists u pos
      rcases N.root_or_slot with root|⟨j,hj⟩
      · exact ⟨_, _, fun _ => ⟨⟨N, .inl ⟨root,rfl⟩⟩, N.root_rotation root⟩⟩
      · obtain ⟨p, o⟩ := localOrder u N j hj
        obtain ⟨st, r⟩ := N.realize p.pivot
        exact ⟨_, _, fun _ => ⟨⟨N, .inr ⟨j,st,hj,r,rfl⟩⟩, N.slot_link p r o⟩⟩
    · exact ⟨fun _ _ => 0, 0, fun h => (pos h).elim⟩
  choose k cut hk using per
  let fullCut := fun u => if S.tlev u = 0 then S.outerCut else cut u
  apply walk_of_links (key := S.completeKey k) (cut := fullCut) _ (corners k (fun u h => (hk u h).1))
  intro u
  by_cases e : S.tlev u = 0
  · simpa only [completeKey, fullCut, e, if_true] using S.outer_link u e
  · simpa only [completeKey, fullCut, if_neg e] using (hk u (Nat.pos_of_ne_zero e)).2

end Setup
end Q33.PhaseC
