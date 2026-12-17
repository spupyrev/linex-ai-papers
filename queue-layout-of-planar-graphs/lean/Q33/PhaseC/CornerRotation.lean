import Q33.PhaseC.EndEngine

/-!
# Local rotations for all tripods (`lem:multi-p3t`)

The choice of the cyclic shift and the two intervals at a tripod now
require no assumptions about the binding edges. `Setup.corner_orders`
orders child components by their first edges at the corners.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup.Creator
variable {S : Setup V G} {u : S.T} (N : S.Creator u)
    {D : DTree G} {p : List (Fin 3)} {l r : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N.node p l r i k)
include h

theorem end_order {first : Bool} (slot : S.HighSlot D (N.ch j) (.inr p) first (N.ch j))
    {e f : G.Dart} (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (me : (N.ch j).reg e = 1) (mf : (N.ch j).reg f = 1)
    (ae : S.Upper e ∨ S.IsM e.fst e.snd) (af : S.Upper f ∨ S.IsM f.fst f.snd)
    (lt : N.raw e < N.raw f) : S.OrderedAt first e f := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have outside : ∀ v, S.AtAddr D (.inr p) v → ¬ Interior (N.ch j).reg v := by
    intro v a
    have tv := (N.vertices v).mpr ((show S.tri v = S.tri e.fst from
      Subtype.ext ((S.atE_X (N.slot_address h te) a).mp rfl)).trans te)
    exact path_not_child S.R S.hr0 S.hpar S.o S.hdeg S.hG g N.hrs j v tv
  exact N.block_compare (N.slot_address h) (sl := S.Live D (.inr p)) (ord := S.OrderedAt first)
    (fun B bd z mem xv => S.rs_end (.child j N.sub) slot outside B bd z _
      (bch_chain S.R S.hr0 S.hpar N.hrs j) mem
      (bch_inj S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j) xv)
    te tf me mf ⟨N.slot_address h te,ae⟩ ⟨N.slot_address h tf,af⟩ lt

theorem binding_order : N.BindingOrder D l r := by
  obtain ⟨b,cy,-⟩ := N.cycle_cases h
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have ht : S.tracks D (.inr p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl N.hrs
  refine ⟨?_,?_,fun _ face => N.apex_order h face⟩
  · intro j hj t m tt tm mt mm t' m' _ lt
    have bm : N.block m = j := blk_eq S.R S.hr0 S.hpar S.o g mm
    by_cases hi : S.tracks D r + 2 = S.tracks D l
    · exact N.left_upper h cy hj hi tm bm m'
    have high : S.tracks D l < S.tracks D (.inr p) := by
      rw [ht]; unfold apex; split_ifs <;> omega
    have slot : S.HighSlot D (N.ch j) (.inr p) false (N.ch j) :=
      ⟨.refl,_,_,_,_,_,N.left_block h cy hj tm bm,.inr ⟨rfl,rfl,high⟩⟩
    exact S.not_TM (N.end_order h slot tt tm mt mm (.inl t') (.inr m') lt t') m'
  · intro j hj t m tt tm mt mm t' m' _ lt
    have bm : N.block m = j := blk_eq S.R S.hr0 S.hpar S.o g mm
    by_cases hi : S.tracks D l + 2 = S.tracks D r
    · exact N.right_upper h cy hj hi tm bm m'
    have high : S.tracks D r < S.tracks D (.inr p) := by
      rw [ht]; unfold apex; split_ifs <;> omega
    have slot : S.HighSlot D (N.ch j) (.inr p) true (N.ch j) :=
      ⟨.refl,_,_,_,_,_,N.right_block h cy hj tm bm,.inl ⟨rfl,rfl,high⟩⟩
    exact S.not_TM (N.end_order h slot tm tt mm mt (.inr m') (.inl t') lt t') m'

end Setup.Creator

theorem Setup.slot_orders (S : Setup V G) : S.SlotOrders := by
  rintro u N j ins
  have p : N.Pattern j := by
    obtain ⟨c,p,l,r,i,k,h,rfl⟩ := ins
    exact N.pattern_of_binding h (N.binding_order h)
  exact ⟨p, N.slot_level ins p⟩

end Q33.PhaseC
