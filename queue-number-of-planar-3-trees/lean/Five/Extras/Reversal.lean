import Five.Expansion
import Mathlib.Data.Prod.Lex

/-! # Reversing the order inside each group (lines 450–452)

The comparison of two different groups stays fixed. Within one class,
the reversal preserves rainbow size, even when it swaps the enclosing edge.
-/
namespace Five
open QueueProof
variable {V I : Type} {G : SimpleGraph V} {lt lt' : V → V → Prop}
    {before : I → I → Prop} {P : Groups V I}

namespace Groups

/-- Lines 450–452. The strict order is reversed on each fibre. -/
def Within (P : Groups V I) (lt lt' : V → V → Prop) :=
  ∀ ⦃x y⦄, P.group x = P.group y → (lt' x y ↔ lt y x)

theorem Within.symm (h : P.Within lt lt') : P.Within lt' lt :=
  fun _ _ e => (h e.symm).symm

section
variable [LinearOrder V] [LinearOrder I] (P : Groups V I)

/-- Lines 450–452. Lexicographically compare the group and the reversed vertex. -/
def withinOrder : LinearOrder V :=
  LinearOrder.lift' (fun x => toLex (P.group x,OrderDual.toDual x))
    (fun _ _ e => congrArg (fun p : I ×ₗ Vᵒᵈ => OrderDual.ofDual (ofLex p).2) e)

theorem within_lt {x y : V} :
    P.withinOrder.lt x y ↔ P.group x < P.group y ∨ P.group x = P.group y ∧ y < x :=
  Prod.Lex.toLex_lt_toLex

theorem within_consecutive : P.Consecutive P.withinOrder.lt (· < ·) :=
  fun _ _ l => P.within_lt.mpr (.inl l)

theorem within_reverse : P.Within (· < ·) P.withinOrder.lt := by
  intro x y e
  simp [within_lt,e]

end

/-- Line 452. In an internal class swap the two ends of every edge. -/
theorem internal_reverse {U : I} {r} {a b : Fin r → V}
    (same : P.Within lt lt') (h : Rainbow (P.block G U U) lt a b) :
    Rainbow (P.block G U U) lt' b a := by
  have ends (i) : P.group (a i) = U ∧ P.group (b i) = U :=
    (h.1 i).1.2.elim id id
  have f (i j) (n : Nests lt (a i) (b i) (a j) (b j)) :
      Nests lt' (b i) (a i) (b j) (a j) :=
    ⟨(same ((ends i).2.trans (ends j).2.symm)).mpr n.2.2,
     (same ((ends j).2.trans (ends j).1.symm)).mpr n.2.1,
     (same ((ends j).1.trans (ends i).1.symm)).mpr n.1⟩
  exact ⟨fun i => ⟨(h.1 i).1.symm,(same ((ends i).2.trans (ends i).1.symm)).mpr (h.1 i).2⟩,
    fun i j e => (h.2 i j e).imp (f i j) (f j i)⟩

/-- Lines 451–452. In a cross class keep orientations and reverse containment. -/
theorem cross_reverse {U W : I} {r} {a b : Fin r → V}
    (ord : P.Consecutive lt before) (new : P.Consecutive lt' before)
    (asym : ∀ ⦃x y⦄, lt x y → ¬ lt y x) (same : P.Within lt lt') (uw : before U W)
    (h : Rainbow (P.block G U W) lt a b) : Rainbow (P.block G U W) lt' a b := by
  have ends (i) : P.group (a i) = U ∧ P.group (b i) = W := by
    rcases (h.1 i).1.2 with l|⟨l,m⟩
    · exact l
    exact (asym (h.1 i).2 (ord (by rwa [m,l]))).elim
  have mid (i) : lt' (a i) (b i) := new (by rwa [(ends i).1,(ends i).2])
  have f (i j) (n : Nests lt (a i) (b i) (a j) (b j)) :
      Nests lt' (a j) (b j) (a i) (b i) :=
    ⟨(same ((ends j).1.trans (ends i).1.symm)).mpr n.1,mid i,
     (same ((ends i).2.trans (ends j).2.symm)).mpr n.2.2⟩
  exact ⟨fun i => ⟨(h.1 i).1,mid i⟩,fun i j e => ((h.2 i j e).imp (f i j) (f j i)).symm⟩

section
variable [LinearOrder V] [LinearOrder I]

theorem within_has (ord : P.Consecutive (· < ·) (· < ·)) (U W : I) (r : ℕ) :
    Has (P.block G U W) P.withinOrder.lt r ↔ Has (P.block G U W) (· < ·) r := by
  have cross (X Y : I) (l : X < Y) :
      Has (P.block G X Y) P.withinOrder.lt r ↔ Has (P.block G X Y) (· < ·) r := by
    constructor
    · rintro ⟨a,b,h⟩
      have asy : ∀ ⦃x y⦄, P.withinOrder.lt x y → ¬ P.withinOrder.lt y x := by
        letI := P.withinOrder
        exact fun _ _ => lt_asymm
      exact ⟨a,b,cross_reverse P.within_consecutive ord asy P.within_reverse.symm l h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,cross_reverse ord P.within_consecutive (fun _ _ => lt_asymm) P.within_reverse l h⟩
  rcases lt_trichotomy U W with l|rfl|l
  · exact cross U W l
  · constructor
    · rintro ⟨a,b,h⟩
      exact ⟨b,a,internal_reverse P.within_reverse.symm h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨b,a,internal_reverse P.within_reverse h⟩
  · rw [P.block_comm G U W]
    exact cross W U l

theorem within_height (ord : P.Consecutive (· < ·) (· < ·)) (U W : I) :
    height (P.block G U W) P.withinOrder.lt = height (P.block G U W) (· < ·) := by
  simp only [height,within_has ord]

/-- Lines 450–452. Group order and class membership are unchanged, hence
the chain predicate itself is definitionally identical. -/
theorem within_chainBound {k} (ord : P.Consecutive (· < ·) (· < ·))
    (h : P.ChainBound G (· < ·) (· < ·) k) :
    P.ChainBound G P.withinOrder.lt (· < ·) k :=
  fun L c w b => h L c w (fun i e => (within_has ord _ _ _).mp (b i e))
end
end Groups

namespace OrderedExpansion
variable (E : OrderedExpansion)

/-- Lines 450–452 and 664–666. Reversing each group also preserves both bounds. -/
def reverseGroups : OrderedExpansion := by
  letI := E.order
  letI := E.groupOrder
  exact { E with
    partition := { E.partition with
      order := E.groups.withinOrder
      consecutive := E.groups.within_consecutive }
    bounds := ⟨Groups.within_chainBound E.consecutive E.chains,
      fun U _ b => E.internal U ((Groups.within_has E.consecutive U U _).mp b)⟩ }

end OrderedExpansion
end Five
