import QueueProof.Stacking
import Five.Fans
import Five.Common

/-! ## The input to Sections 4–6

The limit argument constructs this structure from the assumption that every finite
stacked triangulation admits a four-queue layout. The two bounds are the
conclusions of lem:expansion-chain-bound. No maximality or case-analysis
conclusions occur in this interface.
-/
namespace Five

/-- Lines 650–662. An order together with its ordered interval partition,
after deleting both shared vertices. -/
structure Partition (V I : Type) where
  order : LinearOrder V
  groupOrder : LinearOrder I
  groups : Groups V I
  consecutive : groups.Consecutive order.lt groupOrder.lt
  allPrivate : ∀ U, groups.priv U

/-- lem:expansion-chain-bound, lines 664–670. The only two numerical
hypotheses passed to the case analysis. -/
structure Bounds {V I : Type} (G : SimpleGraph V) (P : Partition V I) : Prop where
  chains : P.groups.ChainBound G P.order.lt P.groupOrder.lt 4
  internal : ∀ U, Bounded (P.groups.block G U U) P.order.lt 3

/-- Lines 650–670 and 691–704. The geometry, the ordered partition
and its height bounds. The forest supplies the seed edge. -/
structure OrderedExpansion where
  V : Type
  I : Type
  graph : SimpleGraph V
  forest : Forest graph
  partition : Partition V I
  bounds : Bounds graph partition

namespace OrderedExpansion
variable (E : OrderedExpansion)

abbrev order := E.partition.order
abbrev groupOrder := E.partition.groupOrder
abbrev groups := E.partition.groups
theorem consecutive : E.groups.Consecutive E.order.lt E.groupOrder.lt := E.partition.consecutive
theorem allPrivate : ∀ U, E.groups.priv U := E.partition.allPrivate
theorem chains : E.groups.ChainBound E.graph E.order.lt E.groupOrder.lt 4 := E.bounds.chains
theorem internal : ∀ U, Bounded (E.groups.block E.graph U U) E.order.lt 3 := E.bounds.internal

/-- Lines 449 and 664–666. Reflection preserves all input conditions. -/
def reflect : OrderedExpansion where
  V := E.V
  I := E.I
  graph := E.graph
  forest := E.forest
  partition := ⟨LinearOrder.swap _ E.order, LinearOrder.swap _ E.groupOrder,
    E.groups, E.consecutive.reflect, E.allPrivate⟩
  bounds := ⟨Groups.reflect_chainBound E.chains,
    fun U _ b => E.internal U (reflect_has.mp b)⟩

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

/-- lem:expansion-chain-bound, lines 664–670. Chain heights are actual
maxima, as witnessed by the singleton-chain argument. -/
theorem sum_heights {L} (ch : E.groups.Chain E.graph E.groupOrder.lt L) :
    (L.map (E.groups.h E.graph E.order.lt)).sum ≤ 4 :=
  E.groups.sum_heights _ _ _ E.chains ch

/-- Lines 435–440. A single edge already forces infinitely many vertices. -/
theorem infinite : (Set.univ : Set E.V).Infinite := by
  obtain ⟨x,y,e⟩ := E.forest.seed
  obtain ⟨F⟩ := E.forest.hasFan e
  exact F.infinite.mono (Set.subset_univ _)
end OrderedExpansion

/-- Lines 553–554. The assumption for contradiction applies
to finite stacked triangulations. It is separate from the infinite object. -/
def AllFour : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph (QueueProof.Stacking.Corner V)),
    QueueProof.Stacking.Stacked H → Nonempty (QueueProof.QueueLayout H 4)

end Five
