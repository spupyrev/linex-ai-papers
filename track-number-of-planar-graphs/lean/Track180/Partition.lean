import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Layered partitions of width one (`sec:prelim`, `lem:layered`)

The quotient has one vertex per nonempty part. The lift uses only the
layer span and width bounds, so the definitions apply to any part labels.
-/
namespace Track180

variable {V : Type} {G : SimpleGraph V}

/-- The data needed for the width-one lift. The label type can include
unused labels, but the quotient below has only nonempty parts. -/
structure LayeredPartition (G : SimpleGraph V) (α : Type) where
  layer : V → ℕ
  part : V → α
  span : ∀ {u v}, G.Adj u v → layer u ≤ layer v + 1
  width_one : ∀ {u v}, part u = part v → layer u = layer v → u = v

namespace LayeredPartition
variable {α : Type} (P : LayeredPartition G α)

/-- The nonempty part containing a vertex. -/
def index (v : V) : Set.range P.part := ⟨P.part v, v, rfl⟩

/-- All edges between distinct parts survive, including those between
ports of the same tripod. -/
def quotient : SimpleGraph (Set.range P.part) where
  Adj i j := i ≠ j ∧ ∃ u v, G.Adj u v ∧ P.index u = i ∧ P.index v = j
  symm := by
    rintro i j ⟨ne, u, v, e, hu, hv⟩
    exact ⟨ne.symm, v, u, e.symm, hv, hu⟩
  loopless := fun _ h => h.1 rfl

theorem project {u v : V} (e : G.Adj u v) :
    P.index u = P.index v ∨ P.quotient.Adj (P.index u) (P.index v) := by
  by_cases h : P.index u = P.index v
  · exact .inl h
  · exact .inr ⟨h, u, v, e, rfl, rfl⟩

end LayeredPartition

end Track180
