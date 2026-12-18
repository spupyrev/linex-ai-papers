import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

/-!
# Track layouts

As in Q33's QueueProof.Defs and QueueProof.Basic, use one linear order
and transport it along injections. Here its restriction to each colour
class is the track order. Empty tracks are allowed.
-/
namespace Track180

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- A proper vertex colouring with no two edges in opposite order
between any pair of tracks. Both orientations of an edge are available
because adjacency in a simple graph is symmetric. -/
structure TrackLayout (G : SimpleGraph V) (k : ℕ) where
  track : V → Fin k
  ord : LinearOrder V
  proper : ∀ {u v}, G.Adj u v → track u ≠ track v
  no_cross : ∀ {a b c d}, G.Adj a b → G.Adj c d →
    track a = track c → track b = track d → ord.lt a c → ord.lt d b → False

namespace TrackLayout

/-- Restrict a layout to a subgraph, including a change of vertex type. -/
def pull (L : TrackLayout G k) (f : W → V) (hf : Function.Injective f)
    (he : ∀ {a b}, H.Adj a b → G.Adj (f a) (f b)) : TrackLayout H k :=
  letI := L.ord
  { track := L.track ∘ f
    ord := LinearOrder.lift' f hf
    proper := fun e => L.proper (he e)
    no_cross := fun e g => L.no_cross (he e) (he g) }

variable [Fintype V]

/-- Numerical positions allow different components to use different orders. -/
noncomputable def pos (L : TrackLayout G k) (v : V) : ℕ :=
  letI := L.ord
  ((Fintype.orderIsoFinOfCardEq V rfl).symm v).val

theorem pos_lt (L : TrackLayout G k) {x y : V} :
    L.pos x < L.pos y ↔ L.ord.lt x y := by
  letI := L.ord
  exact (Fintype.orderIsoFinOfCardEq V rfl).symm.lt_iff_lt

theorem pos_injective (L : TrackLayout G k) : Function.Injective L.pos := by
  letI := L.ord
  exact (show StrictMono L.pos from fun _ _ h => L.pos_lt.mpr h).injective

/-- One track per vertex handles the small cases of triangulation. -/
noncomputable def small (G : SimpleGraph V) (h : Fintype.card V ≤ k) : TrackLayout G k where
  track v := Fin.castLE h (Fintype.equivFin V v)
  ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  proper e h' := e.ne ((Fintype.equivFin V).injective (Fin.castLE_inj.mp h'))
  no_cross _ _ h' _ lt _ := (ne_of_lt (α := Fin (Fintype.card V)) lt) (Fin.castLE_inj.mp h')

/-- Isolated vertices need only one track. -/
noncomputable def edgeless (hk : 0 < k) (h : ∀ u v, ¬ G.Adj u v) : TrackLayout G k where
  track _ := ⟨0, hk⟩
  ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  proper e := absurd e (h _ _)
  no_cross e := absurd e (h _ _)

end TrackLayout
end Track180
