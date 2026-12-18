import Track180.Combine
import Q33.PhaseC.TriEuler

/-!
# Reduction to a connected triangulation

The component and augmentation argument of Q33.Main, adapted to tracks.
The input is a layout theorem for triangulations. It is kept separate from
the choice of tripod decomposition.
-/
namespace Track180
open Q33 Classical

/-- A uniform bound on the connected triangulated maps produced by
Q33.PhaseC.triangulate. The Euler inequality suffices for the disk cuts. -/
def TriangulatedBound (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (R : Rotation G),
    G.Connected → (∀ d, (R.face ^ 3) d = d) →
    G.edgeFinset.card + 2 ≤ Fintype.card V + PhaseC.faceCount R →
    3 ≤ Fintype.card V → Nonempty (TrackLayout G k)

/-- The target for finite planar graphs, using Q33's rotation systems. -/
def PlanarBound (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Planar G → Nonempty (TrackLayout G k)

variable {k : ℕ}

/-- A connected graph either fits on singleton tracks or embeds into
a connected triangulation. -/
theorem connected_of_triangulated (hk : 2 ≤ k) (ht : TriangulatedBound k)
    {V : Type} [Fintype V] {G : SimpleGraph V} (hp : Planar G) (hc : G.Connected) :
    Nonempty (TrackLayout G k) := by
  by_cases big : 3 ≤ Fintype.card V
  · obtain ⟨W, _, T, R, f, inj, adj, conn, tri, eul, card⟩ := PhaseC.triangulate hp hc big
    obtain ⟨L⟩ := ht W T R conn tri eul (big.trans card)
    exact ⟨L.pull f inj adj⟩
  · exact ⟨TrackLayout.small G (by omega)⟩

/-- The same bound works for disconnected graphs, including the empty graph. -/
theorem planar_of_triangulated (hk : 2 ≤ k) (ht : TriangulatedBound k) :
    PlanarBound k := by
  intro V _ G hp
  let f := G.connectedComponentMk
  haveI : Finite G.ConnectedComponent := Quot.finite _
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let r : G.ConnectedComponent → ℕ := fun i => (Fintype.equivFin G.ConnectedComponent i).val
  have hr : Function.Injective r := fun _ _ e =>
    (Fintype.equivFin G.ConnectedComponent).injective (Fin.ext e)
  have layouts : ∀ i, Nonempty (TrackLayout (part G f i) k) := by
    intro i
    by_cases h : ∃ u v, G.Adj u v ∧ G.connectedComponentMk u = i
    · exact connected_of_triangulated hk ht (planar_comp hp i h) (compGraph_connected i)
    · exact ⟨TrackLayout.edgeless (by omega) fun u v e => h ⟨u.1, v.1, e, u.2⟩⟩
  exact ⟨TrackLayout.combine f r (fun i => Classical.choice (layouts i))
    (fun e => SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e) hr⟩

end Track180
