import Q33.Restrict
import Q33.Small
import Q33.PhaseB.ToData
import Q33.PhaseC.TriEuler
import Q33.PhaseC.Complete

/-!
# Assembling the main theorem (`thm:main`)

Construct the port data on each large component's triangulation, then
pull its layout back to the component. Small components use the rainbow
bound directly. Concatenating component orders preserves all queues.
-/
namespace Q33
open SimpleGraph Classical QueueProof

/-- An edgeless graph has a `k`-queue layout for every `k`. -/
noncomputable def edgelessLayout {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ u v, ¬ G.Adj u v) : QueueLayout G k where
  ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  queue u v e := absurd e (h u v)
  queue_symm u v e := absurd e (h u v)
  no_nest _ _ _ _ e := absurd e (h _ _)

/-- The tripod decomposition of a triangulated map supplies the port data
for `lem:new-admissible-ports`. -/
theorem ports_of_triangulation {W : Type} [Fintype W] {T : SimpleGraph W}
    (R : Rotation T) (conn : T.Connected) (tri3 : ∀ d, (R.face ^ 3) d = d)
    (eul : T.edgeFinset.card + 2 ≤ Fintype.card W + PhaseC.faceCount R)
    (card : 1 < Fintype.card W) : Nonempty (PhaseB.Ports T) := by
  have hdeg := PhaseC.dart_at conn card
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨o, _⟩ := hdeg v
  obtain ⟨t₀, g, hreg, hseg⟩ := PhaseC.root_tree R conn eul tri3 hdeg o
  let S : PhaseC.Setup W T := ⟨R, conn, eul, tri3, hdeg, o, t₀, g, hreg, hseg, fun _ => 0⟩
  exact S.ports

/-- The connected case of `thm:main`. -/
theorem connected_layout {V : Type} [Fintype V] {G : SimpleGraph V}
    (hP : Planar G) (hC : G.Connected) : Nonempty (QueueLayout G 33) := by
  by_cases big : 68 ≤ Fintype.card V
  · obtain ⟨W, _, T, R, f, inj, adj, conn, tri, eul, card⟩ := PhaseC.triangulate hP hC (by omega)
    obtain ⟨P⟩ := ports_of_triangulation R conn tri eul (by omega)
    obtain ⟨L⟩ := P.layout_of_ports
    exact ⟨L.pull f inj adj⟩
  · letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    exact ⟨smallLayout (by omega)⟩

/-- **Every finite simple planar graph has queue number at most 33**
(`thm:main` of *Tripod Reordering*). -/
theorem planar_queue_bound : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Planar G → Nonempty (QueueLayout G 33) := by
  intro V _ G hP
  let f := G.connectedComponentMk
  haveI : Finite G.ConnectedComponent := Quot.finite _
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let r : G.ConnectedComponent → ℕ := fun C => (Fintype.equivFin G.ConnectedComponent C).val
  have hr : Function.Injective r := fun _ _ e =>
    (Fintype.equivFin G.ConnectedComponent).injective (Fin.ext e)
  have part_layout : ∀ C : G.ConnectedComponent, Nonempty (QueueLayout (part G f C) 33) := by
    intro C
    by_cases hE : ∃ v w, G.Adj v w ∧ G.connectedComponentMk v = C
    · obtain ⟨v, w, e, hv⟩ := hE
      exact connected_layout (planar_comp hP C ⟨v, w, e, hv⟩) (compGraph_connected C)
    · push_neg at hE
      exact ⟨edgelessLayout fun u v e => hE u.1 v.1 e u.2⟩
  have L : ∀ C, PosLayout (part G f C) 33 := fun C => (Classical.choice (part_layout C)).toPos
  exact ⟨combine f (fun e => SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e)
    r hr L⟩

end Q33
