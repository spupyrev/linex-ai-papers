import Track180.Partition
import Track180.Q33

/-!
# The Q33 decomposition as a layered partition

The construction of Setup is the part of Q33.ports_of_triangulation
before the choice of a queue-specific port order.
-/
namespace Track180
open Q33 Classical

variable {V : Type} {G : SimpleGraph V}
variable [Fintype V]

/-- Build the original BFS decomposition for a triangulated map. -/
theorem setup_of_triangulation (R : Rotation G) (conn : G.Connected)
    (tri : ∀ d, (R.face ^ 3) d = d)
    (eul : G.edgeFinset.card + 2 ≤ Fintype.card V + PhaseC.faceCount R)
    (card : 1 < Fintype.card V) : Nonempty (PhaseC.Setup V G) := by
  have hdeg := PhaseC.dart_at conn card
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨o, _⟩ := hdeg v
  obtain ⟨t, good, reg, seg⟩ := PhaseC.root_tree R conn eul tri o
  exact ⟨⟨R, conn, eul, tri, hdeg, o, t, good, reg, seg, fun _ => 0⟩⟩

/-- Split each Q33 tripod into its (at most three) constituent ports. -/
noncomputable def portPartition (S : PhaseC.Setup V G) : LayeredPartition G (S.T × Fin 3) where
  layer := S.layer
  part v := (S.tri v, S.path v)
  span := S.layer_adj
  width_one := by
    intro u v eq
    exact S.sep (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end Track180
