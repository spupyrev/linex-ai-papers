import Q33

open QueueProof Q33

/-! The main theorem must inhabit this closed proposition. -/
private def Target : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Planar G → Nonempty (QueueLayout G 33)

example : Target := Q33.planar_queue_bound

/-- Phase A checkpoint: the data of `PhaseA.Data` gives 33 queues. -/
example : ∀ {V : Type} {G : SimpleGraph V}, PhaseA.Data G → Nonempty (QueueLayout G 33) :=
  @PhaseA.phaseA

-- Print the major steps. The audit below also checks private proofs and supplementary results.
#print axioms Q33.planar_queue_bound
#print axioms Q33.connected_layout
#print axioms Q33.ports_of_triangulation

#print axioms Q33.layoutOfBounded
#print axioms Q33.PhaseA.Data.noEleven
#print axioms Q33.PhaseA.phaseA
#print axioms Q33.P3T.GT.planar
#print axioms Q33.P3T.GC.queue
#print axioms Q33.P3T.GTower.bind_queue
#print axioms Q33.PhaseB.WalkData.toPorts
#print axioms Q33.PhaseB.Ports.toData
#print axioms Q33.PhaseB.Ports.layout_of_ports

#print axioms Q33.PhaseC.triangulate
#print axioms Q33.PhaseC.root_tree
#print axioms Q33.PhaseC.Setup.unique_owner
#print axioms Q33.PhaseC.Setup.owner_contains
#print axioms Q33.PhaseC.Setup.slot_orders
#print axioms Q33.PhaseC.Setup.corner_orders
#print axioms Q33.PhaseC.Setup.walk_of_orders
#print axioms Q33.PhaseC.Setup.ports

-- Audit all theorems in the imported project modules, including private
-- helpers. Share the set of visited constants across dependency walks.
open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.getRoot == `Q33 || mod.getRoot == `QueueProof do continue
    for decl in data.constants do
      unless decl.isTheorem do continue
      let (_, s) := ((CollectAxioms.collect decl.name).run env).run state
      for a in s.axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{decl.name} uses an unexpected axiom {a}"
      state := { s with axioms := #[] }
      count := count + 1
  unless state.visited.contains ``Q33.planar_queue_bound do
    throwError "The audit missed Q33.planar_queue_bound"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations"
