import Q33.PhaseC.Classes
import Q33.PhaseB.WalkRot

/-!
# Tripod data for the rotation construction

`Setup.base` collects the fields of `Ports` independent of the rotation.
`Setup.reorder` changes sibling priorities to match the order of first edges.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- **The non-rotation fields of `Ports`** for the tripod decomposition. -/
noncomputable def base : PhaseB.PortsBase G where
  T := S.T
  tri := S.tri
  pos := S.pos
  pos_inj := S.pos_inj
  path := S.path
  layer := S.layer
  sep _ _ := S.sep
  layer_adj _ _ := S.layer_adj
  cls u v _ := S.tcls (S.tri u) (S.tri v)
  cls_symm u v _ := S.tcls_symm (S.tri u) (S.tri v)
  lev := S.tlev
  lev_mono _ _ := S.lev_mono
  comp := S.tcomp
  comp_mono _ _ := S.comp_mono
  binding_lev _ _ e h hc := S.binding_lev e h hc
  level_lev _ _ _ h hc := S.level_lev h hc
  queue _ _ _ _ e f h1 h2 hc := S.queue e f h1 h2 hc
  binding_parent _ _ _ _ e f hc h2 l1 l2 hk := S.binding_parent e f hc h2 l1 l2 hk
  miss _ _ := S.miss
  noncross _ _ _ _ := S.noncross
  cls_par _ _ _ _ _ _ ha hb _ := by simp only [ha, hb]
  port_low := S.port_low

/-- Change only the sibling ordering. The decomposition, levels, addresses,
and edge classes are independent of this choice. -/
noncomputable def reorder (r : S.K → ℕ) : Setup V G :=
  { S with priority := fun c => if h : S.IsRoot c then r (some ⟨c, h⟩) else 0 }

theorem reorder_priority (r : S.K → ℕ) (c : {c // S.IsRoot c}) :
    (S.reorder r).priority c.val = r (some c) := by
  simp [reorder, c.property]

end Setup
end Q33.PhaseC
