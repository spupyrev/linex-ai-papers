import Track180.Basic
import Track180.Partition
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Prod.Lex

/-!
# Lifting a quotient layout (`lem:layered`, `thm:main`)

The first coordinate of a track is the layer modulo three. Order each
track by layer, then by the quotient order. Width one recovers a vertex
from its layer and quotient vertex.
-/
namespace Track180.LayeredPartition
variable {V α : Type} {G : SimpleGraph V} {k : ℕ} (P : LayeredPartition G α)

/-- Lift a k-track layout of the quotient through a layered partition
of width one, and wrap the layers modulo three. -/
noncomputable def lift (L : TrackLayout P.quotient k) : TrackLayout G (3*k) := by
  letI := L.ord
  let key (v : V) := toLex (P.layer v, P.index v)
  let col (v : V) : Fin 3 × Fin k := (⟨P.layer v % 3,Nat.mod_lt _ (by decide)⟩, L.track (P.index v))
  have inj : Function.Injective key := by
    intro u v h
    simp only [key,toLex_inj,Prod.mk.injEq] at h
    exact P.width_one (congrArg Subtype.val h.2) h.1
  have unpack : ∀ {a c}, finProdFinEquiv (col a) = finProdFinEquiv (col c) →
      P.layer a % 3 = P.layer c % 3 ∧ L.track (P.index a) = L.track (P.index c) := by
    intro a c h
    simpa only [col,Prod.mk.injEq,Fin.mk.injEq] using finProdFinEquiv.injective h
  refine ⟨fun v => finProdFinEquiv (col v), LinearOrder.lift' key inj, ?_, ?_⟩
  · intro a b e h
    obtain ⟨m,l⟩ := unpack h
    rcases P.project e with z|z
    · have := P.span e
      have := P.span e.symm
      exact e.ne (P.width_one (congrArg Subtype.val z) (by omega))
    · exact L.proper z l
  · intro a b c d e f ac bd x y
    obtain ⟨u,l⟩ := unpack ac
    obtain ⟨v,r⟩ := unpack bd
    change key a < key c at x
    change key d < key b at y
    rw [Prod.Lex.lt_iff] at x y
    simp only [key, ofLex_toLex] at x y
    have := P.span e
    have := P.span e.symm
    have := P.span f
    have := P.span f.symm
    have x' : P.index a < P.index c := x.resolve_left (by omega) |>.2
    have y' : P.index d < P.index b := y.resolve_left (by omega) |>.2
    rcases P.project e with ab|ab <;> rcases P.project f with cd|cd
    · rw [ab,cd] at x'
      exact lt_asymm x' y'
    · exact L.proper cd (l.symm.trans ((congrArg L.track ab).trans r))
    · exact L.proper ab (l.trans ((congrArg L.track cd).trans r.symm))
    · exact L.no_cross ab cd l r x' y'
end Track180.LayeredPartition
