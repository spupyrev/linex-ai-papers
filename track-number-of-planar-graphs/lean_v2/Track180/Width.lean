import Track180.Lift

/-!
# Lifting a layout through a partition of width ℓ (`lem:lift`)

A layered partition of width ℓ is recorded by a bag and a slot in Fin ℓ.
The pair is unique within a layer. Expand each bag track into ℓ slot
tracks, then use the width-one lift.
-/
namespace Track180.LayeredPartition
noncomputable section
variable {V α : Type} {G : SimpleGraph V} {k l : ℕ}
  (P : LayeredPartition G (α × Fin l))

def bag (a : Set.range P.part) := a.val.1
def bags : SimpleGraph (Set.range (bag P)) where
  Adj i j := i ≠ j ∧ ∃ a b, P.quotient.Adj a b ∧ bag P a = i.val ∧ bag P b = j.val
  symm := by
    rintro i j ⟨ne,a,b,h,e,f⟩
    exact ⟨ne.symm,b,a,h.symm,f,e⟩
  loopless := fun _ h => h.1 rfl

/-- Give the slots of each bag separate copies of its track. -/
def expand (L : TrackLayout P.bags k) : TrackLayout P.quotient (l*k) := by
  letI := L.ord
  let b (a : Set.range P.part) : Set.range (bag P) := ⟨bag P a,a,rfl⟩
  let slot (a : Set.range P.part) := a.val.2
  let key (a) := toLex (b a,slot a)
  let tr (a) := finProdFinEquiv (slot a,L.track (b a))
  have inj : Function.Injective key := by
    intro a d eq
    simp only [key,toLex_inj,Prod.mk.injEq] at eq
    exact Subtype.ext (Prod.ext (congrArg Subtype.val eq.1) eq.2)
  have split {a d} (h : tr a = tr d) : slot a = slot d ∧ L.track (b a) = L.track (b d) :=
    Prod.mk.inj (finProdFinEquiv.injective h)
  have adj {a d} (e : P.quotient.Adj a d) :
      b a = b d ∨ P.bags.Adj (b a) (b d) :=
    or_iff_not_imp_left.mpr fun h => ⟨h,a,d,e,rfl,rfl⟩
  have lt {a d} (h : tr a = tr d) (l : key a < key d) : b a < b d := by
    rw [Prod.Lex.lt_iff] at l
    exact l.resolve_right (fun e => e.2.ne (split h).1)
  refine ⟨tr,LinearOrder.lift' key inj,?_,?_⟩
  · intro a d e h
    rcases adj e with t|t
    · exact e.ne (inj (congrArg toLex (Prod.ext t (split h).1)))
    · exact L.proper t (split h).2
  · intro a d f g e u x y p q
    have i := lt x p
    have j := lt y.symm q
    have m := (split x).2
    have n := (split y).2
    rcases adj e with s|s <;> rcases adj u with t|t
    · rw [s,t] at i; exact lt_asymm i j
    · exact L.proper t (m.symm.trans ((congrArg _ s).trans n))
    · exact L.proper s (m.trans ((congrArg _ t).trans n.symm))
    · exact L.no_cross s t m n i j

/-- Apply the width-one lift after separating the slots (`lem:lift`). -/
def liftWidth (L : TrackLayout P.bags k) : TrackLayout G (3 * (l*k)) := P.lift (P.expand L)

end
end Track180.LayeredPartition
