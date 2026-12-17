import Five.InternalThree

/-! ## A single application of the marked-edge lemma (lines 833–868)

The argument uses finiteness of the exceptional set and an attained
three-rainbow. The quantitative bound is in `Five.Extras.CaseAnalysis`.
The selected marked edge itself is enough. No successor fan is needed.
-/
namespace Five.Shortcuts
open OrderedExpansion Marked.Vertex
attribute [local instance] OrderedExpansion.order OrderedExpansion.groupOrder
variable (E : OrderedExpansion) {U : E.I} {x y : E.V}

/-- lem:isolation, lines 833–844. Finitely many neighbouring groups,
each contributing at most two exceptions, suffice. -/
theorem finiteIsolation (hx : E.g x = U) (hu : E.h U U = 3) :
    (E.exceptional x U).Finite := by
  have uu := E.pos_iff.mpr (show 0 < E.h U U by omega)
  have size (Q) (q : E.pos U Q) (ne : U ≠ Q) : E.h U Q ≤ 1 := by
    have := E.h_le_w uu
    rcases lt_or_gt_of_ne ne with l|l
    · have := E.nestL q uu le_rfl l
      have := E.w_le q
      omega
    rw [E.h_comm]
    have := E.nestR q.swap uu l le_rfl
    have := E.w_le q.swap
    omega
  have fin : {Q | E.pos U Q ∧ U ≠ Q}.Finite :=
    (E.lemNine U).1.subset fun _ h => h.1
  apply (fin.biUnion (fun Q q => (E.exceptions hx q.2 (size Q q.1 q.2)).1)).subset
  rintro z ⟨ne,e,f⟩
  exact Set.mem_biUnion ⟨E.edge e hx rfl,ne.symm⟩ ⟨rfl,e,f⟩

/-- Lines 851–865. A single inner edge, with no descendant requirements. -/
theorem inner (hu : E.h U U = 3) (e : (E.block U U).Adj x y) (l : x < y) :
    ∃ a b, (E.block U U).Adj a b ∧ QueueProof.Nests (· < ·) x y a b := by
  obtain ⟨hx,hy⟩ := e.2.elim id id
  obtain ⟨F⟩ := E.forest.hasFan e.1
  have fin := (finiteIsolation E hx hu).union (finiteIsolation E hy hu)
  obtain ⟨n,hs,ht,xs,sy,xt,ty⟩ := E.cleanMarked F hx hy l ⟨fin,le_refl _⟩
  have st : E.graph.Adj (F.marked n s) (F.marked n t) := F.consecutive _
  rcases lt_or_gt_of_ne st.ne with o|o
  · exact ⟨_,_,⟨st,.inl ⟨hs,ht⟩⟩,xs,o,ty⟩
  exact ⟨_,_,⟨st.symm,.inl ⟨ht,hs⟩⟩,xt,o,sy⟩

/-- lem:no-internal-three, lines 846–867. Apply the marked-edge step
once to the innermost edge of an attained three-rainbow. -/
theorem noInternalThree (U : E.I) : E.h U U ≠ 3 := by
  intro hu
  have bnd : Bounded (E.block U U) (· < ·) 3 := E.internal U
  have attained : Has (E.block U U) (· < ·) (E.h U U) := bnd.attained
  rw [hu] at attained
  obtain ⟨_,_,p⟩ := attained
  obtain ⟨R,_⟩ := Bow.sort p
  obtain ⟨_,_,e,n⟩ := inner E hu (R.edge 2) (R.lr 2)
  have := (rank_le bnd (R.a 0) (R.b 0)).trans bnd.le
  have := rank_strict bnd (R.edge 0) (R.nest (j := 1) (by decide))
  have := rank_strict bnd (R.edge 1) (R.nest (j := 2) (by decide))
  have := rank_strict bnd (R.edge 2) n
  have := rank_pos bnd e n.2.1
  omega
end Five.Shortcuts

/-- Lines 846–868. One marked edge extends the three-rainbow. -/
theorem Five.OrderedExpansion.internalTwo (E : Five.OrderedExpansion) (U : E.I) :
    E.h U U ≤ 2 :=
  Nat.le_of_lt_succ (lt_of_le_of_ne (E.internal U).le (Five.Shortcuts.noInternalThree E U))
