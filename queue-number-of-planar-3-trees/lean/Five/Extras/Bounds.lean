import Five.ChainBound
import Five.FanTools

/-! # Additional bounds on chains and choices of vertices -/
namespace Five
namespace Groups
/-- Lines 673–674. Inserting a positive term strictly increases the sum. -/
theorem sublist_gain {α : Type} {f : α → ℕ} {L M : List α} (s : L.Sublist M)
    (p : ∀ x ∈ M, 0 < f x) : (L.map f).sum + M.length ≤ (M.map f).sum + L.length := by
  induction s with
  | slnil => simp
  | cons x _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    have := ih b
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega
  | cons₂ x _ ih =>
    have := ih (List.forall_mem_cons.mp p).2
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega
end Groups

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion)
variable {A B : E.I} {x y : E.V}

theorem h_edge (e : E.graph.Adj x y) (a : E.g x = A) (b : E.g y = B) : 0 < E.h A B :=
  E.pos_iff.mp (E.edge e a b)

/-- Lines 673–674. Even insertions in the middle of a full chain are impossible. -/
theorem noExtension {L M} (full : (List.map (E.groups.h E.graph E.order.lt) L).sum = 4)
    (ext : E.groups.Extends E.graph E.groupOrder.lt L M) : False := by
  obtain ⟨_,c,s,l⟩ := ext
  have b := E.sum_heights c
  have t := Groups.sublist_gain (f := E.groups.h E.graph E.order.lt) s
    (fun ⟨_,_⟩ m => E.pos_iff.mp (c.1 _ m))
  omega

theorem neighbourGroups (x : E.V) :
    AtMost (E.g '' {v | E.graph.Adj x v}) 9 := by
  apply (E.lemNine (E.g x)).mono
  rintro _ ⟨v,e,rfl⟩
  exact E.edge e rfl rfl

/-- Lines 435–440. A single edge already forces infinitely many vertices. -/
theorem infinite : (Set.univ : Set E.V).Infinite := by
  obtain ⟨x,y,e⟩ := E.forest.seed
  obtain ⟨F⟩ := E.forest.hasFan e
  exact F.infinite.mono (Set.subset_univ _)
end OrderedExpansion

section
variable {V : Type} [LinearOrder V] (X : Set V)

/-- lem:selection(a), lines 722–724. At most n points have fewer than n predecessors. -/
theorem fewBefore (n : ℕ) :
    AtMost {x | x ∈ X ∧ ¬ ∃ f : Fin n → V, StrictMono f ∧ ∀ i, f i ∈ X ∧ f i < x} n := by
  by_contra h
  obtain ⟨f,m,a⟩ := sample h
  exact (a (Fin.last n)).2 ⟨fun i => f i.castSucc,
    fun _ _ l => m (Fin.castSucc_lt_castSucc_iff.mpr l),
    fun i => ⟨(a _).1,m (Fin.castSucc_lt_last i)⟩⟩

/-- lem:selection(a), lines 722–724. The exceptions are the first and last n
points, when those exist. Taking n=1 and n=2 gives both stated bounds. -/
theorem selectionA (n : ℕ) :
    AtMost {x | x ∈ X ∧ ¬ ((∃ f : Fin n → V, StrictMono f ∧ ∀ i, f i ∈ X ∧ f i < x) ∧
      (∃ f : Fin n → V, StrictAnti f ∧ ∀ i, f i ∈ X ∧ x < f i))} (n+n) := by
  apply ((fewBefore X n).union (@fewBefore V (LinearOrder.swap V inferInstance) X n)).mono
  rintro x ⟨hx,bad⟩
  by_cases p : ∃ f : Fin n → V, StrictMono f ∧ ∀ i, f i ∈ X ∧ f i < x
  · exact .inr ⟨hx,fun q => bad ⟨p,q⟩⟩
  exact .inl ⟨hx,p⟩
end

variable {W : Type} {H : SimpleGraph W} {S : Set W} {k : ℕ}

/-- Lines 611–613. Connectivity forces an edge leaving every private
group. Prepending that class costs at least one unit of height. -/
theorem privateBound {I : Type} [LinearOrder W] [LinearOrder I]
    (conn : ConnectedOn H Set.univ) (non : S.Nonempty) (P : Groups W I)
    (priv : ∀ x, P.priv (P.group x) ↔ x ∉ S)
    (chains : P.ChainBound H (· < ·) (· < ·) k)
    (U : I) (pr : P.priv U) : Bounded (P.block H U U) (· < ·) (k-1) := by
  have exit : ∃ x y, P.group x = U ∧ P.group y ≠ U ∧ H.Adj x y := by
    by_contra! no
    obtain ⟨x,hx⟩ := P.onto U
    obtain ⟨z,hz⟩ := non
    have e : P.group z = U :=
      conn (fun w => P.group w = U)
        (fun a _ b _ edge ha => by_contradiction fun hb => no a b ha hb edge)
        x (Set.mem_univ _) hx z (Set.mem_univ _)
    exact (priv z).mp (e.symm ▸ pr) hz
  exact privateFromExit P chains U pr exit

end Five
