import Five.Chains
import Mathlib.Data.Set.Card
import Five.Ramsey
import Five.Placement
import Five.Common

/-! ## Counting spokes and neighbouring groups (lines 680–685, 709–719) -/
namespace Five
variable {α β : Type} {S T : Set α} {n m : ℕ}

/-- eq:count, lines 680–685. Every numerical set bound includes finiteness, also on infinite types. -/
def AtMost (S : Set α) (n : ℕ) := S.Finite ∧ S.ncard ≤ n

theorem AtMost.mono (h : AtMost S n) (sub : T ⊆ S) : AtMost T n :=
  ⟨h.1.subset sub,(Set.ncard_le_ncard sub h.1).trans h.2⟩

theorem AtMost.union (h : AtMost S n) (g : AtMost T m) : AtMost (S ∪ T) (n+m) :=
  ⟨h.1.union g.1,(Set.ncard_union_le _ _).trans (Nat.add_le_add h.2 g.2)⟩

theorem AtMost.one (a : α) : AtMost ({a} : Set α) 1 :=
  ⟨Set.finite_singleton _,(Set.ncard_singleton _).le⟩

theorem AtMost.slots (f : α → ℕ) (bounds : ∀ i ∈ S, 0 < f i ∧ f i ≤ n)
    (inj : Set.InjOn f S) : AtMost S n := by
  let t := Finset.Icc 1 n
  have sub : f '' S ⊆ (t : Set ℕ) := by
    rintro _ ⟨i,hi,rfl⟩
    exact Finset.mem_Icc.mpr (bounds i hi)
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet t).subset sub) inj,?_⟩
  rw [← Set.ncard_image_of_injOn inj]
  exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_coe_Finset]; simp [t,Nat.card_Icc])

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B M : E.I}

theorem spokes_pos (mid : E.Mid A B M) : E.pos A B ∧ E.pos A M ∧ E.pos M B := by
  obtain ⟨_,_,x,y,z,a,b,c,e,f,h⟩ := mid
  exact ⟨E.edge e a b,E.edge f a c,E.edge h.symm c b⟩

theorem right_weight {S : Set E.I} (ps : ∀ M ∈ S, A < M ∧ E.pos A M) :
    Set.InjOn (E.w A) S := by
  have inc {i j} (hi : i ∈ S) (hj : j ∈ S) (l : i < j) : E.w A i < E.w A j := by
    have := E.nestL (ps j hj).2 (ps i hi).2 (ps i hi).1.le l
    have := E.pos_iff.mp (ps j hj).2
    omega
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun t => (inc hj hi t).ne eq.symm)
    (le_of_not_gt fun t => (inc hi hj t).ne eq)

/-- eq:count, lines 680–685. The chain sums beginning at AM are distinct
integers from 1 to 4-h(AB), even before finiteness of the set is known. -/
theorem count : AtMost {M | E.Mid A B M} (4 - E.h A B) := by
  apply AtMost.slots (E.w A)
  · intro M mid
    obtain ⟨p,q,_⟩ := E.spokes_pos mid
    have u := E.nestL p q mid.1.le mid.2.1
    have b := E.w_le p
    exact ⟨(E.pos_iff.mp q).trans_le (E.h_le_w q),by omega⟩
  · exact E.right_weight fun _ mid => ⟨mid.1,(E.spokes_pos mid).2.1⟩

/-- eq:count, lines 680–685. Add the base height to the number of intermediate groups. -/
theorem eqCount (A B : E.I) :
    E.h A B + {M | E.Mid A B M}.ncard ≤ 4 := by
  have s := (E.count (A := A) (B := B)).2
  have l : E.h A B ≤ 4 := (E.bound A B).le
  omega

/-- lem:nine, lines 709–719. Each of the two rays has four slots. -/
theorem ray (K : E.I) : AtMost {M | K < M ∧ E.pos K M} 4 :=
  AtMost.slots (E.w K)
    (fun _ h => ⟨(E.pos_iff.mp h.2).trans_le (E.h_le_w h.2),E.w_le h.2⟩)
    (E.right_weight fun _ h => h)

/-- lem:nine, lines 709–719. The same group K may also contribute. -/
theorem lemNine (K : E.I) : AtMost {M | E.pos K M} 9 := by
  have left : AtMost {M | M < K ∧ E.pos K M} 4 := E.reflect.ray K
  apply ((left.union (E.ray K)).union (AtMost.one K)).mono
  intro M h
  rcases lt_trichotomy M K with l|e|l
  · exact .inl (.inl ⟨l,h⟩)
  · exact .inr e
  · exact .inl (.inr ⟨l,h⟩)

theorem neighbourGroups (x : E.V) :
    AtMost (E.g '' {v | E.graph.Adj x v}) 9 := by
  apply (E.lemNine (E.g x)).mono
  rintro _ ⟨v,e,rfl⟩
  exact E.edge e rfl rfl

end OrderedExpansion
end Five

/-! ## Selecting vertices and edges (lem:selection, lines 721–736) -/
namespace Five
variable {α β V : Type} {S : Set α} {T : Set β} {n : ℕ}

theorem infiniteChoice (s : S.Infinite) (P : α → Prop) :
    {i | i ∈ S ∧ P i}.Infinite ∨ {i | i ∈ S ∧ ¬ P i}.Infinite := by
  by_contra! h
  simp only [Set.not_infinite] at h
  apply s
  apply (h.1.union h.2).subset
  exact fun i hi => (Classical.em (P i)).imp (fun p => ⟨hi,p⟩) (fun p => ⟨hi,p⟩)

/-- Lines 721–736. A finite increasing sample from a set with more than n points. -/
theorem sample [LinearOrder α] (large : ¬ AtMost S n) :
    ∃ f : Fin (n+1) → α, StrictMono f ∧ ∀ i, f i ∈ S := by
  have sub : ∃ t : Finset α, ↑t ⊆ S ∧ n+1 ≤ t.card := by
    by_cases h : S.Finite
    · have l : n < S.ncard := lt_of_not_ge (fun w => large ⟨h,w⟩)
      rw [Set.ncard_eq_toFinset_card _ h] at l
      exact ⟨h.toFinset,fun _ i => h.mem_toFinset.mp i,l⟩
    obtain ⟨t,u,e⟩ := Set.Infinite.exists_subset_card_eq h (n+1)
    exact ⟨t,u,e.ge⟩
  obtain ⟨t,u,e⟩ := sub
  exact ⟨_,(t.orderEmbOfCardLe e).strictMono,fun i => u (t.orderEmbOfCardLe_mem e i)⟩

/-- Lines 721–736. Indexing a family by any type allows repeated thinning. -/
theorem sortedSample [LinearOrder β] (s : S.Infinite) (key : α → β)
    (inj : Set.InjOn key S) (n : ℕ) :
    ∃ f : Fin n → α, (∀ i, f i ∈ S) ∧ StrictMono (key ∘ f) := by
  obtain ⟨t,u,e⟩ := (s.image inj).exists_subset_card_eq n
  choose f hf eq using fun i => u (t.orderEmbOfFin_mem e i)
  refine ⟨f,hf,?_⟩
  intro i j l
  simp only [Function.comp_apply,eq]
  exact (t.orderEmbOfFin e).strictMono l

section
variable [LinearOrder V] (X : Set V)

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

/-- lem:selection(a), lines 722–724, in the three-vertex form of the median rule. -/
theorem noMiddle : AtMost {x | x ∈ X ∧ ¬ ∃ a ∈ X, ∃ b ∈ X, a < x ∧ x < b} 2 := by
  by_contra h
  obtain ⟨f,m,a⟩ := sample h
  exact (a 1).2 ⟨f 0,(a 0).1,f 2,(a 2).1,m (by decide),m (by decide)⟩

/-- lem:selection(b), lines 725–735. Injectivity of each endpoint map
separately suffices. The ambient graph can be any bounded class. -/
theorem selectionB {G : SimpleGraph V} {k} (bound : Bounded G (· < ·) k)
    (s : S.Infinite) (a b : α → V) (ai : Set.InjOn a S) (bi : Set.InjOn b S)
    (edges : ∀ i ∈ S, G.Adj (a i) (b i) ∧ a i < b i) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ r, (∀ i ∈ T, rank G (· < ·) (a i) (b i) = r) ∧
      ∀ i ∈ T, ∀ j ∈ T, a i < a j ↔ b i < b j := by
  let f (i : α) := rank G (· < ·) (a i) (b i)
  obtain ⟨r,_,t⟩ := infiniteFibre s (Set.finite_Iic k) f
    (fun i _ => (rank_le bound (a i) (b i)).trans bound.le)
  let T := {i | i ∈ S ∧ f i = r}
  have inc {i j} (hi : i ∈ T) (hj : j ∈ T) (l : a i < a j) : b i < b j := by
    rcases lt_or_gt_of_ne (show b i ≠ b j from
      fun e => l.ne (congrArg a (bi hi.1 hj.1 e))) with u|u
    · exact u
    have ne : f j < f i := rank_strict bound (edges i hi.1).1 ⟨l,(edges j hj.1).2,u⟩
    exact (ne.ne (hj.2.trans hi.2.symm)).elim
  refine ⟨T,fun _ h => h.1,t,r,fun _ h => h.2,?_⟩
  intro i hi j hj
  refine ⟨inc hi hj,fun l => ?_⟩
  rcases lt_or_gt_of_ne (show a i ≠ a j from
    fun e => l.ne (congrArg b (ai hi.1 hj.1 e))) with u|u
  · exact u
  exact (lt_asymm l (inc hj hi u)).elim
end
end Five

/-! ## Tools for fans (Section 4.2, lines 739–772) -/
namespace Five
variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- Lines 742–744. No vertex occurs in two distinct pairs. -/
def Apart (a b : Fin r → V) :=
  ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j

/-- lem:fanedges(a), line 749. The r=1 instance of lem:nesting.
It works in any graph and permits either orientation of each pair. -/
theorem starFour [LinearOrder V] (x : V) (a b : Fin 4 → V)
    (ap : Apart a b) (edges : ∀ i, G.Adj (a i) (b i))
    (star : ∀ i, G.Adj x (a i) ∧ G.Adj x (b i)) : Has G (· < ·) 2 := by
  have pick (i) : ∃ u v, G.Adj u v ∧ u < v ∧
      ((u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)) := by
    rcases lt_or_gt_of_ne (edges i).ne with l|l
    · exact ⟨_,_,edges i,l,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,(edges i).symm,l,.inr ⟨rfl,rfl⟩⟩
  choose u v e l pair using pick
  let R (i : Fin 4) : Bow G (· < ·) 1 :=
    ⟨fun _ => u i,fun _ => v i,fun _ => e i,fun _ => l i,fun _ _ h => by omega⟩
  have joins (i) : (R i).Joined x := by
    intro k
    change G.Adj x (u i) ∧ G.Adj x (v i)
    rcases pair i with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g]
    · exact star i
    exact (star i).symm
  have sep (i j) (n : i ≠ j) : (R i).Separate (R j) := by
    intro k
    change u i ≠ u j ∧ v i ≠ v j
    obtain ⟨aa,ab,ba,bb⟩ := ap i j n
    rcases pair i with ⟨h,g⟩|⟨h,g⟩ <;> rcases pair j with ⟨p,q⟩|⟨p,q⟩ <;>
      rw [h,g,p,q] <;> constructor <;> assumption
  obtain ⟨_,_,_,s⟩ := Bow.lemNesting (r := 1) (by decide) R x joins sep
  exact s.has

theorem AtMost.limit {S : Set V} {k n} (h : AtMost S k) {a : Fin n → V}
    (inj : Function.Injective a) (mem : ∀ i, a i ∈ S) : n ≤ k := by
  have b := Set.ncard_le_ncard_of_injOn (s := Set.univ) a (fun i _ => mem i) inj.injOn h.1
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using b.trans h.2

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {P Q : E.I} {x y : E.V}

theorem of_height {n} (l : E.h P Q ≤ n) : Bounded (E.block P Q) (· < ·) n :=
  fun _ b => (b.le_height (E.bound P Q)).trans l

theorem unitClass (p : E.pos P Q) (l : E.h P Q ≤ 1) :
    E.groups.UnitClass E.graph E.order.lt P Q := ⟨p,E.of_height l⟩

/-- Lines 749–753, 842–844. In a unit cross class at most two neighbours
of x can have a second neighbour in the group of x. -/
theorem exceptions (xp : E.g x = P) (ne : P ≠ Q) (l : E.h P Q ≤ 1) :
    AtMost {z | E.g z = Q ∧ E.graph.Adj x z ∧ ¬ E.groups.Frozen E.graph z x} 2 := by
  let S := {z | E.g z = Q ∧ E.graph.Adj x z}
  apply (noMiddle S).mono
  rintro z ⟨hz,ez,n⟩
  refine ⟨⟨hz,ez⟩,?_⟩
  rintro ⟨a,⟨ha,ea⟩,b,⟨hb,eb⟩,az,zb⟩
  have u := E.unitClass (E.edge ez.symm hz xp) (by rw [E.h_comm]; exact l)
  exact n (Groups.medianRule E.consecutive ne.symm u ha hz hb xp ea.symm ez.symm eb.symm az zb)

/-- lem:fanedges(a), lines 742–749. Any four disjoint edges among common
neighbours suffice. Here a and b name their two ends. -/
theorem fanEdgesA (xp : E.g x = P) (a b : Fin 4 → E.V) (dis : Apart a b)
    (inP : ∀ i, E.g (a i) = P ∧ E.g (b i) = P)
    (edges : ∀ i, E.graph.Adj (a i) (b i))
    (star : ∀ i, E.graph.Adj x (a i) ∧ E.graph.Adj x (b i)) : 2 ≤ E.h P P := by
  apply Has.le_height _ (E.bound P P)
  exact starFour x a b dis (fun i => ⟨edges i,.inl (inP i)⟩)
    (fun i => ⟨⟨(star i).1,.inl ⟨xp,(inP i).1⟩⟩,⟨(star i).2,.inl ⟨xp,(inP i).2⟩⟩⟩)

/-- lem:fanedges(b), lines 744–753. Only the Q ends need to be distinct.
The P ends can repeat as long as they differ from x. -/
theorem fanEdgesB (xp : E.g x = P) (ne : P ≠ Q) (a b : Fin 3 → E.V)
    (inj : Function.Injective b) (groups : ∀ i, E.g (a i) = P ∧ E.g (b i) = Q)
    (edges : ∀ i, E.graph.Adj (a i) (b i))
    (star : ∀ i, x ≠ a i ∧ E.graph.Adj x (b i)) : 2 ≤ E.h P Q := by
  by_contra! bad
  apply (by decide : ¬ 3 ≤ 2)
  apply (E.exceptions xp ne (by omega)).limit inj
  exact fun i => ⟨(groups i).2,(star i).2,fun f =>
    (star i).1 (f.2.2 _ ((groups i).1.trans xp.symm) (edges i).symm).symm⟩

theorem fourPaired (F : E.forest.Fan x y) (xp : E.g x = P)
    (n : ℕ) (inside : ∀ m, n ≤ m → E.g (F.h m) = P) : 2 ≤ E.h P P := by
  let f (i : Fin 4) := n+i.val
  have inj : Function.Injective f := fun _ _ e => Fin.ext (Nat.add_left_cancel e)
  exact E.fanEdgesA xp (fun i => F.h (2*f i)) (fun i => F.h (2*f i+1))
    (fun _ _ ne => F.paired_disjoint (inj.ne ne))
    (fun i => ⟨inside _ (by unfold f; omega),inside _ (by unfold f; omega)⟩)
    (fun _ => F.consecutive _) (fun _ => ⟨(F.common _).1,(F.common _).1⟩)

/-- lem:escape(i), lines 757–769. If finitely many heads escaped, four
paired edges from a fresh tail would all lie in P. -/
theorem escape (F : E.forest.Fan x y) (xp : E.g x = P) (l : E.h P P ≤ 1) :
    ∃ Q, Q ≠ P ∧ (F.groupHeads E.groups Q).Infinite := by
  let S := {z | z ∈ Set.range F.h ∧ E.g z ≠ P}
  have out : S.Infinite := by
    intro fin
    obtain ⟨n,hn⟩ := F.fresh fin
    have allP (m) (ge : n ≤ m) : E.g (F.h m) = P := by
      by_contra ne
      apply hn (m-n)
      rw [F.tail_h,Nat.add_sub_of_le ge]
      exact ⟨⟨m,rfl⟩,ne⟩
    exact (by decide : ¬ 2 ≤ 1) ((E.fourPaired F xp n allP).trans l)
  obtain ⟨Q,_,t⟩ := infiniteFibre out (E.lemNine P).1 E.g (by
    rintro _ ⟨⟨i,rfl⟩,_⟩
    exact E.edge (F.common i).1 xp rfl)
  obtain ⟨z,⟨_,ne⟩,e⟩ := t.nonempty
  exact ⟨Q,fun eq => ne (e.trans eq),t.mono (fun _ h => ⟨h.1.1,h.2⟩)⟩

/-- lem:escape(ii), lines 761–772. The common neighbours give both
diagonals of a complete bipartite graph on two vertices per side. -/
theorem escapeTwo (ne : Q ≠ P) {a b : E.V} (qa : E.g a = Q) (qb : E.g b = Q)
    (px : E.g x = P) (py : E.g y = P) (ab : a ≠ b) (xy : x ≠ y)
    (ax : E.graph.Adj a x) (ay : E.graph.Adj a y)
    (bx : E.graph.Adj b x) (by' : E.graph.Adj b y) : 2 ≤ E.h Q P := by
  apply Has.le_height _ (E.bound Q P)
  rcases lt_or_gt_of_ne ab with u|u <;> rcases lt_or_gt_of_ne xy with v|v
  · exact Groups.inversion₂ E.consecutive ne qa py qb px ay bx u v
  · exact Groups.inversion₂ E.consecutive ne qa px qb py ax by' u v
  · exact Groups.inversion₂ E.consecutive ne qb py qa px by' ax u v
  · exact Groups.inversion₂ E.consecutive ne qb px qa py bx ay u v
end OrderedExpansion
end Five
