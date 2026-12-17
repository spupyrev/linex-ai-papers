import Five.Unit

/-! # Alternative proofs for internal height three, triangle selection and maximality

These follow the longer manuscript arguments. The main proof uses
`Shortcuts.noInternalThree`, `Shortcuts.fiveTriangles` and `Shortcuts.maximalExists`.
-/

/-! ## Isolating a group of internal height three (lines 833–844) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {U : E.I} {x : E.V}

/-- Lines 839–844. Every positive class to the right has weight four.
Injectivity of weights forces all these neighbours into a single group. -/
theorem rightIsolation (hx : E.g x = U) (hu : E.h U U = 3) :
    AtMost {z | U < E.g z ∧ E.graph.Adj x z ∧ ¬ E.groups.Frozen E.graph z x} 2 := by
  let S := {Q | U < Q ∧ E.pos U Q}
  have uu : E.pos U U := E.pos_iff.mpr (by omega)
  have size (Q) (q : Q ∈ S) : E.h U Q ≤ 1 ∧ E.w U Q = 4 := by
    have := E.nestL q.2 uu le_rfl q.1
    have := E.h_le_w uu
    have := E.pos_iff.mp q.2
    have := E.w_le q.2
    omega
  by_cases s : S.Nonempty
  · obtain ⟨Q,q⟩ := s
    apply (E.exceptions hx q.1.ne (size Q q).1).mono
    rintro z ⟨l,e,f⟩
    have g : E.g z ∈ S := ⟨l,E.edge e hx rfl⟩
    exact ⟨E.right_weight (S := S) (fun _ p => p) g q
      ((size _ g).2.trans (size _ q).2.symm),e,f⟩
  apply (AtMost.one x |>.union (AtMost.one x)).mono
  rintro z ⟨l,e,_⟩
  exact (s ⟨_,l,E.edge e hx rfl⟩).elim

/-- lem:isolation, lines 833–844. At most two exceptions on each side. -/
theorem isolation (hx : E.g x = U) (hu : E.h U U = 3) :
    AtMost (E.exceptional x U) 4 := by
  apply ((E.rightIsolation hx hu).union
    (E.reflect.rightIsolation hx ((E.h_reflect U U).trans hu))).mono
  rintro z ⟨ne,e,f⟩
  exact (lt_or_gt_of_ne ne.symm).imp (fun l => ⟨l,e,f⟩) (fun l => ⟨l,e,f⟩)

end Five.OrderedExpansion

/-! ## Excluding internal height three (lines 846–868) -/
namespace Five
open Marked Marked.Vertex QueueProof
namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {U : E.I} {x y : E.V}

/-- Lines 863–867. Obtain the next fan in the face stw₁ on the x side. -/
theorem innerMarked (hu : E.h U U = 3) (F : E.forest.Fan x y)
    (hx : E.g x = U) (hy : E.g y = U) (l : x < y) :
    ∃ a b, Nonempty (E.forest.Fan a b) ∧ E.g a = U ∧ E.g b = U ∧ Nests (· < ·) x y a b := by
  obtain ⟨n,hs,ht,xs,sy,xt,ty⟩ :=
    E.cleanMarked F hx hy l ((E.isolation hx hu).union (E.isolation hy hu))
  let D := F.branch (2*n) false
  have st : E.graph.Adj (F.marked n s) (F.marked n t) := F.consecutive _
  have left : E.forest.corner (E.forest.child D.start D.i) D.j = some (F.marked n s) := by
    rw [E.forest.replace, if_neg D.ij.symm]
    exact D.right
  have right : E.forest.corner (E.forest.child D.start D.i) D.k = some (F.marked n t) := by
    rw [E.forest.replace,if_neg D.ik.symm]
    exact (F.sideX_corners _).2.2
  obtain ⟨L,_⟩ := E.forest.fanIn st left right
  rcases lt_or_gt_of_ne st.ne with o|o
  · exact ⟨_,_,⟨L⟩,hs,ht,xs,o,ty⟩
  exact ⟨_,_,⟨L.swap⟩,ht,hs,xt,o,sy⟩

/-- lem:no-internal-three, lines 846–868. The three marked edges have
strictly decreasing positive ranks, all below the original rank at most 3. -/
theorem noInternalThree (U : E.I) : E.h U U ≠ 3 := by
  intro hu
  obtain ⟨a,b,e,p⟩ := E.pos_iff.mpr (show 0 < E.h U U by omega)
  obtain ⟨ha,hb⟩ := p.elim id id
  have start : ∃ x y, E.graph.Adj x y ∧ E.g x = U ∧ E.g y = U ∧ x < y := by
    rcases lt_or_gt_of_ne e.ne with l|l
    · exact ⟨_,_,e,ha,hb,l⟩
    exact ⟨_,_,e.symm,hb,ha,l⟩
  obtain ⟨x,y,xy,hx,hy,l⟩ := start
  obtain ⟨F⟩ := E.forest.hasFan xy
  obtain ⟨u,v,⟨D⟩,hu',hv,n⟩ := E.innerMarked hu F hx hy l
  obtain ⟨r,s,⟨L⟩,hr,hs,m⟩ := E.innerMarked hu D hu' hv n.2.1
  obtain ⟨i,j,⟨K⟩,hi,hj,o⟩ := E.innerMarked hu L hr hs m.2.1
  have bnd : Bounded (E.block U U) (· < ·) 3 := E.internal U
  have := (rank_le bnd x y).trans bnd.le
  have := rank_strict bnd ⟨xy,.inl ⟨hx,hy⟩⟩ n
  have := rank_strict bnd ⟨D.edge,.inl ⟨hu',hv⟩⟩ m
  have := rank_strict bnd ⟨L.edge,.inl ⟨hr,hs⟩⟩ o
  have := rank_pos bnd ⟨K.edge,.inl ⟨hi,hj⟩⟩ o.2.1
  omega
end OrderedExpansion
end Five

/-! ## Height two and the extra separation of side faces (lines 871–965) -/
namespace Five.OrderedExpansion
open QueueProof
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A : E.I} {a b c d : E.V}

-- Keep the manuscript hypotheses and their argument names in both corollaries.
set_option linter.unusedVariables false in
/-- The original freshness hypothesis is redundant by `outsideHeads` (lines 881–895). -/
theorem richExit (F : E.forest.Fan a b) (outer : (E.block A A).Adj c d)
    (nest : Nests (· < ·) c d a b) (ha : E.g a = A) (hb : E.g b = A)
    (fresh : ∀ i, F.h i ≠ c ∧ F.h i ≠ d) :
    {z | z ∈ Set.range F.h ∧ E.g z ≠ A}.Infinite :=
  E.outsideHeads F outer nest ha hb

set_option linter.unusedVariables false in
/-- The original `lem:rich` (lines 871–906) follows even without its two extra assumptions. -/
theorem rich (F : E.forest.Fan a b) (outer : (E.block A A).Adj c d)
    (nest : Nests (· < ·) c d a b) (ha : E.g a = A) (hb : E.g b = A)
    (hu : E.h A A = 2) (fresh : ∀ i, F.h i ≠ c ∧ F.h i ≠ d) :
    ∃ B, B ≠ A ∧ (F.groupHeads E.groups B).Infinite ∧ E.h A B = 2 ∧
      ∀ y, Central (F.groupHeads E.groups B) y → ∀ z, E.g z = A → E.graph.Adj y z →
        z = a ∨ z = b :=
  Shortcuts.rich E F outer nest ha hb

end Five.OrderedExpansion

namespace Five.Forest.Fan
variable {V : Type} {L : SimpleGraph V} {T : Forest L} {x y : V} (G : T.Fan x y)

theorem later (n) : T.birth y < T.birth (G.m n) := T.older (G.sideY_corners (3*n)).1

theorem patch_triangle (r) (j) :
    Disjoint (G.patch r) (T.descendants (G.triangle j)) := by
  have diff : wingIndex r ≠ 3*j+1 := by unfold wingIndex; split <;> omega
  have dis : Disjoint (T.descendants (G.sideY (wingIndex r)))
      (T.descendants (G.sideY (3*j+1))) :=
    G.side_disjoint G.ik G.ik (fun e => diff (congrArg Prod.fst e))
  rw [Set.disjoint_left]
  intro z h g
  have m : z ∈ T.descendants (G.sideY (3*j+1)) := (Below.step .refl G.j).subset g
  exact h.elim (fun e => G.side_avoids G.ik _ _ (e ▸ m)) (fun a => Set.disjoint_left.mp dis a m)
end Five.Forest.Fan

/-! ## Spans of disjoint triangles (lem:unit-one, lines 1224–1238) -/
namespace Five
variable {V : Type} [LinearOrder V] {G : SimpleGraph V}
namespace Triangle
/-- Lines 1224–1238. Use infinite two-colour Ramsey on the order of
left ends. Alternate members then have pairwise disjoint spans. -/
theorem separated {α : Type} {S : Set α} (inf : S.Infinite) (T : S → Triangle G)
    (dis : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (unit : Bounded G (· < ·) 1) :
    ∃ f : ℕ → S, (∀ i j, i < j → (T (f i)).r < (T (f j)).l) ∨
      ∀ i j, i < j → (T (f j)).r < (T (f i)).l := by
  let a := inf.natEmbedding S
  letI : IsTrans V (fun a b => a < b) := ⟨fun _ _ _ h g => lt_trans h g⟩
  obtain ⟨g,p⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) (fun n => (T (a n)).l)
  let b := a ∘ g
  have d {i j} (h : i < j) := dis (b i) (b j) (a.injective.ne (g.injective.ne h.ne))
  refine ⟨fun i => b (2*i),?_⟩
  rcases p with p|p
  · exact .inl (fun i j h => gap unit (d (show 2*i < 2*i+1 by omega)) (d (by omega))
      (p _ _ (by omega)) (p _ _ (by omega)))
  have l {i j} (h : i < j) : (T (b j)).l < (T (b i)).l :=
    lt_of_le_of_ne (le_of_not_gt (p i j h)) (fun e =>
      Set.disjoint_left.mp (d h) (.inl e) (.inl rfl))
  exact .inr (fun i j h => gap unit (d (show 2*i+1 < 2*j by omega)).symm
    (d (by omega)).symm (l (by omega)) (l (by omega)))
end Triangle
end Five

/-! ## Completing the contradiction (Section 6, lines 1412–1429) -/
namespace Five
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {x y z w : V}

/-- Lines 1417–1421. Insert the fourth vertex in the sorted triangle. -/
theorem cliqueFour (xy : G.Adj x y) (yz : G.Adj y z) (xz : G.Adj x z)
    (xw : G.Adj x w) (yw : G.Adj y w) (zw : G.Adj z w) : Has G (· < ·) 2 := by
  obtain ⟨T,h⟩ := Triangle.sort xy yz xz
  have star (v) (m : v ∈ T.vertices) : G.Adj v w := by
    rw [h] at m
    rcases m with e|e|e <;> rw [e] <;> assumption
  have a := star T.l (.inl rfl)
  have b := star T.m (.inr (.inl rfl))
  have c := star T.r (.inr (.inr rfl))
  rcases lt_or_gt_of_ne a.ne with l|l
  · rcases lt_or_gt_of_ne c.ne with r|r
    · exact twoBow a T.right T.lm T.mr r
    rcases lt_or_gt_of_ne b.ne with m|m
    · exact twoBow T.outer b T.lm m r
    exact twoBow T.outer b.symm l m T.mr
  exact twoBow c.symm T.left l T.lm T.mr

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion)

/-- Lines 1417–1421. Take the first two heads at the seed edge. -/
theorem crossExists : ∃ A B, A ≠ B ∧ E.pos A B := by
  obtain ⟨a,b,e⟩ := E.forest.seed
  obtain ⟨F⟩ := E.forest.hasFan e
  by_cases hb : E.g b = E.g a
  · by_cases hu : E.g (F.h 0) = E.g a
    · by_cases hv : E.g (F.h 1) = E.g a
      · have h := cliqueFour (E.blockAdj e rfl hb) (E.blockAdj (F.common 0).2 hb hu)
          (E.blockAdj (F.common 0).1 rfl hu) (E.blockAdj (F.common 1).1 rfl hv)
          (E.blockAdj (F.common 1).2 hb hv) (E.blockAdj (F.consecutive 0) hu hv)
        exact ((by decide : ¬ 2 ≤ 1) (E.of_height (E.internalOne _) h)).elim
      exact ⟨_,_,hv,E.edge (F.common 1).1.symm rfl rfl⟩
    exact ⟨_,_,hu,E.edge (F.common 0).1.symm rfl rfl⟩
  exact ⟨_,_,hb,E.edge e.symm rfl rfl⟩

/-- Lines 1421–1425. Replace a non-maximal cross class by a strictly
larger one. Its weight increases, and is bounded by four. -/
theorem maximalExists : ∃ A B, A < B ∧ E.Max A B := by
  obtain ⟨A,B,n,p⟩ := E.crossExists
  suffices aux : ∀ k : ℕ, ∀ A B, A ≠ B → E.pos A B → 4 ≤ E.w A B + k →
      ∃ X Y, E.Max X Y by
    obtain ⟨X,Y,m⟩ := aux 4 A B n p (by omega)
    rcases lt_or_gt_of_ne (show X ≠ Y from m.1) with l|l
    · exact ⟨_,_,l,m⟩
    exact ⟨_,_,l,E.maxSwap m⟩
  intro k
  induction k with
  | zero =>
    intro X Y ne q l
    exact ⟨_,_,E.fullMax q ne (le_antisymm (E.w_le q) l)⟩
  | succ k ih =>
    intro X Y ne q l
    by_cases m : E.Max X Y
    · exact ⟨_,_,m⟩
    have z : ∃ D, E.groups.Above E.graph E.groupOrder.lt D (X,Y) := by
      by_contra h
      exact m ⟨ne,q,fun D a => h ⟨D,a⟩⟩
    obtain ⟨⟨U,W⟩,h⟩ := z
    have diff : U ≠ W := by
      rintro rfl
      have sub := h.2.2.1.1
      rw [Groups.interval_eq (le_refl U),Set.Icc_self] at sub
      have i : X = U := sub (.inl rfl)
      have j : Y = U := sub (.inr (.inl rfl))
      exact ne (i.trans j.symm)
    have := E.pos_iff.mp (show E.pos U W from h.1)
    have : E.h U W + E.w X Y ≤ E.w U W := E.chains.step h
    exact ih _ _ diff h.1 (by omega)

end OrderedExpansion
end Five
