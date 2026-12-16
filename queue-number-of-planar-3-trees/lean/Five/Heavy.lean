import Five.Tools

namespace Five.Shortcuts
open OrderedExpansion
attribute [local instance] OrderedExpansion.order OrderedExpansion.groupOrder
variable {E : OrderedExpansion} {A B M : E.I} {a b : E.V} {F : E.forest.Fan a b}

/-- Lines 1073–1083. Three square triples in one intermediate group
are impossible. Sort only the t ends. Use the middle s and choose
the first or the last t according to the side of a. -/
theorem middleThree (D : E.Batch F A B) (ha : E.g a = A)
    (m : E.Mid A B M) (l : E.h A M ≤ 1) (r : E.h M B ≤ 1) :
    AtMost {i | i ∈ D.S ∧ E.g (Batch.w (E := E) F i) = M} 2 := by
  classical
  apply Classical.byContradiction
  intro big
  obtain ⟨f,h,k⟩ := sample big
  let T := Finset.univ.image (D.t ∘ f)
  have card : T.card = 3 := by
    unfold T
    rw [Finset.card_image_of_injective _ (D.ti.comp h.injective)]
    simp
  have pick (i) : ∃ j, D.t (f j) = T.orderEmbOfFin card i := by
    obtain ⟨j,_,p⟩ := Finset.mem_image.mp (T.orderEmbOfFin_mem card i)
    exact ⟨j,p⟩
  choose u v using pick
  let g := f ∘ u
  have inc : StrictMono (D.t ∘ g) := by
    intro i j p
    change D.t (f (u i)) < D.t (f (u j))
    rw [v,v]
    exact (T.orderEmbOfFin card).strictMono p
  have n (i j) (lt : i < j) : Batch.w (E := E) F (g i) ≠ Batch.w (E := E) F (g j) :=
    Batch.wi.ne (fun e => (inc lt).ne (congrArg D.t e))
  have t (i) := D.gq _ (k (u i)).1
  have w (i) := (k (u i)).2
  have s := D.gp _ (k (u 1)).1
  rcases lt_or_gt_of_ne (D.as' (g 1)).ne with p|p
  · exact E.lemO m.1.ne m.2.1.ne l r ha (t 2) s (t 1) (w 2) (w 1) p
      (inc (by decide)) (n 1 2 (by decide)).symm (Batch.aw _).symm (D.tw _).symm
      (D.sw _).symm (D.tw _).symm
  exact E.lemO m.1.ne m.2.1.ne l r s (t 1) ha (t 0) (w 1) (w 0) p
    (inc (by decide)) (n 0 1 (by decide)).symm (D.sw _).symm (D.tw _).symm
    (Batch.aw _).symm (D.tw _).symm

end Five.Shortcuts

/-! ## Paired edges in the boundary class (lines 1059–1086) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {A B M : E.I} {a b : E.V} {F : E.forest.Fan a b}

theorem midBounds (E : OrderedExpansion) {A M B : E.I} (m : E.Mid A B M) :
    E.h A B + E.w A M ≤ 4 ∧ E.h A B + E.w M B ≤ 4 := by
  obtain ⟨p,q,r⟩ := E.spokes_pos m
  exact ⟨(E.nestL p q m.1.le m.2.1).trans (E.w_le p),
    (E.nestR p r m.1 m.2.1.le).trans (E.w_le p)⟩

namespace Batch
variable (D : E.Batch F A B)

include D
theorem baseLeft (ha : E.g a = A) : E.pos A A := by
  obtain ⟨i,h⟩ := D.inf.nonempty
  exact E.edge (D.as' i) ha (D.gp _ h)

theorem baseRight (hb : E.g b = B) : E.pos B B := by
  obtain ⟨i,h⟩ := D.inf.nonempty
  exact E.edge (D.bt i) hb (D.gq _ h)

theorem wInA (ha : E.g a = A) (g : ∀ i ∈ D.S, E.g (w (E := E) F i) = A) : False := by
  obtain ⟨f,h,inj⟩ := D.sample 4
  have sep : Apart (D.s ∘ f) (w (E := E) F ∘ f) :=
    fun i j n => ⟨D.si.ne (inj.ne n),F.notHead _ _ _ _,(F.notHead _ _ _ _).symm,
      wi.ne (inj.ne n)⟩
  have l := E.fanEdgesA ha _ _ sep (fun i => ⟨D.gp _ (h i),g _ (h i)⟩)
    (fun _ => D.sw _) (fun _ => ⟨D.as' _,aw _⟩)
  exact (by decide : ¬ 2 ≤ 1) (l.trans (E.internalOne A))

/-- Lines 1073–1083. Apply the three-triple bound after the two
spokes have been shown to be unit. -/
theorem wMiddle (ha : E.g a = A) (hb : E.g b = B) (mid : E.Mid A B M)
    (g : ∀ i ∈ D.S, E.g (w (E := E) F i) = M) : False := by
  have ab := mid.1.trans mid.2.1
  have := D.double ha ab.ne
  obtain ⟨_,q,r⟩ := E.spokes_pos mid
  obtain ⟨l,u⟩ := E.midBounds mid
  have := E.nestL q (D.baseLeft ha) le_rfl mid.1
  have := E.nestR r (D.baseRight hb) mid.2.1 le_rfl
  have := E.h_le_w (D.baseLeft ha)
  have := E.h_le_w (D.baseRight hb)
  have := E.pos_iff.mp (D.baseLeft ha)
  have := E.pos_iff.mp (D.baseRight hb)
  have am : E.h A M ≤ 1 := by omega
  have mb : E.h M B ≤ 1 := by omega
  have few := Shortcuts.middleThree D ha mid am mb
  exact D.inf (few.1.subset fun i h => ⟨h,g i h⟩)

/-- lem:boundary-pairs, lines 1059–1086. Pigeonhole the side heads.
The A case gives an internal two-rainbow and every middle case violates O. -/
theorem boundaryPairs (ha : E.g a = A) (hb : E.g b = B) (ab : A < B) (maxi : E.Max A B) :
    E.h A B = 3 ∧ Extreme (E.block A B) a b := by
  let K := insert A (insert B {M | E.Mid A B M})
  have fin : K.Finite := ((E.count (A := A) (B := B)).1.insert B).insert A
  have loc (i) (h : i ∈ D.S) : E.g (w (E := E) F i) ∈ K :=
    E.maximality ab maxi ha (D.gq i h) (D.at' i) (aw i) (D.tw i)
  obtain ⟨M,r,t⟩ := infiniteFibre D.inf fin _ loc
  let C := D.restrict t (fun _ h => h.1)
  have g (i) (h : i ∈ C.S) : E.g (w (E := E) F i) = M := h.2
  rcases r with e|e|m
  · subst M; exact (C.wInA ha g).elim
  · subst M
    have := E.crossCap ab.ne D.pos (D.baseLeft ha)
    have := E.pos_iff.mp (D.baseLeft ha)
    rcases C.lemS ha hb ab (E.internalOne _) g with l|h
    · omega
    have z : 3 ≤ E.h A B := h.three.le_height (E.bound A B)
    exact ⟨by omega,h⟩
  exact (C.wMiddle ha hb m g).elim
end Batch
end Five.OrderedExpansion

/-! ## Heights four to two (lem:heavy, lines 1088–1114) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B X Y M : E.I} {a b : E.V}

theorem witness (p : E.pos A B) : ∃ x y, E.g x = A ∧ E.g y = B ∧ E.graph.Adj x y := by
  obtain ⟨x,y,e,h|h⟩ := p
  · exact ⟨_,_,h.1,h.2,e⟩
  exact ⟨_,_,h.2,h.1,e.symm⟩

theorem ends (ab : A < B) (e : (E.block A B).Adj a b) (l : a < b) :
    E.g a = A ∧ E.g b = B :=
  e.2.resolve_right (fun h => lt_asymm l (E.before h.2 h.1 ab))

theorem maxSwap (p : E.Max A B) : E.Max B A := by
  refine ⟨Ne.symm p.1,p.2.1.swap,fun D h => p.2.2 D ⟨h.1,p.2.1,?_,?_⟩⟩
  · rw [Groups.interval_swap]; exact h.2.2.1
  exact fun M i j => h.2.2.2 M i j.symm

theorem maxReflect (p : E.Max A B) : E.reflect.Max B A :=
  ⟨Ne.symm p.1,p.2.1.swap,fun D h => (E.maxSwap p).2.2 D (Groups.reflect_above.mp h)⟩

theorem midReflect (m : E.Mid A B M) : E.reflect.Mid B A M := by
  obtain ⟨l,r,x,y,z,hx,hy,hz,e,u,v⟩ := m
  exact ⟨r,l,y,x,z,hy,hx,hz,e.symm,v,u⟩

/-- Lines 1109–1114. The larger of two distinct left spokes contains
the smaller. When there is only one group, use its internal edge. -/
theorem twoMiddle (mx : E.Mid A B X) (my : E.Mid A B Y) (p : E.pos X Y) :
    E.h A B ≤ 2 := by
  obtain ⟨_,ax,_⟩ := E.spokes_pos mx
  obtain ⟨_,ay,_⟩ := E.spokes_pos my
  have := E.pos_iff.mp ax
  have := E.pos_iff.mp ay
  have := E.h_le_w ax
  have := E.h_le_w ay
  have := (E.midBounds mx).1
  have := (E.midBounds my).1
  rcases lt_trichotomy X Y with l|e|l
  · have := E.nestL ay ax mx.1.le l
    omega
  · subst Y
    have := E.nestR ax p mx.1 le_rfl
    have := E.pos_iff.mp p
    have := E.h_le_w p
    omega
  have := E.nestL ax ay my.1.le l
  omega

variable {E} {F : E.forest.Fan a b}
namespace Batch

/-- Lines 1105–1109 and 1269–1273. The chain through a double spoke
and a positive base group fills the budget. -/
theorem baseMid (D : E.Batch F A M) (ha : E.g a = A) (m : E.Mid A B M) :
    E.h A B = 1 ∧ E.h A M = 2 := by
  obtain ⟨p,q,_⟩ := E.spokes_pos m
  have := E.pos_iff.mp p
  have := D.double ha m.1.ne
  have := E.pos_iff.mp (D.baseLeft ha)
  have := E.nestL q (D.baseLeft ha) le_rfl m.1
  have := E.h_le_w (D.baseLeft ha)
  have := (E.midBounds m).1
  omega

/-- Lines 1097–1114. Group the alternatives symmetrically for use
also in the height-one case. -/
theorem classes (D : E.Batch F X Y) (ha : E.g a = A) (hb : E.g b = B)
    (ab : A < B) (maxi : E.Max A B) :
    Nonempty (E.Batch F A B) ∨
    (∃ M, E.Mid A B M ∧ Nonempty (E.Batch F A M)) ∨
    (∃ M, E.Mid A B M ∧ Nonempty (E.Batch F.swap B M)) ∨
    (E.Mid A B X ∧ E.Mid A B Y) := by
  have q := D.exchange.location ha hb ab maxi
  rcases D.location ha hb ab maxi with rfl|rfl|mx <;> rcases q with rfl|rfl|my
  · exact (D.noBase ha rfl).elim
  · exact .inl ⟨D⟩
  · exact .inr (.inl ⟨_,my,⟨D⟩⟩)
  · exact .inl ⟨D.exchange⟩
  · exact (D.swap.noBase hb rfl).elim
  · exact .inr (.inr (.inl ⟨_,my,⟨D.exchange.swap⟩⟩))
  · exact .inr (.inl ⟨_,mx,⟨D.exchange⟩⟩)
  · exact .inr (.inr (.inl ⟨_,mx,⟨D.swap⟩⟩))
  exact .inr (.inr (.inr ⟨mx,my⟩))

def reflected (D : E.Batch F X Y) : E.reflect.Batch F X Y :=
  ⟨D.S,D.inf,D.p,D.q,D.pair,D.gp,D.gq⟩

end Batch

theorem heavyCases (F : E.forest.Fan a b) (ha : E.g a = A) (hb : E.g b = B)
    (ab : A < B) (maxi : E.Max A B) (l : 2 ≤ E.h A B) :
    (E.h A B = 3 ∧ Extreme (E.block A B) a b) ∨
    (E.h A B = 2 ∧ ∃ X Y, E.Mid A B X ∧ E.Mid A B Y ∧ Nonempty (E.Batch F X Y)) := by
  obtain ⟨X,Y,⟨D⟩⟩ := E.batch F
  rcases D.classes ha hb ab maxi with ⟨C⟩|⟨_,m,⟨C⟩⟩|⟨_,m,⟨C⟩⟩|⟨mx,my⟩
  · obtain ⟨C⟩ := C
    exact .inl (C.boundaryPairs ha hb ab maxi)
  · have := (C.baseMid ha m).1
    omega
  · have h := (C.reflected.baseMid hb (E.midReflect m)).1
    rw [E.h_reflect,E.h_comm] at h
    omega
  exact .inr ⟨le_antisymm (E.twoMiddle mx my D.pos) l,X,Y,mx,my,⟨D⟩⟩
end Five.OrderedExpansion

/-! ## Exclusion of maximal classes of heights four through two (lines 1088–1143) -/
namespace Five
theorem AtMost.two {α : Type} {S : Set α} {x y z : α} (h : AtMost S 2)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (ne : x ≠ y) : z = x ∨ z = y := by
  by_contra! n
  have inj : Function.Injective (![x,y,z] : Fin 3 → α) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,ne.symm,n.1,n.2,n.1.symm,n.2.symm]
  apply (by decide : ¬ 3 ≤ 2)
  apply h.limit inj
  intro i
  fin_cases i
  · exact hx
  · exact hy
  exact hz

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B X Y M : E.I} {a b : E.V}

/-- Lines 1116–1122. Use the middle edge of an attained three-rainbow. -/
theorem noHeavyThree (ab : A < B) (m : E.Max A B) (l : 2 ≤ E.h A B) : E.h A B = 2 := by
  by_contra bad
  have h : Has (E.block A B) (· < ·) 3 := (E.bound A B).attained.take
    (show 3 ≤ E.h A B by omega)
  obtain ⟨u,v,r⟩ := h
  obtain ⟨R,_⟩ := Bow.sort r
  obtain ⟨ha,hb⟩ := E.ends ab (R.edge 1) (R.lr 1)
  obtain ⟨F⟩ := E.forest.hasFan (R.edge 1).1
  obtain ⟨e,o⟩ := (heavyCases F ha hb ab m l).resolve_right (fun g => bad g.1)
  have z : 4 ≤ E.h A B := middleFour (E.bound A B) o (R.edge 0) (R.edge 2)
    (R.nest (by decide)) (R.nest (by decide))
  omega

/-- Lines 1132–1142. In a two-group configuration the spokes are
unit and neither intermediate group can have an internal edge. -/
theorem doubleMids (h : E.h A B = 2) (x : E.Mid A B X) (y : E.Mid A B Y) (l : X < Y) :
    (E.h A X ≤ 1 ∧ E.h X B ≤ 1 ∧ ¬ E.pos X X) ∧
    (E.h A Y ≤ 1 ∧ E.h Y B ≤ 1 ∧ ¬ E.pos Y Y) := by
  obtain ⟨_,ax,xb⟩ := E.spokes_pos x
  obtain ⟨_,ay,yb⟩ := E.spokes_pos y
  have := E.nestL ay ax x.1.le l
  have := E.nestR xb yb l y.2.1.le
  have := E.h_le_w ax
  have := E.h_le_w yb
  have := E.pos_iff.mp ax
  have := E.pos_iff.mp xb
  have := E.pos_iff.mp ay
  have := E.pos_iff.mp yb
  have := (E.midBounds y).1
  have := (E.midBounds x).2
  refine ⟨⟨by omega,by omega,fun u => ?_⟩,⟨by omega,by omega,fun u => ?_⟩⟩
  · have := E.nestR ax u x.1 le_rfl
    have := E.pos_iff.mp u
    have := E.h_le_w u
    omega
  have := E.nestL yb u le_rfl y.2.1
  have := E.pos_iff.mp u
  have := E.h_le_w u
  omega

/-- Lines 1124–1142. Every intermediate group works for every fan. -/
theorem heavyHeads (ab : A < B) (m : E.Max A B) (h : E.h A B = 2)
    (mid : E.Mid A B M) (F : E.forest.Fan a b) (ha : E.g a = A) (hb : E.g b = B) :
    E.h A M ≤ 1 ∧ E.h M B ≤ 1 ∧ (F.groupHeads E.groups M).Infinite := by
  obtain ⟨_,X,Y,x,y,⟨D⟩⟩ := (heavyCases F ha hb ab m h.ge).resolve_left (fun z => by
    have := z.1; omega)
  by_cases ne : X = Y
  · subst Y
    have p := D.pos
    have eq : X = M := by
      rcases lt_trichotomy X M with l|e|l
      · exact ((E.doubleMids h x mid l).1.2.2 p).elim
      · exact e
      exact ((E.doubleMids h mid x l).2.2.2 p).elim
    subst M
    obtain ⟨_,q,r⟩ := E.spokes_pos x
    have := E.nestR q p x.1 le_rfl
    have := E.nestL r p le_rfl x.2.1
    have := E.pos_iff.mp p
    have := E.h_le_w p
    obtain ⟨l,u⟩ := E.midBounds x
    exact ⟨by omega,by omega,D.many⟩
  have k : AtMost {M | E.Mid A B M} 2 := by simpa [h] using E.count (A := A) (B := B)
  have d := (lt_or_gt_of_ne ne).elim (E.doubleMids h x y) (fun l => (E.doubleMids h y x l).symm)
  rcases k.two x y mid ne with e|e
  · subst M; exact ⟨d.1.1,d.1.2.1,D.many⟩
  subst M; exact ⟨d.2.1,d.2.2.1,D.exchange.many⟩

/-- lem:heavy, lines 1088–1143. The two fans use distinct heads in
the same intermediate group, contradicting lem:O. -/
theorem heavy (ab : A < B) (m : E.Max A B) : E.h A B = 1 := by
  have p : 0 < E.h A B := E.pos_iff.mp m.2.1
  by_contra bad
  have h := E.noHeavyThree ab m (by omega)
  obtain ⟨a,b,u,v,o,e,n⟩ := nestedPair ((E.bound A B).attained.take (show 2 ≤ E.h A B from h.ge))
  obtain ⟨ha,hb⟩ := E.ends ab o (n.1.trans (n.2.1.trans n.2.2))
  obtain ⟨hu,hv⟩ := E.ends ab e n.2.1
  obtain ⟨F⟩ := E.forest.hasFan o.1
  obtain ⟨G⟩ := E.forest.hasFan e.1
  obtain ⟨_,M,_,mid,_⟩ := (heavyCases F ha hb ab m h.ge).resolve_left (fun z => by
    have := z.1; omega)
  obtain ⟨l,r,t⟩ := E.heavyHeads ab m h mid F ha hb
  obtain ⟨x,hx⟩ := t.nonempty
  obtain ⟨y,hy,ne⟩ := ((E.heavyHeads ab m h mid G hu hv).2.2.diff
    (Set.finite_singleton x)).nonempty
  exact E.lemO mid.1.ne mid.2.1.ne l r ha hb hu hv hx.2 hy.2 n.1 n.2.2
    (Ne.symm (show y ≠ x from ne)) (E.headsAdj F hx).1 (E.headsAdj F hx).2
    (E.headsAdj G hy).1 (E.headsAdj G hy).2

end OrderedExpansion
end Five
