import Five.Heavy
import Mathlib.Order.OrderIsoNat

/-! ## Intermediate groups (lem:middle-independent and cl:P1, lines 1151–1197) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A M B T : E.I} {a b u v : E.V}

/-- Lines 1159–1166. A double class from the left must begin at A. -/
theorem middleLeft (am : A < M) (mb : M < B) (p : E.pos A B) (q : E.pos A M)
    (r : E.pos M M) (tm : T < M) (h : 2 ≤ E.h T M) : T = A := by
  have t : E.pos T M := E.pos_iff.mpr (by omega)
  have := E.h_le_w r
  have := E.pos_iff.mp p
  have := E.pos_iff.mp q
  have := E.pos_iff.mp r
  rcases lt_trichotomy T A with l|e|l
  · have := E.nestR t q l am.le
    have := E.nestR q r am le_rfl
    have := E.w_le t
    have := E.heavy tm (E.fullMax t tm.ne (by omega))
    omega
  · exact e
  have := E.nestL p q am.le mb
  have := E.nestR q t l tm.le
  have := E.nestR t r tm le_rfl
  have := E.w_le p
  omega

/-- lem:middle-independent, lines 1151–1167. Both orientations. -/
theorem middleIndependent (am : A < M) (mb : M < B) (p : E.pos A B)
    (q : E.pos A M) (s : E.pos M B) (r : E.pos M M) (ne : T ≠ M)
    (h : 2 ≤ E.h T M) : T = A ∨ T = B := by
  rcases lt_or_gt_of_ne ne with l|l
  · exact .inl (E.middleLeft am mb p q r l h)
  exact .inr (E.reflect.middleLeft mb am p.swap s.swap r l (by rw [E.h_reflect]; exact h))

theorem commonMany (e : E.graph.Adj u v) (hu : E.g u = M) (hv : E.g v = M) :
    ∃ T, T ≠ M ∧ 2 ≤ E.h T M ∧
      {x | E.g x = T ∧ E.graph.Adj x u ∧ E.graph.Adj x v}.Infinite := by
  obtain ⟨F⟩ := E.forest.hasFan e
  obtain ⟨T,n,inf⟩ := E.escape F hu (E.internalOne M)
  exact ⟨T,n,E.headsTwo F hu hv n inf,inf.mono (fun _ h => ⟨h.2,E.headsAdj F h⟩)⟩

theorem independent (am : A < M) (mb : M < B) (p : E.pos A B)
    (q : E.pos A M) (s : E.pos M B) (l : E.h A M ≤ 1) (r : E.h M B ≤ 1) : ¬ E.pos M M := by
  intro m
  obtain ⟨_,_,u,v,e⟩ := E.witness m
  obtain ⟨T,n,h,_⟩ := E.commonMany e u v
  rcases E.middleIndependent am mb p q s m n h with t|t
  · subst T; omega
  subst T; rw [E.h_comm] at h; omega

/-- Lines 1169–1174. Two neighbours strictly enclosing the ordered edge. -/
def Bracket (a : E.V) (M : E.I) (u v : E.V) :=
  ∃ x y, E.g x = M ∧ E.g y = M ∧ E.graph.Adj a x ∧ E.graph.Adj a y ∧ x < u ∧ v < y

theorem finiteCommon (ha : E.g a = A) (ne : A ≠ M) (l : E.h A M ≤ 2)
    (hu : E.g u = M) (hv : E.g v = M) (uv : u < v) (p : E.Bracket a M u v) :
    {x | E.g x = A ∧ E.graph.Adj x u ∧ E.graph.Adj x v}.Finite := by
  obtain ⟨_,_,x,y,e,f,i,j⟩ := p
  exact Set.Finite.of_finite_image (Set.toFinite _)
    (Groups.twoSpoke E.consecutive ne (E.of_height l) ha x hu hv y e f i uv j)

/-- cl:P1, lines 1169–1186. Escape directly selects an infinite
family, so there is no need to count the other groups. -/
theorem clP1 (am : A < M) (mb : M < B) (p : E.pos A B)
    (q : E.pos A M) (s : E.pos M B) (ha : E.g a = A) (hb : E.g b = B)
    (hu : E.g u = M) (hv : E.g v = M) (e : E.graph.Adj u v) (uv : u < v)
    (x : E.Bracket a M u v) (y : E.Bracket b M u v) : False := by
  have r := E.edge e hu hv
  have := E.pos_iff.mp p
  have := E.pos_iff.mp r
  have := E.h_le_w r
  have := E.w_le p
  obtain ⟨T,n,h,inf⟩ := E.commonMany e hu hv
  rcases E.middleIndependent am mb p q s r n h with t|t
  · subst T
    have := E.nestL p q am.le mb
    have := E.nestR q r am le_rfl
    exact inf (E.finiteCommon ha am.ne (by omega) hu hv uv x)
  subst T
  have := E.nestR p s am mb.le
  have := E.nestL s r le_rfl mb
  exact inf (E.finiteCommon hb mb.ne.symm (by rw [E.h_comm]; omega) hu hv uv y)

/-- Lines 1188–1192. For three disjoint edges, orient and sort them
by their left ends. The right ends have the same order. -/
theorem clP1Three (mid : E.Mid A B M) (ha : E.g a = A) (hb : E.g b = B)
    (x y : Fin 3 → E.V) (apart : Apart x y) (edges : ∀ i, E.graph.Adj (x i) (y i))
    (ok : ∀ i, (E.g (x i) = M ∧ E.graph.Adj a (x i) ∧ E.graph.Adj b (x i)) ∧
      (E.g (y i) = M ∧ E.graph.Adj a (y i) ∧ E.graph.Adj b (y i))) : False := by
  let P (z : E.V) := E.g z = M ∧ E.graph.Adj a z ∧ E.graph.Adj b z
  have pick (i) : ∃ l r, E.graph.Adj l r ∧ l < r ∧ P l ∧ P r ∧
      ((l = x i ∧ r = y i) ∨ (l = y i ∧ r = x i)) := by
    rcases lt_or_gt_of_ne (edges i).ne with h|h
    · exact ⟨_,_,edges i,h,(ok i).1,(ok i).2,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,(edges i).symm,h,(ok i).2,(ok i).1,.inr ⟨rfl,rfl⟩⟩
  choose l r e lt hl hr pair using pick
  have inj : Function.Injective l ∧ Function.Injective r := by
    have aux (i j) (n : i ≠ j) : l i ≠ l j ∧ r i ≠ r j := by
      obtain ⟨aa,ab,ba,bb⟩ := apart i j n
      rcases pair i with ⟨s,t⟩|⟨s,t⟩ <;> rcases pair j with ⟨u,v⟩|⟨u,v⟩ <;>
        rw [s,t,u,v] <;> constructor <;> assumption
    exact ⟨fun i j h => Classical.byContradiction (fun n => (aux i j n).1 h),
      fun i j h => Classical.byContradiction (fun n => (aux i j n).2 h)⟩
  let D := Finset.univ.image l
  have card : D.card = 3 := by unfold D; rw [Finset.card_image_of_injective _ inj.1]; simp
  have pick' (i) : ∃ j, l j = D.orderEmbOfFin card i := by
    obtain ⟨j,_,g⟩ := Finset.mem_image.mp (D.orderEmbOfFin_mem card i)
    exact ⟨j,g⟩
  choose f hf using pick'
  have inc : StrictMono (l ∘ f) := by
    intro i j h; simp only [Function.comp_apply,hf]; exact (D.orderEmbOfFin card).strictMono h
  have left := inc (show 0 < (1 : Fin 3) by decide)
  have last := inc (show 1 < (2 : Fin 3) by decide)
  have right : r (f 1) < r (f 2) := by
    rcases lt_or_gt_of_ne (inj.2.ne (fun h => last.ne (congrArg l h))) with t|t
    · exact t
    have z (i) := E.blockAdj (e i) (hl i).1 (hr i).1
    exact ((by decide : ¬ 2 ≤ 1) (E.of_height (E.internalOne M)
      (twoBow (z _) (z _) last (lt _) t))).elim
  obtain ⟨p,q,s⟩ := E.spokes_pos mid
  exact E.clP1 mid.1 mid.2.1 p q s ha hb (hl (f 1)).1 (hr (f 1)).1 (e _) (lt _)
    ⟨_,_,(hl (f 0)).1,(hr (f 2)).1,(hl _).2.1,(hr _).2.1,left,right⟩
    ⟨_,_,(hl (f 0)).1,(hr (f 2)).1,(hl _).2.2,(hr _).2.2,left,right⟩
end Five.OrderedExpansion

/-! ## The two extra heads of a paired fan edge (lem:unit-one, lines 1203–1219) -/
namespace Five.Forest.Fan
variable {V : Type} {L : SimpleGraph V} {T : Forest L} {a b : V} (F : T.Fan a b)

/-- Lines 1205–1207. False is z in bxy and true is v in xyz. -/
def satFace (i : ℕ) (d : Bool) :=
  if d then T.child (F.sideY (2*i+1)) F.j else F.sideY (2*i+1)

def sat (d : Bool) (i : ℕ) := T.head (F.satFace i d)

theorem sat_mem (d i) : F.sat d i ∈ T.descendants (F.sideY (2*i+1)) := by
  cases d
  · exact ⟨_,.refl,rfl⟩
  exact ⟨_,.step .refl F.j,rfl⟩

theorem sat_sep {i j} (n : i ≠ j) (d e) : F.sat d i ≠ F.sat e j := by
  have l : (2*i+1,F.i) ≠ (2*j+1,F.i) := fun h => by
    have z := congrArg Prod.fst h
    dsimp at z
    omega
  exact fun h => Set.disjoint_left.mp (F.side_disjoint F.ik F.ik l)
    (F.sat_mem d i) (h.symm ▸ F.sat_mem e j)

theorem sat_inj (d) : Function.Injective (F.sat d) :=
  fun _ _ h => Classical.byContradiction (fun n => F.sat_sep n _ _ h)

theorem sat_head (d i k) : F.sat d i ≠ F.h k :=
  fun h => F.side_avoids F.ik _ k (h ▸ F.sat_mem d i)

theorem sat_old (d i) : T.birth (F.h (2*i)) < T.birth (F.sat d i) :=
  (T.older (F.sideY_corners _).2.1).trans_le (born (F.sat_mem d i))

theorem sat_a (d i) : F.sat d i ≠ a :=
  fun h => ((F.old_left _).trans (F.sat_old d i)).ne (congrArg T.birth h.symm)

theorem sat_b (d i) : F.sat d i ≠ b :=
  fun h => ((F.old_right _).trans (F.sat_old d i)).ne (congrArg T.birth h.symm)

theorem bz (i) : L.Adj b (F.sat false i) := T.touch (F.sideY_corners (2*i)).1
theorem zv (i) : L.Adj (F.sat false i) (F.sat true i) :=
  T.touch (f := T.child (F.sideY (2*i+1)) F.j) (i := F.j) (by simp [T.replace,sat,satFace])

theorem sat_pair (d i) : L.Adj (F.h (2*i)) (F.sat d i) ∧ L.Adj (F.h (2*i+1)) (F.sat d i) := by
  obtain ⟨_,u,v⟩ := F.sideY_corners (2*i)
  cases d
  · exact ⟨T.touch u,T.touch v⟩
  have c {z k} (ne : k ≠ F.j) (e : T.corner (F.sideY (2*i+1)) k = some z) :
      L.Adj z (F.sat true i) :=
    T.touch (f := T.child (F.sideY (2*i+1)) F.j) (i := k) (by rw [T.replace,if_neg ne]; exact e)
  exact ⟨c F.jk.symm u,c F.ij v⟩
end Five.Forest.Fan

namespace Five.OrderedExpansion.Batch
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {a b : E.V} {A B M : E.I} {F : E.forest.Fan a b}
    (D : E.Batch F A M)

theorem satS (d i) : E.graph.Adj (D.s i) (F.sat d i) := by
  unfold s
  rcases D.pair i with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
  · exact (F.sat_pair _ _).1
  exact (F.sat_pair _ _).2

theorem satT (d i) : E.graph.Adj (D.t i) (F.sat d i) := D.exchange.satS _ _

/-- Lines 1207–1211. Discard at most two exceptional x vertices. -/
theorem frozenMany (hb : E.g b = B) (ne : A ≠ B) (l : E.h A B ≤ 1) :
    {i | i ∈ D.S ∧ E.groups.Frozen E.graph (D.s i) b}.Infinite := by
  rcases infiniteChoice D.inf (fun i => E.groups.Frozen E.graph (D.s i) b) with h|h
  · exact h
  exact (h.image D.si.injOn ( (E.exceptions hb ne.symm ((E.h_comm _ _).trans_le l)).1.subset
    (by rintro _ ⟨i,⟨m,t⟩,rfl⟩; exact ⟨D.gp _ m,D.bs _,t⟩))).elim

/-- Lines 1210–1216. Either extra head in A would produce a third
edge in the double class AM by lem:Sprime. -/
theorem noSatA (ha : E.g a = A) (ne : A ≠ M) (h : E.h A M = 2) (d : Bool)
    (g : ∀ i ∈ D.S, E.g (F.sat d i) = A) : False := by
  obtain ⟨S,u,t,m⟩ := syncPair D.inf D.s D.t D.si D.ti ne D.gp D.gq D.st
  obtain ⟨T,v,r,side⟩ := oneSide t D.s a (fun _ _ => (D.as' _).ne)
  obtain ⟨f,k,l⟩ := sortedSample r D.s D.si.injOn 4
  have mem (i) := u (v (k i))
  have four : E.Four M A a (D.t ∘ f) (D.s ∘ f) (F.sat d ∘ f) :=
    ⟨ne.symm,E.internalOne _,ha,fun _ => D.gq _ (mem _),fun _ => D.gp _ (mem _),
      fun _ => g _ (mem _),fun _ => (D.at' _).symm,fun _ => (D.as' _).symm,
      fun _ => (D.st _).symm,fun _ => D.satT _ _,fun _ => D.satS _ _,
      fun _ => F.sat_a _ _,fun _ _ => F.sat_head _ _ _,
      fun i j e => (m _ (v (k i)) _ (v (k j))).mp (l e),l⟩
  have z := lemSprime four (side.symm.imp (fun h i => h _ (k i)) (fun h i => h _ (k i)))
  rw [E.h_comm,h] at z
  omega

end Five.OrderedExpansion.Batch

/-! ## Spans of disjoint triangles (lem:unit-one, lines 1224–1238) -/
namespace Five
variable {V : Type} [LinearOrder V] {G : SimpleGraph V}

/-- Lines 1224–1230. Three vertices in the order of their positions. -/
structure Triangle (G : SimpleGraph V) [LinearOrder V] where
  l : V
  m : V
  r : V
  lm : l < m
  mr : m < r
  left : G.Adj l m
  right : G.Adj m r
  outer : G.Adj l r

namespace Triangle
def points (a b c : V) : Set V := {x | x = a ∨ x = b ∨ x = c}
def vertices (T : Triangle G) := points T.l T.m T.r

theorem sort {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) (xz : G.Adj x z) :
    ∃ T : Triangle G, T.vertices = points x y z := by
  rcases lt_or_gt_of_ne xy.ne with p|p
  · rcases lt_or_gt_of_ne yz.ne with q|q
    · exact ⟨⟨x,y,z,p,q,xy,yz,xz⟩,rfl⟩
    rcases lt_or_gt_of_ne xz.ne with l|l
    · exact ⟨⟨x,z,y,l,q,xz,yz.symm,xy⟩,by ext; simp [vertices,points,or_comm]⟩
    exact ⟨⟨z,x,y,l,p,xz.symm,xy,yz.symm⟩,by ext; simp [vertices,points]; tauto⟩
  rcases lt_or_gt_of_ne xz.ne with q|q
  · exact ⟨⟨y,x,z,p,q,xy.symm,xz,yz⟩,by ext; simp [vertices,points]; tauto⟩
  rcases lt_or_gt_of_ne yz.ne with l|l
  · exact ⟨⟨y,z,x,l,q,yz,xz.symm,xy.symm⟩,by ext; simp [vertices,points]; tauto⟩
  exact ⟨⟨z,y,x,l,p,yz.symm,xy.symm,xz.symm⟩,by ext; simp [vertices,points]; tauto⟩

theorem bounds (T : Triangle G) {x} (h : x ∈ T.vertices) : T.l ≤ x ∧ x ≤ T.r := by
  rcases h with e|e|e <;> rw [e]
  · exact ⟨le_rfl,(T.lm.trans T.mr).le⟩
  · exact ⟨T.lm.le,T.mr.le⟩
  exact ⟨(T.lm.trans T.mr).le,le_rfl⟩

theorem increasing (unit : Bounded G (· < ·) 1) {T U : Triangle G}
    (dis : Disjoint T.vertices U.vertices) (l : T.l < U.l) : T.r < U.r := by
  have n : T.r ≠ U.r := fun e => Set.disjoint_left.mp dis (.inr (.inr e.symm)) (.inr (.inr rfl))
  rcases lt_or_gt_of_ne n with r|r
  · exact r
  exact ((by decide : ¬ 2 ≤ 1) (unit (twoBow T.outer U.outer l (U.lm.trans U.mr) r))).elim

/-- Lines 1227–1237. Compare the middle vertex of the second triangle
to the first vertex of the third. These are the two sides of the cut. -/
theorem gap (unit : Bounded G (· < ·) 1) {T U W : Triangle G}
    (d : Disjoint T.vertices U.vertices) (e : Disjoint U.vertices W.vertices)
    (p : T.l < U.l) (q : U.l < W.l) : T.r < W.l := by
  have n : U.m ≠ W.l := fun h => Set.disjoint_left.mp e (.inr (.inl h.symm)) (.inl rfl)
  rcases lt_or_gt_of_ne n with a|a
  · have z : T.r ≠ U.m := fun h => Set.disjoint_left.mp d (.inr (.inr h.symm)) (.inr (.inl rfl))
    rcases lt_or_gt_of_ne z with b|b
    · exact b.trans a
    exact ((by decide : ¬ 2 ≤ 1) (unit (twoBow T.outer U.left p U.lm b))).elim
  exact ((by decide : ¬ 2 ≤ 1) (unit (twoBow W.outer U.right a U.mr (increasing unit e q)))).elim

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

namespace Five.Shortcuts
/-- Lines 1224–1238. Five triangles in order of their first vertices
already give three separated spans. No infinite homogeneous set is needed. -/
theorem fiveTriangles {V : Type} [LinearOrder V] {G : SimpleGraph V}
    (unit : Bounded G (· < ·) 1) (T : Fin 5 → Triangle G)
    (dis : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (s : StrictMono (fun i => (T i).l)) :
    (T 0).r < (T 2).l ∧ (T 2).r < (T 4).l :=
  ⟨Triangle.gap unit (dis 0 1 (by decide)) (dis 1 2 (by decide)) (s (by decide)) (s (by decide)),
   Triangle.gap unit (dis 2 3 (by decide)) (dis 3 4 (by decide)) (s (by decide)) (s (by decide))⟩

end Five.Shortcuts

/-! ## Three separated edges (lem:unit-one, lines 1220–1252) -/
namespace Five.OrderedExpansion.Batch
open Triangle
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {a b : E.V} {A B G M : E.I} {F : E.forest.Fan a b}
    (D : E.Batch F A M)

theorem pointsDisjoint {i j} (n : i ≠ j) :
    Disjoint (points (D.t i) (F.sat false i) (F.sat true i))
      (points (D.t j) (F.sat false j) (F.sat true j)) := by
  rw [Set.disjoint_left]
  intro z u v
  rcases u with e|e|e <;> subst z <;> rcases v with h|h|h
  · exact D.ti.ne n h
  · exact F.sat_head _ _ _ h.symm
  · exact F.sat_head _ _ _ h.symm
  · exact F.sat_head _ _ _ h
  · exact F.sat_sep n _ _ h
  · exact F.sat_sep n _ _ h
  · exact F.sat_head _ _ _ h
  · exact F.sat_sep n _ _ h
  exact F.sat_sep n _ _ h

/-- Lines 1220–1223. Only the middle edge needs to be enclosed. -/
theorem between (ha : E.g a = A) (hb : E.g b = B) (mid : E.Mid A B M)
    (z : ∀ i ∈ D.S, E.g (F.sat false i) = M) (i j k : D.S)
    (l : D.t i < D.t j) (p : D.t i < F.sat false j)
    (r : D.t j < D.t k) (q : F.sat false j < D.t k) : False := by
  obtain ⟨ab,am,mb⟩ := E.spokes_pos mid
  have ai := D.gq _ i.property
  have ak := D.gq _ k.property
  have e := D.satT false j
  rcases lt_or_gt_of_ne e.ne with t|t
  · exact E.clP1 mid.1 mid.2.1 ab am mb ha hb (D.gq _ j.property) (z _ j.property) e t
      ⟨_,_,ai,ak,D.at' _,D.at' _,l,q⟩ ⟨_,_,ai,ak,D.bt _,D.bt _,l,q⟩
  exact E.clP1 mid.1 mid.2.1 ab am mb ha hb (z _ j.property) (D.gq _ j.property) e.symm t
    ⟨_,_,ai,ak,D.at' _,D.at' _,p,r⟩ ⟨_,_,ai,ak,D.bt _,D.bt _,p,r⟩

/-- Lines 1224–1238. If v also lies in M, use the triangles yzv. -/
theorem triangles (ha : E.g a = A) (hb : E.g b = B) (mid : E.Mid A B M)
    (z : ∀ i ∈ D.S, E.g (F.sat false i) = M) (v : ∀ i ∈ D.S, E.g (F.sat true i) = M) :
    False := by
  choose T p using fun i : D.S => Triangle.sort
    (E.blockAdj (D.satT false i) (D.gq _ i.property) (z _ i.property))
    (E.blockAdj (F.zv i) (z _ i.property) (v _ i.property))
    (E.blockAdj (D.satT true i) (D.gq _ i.property) (v _ i.property))
  have d (i j) (n : i ≠ j) : Disjoint (T i).vertices (T j).vertices := by
    rw [p,p]
    exact D.pointsDisjoint (fun h => n (Subtype.ext h))
  have inj : Function.Injective (fun i => (T i).l) := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (d i j ne) (.inl rfl) (.inl eq)
  letI : Infinite D.S := D.inf.to_subtype
  obtain ⟨f,_,inc⟩ := sortedSample (Set.infinite_univ (α := D.S))
    (fun i => (T i).l) inj.injOn 5
  obtain ⟨l,r⟩ := Shortcuts.fiveTriangles (E.of_height (E.internalOne _)) (T ∘ f)
    (fun i j n => d _ _ (fun e => n (inc.injective (congrArg (fun k => (T k).l) e)))) inc
  let i := f 0
  let j := f 2
  let k := f 4
  have y (i) := (T i).bounds (x := D.t i) (by rw [p]; exact .inl rfl)
  have w (i) := (T i).bounds (x := F.sat false i) (by rw [p]; exact .inr (.inl rfl))
  exact D.between ha hb mid z i j k
    (((y i).2.trans_lt l).trans_le (y j).1) (((y i).2.trans_lt l).trans_le (w j).1)
    (((y j).2.trans_lt r).trans_le (y k).1) (((w j).2.trans_lt r).trans_le (y k).1)

/-- Lines 1248–1252. In the other case the v vertices in a unit class
order all corresponding pairs of endpoints. -/
theorem separatedByV (ha : E.g a = A) (hb : E.g b = B) (mid : E.Mid A B M)
    (z : ∀ i ∈ D.S, E.g (F.sat false i) = M) (v : ∀ i ∈ D.S, E.g (F.sat true i) = G)
    (ne : G ≠ M) (unit : E.h G M ≤ 1) : False := by
  obtain ⟨f,m,h⟩ := sortedSample D.inf (F.sat true) (F.sat_inj _).injOn 3
  have order (i j : Fin 3) (l : i < j) :
      D.t (f i) < D.t (f j) ∧ D.t (f i) < F.sat false (f j) ∧ F.sat false (f i) < D.t (f j) := by
    have n : f i ≠ f j := fun e => (h l).ne (congrArg (F.sat true) e)
    have t (k) := (D.satT true (f k)).symm
    have w (k) := (F.zv (f k)).symm
    exact ⟨E.nonInvert ne unit (v _ (m i)) (D.gq _ (m i)) (v _ (m j)) (D.gq _ (m j))
        (t _) (t _) (h l) (D.ti.ne n),
      E.nonInvert ne unit (v _ (m i)) (D.gq _ (m i)) (v _ (m j)) (z _ (m j))
        (t _) (w _) (h l) (F.sat_head _ _ _).symm,
      E.nonInvert ne unit (v _ (m i)) (z _ (m i)) (v _ (m j)) (D.gq _ (m j))
        (w _) (t _) (h l) (F.sat_head _ _ _)⟩
  obtain ⟨l,p,_⟩ := order 0 1 (by decide)
  obtain ⟨r,_,q⟩ := order 1 2 (by decide)
  exact D.between ha hb mid z ⟨_,m 0⟩ ⟨_,m 1⟩ ⟨_,m 2⟩ l p r q

end Five.OrderedExpansion.Batch

/-! ## A single intermediate group (lem:unit-one, lines 1193–1252) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {A B M X : E.I} {a b : E.V} {F : E.forest.Fan a b}

namespace Batch
variable (D : E.Batch F A M)
include D

/-- Lines 1240–1247, 1269–1274. In either position of X an extra
spoke would split the full chain AB > AM > AA. -/
theorem onlySpoke (ha : E.g a = A) (mid : E.Mid A B M)
    (l : A < X) (r : X < B) (ax : E.pos A X) : X = M := by
  obtain ⟨p,q,_⟩ := E.spokes_pos mid
  have := D.double ha mid.1.ne
  have := E.pos_iff.mp p
  have := E.pos_iff.mp ax
  have := E.pos_iff.mp (D.baseLeft ha)
  have := E.h_le_w (D.baseLeft ha)
  have := E.w_le p
  rcases lt_trichotomy X M with t|e|t
  · have := E.nestL p q mid.1.le mid.2.1
    have := E.nestL q ax l.le t
    have := E.nestL ax (D.baseLeft ha) le_rfl l
    omega
  · exact e
  have := E.nestL p ax l.le r
  have := E.nestL ax q mid.1.le t
  have := E.nestL q (D.baseLeft ha) le_rfl mid.1
  omega

theorem remote (ha : E.g a = A) (mid : E.Mid A B M) (maxi : E.Max A B)
    (na : X ≠ A) (nb : X ≠ B) (nm : X ≠ M) (ax : E.pos A X) (xm : E.pos X M) :
    E.h X M ≤ 1 := by
  obtain ⟨p,q,_⟩ := E.spokes_pos mid
  have ab := mid.1.trans mid.2.1
  rcases lt_or_gt_of_ne na with l|l
  · have := E.nestR xm q l mid.1.le
    have := E.nestL q (D.baseLeft ha) le_rfl mid.1
    have := E.pos_iff.mp (D.baseLeft ha)
    have := E.h_le_w (D.baseLeft ha)
    have := D.double ha mid.1.ne
    have := E.w_le xm
    omega
  rcases lt_or_gt_of_ne nb with r|r
  · exact (nm (D.onlySpoke ha mid l r ax)).elim
  exact (maxi.2.2 _ (E.above ax p l.le ab.le le_rfl r.le (.inr r))).elim

/-- Lines 1206–1219. Thin first for freezing, then discard the two
possible A exceptions by S-prime. Choose a constant group for v. -/
theorem satellites (ha : E.g a = A) (hb : E.g b = B) (mid : E.Mid A B M) (maxi : E.Max A B)
    (only : ∀ G, E.Mid A B G → G = M) :
    ∃ G, G ≠ A ∧ G ≠ B ∧ {i | i ∈ D.S ∧ E.g (F.sat false i) = M ∧ E.g (F.sat true i) = G}.Infinite := by
  have ab := mid.1.trans mid.2.1
  have h := (D.baseMid ha mid).2
  have frozen := D.frozenMany hb ab.ne (E.heavy ab maxi).le
  have nb (i) (fr : E.groups.Frozen E.graph (D.s i) b) (d) : E.g (F.sat d i) ≠ B :=
    fun g => F.sat_b _ _ (fr.2.2 _ (g.trans hb.symm) (D.satS d i))
  rcases infiniteChoice frozen (fun i => E.g (F.sat false i) = A) with t|t
  · exact ((D.restrict t (fun _ m => m.1.1)).noSatA ha mid.1.ne h false (fun _ m => m.2)).elim
  rcases infiniteChoice t (fun i => E.g (F.sat true i) = A) with u|u
  · exact ((D.restrict u (fun _ m => m.1.1.1)).noSatA ha mid.1.ne h true (fun _ m => m.2)).elim
  obtain ⟨G,_,v⟩ := infiniteFibre u (E.lemNine A).1 (fun i => E.g (F.sat true i))
    (fun i m => E.edge (D.satS true i) (D.gp _ m.1.1.1) rfl)
  obtain ⟨i,⟨⟨⟨s,fr⟩,_⟩,na⟩,g⟩ := v.nonempty
  refine ⟨G,fun e => na (g.trans e),fun e => nb i fr true (g.trans e),v.mono ?_⟩
  rintro j ⟨⟨⟨⟨sj,fj⟩,nj⟩,_⟩,gj⟩
  have loc := E.maximality ab maxi (D.gp _ sj) hb (D.bs _).symm (D.satS false j) (F.bz _)
  exact ⟨sj,only _ ((loc.resolve_left nj).resolve_left (nb _ fj false)),gj⟩

theorem unitOneLeft (ha : E.g a = A) (hb : E.g b = B) (mid : E.Mid A B M) (maxi : E.Max A B)
    (only : ∀ G, E.Mid A B G → G = M) : False := by
  obtain ⟨G,na,nb,t⟩ := D.satellites ha hb mid maxi only
  let C := D.restrict t (fun _ m => m.1)
  have z (i) (h : i ∈ C.S) : E.g (F.sat false i) = M := h.2.1
  have v (i) (h : i ∈ C.S) : E.g (F.sat true i) = G := h.2.2
  by_cases e : G = M
  · subst G; exact C.triangles ha hb mid z v
  obtain ⟨i,m⟩ := C.inf.nonempty
  exact C.separatedByV ha hb mid z v e (C.remote ha mid maxi na nb e
    (E.edge (C.satS true i) (C.gp _ m) (v i m)) (E.edge (C.satT true i).symm (v i m) (C.gq _ m)))

omit D in
theorem noMiddlePairs {B : E.I} (ha : E.g a = A) (hb : E.g b = B)
    {Y : E.I} (mid : E.Mid A B Y) (K : E.Batch F Y Y) : False := by
  obtain ⟨f,u,r⟩ := K.sample 3
  exact E.clP1Three mid ha hb (K.s ∘ f) (K.t ∘ f)
    (fun _ _ n => K.dis (r.ne n)) (fun _ => K.st _)
    (fun i => ⟨⟨K.gp _ (u i),K.as' _,K.bs _⟩,⟨K.gq _ (u i),K.at' _,K.bt _⟩⟩)
end Batch

variable (E) in
/-- lem:unit-one, lines 1193–1252. Heavy has already made every
maximal class unit. Express uniqueness as membership plus an equality test. -/
theorem unitOne (maxi : E.Max A B) (mid : E.Mid A B M)
    (only : ∀ G, E.Mid A B G → G = M) : False := by
  have ab := mid.1.trans mid.2.1
  obtain ⟨a,b,ha,hb,e⟩ := E.witness maxi.2.1
  obtain ⟨F⟩ := E.forest.hasFan e
  obtain ⟨X,Y,⟨D⟩⟩ := E.batch F
  rcases D.classes ha hb ab maxi with K|⟨G,m,⟨K⟩⟩|⟨G,m,⟨K⟩⟩|⟨x,y⟩
  · obtain ⟨K⟩ := K
    have := K.double ha ab.ne
    have := E.heavy ab maxi
    omega
  · obtain rfl := only G m
    exact K.unitOneLeft ha hb m maxi only
  · obtain rfl := only G m
    apply K.reflected.unitOneLeft hb ha (E.midReflect m) (E.maxReflect maxi)
    intro Z z
    exact only _ (E.reflect.midReflect z)
  obtain rfl := only X x
  obtain rfl := only Y y
  exact Batch.noMiddlePairs ha hb x D

end Five.OrderedExpansion
