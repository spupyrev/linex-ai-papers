import Five.UnitOne

/-! ## Fans between intermediate groups (lem:R and lem:spokes, lines 1255–1304) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B X Y M : E.I} {a b : E.V}

/-- lem:R, lines 1255–1276. The final pair is oriented by group order. -/
theorem lemR (ab : A < B) (m : E.Max A B) (ha : E.g a = A) (hb : E.g b = B)
    (F : E.forest.Fan a b) :
    ∃ X Y, E.Mid A B X ∧ E.Mid A B Y ∧ X < Y ∧ Nonempty (E.Batch F X Y) := by
  obtain ⟨X,Y,⟨D⟩⟩ := E.batch F
  rcases D.classes ha hb ab m with K|⟨_,u,⟨K⟩⟩|⟨_,u,⟨K⟩⟩|⟨x,y⟩
  · obtain ⟨K⟩ := K
    have := K.double ha ab.ne
    have := E.heavy ab m
    omega
  · exact (E.unitOne m u (fun _ z =>
      K.onlySpoke ha u z.1 z.2.1 (E.spokes_pos z).2.1)).elim
  · exact (E.unitOne m u (fun _ z =>
      K.reflected.onlySpoke hb (E.midReflect u) z.2.1 z.1 (E.spokes_pos z).2.2.swap)).elim
  rcases lt_trichotomy X Y with l|e|l
  · exact ⟨X,Y,x,y,l,⟨D⟩⟩
  · subst Y; exact (Batch.noMiddlePairs ha hb x D).elim
  exact ⟨Y,X,y,x,l,⟨D.exchange⟩⟩

theorem twoSpokes (x : E.Mid A B X) (y : E.Mid A B Y) (ne : X ≠ Y) :
    E.h A X + E.h A Y ≤ 3 ∧ (E.pos A A → E.h A X ≤ 1) := by
  obtain ⟨p,q,_⟩ := E.spokes_pos x
  obtain ⟨_,r,_⟩ := E.spokes_pos y
  have := E.pos_iff.mp p
  have := E.pos_iff.mp q
  have := E.pos_iff.mp r
  have := E.h_le_w q
  have := E.h_le_w r
  have := (E.midBounds x).1
  have := (E.midBounds y).1
  have l := (lt_or_gt_of_ne ne).imp (E.nestL r q x.1.le) (E.nestL q r y.1.le)
  refine ⟨by omega,fun u => ?_⟩
  have := E.pos_iff.mp u
  have := E.h_le_w u
  have := E.nestL q u le_rfl x.1
  have := E.nestL r u le_rfl y.1
  omega

theorem threeSpokes (x : E.Mid A B X) (y : E.Mid A B Y) (z : E.Mid A B M)
    (xy : X < Y) (ym : Y < M) :
    E.h A X ≤ 1 ∧ E.h A Y ≤ 1 ∧ E.h A M ≤ 1 := by
  obtain ⟨p,u,_⟩ := E.spokes_pos x
  have v := (E.spokes_pos y).2.1
  have w := (E.spokes_pos z).2.1
  have := E.pos_iff.mp p
  have := E.pos_iff.mp u
  have := E.pos_iff.mp v
  have := E.pos_iff.mp w
  have := E.h_le_w u
  have := E.nestL v u x.1.le xy
  have := E.nestL w v y.1.le ym
  have := (E.midBounds z).1
  omega

theorem thirdSpoke (x : E.Mid A B X) (y : E.Mid A B Y) (z : E.Mid A B M)
    (xy : X < Y) (nx : M ≠ X) (ny : M ≠ Y) : E.h A M ≤ 1 := by
  rcases lt_or_gt_of_ne nx with l|l
  · exact (E.threeSpokes z x y l xy).1
  rcases lt_or_gt_of_ne ny with r|r
  · exact (E.threeSpokes x z y l r).2.1
  exact (E.threeSpokes x y z xy r).2.2

/-- Lines 1296–1303. Independence at the first end of the pair from R. -/
theorem firstIndependent (x : E.Mid A B X) (y : E.Mid A B Y)
    (xy : X < Y) (r : E.pos X Y) : ¬ E.pos X X := by
  intro t
  obtain ⟨p,q,s⟩ := E.spokes_pos x
  have v := (E.spokes_pos y).2.1
  have := E.pos_iff.mp p
  have := E.pos_iff.mp t
  have := E.pos_iff.mp v
  have := E.pos_iff.mp r
  have := E.h_le_w t
  have := E.nestR q t x.1 le_rfl
  have := E.nestL v q x.1.le xy
  have := (E.midBounds y).1
  have := E.nestL r t le_rfl xy
  have := E.nestL s r xy.le y.2.1
  have := (E.midBounds x).2
  exact E.independent x.1 x.2.1 p q s (by omega) (by omega) t

/-- lem:spokes, lines 1278–1304. Numerical count, independence, and
the two conclusions at each boundary. -/
structure Spokes (A B : E.I) : Prop where
  size : {M | E.Mid A B M}.ncard = 2 ∨ {M | E.Mid A B M}.ncard = 3
  independent : ∀ {M}, E.Mid A B M → ¬ E.pos M M
  left : ∀ {X Y}, E.Mid A B X → E.Mid A B Y → X ≠ Y → E.h A X = 1 ∨ E.h A Y = 1
  right : ∀ {X Y}, E.Mid A B X → E.Mid A B Y → X ≠ Y → E.h X B = 1 ∨ E.h Y B = 1
  allLeft : E.pos A A → ∀ {M}, E.Mid A B M → E.h A M = 1
  allRight : E.pos B B → ∀ {M}, E.Mid A B M → E.h M B = 1

/-- lem:spokes, lines 1278–1304. Bound both sets of spokes and exclude internal edges. -/
theorem spokes (ab : A < B) (m : E.Max A B) : E.Spokes A B := by
  obtain ⟨a,b,ha,hb,e⟩ := E.witness m.2.1
  obtain ⟨F⟩ := E.forest.hasFan e
  obtain ⟨X,Y,x,y,l,⟨D⟩⟩ := E.lemR ab m ha hb F
  have other {M} (z : E.Mid A B M) : ∃ N, E.Mid A B N ∧ M ≠ N := by
    by_cases n : M = X
    · exact ⟨Y,y,n.symm ▸ l.ne⟩
    exact ⟨X,x,n⟩
  constructor
  · let S := {M | E.Mid A B M}
    have sub : ({X,Y} : Set E.I) ⊆ S := by
      rintro _ (h|h)
      · exact h.symm ▸ x
      exact (Set.mem_singleton_iff.mp h).symm ▸ y
    have low := Set.ncard_le_ncard sub (E.count (A := A) (B := B)).1
    rw [Set.ncard_pair l.ne] at low
    have := E.eqCount A B
    have := E.heavy ab m
    unfold S at low
    omega
  · intro M z
    rcases eq_or_ne M X with rfl|nx
    · exact E.firstIndependent x y l D.pos
    rcases eq_or_ne M Y with rfl|ny
    · exact E.reflect.firstIndependent (E.midReflect y) (E.midReflect x) l D.pos.swap
    obtain ⟨p,q,r⟩ := E.spokes_pos z
    apply E.independent z.1 z.2.1 p q r (E.thirdSpoke x y z l nx ny)
    have h := E.reflect.thirdSpoke (E.midReflect y) (E.midReflect x) (E.midReflect z) l ny nx
    rwa [E.h_reflect,E.h_comm] at h
  · intro U V u v n
    have := E.pos_iff.mp (E.spokes_pos u).2.1
    have := E.pos_iff.mp (E.spokes_pos v).2.1
    have := (E.twoSpokes u v n).1
    omega
  · intro U V u v n
    have := E.pos_iff.mp (E.spokes_pos u).2.2
    have := E.pos_iff.mp (E.spokes_pos v).2.2
    have h := (E.reflect.twoSpokes (E.midReflect u) (E.midReflect v) n).1
    rw [E.h_reflect,E.h_reflect,E.h_comm B U,E.h_comm B V] at h
    omega
  · intro p M z
    obtain ⟨_,u,n⟩ := other z
    exact le_antisymm ((E.twoSpokes z u n).2 p) (E.pos_iff.mp (E.spokes_pos z).2.1)
  intro p M z
  obtain ⟨_,u,n⟩ := other z
  have k := (E.reflect.twoSpokes (E.midReflect z) (E.midReflect u) n).2 p
  rw [E.h_reflect,E.h_comm] at k
  exact le_antisymm k (E.pos_iff.mp (E.spokes_pos z).2.2)
end Five.OrderedExpansion

/-! ## Two groups and three available slots (cl:two-groups, lines 1306–1318) -/
namespace Five

theorem AtMost.three {α : Type} {S : Set α} {x y z u : α} (h : AtMost S 3)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : u = x ∨ u = y ∨ u = z := by
  classical
  by_contra! n
  have sub : ({u,x,y,z} : Set α) ⊆ S := by
    intro i w
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at w
    rcases w with rfl|rfl|rfl|rfl <;> assumption
  have k := (Set.ncard_le_ncard sub h.1).trans h.2
  rw [Set.ncard_insert_of_not_mem (by simp [n]),Set.ncard_insert_of_not_mem (by simp [xy,xz]),
    Set.ncard_pair yz] at k
  omega

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B X Y G H M : E.I} {x y z : E.V}

/-- Lines 1313–1316. Allow the internal class at B as one of the three. -/
theorem rightSlots (p : E.pos A B) :
    AtMost {K | A < K ∧ K ≤ B ∧ E.pos K B} 3 := by
  apply AtMost.slots (fun K => E.w K B)
  · rintro K ⟨l,r,k⟩
    have := E.nestR p k l r
    have := E.pos_iff.mp p
    have := E.pos_iff.mp k
    have := E.h_le_w k
    have := E.w_le p
    omega
  rintro i ⟨_,l,a⟩ j ⟨_,r,b⟩ e
  dsimp at e
  rcases lt_trichotomy i j with h|h|h
  · have := E.nestR a b h r
    have := E.pos_iff.mp a
    omega
  · exact h
  have := E.nestR b a h l
  have := E.pos_iff.mp b
  omega

def Common (x y : E.V) (K : E.I) := {z | E.g z = K ∧ E.graph.Adj x z ∧ E.graph.Adj y z}

theorem commonOfHeads (F : E.forest.Fan x y) (h : (F.groupHeads E.groups M).Infinite) :
    (E.Common x y M).Infinite := by
  apply h.mono
  rintro _ ⟨⟨i,rfl⟩,g⟩
  exact ⟨g,F.common i⟩

/-- cl:two-groups, lines 1306–1318. A and B stand for D and E in the text. -/
theorem twoGroups (m : E.Max A B) (hx : E.g x = A) (hy : E.g y = B) (e : E.graph.Adj x y)
    (ag : A < G) (gh : G < H) (hb : H ≤ B) (g : E.pos G B) (h : E.pos H B) :
    (G < B ∧ (E.Common x y G).Infinite) ∨ (H < B ∧ (E.Common x y H).Infinite) := by
  obtain ⟨F⟩ := E.forest.hasFan e
  obtain ⟨U,V,u,v,l,⟨D⟩⟩ := E.lemR ((ag.trans gh).trans_le hb) m hx hy F
  have s := E.rightSlots m.2.1
  have ui := E.commonOfHeads F D.many
  have vi := E.commonOfHeads F D.exchange.many
  by_cases ug : U = G
  · subst G; exact .inl ⟨u.2.1,ui⟩
  by_cases vg : V = G
  · subst G; exact .inl ⟨v.2.1,vi⟩
  rcases s.three ⟨u.1,u.2.1.le,(E.spokes_pos u).2.2⟩ ⟨v.1,v.2.1.le,(E.spokes_pos v).2.2⟩
    ⟨ag,gh.le.trans hb,g⟩ ⟨ag.trans gh,hb,h⟩ l.ne ug vg with rfl|rfl|t
  · exact .inr ⟨u.2.1,ui⟩
  · exact .inr ⟨v.2.1,vi⟩
  exact (gh.ne t.symm).elim

abbrev Frozen (x a : E.V) := E.groups.Frozen E.graph x a

theorem frozenFinite {a} (f : E.Frozen y a) (ha : E.g a = G) : (E.Common x y G).Finite :=
  (Set.finite_singleton a).subset (fun _ h => f.2.2 _ (h.1.trans ha.symm) h.2.2)

theorem frozenFiniteLeft {a} (f : E.Frozen x a) (ha : E.g a = G) : (E.Common x y G).Finite :=
  (Set.finite_singleton a).subset (fun _ h => f.2.2 _ (h.1.trans ha.symm) h.2.1)

theorem noTwo (m : E.Max A B) (hx : E.g x = A) (hy : E.g y = B) (e : E.graph.Adj x y)
    (ag : A < G) (gh : G < H) (hb : H ≤ B) (g : E.pos G B) (h : E.pos H B)
    (one : (E.Common x y G).Finite) (two : (E.Common x y H).Finite) : False :=
  (E.twoGroups m hx hy e ag gh hb g h).elim (fun t => t.2 one) (fun t => t.2 two)

theorem noFrozenEnd (m : E.Max A B) (hx : E.g x = A) (hy : E.g y = B) (e : E.graph.Adj x y)
    (ag : A < G) (gb : G < B) (g : E.pos G B) (p : E.pos B B)
    (f : E.Frozen y z) (hz : E.g z = G) : False :=
  (E.twoGroups m hx hy e ag gb le_rfl g p).elim
    (fun t => t.2 (E.frozenFinite f hz)) (fun t => (lt_irrefl _) t.1)
end OrderedExpansion
end Five

/-! ## Three common neighbours outside a group interval (lines 1320–1351) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {X Y R : E.I} {x y r : E.V}

/-- Lines 1326–1336. Any vertex strictly between two neighbours of
the same vertex in a unit class is frozen if it too is adjacent. -/
theorem freeze (hx : E.g x = X) (hr : E.g r = R) (ne : X ≠ R) (l : E.h X R ≤ 1)
    (e : E.graph.Adj x r) {a b} (ha : E.g a = R) (hb : E.g b = R)
    (xa : E.graph.Adj x a) (xb : E.graph.Adj x b) (ar : a < r) (rb : r < b) :
    E.Frozen r x :=
  Groups.medianRule E.consecutive ne.symm
    (E.unitClass (E.edge e.symm hr hx) ((E.h_comm _ _).trans_le l))
    ha hr hb hx xa.symm e.symm xb.symm ar rb

theorem outsideRight (xy : X < Y) (yr : Y < R) (hx : E.g x = X) (hy : E.g y = Y)
    (e : E.graph.Adj x y) (many : ¬ AtMost (E.Common x y R) 2) : ¬ E.pos R R := by
  intro rr
  obtain ⟨f,l,h⟩ := sample many
  let r := f 1
  have hr : E.g r = R := (h 1).1
  have ex : E.graph.Adj x r := (h 1).2.1
  have ey : E.graph.Adj y r := (h 1).2.2
  have xr := xy.trans yr
  have p := E.edge ex hx hr
  have q := E.edge ey hy hr
  have fy (u : E.h Y R ≤ 1) := E.freeze hy hr yr.ne u ey (h 0).1 (h 2).1
    (h 0).2.2 (h 2).2.2 (l (by decide)) (l (by decide))
  have mid : E.Mid X R Y := ⟨xy,yr,x,r,y,hx,hr,hy,ex,e,ey.symm⟩
  have low : E.w X R ≤ 3 := by
    by_contra! big
    have maxi := E.fullMax p xr.ne (le_antisymm (E.w_le p) big)
    exact E.noFrozenEnd maxi hx hr ex xy yr q rr (fy ((E.spokes xr maxi).allRight rr mid).le) hy
  have := E.nestR p q xy yr.le
  have := E.nestR q rr yr le_rfl
  have := E.pos_iff.mp p
  have := E.pos_iff.mp q
  have := E.pos_iff.mp rr
  have := E.h_le_w rr
  have fx := E.freeze hx hr xr.ne (by omega) ex (h 0).1 (h 2).1
    (h 0).2.1 (h 2).2.1 (l (by decide)) (l (by decide))
  have fr := fy (by omega)
  obtain ⟨F⟩ := E.forest.hasFan ex
  obtain ⟨n,avoid⟩ := F.fresh (Set.finite_singleton y)
  let D := F.tail n
  have inside (i) : E.g (D.h i) = R := by
    let s := D.h i
    let S := E.g s
    obtain ⟨xs,rs⟩ := D.common i
    have nx : S ≠ X := fun g => xs.ne (fx.2.2 s (g.trans hx.symm) rs).symm
    have ny : S ≠ Y := fun g => avoid i (fr.2.2 s (g.trans hy.symm) rs)
    have sr : E.pos S R := E.edge rs.symm rfl hr
    rcases lt_or_gt_of_ne nx with a|a
    · have := E.nestR sr p a xr.le
      have := E.pos_iff.mp sr
      have := E.w_le sr
      have m := E.fullMax sr (a.trans xr).ne (by omega)
      exact (E.noFrozenEnd m rfl hr rs.symm (a.trans xy) yr q rr fr hy).elim
    rcases lt_trichotomy S R with b|b|b
    · have := E.pos_iff.mp sr
      rcases lt_or_gt_of_ne ny with v|v
      · have := E.nestR p sr a b.le
        have := E.nestR sr q v yr.le
        omega
      have := E.nestR q sr v b.le
      have := E.nestR sr rr b le_rfl
      omega
    · exact b
    have t : E.pos X S := E.edge xs hx rfl
    have := E.nestL t p xr.le b
    have := E.pos_iff.mp t
    have := E.w_le t
    have m := E.fullMax t (xr.trans b).ne (by omega)
    exact ((E.spokes (xr.trans b) m).independent
      ⟨xr,b,x,s,r,hx,rfl,hr,xs,ex,rs.symm⟩ rr).elim
  have z := E.fourPaired D.swap hr 0 (by intro i _; rw [D.swap_h]; exact inside i)
  exact (by decide : ¬ 2 ≤ 1) (z.trans (E.internalOne _))

/-- lem:outside-three-neighbours, lines 1320–1351. Both sides of the interval. -/
theorem outsideThreeNeighbours (xy : X < Y) (hx : E.g x = X) (hy : E.g y = Y)
    (e : E.graph.Adj x y) (out : R < X ∨ Y < R) (many : ¬ AtMost (E.Common x y R) 2) :
    ¬ E.pos R R := by
  rcases out with l|l
  · exact E.reflect.outsideRight xy l hy hx e.symm (fun h =>
      many (h.mono (fun _ m => ⟨m.1,m.2.2,m.2.1⟩)))
  exact E.outsideRight xy l hx hy e many

end Five.OrderedExpansion

/-! ## Choosing two paired fan edges (lem:unit, lines 1355–1378) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B X Y P Q : E.I} {a b x y : E.V}

/-- Lines 1362–1378. A selected edge records the four conditional
applications of the median rule, one for each spoke. -/
structure Chosen (a b : E.V) (A B X Y : E.I) where
  x : E.V
  y : E.V
  hx : E.g x = X
  hy : E.g y = Y
  xy : E.graph.Adj x y
  ax : E.graph.Adj a x
  ay : E.graph.Adj a y
  bx : E.graph.Adj b x
  by' : E.graph.Adj b y
  xa : E.h A X ≤ 1 → E.Frozen x a
  ya : E.h A Y ≤ 1 → E.Frozen y a
  xb : E.h B X ≤ 1 → E.Frozen x b
  yb : E.h B Y ≤ 1 → E.Frozen y b

variable {E}
def Chosen.reflect (D : E.Chosen a b A B X Y) : E.reflect.Chosen b a B A Y X :=
  ⟨D.y,D.x,D.hy,D.hx,D.xy.symm,D.by',D.bx,D.ay,D.ax,
    fun h => D.yb ((E.h_reflect _ _).symm.trans_le h),
    fun h => D.xb ((E.h_reflect _ _).symm.trans_le h),
    fun h => D.ya ((E.h_reflect _ _).symm.trans_le h),
    fun h => D.xa ((E.h_reflect _ _).symm.trans_le h)⟩

/-- Lines 1363–1366 and 1376–1378. The middle of three synchronized
pairs has the required two neighbours in each order. -/
theorem Batch.choose {F : E.forest.Fan a b} (D : E.Batch F X Y)
    (ha : E.g a = A) (hb : E.g b = B) (xy : X < Y)
    (ax : A ≠ X) (ay : A ≠ Y) (bx : B ≠ X) (by' : B ≠ Y) :
    Nonempty (E.Chosen a b A B X Y) := by
  obtain ⟨S,u,h,t⟩ := syncPair D.inf D.s D.t D.si D.ti xy.ne D.gp D.gq D.st
  obtain ⟨f,m,l⟩ := sortedSample h D.s D.si.injOn 3
  have k : StrictMono (D.t ∘ f) := fun i j e => (t _ (m i) _ (m j)).mp (l e)
  have s (i) := D.gp _ (u (m i))
  have v (i) := D.gq _ (u (m i))
  have o : (0 : Fin 3) < 1 := by decide
  have r : (1 : Fin 3) < 2 := by decide
  exact ⟨⟨_,_,s 1,v 1,D.st _,D.as' _,D.at' _,D.bs _,D.bt _,
    fun g => E.freeze ha (s 1) ax g (D.as' _) (s 0) (s 2) (D.as' _) (D.as' _) (l o) (l r),
    fun g => E.freeze ha (v 1) ay g (D.at' _) (v 0) (v 2) (D.at' _) (D.at' _) (k o) (k r),
    fun g => E.freeze hb (s 1) bx g (D.bs _) (s 0) (s 2) (D.bs _) (D.bs _) (l o) (l r),
    fun g => E.freeze hb (v 1) by' g (D.bt _) (v 0) (v 2) (D.bt _) (D.bt _) (k o) (k r)⟩⟩

/-- Lines 1355–1378. The data after choosing both edges. -/
structure Ladder (E : OrderedExpansion) (A B X Y P Q : E.I) where
  a : E.V
  b : E.V
  ha : E.g a = A
  hb : E.g b = B
  maxi : E.Max A B
  mx : E.Mid A B X
  my : E.Mid A B Y
  xy : X < Y
  pq : P < Q
  D : E.Chosen a b A B X Y
  K : E.Chosen D.x D.y X Y P Q
  np : P ≠ A ∧ P ≠ B ∧ P ≠ X ∧ P ≠ Y
  nq : Q ≠ A ∧ Q ≠ B ∧ Q ≠ X ∧ Q ≠ Y

def Ladder.reflect (L : E.Ladder A B X Y P Q) : E.reflect.Ladder B A Y X Q P :=
  ⟨L.b,L.a,L.hb,L.ha,E.maxReflect L.maxi,E.midReflect L.my,E.midReflect L.mx,
    L.xy,L.pq,L.D.reflect,L.K.reflect,
    ⟨L.nq.2.1,L.nq.1,L.nq.2.2.2,L.nq.2.2.1⟩,⟨L.np.2.1,L.np.1,L.np.2.2.2,L.np.2.2.1⟩⟩

variable (E)
theorem secondDistinct (mx : E.Mid A B X) (my : E.Mid A B Y) (xy : X < Y)
    (hx : E.g x = X) (hy : E.g y = Y) (e : E.graph.Adj x y)
    (F : E.forest.Fan x y) (D : E.Batch F P P) (nx : P ≠ X) (ny : P ≠ Y) : False := by
  have i := E.commonOfHeads F D.many
  have out (o : P < X ∨ Y < P) :=
    E.outsideThreeNeighbours xy hx hy e o (fun h => i h.1) D.pos
  rcases lt_or_gt_of_ne nx with l|l
  · exact out (.inl l)
  rcases lt_or_gt_of_ne ny with r|r
  · obtain ⟨_,ay,_⟩ := E.spokes_pos my
    obtain ⟨j,h⟩ := D.inf.nonempty
    have xp := E.edge (D.as' j) hx (D.gp j h)
    have p := E.edge e hx hy
    have := E.nestR ay p mx.1 xy.le
    have := E.nestL p xp l.le r
    have := E.nestR xp D.pos l le_rfl
    have := E.h_le_w D.pos
    have := E.pos_iff.mp D.pos
    have := E.pos_iff.mp xp
    have := E.pos_iff.mp p
    have := E.pos_iff.mp ay
    have := E.pos_iff.mp (E.spokes_pos my).1
    have := (E.midBounds my).1
    omega
  exact out (.inr r)

/-- Lines 1368–1378. Fresh heads avoid all four old groups. -/
theorem chooseLadder (ab : A < B) (m : E.Max A B) :
    ∃ X Y P Q, Nonempty (E.Ladder A B X Y P Q) := by
  obtain ⟨a,b,ha,hb,e⟩ := E.witness m.2.1
  obtain ⟨F⟩ := E.forest.hasFan e
  obtain ⟨X,Y,mx,my,xy,⟨C⟩⟩ := E.lemR ab m ha hb F
  obtain ⟨D⟩ := C.choose ha hb xy mx.1.ne my.1.ne mx.2.1.ne.symm my.2.1.ne.symm
  have sp := E.spokes ab m
  obtain ⟨G⟩ := E.forest.hasFan D.xy
  obtain ⟨n,fr⟩ := G.fresh ((Set.finite_singleton b).insert a)
  let W := G.tail n
  have avoid (i) : E.g (W.h i) ≠ A ∧ E.g (W.h i) ≠ B ∧ E.g (W.h i) ≠ X ∧ E.g (W.h i) ≠ Y := by
    obtain ⟨u,v⟩ := W.common i
    refine ⟨fun h => fr i (.inl ?_),fun h => fr i (.inr ?_),
      fun h => sp.independent mx (E.edge u D.hx h),fun h => sp.independent my (E.edge v D.hy h)⟩
    · rcases sp.left mx my xy.ne with l|l
      · exact (D.xa l.le).2.2 _ (h.trans ha.symm) u
      exact (D.ya l.le).2.2 _ (h.trans ha.symm) v
    rcases sp.right mx my xy.ne with l|l
    · exact (D.xb ((E.h_comm _ _).trans_le l.le)).2.2 _ (h.trans hb.symm) u
    exact (D.yb ((E.h_comm _ _).trans_le l.le)).2.2 _ (h.trans hb.symm) v
  obtain ⟨P,Q,⟨J⟩⟩ := E.batch W
  obtain ⟨i,u⟩ := J.inf.nonempty
  have p := avoid (J.p i)
  have q := avoid (J.q i)
  rw [J.gp _ u] at p
  rw [J.gq _ u] at q
  rcases lt_trichotomy P Q with l|t|l
  · obtain ⟨K⟩ := J.choose D.hx D.hy l p.2.2.1.symm q.2.2.1.symm p.2.2.2.symm q.2.2.2.symm
    exact ⟨X,Y,P,Q,⟨⟨a,b,ha,hb,m,mx,my,xy,l,D,K,p,q⟩⟩⟩
  · subst Q
    exact (E.secondDistinct mx my xy D.hx D.hy D.xy W J p.2.2.1 p.2.2.2).elim
  obtain ⟨K⟩ := J.exchange.choose D.hx D.hy l q.2.2.1.symm p.2.2.1.symm q.2.2.2.symm p.2.2.2.symm
  exact ⟨X,Y,Q,P,⟨⟨a,b,ha,hb,m,mx,my,xy,l,D,K,q,p⟩⟩⟩
end Five.OrderedExpansion

/-! ## The order of the six groups (lem:unit, lines 1380–1399) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B C D F G H I : E.I}

/-- Lines 1147–1150. A chain of four positive classes fills the budget. -/
theorem fullFour (a : E.pos A B) (b : E.pos C D) (c : E.pos F G) (d : E.pos H I)
    (u : E.h A B + E.w C D ≤ E.w A B) (v : E.h C D + E.w F G ≤ E.w C D)
    (w : E.h F G + E.w H I ≤ E.w F G) :
    E.w A B = 4 ∧ E.h A B = 1 ∧ E.h C D = 1 ∧ E.h F G = 1 ∧ E.h H I = 1 := by
  have := E.pos_iff.mp a
  have := E.pos_iff.mp b
  have := E.pos_iff.mp c
  have := E.pos_iff.mp d
  have := E.h_le_w d
  have := E.w_le a
  omega

/-- Lines 1391–1398. Under AB there is room for at most three positive
classes with fixed left boundary C in (A,B). This includes CC and CB. -/
theorem row (p : E.pos A B) (ac : A < C) :
    AtMost {T | C ≤ T ∧ T ≤ B ∧ E.pos C T} 3 := by
  apply AtMost.slots (E.w C)
  · rintro t ⟨l,r,q⟩
    have := E.step p q ac.le l r (.inl ac)
    have := E.pos_iff.mp p
    have := E.w_le p
    exact ⟨(E.pos_iff.mp q).trans_le (E.h_le_w q),by omega⟩
  rintro i ⟨l,_,a⟩ j ⟨r,_,b⟩ e
  rcases lt_trichotomy i j with h|h|h
  · have := E.nestL b a l h
    have := E.pos_iff.mp b
    omega
  · exact h
  have := E.nestL a b r h
  have := E.pos_iff.mp a
  omega

namespace Ladder
variable {E} {X Y P Q : E.I} (L : E.Ladder A B X Y P Q)
include L
theorem posXY : E.pos X Y := E.edge L.D.xy L.D.hx L.D.hy
theorem posPQ : E.pos P Q := E.edge L.K.xy L.K.hx L.K.hy
theorem posPX : E.pos P X := E.edge L.K.ax.symm L.K.hx L.D.hx
theorem posPY : E.pos P Y := E.edge L.K.bx.symm L.K.hx L.D.hy
theorem posQX : E.pos Q X := E.edge L.K.ay.symm L.K.hy L.D.hx
theorem posQY : E.pos Q Y := E.edge L.K.by'.symm L.K.hy L.D.hy

/-- Lines 1381–1388. Insert QY and then certify PX in each of the
three possible locations of Q. -/
theorem beforeY (pa : P < A) (qy : Q < Y) : False := by
  have ax := L.mx.1
  have ay := L.my.1
  have px := pa.trans ax
  have py := pa.trans ay
  have u := (E.spokes_pos L.mx).2.1
  have v := (E.spokes_pos L.my).2.1
  have i := L.posPY
  have j := L.posPX
  have k := L.posXY
  have w := L.posQY
  have t := L.posQX
  have chain : E.w P Y = 4 ∧ E.h A Y = 1 ∧ E.h P X = 1 := by
    rcases lt_or_gt_of_ne L.nq.1 with qa|aq
    · have a := E.fullFour i w v k (E.nestR i w L.pq qy.le)
        (E.nestR w v qa ay.le) (E.nestR v k ax L.xy.le)
      have b := E.fullFour i j t u (E.nestL i j px.le L.xy)
        (E.nestR j t L.pq (qa.trans ax).le) (E.nestR t u qa ax.le)
      exact ⟨a.1,a.2.2.2.1,b.2.2.1⟩
    rcases lt_or_gt_of_ne L.nq.2.2.1 with qx|xq
    · have a := E.fullFour i v w k (E.nestR i v pa ay.le)
        (E.nestR v w aq qy.le) (E.nestR w k qx L.xy.le)
      have b := E.fullFour i j u t (E.nestL i j px.le L.xy)
        (E.nestR j u pa ax.le) (E.nestR u t aq qx.le)
      exact ⟨a.1,a.2.2.1,b.2.2.1⟩
    have a := E.fullFour i v k w (E.nestR i v pa ay.le)
      (E.nestR v k ax L.xy.le) (E.nestR k w xq qy.le)
    have b := E.fullFour i L.posPQ j u (E.nestL i L.posPQ L.pq.le qy)
      (E.nestL L.posPQ j px.le xq) (E.nestR j u pa ax.le)
    exact ⟨a.1,a.2.2.1,b.2.2.2.1⟩
  have fy := L.D.ya chain.2.1.le
  have fp := L.K.xa ((E.h_comm _ _).trans_le chain.2.2.le)
  exact E.noTwo (E.fullMax i py.ne chain.1) L.K.hx L.D.hy L.K.bx.symm pa ax L.xy.le v k
    (E.frozenFinite fy L.ha) (E.frozenFiniteLeft fp L.D.hx)

/-- Lines 1388–1390. If Q lies beyond Y, use two-groups at P. -/
theorem inside : A < P := by
  rcases lt_or_gt_of_ne L.np.1 with pa|ap
  · rcases lt_or_gt_of_ne L.nq.2.2.2 with qy|yq
    · exact (L.beforeY pa qy).elim
    have px := pa.trans L.mx.1
    have py := pa.trans L.my.1
    have u := (E.spokes_pos L.mx).2.1
    have c := E.fullFour L.posPQ L.posPY L.posPX u (E.nestL L.posPQ L.posPY py.le yq)
      (E.nestL L.posPY L.posPX px.le L.xy) (E.nestR L.posPX u pa L.mx.1.le)
    have fy := L.K.xb ((E.h_comm _ _).trans_le c.2.2.1.le)
    have fx := L.K.xa ((E.h_comm _ _).trans_le c.2.2.2.1.le)
    have m := E.fullMax L.posPQ L.pq.ne c.1
    exact (E.reflect.noTwo (E.maxReflect m) L.K.hy L.K.hx L.K.xy.symm yq L.xy px.le
      L.posPY.swap L.posPX.swap (E.reflect.frozenFinite fy L.D.hy)
      (E.reflect.frozenFinite fx L.D.hx)).elim
  exact ap

/-- Lines 1391–1398. If X were leftmost, XY, XP, XQ and XB
would be four distinct classes in the same row. -/
theorem first : P < X := by
  have qb : Q < B := L.reflect.inside
  have pb := L.pq.trans qb
  rcases lt_or_gt_of_ne L.np.2.2.1 with px|xp
  · exact px
  have g := (E.row L.maxi.2.1 L.mx.1).three
    ⟨L.xy.le,L.my.2.1.le,L.posXY⟩ ⟨xp.le,pb.le,L.posPX.swap⟩
    ⟨(xp.trans L.pq).le,qb.le,L.posQX.swap⟩
    ⟨L.mx.2.1.le,le_rfl,(E.spokes_pos L.mx).2.2⟩
    L.np.2.2.2.symm L.nq.2.2.2.symm L.pq.ne
  exact (g.elim L.my.2.1.ne.symm (fun h => h.elim pb.ne.symm qb.ne.symm)).elim
end Ladder
end Five.OrderedExpansion

/-! ## The last common neighbour (lem:unit, lines 1400–1409) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {A B X Y P Q : E.I} {s : E.V}

namespace Ladder
variable (L : E.Ladder A B X Y P Q)
include L

theorem frozen : E.Frozen L.K.x L.D.x ∧ E.Frozen L.K.x L.D.y := by
  have yq : Y < Q := L.reflect.first
  have qb : Q < B := L.reflect.inside
  have p := L.maxi.2.1
  have t := E.fullFour p L.posPQ L.posPY L.posPX
    (E.step p L.posPQ L.inside.le L.pq.le qb.le (.inl L.inside))
    (E.nestL L.posPQ L.posPY (L.first.trans L.xy).le yq)
    (E.nestL L.posPY L.posPX L.first.le L.xy)
  exact ⟨L.K.xa ((E.h_comm _ _).trans_le t.2.2.2.2.le),
    L.K.xb ((E.h_comm _ _).trans_le t.2.2.2.1.le)⟩

/-- Lines 1404–1409. An extra vertex beyond B would make PS maximal. -/
theorem notBeyond (e : E.graph.Adj L.K.x s) : E.g s ≤ B := by
  by_contra! h
  have yq : Y < Q := L.reflect.first
  have qb : Q < B := L.reflect.inside
  have u := E.edge e L.K.hx rfl
  have t := E.fullFour u L.posPQ L.posPY L.posPX
    (E.nestL u L.posPQ L.pq.le (qb.trans h))
    (E.nestL L.posPQ L.posPY (L.first.trans L.xy).le yq)
    (E.nestL L.posPY L.posPX L.first.le L.xy)
  have m := E.fullMax u (L.pq.trans (qb.trans h)).ne t.1
  exact E.reflect.noTwo (E.maxReflect m) rfl L.K.hx e.symm (yq.trans (qb.trans h))
    L.xy L.first.le L.posPY.swap L.posPX.swap (E.reflect.frozenFinite L.frozen.2 L.D.hy)
    (E.reflect.frozenFinite L.frozen.1 L.D.hx)

/-- Lines 1392–1407. For s at or after P the only slots in P's row
are X,Y,Q. The first two are excluded by freezing. -/
theorem lastSlot (e : E.graph.Adj L.K.x s) (sx : s ≠ L.D.x) (sy : s ≠ L.D.y)
    (l : P ≤ E.g s) : E.g s = Q := by
  have yq : Y < Q := L.reflect.first
  have qb : Q < B := L.reflect.inside
  have t := (E.row L.maxi.2.1 L.inside).three
    ⟨L.first.le,L.mx.2.1.le,L.posPX⟩ ⟨(L.first.trans L.xy).le,L.my.2.1.le,L.posPY⟩
    ⟨L.pq.le,qb.le,L.posPQ⟩ ⟨l,L.notBeyond e,E.edge e L.K.hx rfl⟩
    L.xy.ne (L.xy.trans yq).ne yq.ne
  rcases t with h|h|h
  · exact (sx (L.frozen.1.2.2 _ (h.trans L.D.hx.symm) e)).elim
  · exact (sy (L.frozen.2.2.2 _ (h.trans L.D.hy.symm) e)).elim
  exact h

theorem impossible : False := by
  obtain ⟨F⟩ := E.forest.hasFan L.K.xy
  obtain ⟨n,h⟩ := F.fresh ((Set.finite_singleton L.D.y).insert L.D.x)
  let s := (F.tail n).h 0
  have sx : s ≠ L.D.x := fun e => h 0 (.inl e)
  have sy : s ≠ L.D.y := fun e => h 0 (.inr e)
  obtain ⟨e,f⟩ := (F.tail n).common 0
  by_cases l : P ≤ E.g s
  · have eq := L.lastSlot e sx sy l
    exact L.pq.ne ((L.reflect.lastSlot f sy sx (le_of_eq eq.symm)).symm.trans eq)
  have t := L.reflect.lastSlot f sy sx ((lt_of_not_ge l).trans L.pq).le
  exact l (le_of_eq t.symm)
end Ladder

variable (E) in
/-- lem:unit, lines 1350–1409. No maximal unit class survives the
choice of the second paired edge. The height hypothesis follows from heavy. -/
theorem unit (ab : A < B) (m : E.Max A B) : False := by
  obtain ⟨_,_,_,_,⟨L⟩⟩ := E.chooseLadder ab m
  exact L.impossible
end Five.OrderedExpansion
