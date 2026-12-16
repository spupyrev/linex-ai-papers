import Five.InternalTwo

/-! ## Tools for the case analysis (lines 983–1021) -/
namespace Five
variable {V : Type} [LinearOrder V] {L : SimpleGraph V} {a b c d : V}

/-- Lines 1013–1020. Edges ac, dc, bw with a < b < d < c force
w before a in a unit class. The order of b and w is irrelevant. -/
theorem pushLeft (bound : Bounded L (· < ·) 1) {w : V}
    (ac : L.Adj a c) (dc : L.Adj d c) (bw : L.Adj b w)
    (ab : a < b) (bd : b < d) (lt : d < c) (wa : w ≠ a) (wc : w ≠ c) : w < a := by
  rcases lt_or_gt_of_ne wa with h|aw
  · exact h
  exfalso
  apply (by decide : ¬ 2 ≤ 1)
  apply bound
  rcases lt_or_gt_of_ne wc with h|cw
  · rcases lt_or_gt_of_ne bw.ne with p|p
    · exact twoBow ac bw ab p h
    exact twoBow ac bw.symm aw p (bd.trans lt)
  exact twoBow bw dc bd lt cw

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A M B P C : E.I}
    {a b u v m n c : E.V}

theorem blockAdj (e : E.graph.Adj a b) (ha : E.g a = A) (hb : E.g b = B) :
    (E.block A B).Adj a b := ⟨e,.inl ⟨ha,hb⟩⟩

theorem before (ha : E.g a = A) (hb : E.g b = B) (l : A < B) : a < b :=
  E.consecutive (by change E.g a < E.g b; rw [ha,hb]; exact l)

theorem nonInvert (ne : A ≠ B) (l : E.h A B ≤ 1)
    (ha : E.g a = A) (hb : E.g b = B) (hu : E.g u = A) (hv : E.g v = B)
    (ab : E.graph.Adj a b) (uv : E.graph.Adj u v) (au : a < u) (bv : b ≠ v) : b < v := by
  rcases lt_or_gt_of_ne bv with t|t
  · exact t
  exact False.elim ((by decide : ¬ 2 ≤ 1) (E.of_height l
    (Groups.inversion₂ E.consecutive ne ha hb hu hv ab uv au t)))

/-- lem:O, lines 983–996. Only the opposite orders of the two pairs
of ends matter. The two base edges themselves are unnecessary. -/
theorem lemO (am : A ≠ M) (mb : M ≠ B) (l : E.h A M ≤ 1) (r : E.h M B ≤ 1)
    (ha : E.g a = A) (hb : E.g b = B) (hu : E.g u = A) (hv : E.g v = B)
    (hm : E.g m = M) (hn : E.g n = M) (au : a < u) (vb : v < b) (ne : m ≠ n)
    (ma : E.graph.Adj m a) (mb' : E.graph.Adj m b)
    (nu : E.graph.Adj n u) (nv : E.graph.Adj n v) : False :=
  lt_asymm (E.nonInvert am l ha hm hu hn ma.symm nu.symm au ne)
    (E.nonInvert mb.symm ((E.h_comm _ _).trans_le r) hv hn hb hm nv.symm mb'.symm vb ne.symm)

/-- lem:Sprime, lines 998–1021. The inequalities below work for either
group order. The only distinctness tests needed beyond strict increase
and adjacency involve the third vertex of each triple. -/
structure Four (P C : E.I) (c : E.V) (p t w : Fin 4 → E.V) : Prop where
  ne : P ≠ C
  bound : E.h C C ≤ 1
  hc : E.g c = C
  hp : ∀ i, E.g (p i) = P
  ht : ∀ i, E.g (t i) = C
  hw : ∀ i, E.g (w i) = C
  pc : ∀ i, E.graph.Adj (p i) c
  tc : ∀ i, E.graph.Adj (t i) c
  pt : ∀ i, E.graph.Adj (p i) (t i)
  pw : ∀ i, E.graph.Adj (p i) (w i)
  tw : ∀ i, E.graph.Adj (t i) (w i)
  wc : ∀ i, w i ≠ c
  wt : ∀ i j, w i ≠ t j
  mp : StrictMono p
  mt : StrictMono t

variable {E} {p t w : Fin 4 → E.V}
namespace Four
variable (D : E.Four P C c p t w)
include D

theorem left (side : ∀ i, t i < c) {j k : Fin 4} (jk : j < k) (l : k < 3) :
    w k < t j :=
  pushLeft (E.of_height D.bound) (E.blockAdj (D.tc j) (D.ht _) D.hc)
    (E.blockAdj (D.tc 3) (D.ht _) D.hc) (E.blockAdj (D.tw k) (D.ht _) (D.hw _))
    (D.mt jk) (D.mt l) (side 3) (D.wt _ _) (D.wc _)

theorem right (side : ∀ i, c < t i) {j k : Fin 4} (kj : k < j) (l : 0 < k) :
    t j < w k :=
  @pushLeft _ (LinearOrder.swap _ E.order) (E.block C C) (t j) (t k) c (t 0)
    (fun _ h => E.of_height D.bound (reflect_has.mp h)) (w k)
    (E.blockAdj (D.tc j) (D.ht _) D.hc) (E.blockAdj (D.tc 0) (D.ht _) D.hc)
    (E.blockAdj (D.tw k) (D.ht _) (D.hw _)) (D.mt kj) (D.mt l)
    (side 0) (D.wt _ _) (D.wc _)
end Four

/-- lem:Sprime, lines 997–1021. Join the four triples to the common vertex c. -/
theorem lemSprime (D : E.Four P C c p t w) (same : (∀ i, t i < c) ∨ (∀ i, c < t i)) :
    3 ≤ E.h P C := by
  apply Has.le_height _ (E.bound P C)
  rcases same with h|h
  · exact Groups.inversion₃ E.consecutive D.ne (D.hp 0) D.hc (D.hp 1) (D.ht 1)
      (D.hp 2) (D.hw 2) (D.pc _) (D.pt _) (D.pw _) (D.mp (by decide)) (D.mp (by decide))
      (D.left h (by decide) (by decide)) (h 1)
  exact Groups.inversion₃ E.consecutive D.ne (D.hp 1) (D.hw 1) (D.hp 2) (D.ht 2)
    (D.hp 3) D.hc (D.pw _) (D.pt _) (D.pc _) (D.mp (by decide)) (D.mp (by decide))
    (h 2) (D.right h (by decide) (by decide))
end OrderedExpansion
end Five

/-! ## Infinite families of paired edges (lines 1023–1031, 1097–1103, 1263–1275) -/
namespace Five
open Forest
namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {a b : E.V}

/-- Lines 1023–1031. Retain the actual index of each paired edge and
name its two ends independently of the order of their births. -/
structure Batch (F : E.forest.Fan a b) (X Y : E.I) where
  S : Set ℕ
  inf : S.Infinite
  p : ℕ → ℕ
  q : ℕ → ℕ
  pair : ∀ i, (p i = 2*i ∧ q i = 2*i+1) ∨ (p i = 2*i+1 ∧ q i = 2*i)
  gp : ∀ i ∈ S, E.g (F.h (p i)) = X
  gq : ∀ i ∈ S, E.g (F.h (q i)) = Y

/-- Lines 1097–1103. The groups joined to the first base vertex are
finite, even when the base class is not known to be maximal. -/
theorem batch (F : E.forest.Fan a b) : ∃ X Y, Nonempty (E.Batch F X Y) := by
  have fin := (E.lemNine (E.g a)).1
  obtain ⟨X,_,t⟩ := infiniteFibre (Set.infinite_univ (α := ℕ)) fin (fun i => E.g (F.h (2*i)))
    (fun i _ => E.edge (F.common _).1 rfl rfl)
  obtain ⟨Y,_,u⟩ := infiniteFibre t fin (fun i => E.g (F.h (2*i+1)))
    (fun i _ => E.edge (F.common _).1 rfl rfl)
  exact ⟨X,Y,⟨⟨_,u,_,_,fun _ => .inl ⟨rfl,rfl⟩,fun _ m => m.1.2,fun _ m => m.2⟩⟩⟩

namespace Batch
variable {E} {F : E.forest.Fan a b} {A B X Y : E.I} (D : E.Batch F X Y)
abbrev s (i : ℕ) := F.h (D.p i)
abbrev t (i : ℕ) := F.h (D.q i)

def exchange : E.Batch F Y X :=
  ⟨D.S,D.inf,D.q,D.p,fun i => (D.pair i).symm.imp And.symm And.symm,D.gq,D.gp⟩

def swap : E.Batch F.swap Y X :=
  ⟨D.S,D.inf,D.q,D.p,D.exchange.pair,fun i h => by rw [F.swap_h]; exact D.gq i h,
    fun i h => by rw [F.swap_h]; exact D.gp i h⟩

def reflect : E.reflect.Batch F.swap Y X :=
  ⟨D.S,D.inf,D.q,D.p,D.swap.pair,D.swap.gp,D.swap.gq⟩

def restrict {S : Set ℕ} (h : S.Infinite) (sub : S ⊆ D.S) : E.Batch F X Y :=
  {D with S := S, inf := h, gp := fun i m => D.gp i (sub m),gq := fun i m => D.gq i (sub m)}

theorem dis {i j} (n : i ≠ j) :
    D.s i ≠ D.s j ∧ D.s i ≠ D.t j ∧ D.t i ≠ D.s j ∧ D.t i ≠ D.t j := by
  have := D.pair i
  have := D.pair j
  simp only [s,t,Ne,F.injective.eq_iff]
  omega

theorem si : Function.Injective D.s := fun _ _ e => Classical.byContradiction (fun n => (D.dis n).1 e)
theorem ti : Function.Injective D.t := D.exchange.si
theorem st (i) : E.graph.Adj (D.s i) (D.t i) := by
  unfold s t
  rcases D.pair i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact F.consecutive _
  exact (F.consecutive _).symm

theorem as' (i) : E.graph.Adj a (D.s i) := (F.common _).1
theorem at' (i) : E.graph.Adj a (D.t i) := (F.common _).1
theorem bs (i) : E.graph.Adj b (D.s i) := (F.common _).2
theorem bt (i) : E.graph.Adj b (D.t i) := (F.common _).2

include D
theorem many : (F.groupHeads E.groups X).Infinite :=
  (D.inf.image D.si.injOn).mono (by rintro _ ⟨i,m,rfl⟩; exact ⟨⟨_,rfl⟩,D.gp i m⟩)

theorem pos : E.pos X Y := by
  obtain ⟨i,m⟩ := D.inf.nonempty
  exact E.edge (D.st i) (D.gp i m) (D.gq i m)

theorem sample (n : ℕ) :
    ∃ f : Fin n → ℕ, (∀ i, f i ∈ D.S) ∧ Function.Injective f :=
  (sortedSample D.inf id Function.injective_id.injOn n).imp (fun _ h => ⟨h.1,h.2.injective⟩)

theorem noBase (ha : E.g a = X) (eq : Y = X) : False := by
  subst Y
  obtain ⟨f,m,r⟩ := D.sample 4
  have := E.fanEdgesA ha (D.s ∘ f) (D.t ∘ f) (fun _ _ n => D.dis (r.ne n))
    (fun i => ⟨D.gp _ (m i),D.gq _ (m i)⟩) (fun _ => D.st _) (fun _ => ⟨D.as' _,D.at' _⟩)
  exact (by decide : ¬ 2 ≤ 1) (this.trans (E.internalOne _))

theorem double (ha : E.g a = X) (ne : X ≠ Y) : 2 ≤ E.h X Y := by
  obtain ⟨f,m,r⟩ := D.sample 3
  exact E.fanEdgesB ha ne (D.s ∘ f) (D.t ∘ f) (D.ti.comp r)
    (fun i => ⟨D.gp _ (m i),D.gq _ (m i)⟩) (fun _ => D.st _)
    (fun _ => ⟨(D.as' _).ne,D.at' _⟩)

theorem location (ha : E.g a = A) (hb : E.g b = B) (ab : A < B) (m : E.Max A B) :
    X = A ∨ X = B ∨ E.Mid A B X := by
  obtain ⟨i,h⟩ := D.inf.nonempty
  rw [← D.gp i h]
  exact E.maximality ab m ha hb F.edge (D.as' i) (D.bs i)

end Batch
end OrderedExpansion
end Five

/-! ## Extremal edges of three-rainbows (lines 1031–1055, 1116–1122) -/
namespace Five
open QueueProof
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {a b c d e f u v : V}

/-- Lines 1034–1036. The other two edges are listed outer first. -/
def Extreme (G : SimpleGraph V) (a b : V) :=
  G.Adj a b ∧ ∃ c d e f, G.Adj c d ∧ G.Adj e f ∧ Nests (· < ·) c d e f ∧
    (Nests (· < ·) a b c d ∨ Nests (· < ·) e f a b)

theorem Extreme.three (h : Extreme G a b) : Has G (· < ·) 3 := by
  obtain ⟨ab,c,d,e,f,cd,ef,n,l|l⟩ := h
  · exact threeBow ab cd ef l.1 n.1 n.2.1 n.2.2 l.2.2
  exact threeBow cd ef ab n.1 l.1 l.2.1 l.2.2 n.2.2

/-- Lines 1050–1054, 1116–1122. Count the four explicitly given edges
by strict rank inequalities. -/
theorem fourRanks (bound : Bounded G (· < ·) 4)
    (ab : G.Adj a b) (cd : G.Adj c d) (ef : G.Adj e f) (uv : G.Adj u v)
    (n : Nests (· < ·) a b c d) (m : Nests (· < ·) c d e f)
    (l : Nests (· < ·) e f u v) : 4 ≤ height G (· < ·) := by
  have := rank_pos bound uv l.2.1
  have := rank_strict bound ef l
  have := rank_strict bound cd m
  have := rank_strict bound ab n
  have := rank_le bound a b
  omega

theorem middleFour (bound : Bounded G (· < ·) 4) (h : Extreme G c d)
    (ab : G.Adj a b) (ef : G.Adj e f) (n : Nests (· < ·) a b c d)
    (m : Nests (· < ·) c d e f) : 4 ≤ height G (· < ·) := by
  obtain ⟨cd,u,v,x,y,uv,xy,z,p|p⟩ := h
  · exact fourRanks bound ab cd uv xy n p z
  exact fourRanks bound uv xy cd ef z p m

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {A B : E.I} {x y : E.V} {s t w : Fin 4 → E.V}

/-- Lines 1044–1055. The two orientations are displayed separately.
Reversing both groups exchanges the two extremal conclusions. -/
theorem squareFour (D : E.Four A B y s t w) (ab : A < B) (hx : E.g x = A)
    (xy : E.graph.Adj x y) (xw : ∀ i, E.graph.Adj x (w i)) (mw : StrictMono w)
    (xs : (∀ i, x < s i) ∨ ∀ i, s i < x) (ty : (∀ i, t i < y) ∨ ∀ i, y < t i) :
    4 ≤ E.h A B ∨ Extreme (E.block A B) x y := by
  have base := E.blockAdj xy hx D.hc
  have st (i) := E.blockAdj (D.pt i) (D.hp _) (D.ht _)
  have sw (i) := E.blockAdj (D.pw i) (D.hp _) (D.hw _)
  have sy (i) := E.blockAdj (D.pc i) (D.hp _) D.hc
  have aw (i) := E.blockAdj (xw i) hx (D.hw _)
  rcases ty with l|l <;> rcases xs with h|h
  · exact .inr ⟨base,_,_,_,_,st 0,sw 1,
      ⟨D.mp (by decide),E.before (D.hp _) (D.hw _) ab,D.left l (by decide) (by decide)⟩,
      .inl ⟨h _,E.before (D.hp _) (D.ht _) ab,l _⟩⟩
  · exact .inl (fourRanks (E.bound A B) (sy 0) (st 1) (sw 2) (aw 0)
      ⟨D.mp (by decide),E.before (D.hp _) (D.ht _) ab,l _⟩
      ⟨D.mp (by decide),E.before (D.hp _) (D.hw _) ab,D.left l (by decide) (by decide)⟩
      ⟨h _,E.before hx (D.hw _) ab,mw (by decide)⟩)
  · exact .inl (fourRanks (E.bound A B) (aw 3) (sw 1) (st 2) (sy 3)
      ⟨h _,E.before (D.hp _) (D.hw _) ab,mw (by decide)⟩
      ⟨D.mp (by decide),E.before (D.hp _) (D.ht _) ab,D.right l (by decide) (by decide)⟩
      ⟨D.mp (by decide),E.before (D.hp _) D.hc ab,l _⟩)
  exact .inr ⟨base,_,_,_,_,sw 2,st 3,
    ⟨D.mp (by decide),E.before (D.hp _) (D.ht _) ab,D.right l (by decide) (by decide)⟩,
    .inr ⟨h _,E.before hx D.hc ab,l _⟩⟩
end OrderedExpansion
end Five

/-! ## Square triples (lem:S, lines 1023–1055) -/
namespace Five
variable {V : Type} [LinearOrder V] {R : Set ℕ}

theorem oneSide (h : R.Infinite) (v : ℕ → V) (a : V) (ne : ∀ i ∈ R, a ≠ v i) :
    ∃ S ⊆ R, S.Infinite ∧ ((∀ i ∈ S, a < v i) ∨ ∀ i ∈ S, v i < a) := by
  rcases infiniteChoice h (fun i => a < v i) with t|t
  · exact ⟨_,fun _ m => m.1,t,.inl (fun _ m => m.2)⟩
  exact ⟨_,fun _ m => m.1,t,.inr (fun i m => lt_of_le_of_ne (le_of_not_gt m.2)
    (ne i m.1).symm)⟩

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {X Y : E.I}

/-- Lines 1039–1043. Synchronize two endpoint orders without any
assumption on which of their two groups precedes the other. -/
theorem syncPair (h : R.Infinite) (p q : ℕ → E.V) (pi : Function.Injective p)
    (qi : Function.Injective q) (ne : X ≠ Y) (gp : ∀ i ∈ R, E.g (p i) = X)
    (gq : ∀ i ∈ R, E.g (q i) = Y) (e : ∀ i, E.graph.Adj (p i) (q i)) :
    ∃ S ⊆ R, S.Infinite ∧ ∀ i ∈ S, ∀ j ∈ S, p i < p j ↔ q i < q j := by
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨S,u,t,_,_,m⟩ := selectionB (E.bound X Y) h p q pi.injOn qi.injOn
      (fun i v => ⟨E.blockAdj (e i) (gp i v) (gq i v),E.before (gp i v) (gq i v) l⟩)
    exact ⟨S,u,t,m⟩
  obtain ⟨S,u,t,_,_,m⟩ := selectionB (E.bound Y X) h q p qi.injOn pi.injOn
    (fun i v => ⟨E.blockAdj (e i).symm (gq i v) (gp i v),E.before (gq i v) (gp i v) l⟩)
  exact ⟨S,u,t,fun i p j q => (m i p j q).symm⟩

namespace Batch
variable {a b : E.V} {F : E.forest.Fan a b} (D : E.Batch F X Y)

/-- Line 1025. The extra vertex uses the side at a regardless of the
birth order of the two heads. -/
abbrev w (F : E.forest.Fan a b) (i : ℕ) := (F.branch (2*i) false).h 0

theorem wi : Function.Injective (w (E := E) F) := by
  intro i j h
  have := (F.branch_inj h).1
  omega

theorem aw (i) : E.graph.Adj a (w (E := E) F i) := ((F.branch _ false).common _).1

theorem sw (i) : E.graph.Adj (D.s i) (w (E := E) F i) := by
  unfold s
  rcases D.pair i with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
  · exact ((F.branch _ false).common _).2
  exact F.branch_first _ false

theorem tw (i) : E.graph.Adj (D.t i) (w (E := E) F i) := D.exchange.sw i

/-- lem:S, lines 1031–1055. Sample after both rank selections and
after making the side of each base vertex constant. -/
theorem lemS (ha : E.g a = X) (hb : E.g b = Y) (l : X < Y) (bb : E.h Y Y ≤ 1)
    (g : ∀ i ∈ D.S, E.g (w (E := E) F i) = Y) :
    4 ≤ E.h X Y ∨ Extreme (E.block X Y) a b := by
  let z := w (E := E) F
  obtain ⟨S,u,h,m⟩ := syncPair D.inf D.s D.t D.si D.ti l.ne D.gp D.gq D.st
  obtain ⟨T,v,k,n⟩ := syncPair h D.s z D.si wi l.ne
    (fun i j => D.gp i (u j)) (fun i j => g i (u j)) D.sw
  obtain ⟨A,r,p,x⟩ := oneSide k D.s a (fun _ _ => (D.as' _).ne)
  obtain ⟨B,s,q,y⟩ := oneSide p D.t b (fun _ _ => (D.bt _).ne)
  obtain ⟨f,d,t⟩ := sortedSample q D.s D.si.injOn 4
  have mt : StrictMono (D.t ∘ f) :=
    fun i j lt => (m _ (v (r (s (d i)))) _ (v (r (s (d j))))).mp (t lt)
  have mw : StrictMono (z ∘ f) :=
    fun i j lt => (n _ (r (s (d i))) _ (r (s (d j)))).mp (t lt)
  have mem (i) := u (v (r (s (d i))))
  have four : E.Four X Y b (D.s ∘ f) (D.t ∘ f) (z ∘ f) :=
    ⟨l.ne,bb,hb,fun _ => D.gp _ (mem _),fun _ => D.gq _ (mem _),fun _ => g _ (mem _),
      fun _ => (D.bs _).symm,fun _ => (D.bt _).symm,fun _ => D.st _,fun _ => D.sw _,
      fun _ => D.tw _,fun _ => (F.end_ne_branch true _ _ _).symm,
      fun _ _ => (F.notHead _ _ _ _).symm,t,mt⟩
  exact squareFour four l ha F.edge (fun _ => aw _) mw
    (x.imp (fun h i => h _ (s (d i))) (fun h i => h _ (s (d i))))
    (y.symm.imp (fun h i => h _ (d i)) (fun h i => h _ (d i)))
end Batch
end OrderedExpansion
end Five
