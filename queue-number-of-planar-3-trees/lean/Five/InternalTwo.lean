import Five.Isolation

/-! ## Thinning families of fan edges (lines 883–887 and 928–934) -/
namespace Five
variable {V α : Type} [LinearOrder V] {G : SimpleGraph V} {k : ℕ}

/-- lem:selection(b), lines 725–735, with a finite auxiliary colour.
The two maps permit a fixed orientation of the selected pairs. -/
theorem orderedPairs (bound : Bounded G (· < ·) k)
    (h : ℕ → V) (inj : Function.Injective h) (a b : ℕ → ℕ)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (adj : ∀ i, G.Adj (h (a i)) (h (b i)))
    (color : ℕ → ℕ → ℕ → α) (D : Set α) (fin : D.Finite)
    (mem : ∀ i p q, ((p = a i ∧ q = b i) ∨ (p = b i ∧ q = a i)) → color i p q ∈ D)
    (n : ℕ) :
    ∃ f p q : Fin n → ℕ, Function.Injective f ∧ StrictMono (h ∘ p) ∧ StrictMono (h ∘ q) ∧
      (∀ i, h (p i) < h (q i)) ∧
      (∀ i, (p i = a (f i) ∧ q i = b (f i)) ∨ (p i = b (f i) ∧ q i = a (f i))) ∧
      ∀ i j, color (f i) (p i) (q i) = color (f j) (p j) (q j) := by
  have orient : ∃ S : Set ℕ, S.Infinite ∧ ∃ u v : ℕ → ℕ, Function.Injective u ∧
      Function.Injective v ∧ (∀ i ∈ S, G.Adj (h (u i)) (h (v i)) ∧ h (u i) < h (v i)) ∧
      ∀ i, (u i = a i ∧ v i = b i) ∨ (u i = b i ∧ v i = a i) := by
    rcases infiniteChoice (Set.infinite_univ (α := ℕ)) (fun i => h (a i) < h (b i)) with t|t
    · exact ⟨_,t,a,b,ai,bi,fun i m => ⟨adj i,m.2⟩,fun i => .inl ⟨rfl,rfl⟩⟩
    exact ⟨_,t,b,a,bi,ai,fun i m => ⟨(adj i).symm,
      lt_of_le_of_ne (le_of_not_gt m.2) (adj i).ne.symm⟩,fun i => .inr ⟨rfl,rfl⟩⟩
  obtain ⟨S,s,u,v,ui,vi,edges,pair⟩ := orient
  obtain ⟨c,_,t⟩ := infiniteFibre s fin (fun i => color i (u i) (v i))
    (fun i _ => mem _ _ _ (pair i))
  obtain ⟨T,sub,l,_,_,inc⟩ := selectionB bound t (h ∘ u) (h ∘ v)
    (inj.comp ui).injOn (inj.comp vi).injOn (fun i m => edges i m.1)
  obtain ⟨f,z,m⟩ := sortedSample l (h ∘ u) (inj.comp ui).injOn n
  exact ⟨f,u ∘ f,v ∘ f,fun _ _ e => m.injective (congrArg (h ∘ u) e),m,
    fun i j e => (inc _ (z i) _ (z j)).mp (m e),fun i => (edges _ (sub (z i)).1).2,
    fun _ => pair _,fun i j => (sub (z i)).2.trans (sub (z j)).2.symm⟩

end Five

/-! ## Internal paired edges in lem:rich (lines 880–896) -/
namespace Five
open QueueProof
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {a b c d : V}

def region (a b z : V) := (decide (z < a),decide (b < z))

/-- Lines 882–895. For a straddling pair, the neighbouring indices rule
out the two gaps. All other positions give a direct three-rainbow. -/
theorem richPairs (outer : G.Adj c d) (inner : G.Adj a b) (nest : Nests (· < ·) c d a b)
    (s t : Fin 3 → V) (ms : StrictMono s) (mt : StrictMono t)
    (e : ∀ i, G.Adj (s i) (t i)) (l : ∀ i, s i < t i)
    (sa : ∀ i, G.Adj (s i) a) (sb : ∀ i, G.Adj (s i) b)
    (ta : ∀ i, G.Adj (t i) a) (tb : ∀ i, G.Adj (t i) b)
    (fresh : s 1 ≠ c ∧ t 1 ≠ d)
    (same : ∀ i j, (region a b (s i),region a b (t i)) =
      (region a b (s j),region a b (t j))) : Has G (· < ·) 3 := by
  obtain ⟨ca,ab,bd⟩ := nest
  simp only [region,Prod.mk.injEq,decide_eq_decide] at same
  have s01 := ms (show 0 < (1 : Fin 3) by decide)
  have s12 := ms (show 1 < (2 : Fin 3) by decide)
  have t01 := mt (show 0 < (1 : Fin 3) by decide)
  have t12 := mt (show 1 < (2 : Fin 3) by decide)
  rcases lt_or_gt_of_ne (ta 2).ne with left|at'
  · exact threeBow (sb 0) (sa 1) (e 2) s01 s12 (l 2) left ab
  rcases lt_or_gt_of_ne (sb 0).ne.symm with right|sb'
  · exact threeBow (ta 2).symm (tb 1).symm (e 0) ab right (l 0) t01 t12
  have at0 := lt_of_le_of_ne (le_of_not_gt (fun h =>
    (not_lt_of_ge at'.le) ((same 0 2).2.1.mp h))) (ta 0).ne.symm
  rcases lt_or_gt_of_ne (sa 1).ne with sla|als
  · rcases lt_or_gt_of_ne (tb 1).ne with tlb|blt
    · exact threeBow (sb 0) (e 1) (ta 0).symm s01 sla at0 t01 tlb
    rcases lt_or_gt_of_ne fresh.1 with sc|cs
    · rcases lt_or_gt_of_ne fresh.2 with td|dt
      · exact threeBow outer (ta 1).symm (tb 0).symm ca ab
          ((same 1 0).2.2.mp blt) t01 td
      exact threeBow (e 1) outer inner sc ca ab bd dt
    exact threeBow outer (sb 1) (sa 2) cs s12 ((same 1 2).1.1.mp sla) ab bd
  rcases lt_or_gt_of_ne (tb 1).ne with tlb|blt
  · exact threeBow outer inner (e 1) ca als (l 1) tlb bd
  have sb2 := lt_of_le_of_ne (le_of_not_gt (fun h =>
    (not_lt_of_ge sb'.le) ((same 2 0).1.2.mp h))) (sb 2).ne
  exact threeBow (ta 2).symm (e 1) (sb 2) als s12 sb2 blt t12

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A : E.I} {a b c d : E.V}

/-- Lines 881–895. Even a tail entirely in A is impossible. -/
theorem richExit (F : E.forest.Fan a b) (outer : (E.block A A).Adj c d)
    (nest : Nests (· < ·) c d a b) (ha : E.g a = A) (hb : E.g b = A)
    (fresh : ∀ i, F.h i ≠ c ∧ F.h i ≠ d) :
    {z | z ∈ Set.range F.h ∧ E.g z ≠ A}.Infinite := by
  intro fin
  obtain ⟨n,o⟩ := F.fresh fin
  let D := F.tail n
  have g (i) : E.g (D.h i) = A := by
    by_contra h
    apply o i
    exact ⟨⟨_,(F.tail_h n i).symm⟩,h⟩
  have edge (i) : (E.block A A).Adj (D.h (2*i)) (D.h (2*i+1)) :=
    ⟨D.consecutive _,.inl ⟨g _,g _⟩⟩
  obtain ⟨f,p,q,_,mp,mq,l,r,same⟩ := orderedPairs (E.internal A) D.h D.injective
    (fun i => 2*i) (fun i => 2*i+1) (fun _ _ h => by dsimp at h; omega) (fun _ _ h => by dsimp at h; omega) edge
    (fun _ i j => (region a b (D.h i),region a b (D.h j))) _ Set.finite_univ
    (fun _ _ _ _ => Set.mem_univ _) 3
  have e (i) : (E.block A A).Adj (D.h (p i)) (D.h (q i)) := by
    rcases r i with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
    · exact edge _
    exact (edge _).symm
  have fa (i) : (E.block A A).Adj (D.h i) a := ⟨(D.common i).1.symm,.inl ⟨g _,ha⟩⟩
  have fb (i) : (E.block A A).Adj (D.h i) b := ⟨(D.common i).2.symm,.inl ⟨g _,hb⟩⟩
  have fr (i) : D.h i ≠ c ∧ D.h i ≠ d := by unfold D; rw [F.tail_h]; exact fresh _
  exact (by decide : ¬ 3 ≤ 2) (E.of_height (E.internalTwo A)
    (richPairs outer ⟨F.edge,.inl ⟨ha,hb⟩⟩ nest _ _ mp mq e l (fun _ => fa _) (fun _ => fb _)
      (fun _ => fa _) (fun _ => fb _) ⟨(fr _).1,(fr _).2⟩ same))
end OrderedExpansion
end Five

/-! ## Finding a second group of heads (lem:rich, lines 871–906) -/
namespace Five
open QueueProof
variable {V : Type} [LinearOrder V]

/-- Lines 874–876. Two witnesses on each side in the vertex order. -/
def Central (S : Set V) (y : V) : Prop :=
  y ∈ S ∧ ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ l ∈ S, i < j ∧ j < y ∧ y < k ∧ k < l

theorem centralExists {S : Set V} (h : S.Infinite) : ∃ y, Central S y := by
  obtain ⟨f,hf,m⟩ := sortedSample h id (Function.injective_id.injOn) 5
  exact ⟨f 2,hf _,f 0,hf _,f 1,hf _,f 3,hf _,f 4,hf _,m (by decide),m (by decide),
    m (by decide),m (by decide)⟩

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B : E.I} {a b c d : E.V}

/-- Lines 897–898. Cross and internal heights use the same four slots. -/
theorem crossCap (ne : A ≠ B) (p : E.pos A B) (q : E.pos A A) :
    E.h A B + E.h A A ≤ 4 := by
  have := E.h_le_w q
  rcases lt_or_gt_of_ne ne with l|l
  · exact le_trans (Nat.add_le_add_left this _) ((E.nestL p q le_rfl l).trans (E.w_le p))
  rw [E.h_comm A B]
  exact le_trans (Nat.add_le_add_left this _) ((E.nestR p.swap q l le_rfl).trans (E.w_le p.swap))

theorem headsAdj (F : E.forest.Fan a b) {v} (h : v ∈ F.groupHeads E.groups B) :
    E.graph.Adj v a ∧ E.graph.Adj v b := by
  obtain ⟨⟨i,rfl⟩,_⟩ := h
  exact ⟨(F.common i).1.symm,(F.common i).2.symm⟩

theorem headsTwo (F : E.forest.Fan a b) (ha : E.g a = A) (hb : E.g b = A)
    (ne : B ≠ A) (inf : (F.groupHeads E.groups B).Infinite) : 2 ≤ E.h B A := by
  obtain ⟨x,hx,y,hy,_,_,_,_,_,_,l,u,_,_⟩ := centralExists inf
  have n := (l.trans u).ne.symm
  exact E.escapeTwo ne hx.2 hy.2 ha hb n F.edge.ne (E.headsAdj F hx).1 (E.headsAdj F hx).2
    (E.headsAdj F hy).1 (E.headsAdj F hy).2

/-- Lines 900–905. Inversion witnesses work in either group order. -/
theorem onlyEnds (F : E.forest.Fan a b) (ha : E.g a = A) (hb : E.g b = A) (ab : a < b)
    (ne : B ≠ A) (bound : E.h B A ≤ 2) {y z}
    (cy : Central (F.groupHeads E.groups B) y) (hz : E.g z = A) (yz : E.graph.Adj y z) :
    z = a ∨ z = b := by
  obtain ⟨hy,i,hi,j,hj,k,hk,l,hl,ij,jy,yk,kl⟩ := cy
  by_contra! n
  apply (by decide : ¬ 3 ≤ 2)
  apply E.of_height bound
  rcases lt_or_gt_of_ne n.1 with za|az
  · exact Groups.inversion₃ E.consecutive ne hi.2 hb hj.2 ha hy.2 hz
      (E.headsAdj F hi).2 (E.headsAdj F hj).1 yz ij jy za ab
  rcases lt_or_gt_of_ne n.2 with zb|bz
  · exact Groups.inversion₃ E.consecutive ne hi.2 hb hy.2 hz hk.2 ha
      (E.headsAdj F hi).2 yz (E.headsAdj F hk).1 (ij.trans jy) yk az zb
  exact Groups.inversion₃ E.consecutive ne hy.2 hz hk.2 hb hl.2 ha
    yz (E.headsAdj F hk).2 (E.headsAdj F hl).1 yk kl ab bz

/-- lem:rich, lines 871–906. The witness is a group with infinitely many
heads, and the exclusion applies to every central head in that group. -/
theorem rich (F : E.forest.Fan a b) (outer : (E.block A A).Adj c d)
    (nest : Nests (· < ·) c d a b) (ha : E.g a = A) (hb : E.g b = A)
    (hu : E.h A A = 2) (fresh : ∀ i, F.h i ≠ c ∧ F.h i ≠ d) :
    ∃ B, B ≠ A ∧ (F.groupHeads E.groups B).Infinite ∧ E.h A B = 2 ∧
      ∀ y, Central (F.groupHeads E.groups B) y → ∀ z, E.g z = A → E.graph.Adj y z →
        z = a ∨ z = b := by
  obtain ⟨B,_,s⟩ := infiniteFibre (E.richExit F outer nest ha hb fresh) (E.lemNine A).1 E.g (by
    rintro _ ⟨⟨i,rfl⟩,_⟩
    exact E.edge (F.common i).1 ha rfl)
  obtain ⟨z,⟨_,ne⟩,e⟩ := s.nonempty
  have n : B ≠ A := fun h => ne (e.trans h)
  have inf : (F.groupHeads E.groups B).Infinite := s.mono (fun _ h => ⟨h.1.1,h.2⟩)
  have low := E.headsTwo F ha hb n inf
  have eq := E.h_comm A B
  have := E.crossCap n.symm (E.pos_iff.mpr (by omega)) (E.pos_iff.mpr (by omega))
  exact ⟨B,n,inf,by omega,fun _ cy _ => E.onlyEnds F ha hb nest.2.1 n (by omega) cy⟩

end OrderedExpansion
end Five

namespace Five.Shortcuts
attribute [local instance] OrderedExpansion.order OrderedExpansion.groupOrder
variable (E : OrderedExpansion) {A : E.I} {a b c d : E.V}

/-- lem:rich, lines 871–906. A two-rainbow already forces height two
at this stage. Pass to a tail to remove freshness as a hypothesis. -/
theorem rich (F : E.forest.Fan a b) (outer : (E.block A A).Adj c d)
    (nest : QueueProof.Nests (· < ·) c d a b) (ha : E.g a = A) (hb : E.g b = A) :
    ∃ B, B ≠ A ∧ (F.groupHeads E.groups B).Infinite ∧ E.h A B = 2 ∧
      ∀ y, Central (F.groupHeads E.groups B) y → ∀ z, E.g z = A → E.graph.Adj y z →
        z = a ∨ z = b := by
  have l := (twoBow outer ⟨F.edge,.inl ⟨ha,hb⟩⟩ nest.1 nest.2.1 nest.2.2).le_height (E.bound A A)
  obtain ⟨n,o⟩ := F.fresh ((Set.finite_singleton d).insert c)
  obtain ⟨B,ne,h,u,_⟩ := E.rich (F.tail n) outer nest ha hb (le_antisymm (E.internalTwo _) l)
    (fun i => ⟨fun e => o i (.inl e),fun e => o i (.inr e)⟩)
  refine ⟨B,ne,h.mono ?_,u,fun _ m _ => E.onlyEnds F ha hb nest.2.1 ne
    (by rw [E.h_comm,u]) m⟩
  rintro _ ⟨⟨i,rfl⟩,g⟩
  exact ⟨⟨_,(F.tail_h n i).symm⟩,g⟩

end Five.Shortcuts

/-! ## A second group of height two (lem:no-internal-two, lines 915–927) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {A B C P S : E.I} {x y : E.V}

/-- Lines 921–927 and 958–960. One direction from an internal double
class is exhausted by another double class. -/
theorem onlyRight (aa : E.h A A = 2) (ab : A < B) (h : E.h A B = 2)
    (ac : A < C) (p : E.pos A C) : C = B := by
  have q : E.pos A A := E.pos_iff.mpr (by omega)
  have r : E.pos A B := E.pos_iff.mpr (by omega)
  have := E.pos_iff.mp p
  have := E.h_le_w q
  rcases lt_trichotomy C B with l|e|l
  · have := E.nestL r p ac.le l
    have := E.nestL p q le_rfl ac
    have := E.w_le r
    omega
  · exact e
  have := E.nestL p r ab.le l
  have := E.nestL r q le_rfl ab
  have := E.w_le p
  omega

theorem onlyLeft (aa : E.h A A = 2) (ab : B < A) (h : E.h A B = 2)
    (ac : C < A) (p : E.pos A C) : C = B :=
  E.reflect.onlyRight ((E.h_reflect _ _).trans aa) ab ((E.h_reflect _ _).trans h) ac p

/-- Lines 917–926. The fan g is fixed. Fresh neighbours of y cannot
return to P. This also applies to the later side fans. -/
structure Second (P S : E.I) (x y : E.V) (G : E.forest.Fan x y) : Prop where
  hx : E.g x = P
  hy : E.g y = S
  ps : P < S
  ss : E.h S S = 2
  cross : E.h P S = 2
  heads : ∀ i, E.g (G.h i) = S
  late : ∀ z, E.graph.Adj y z → E.forest.birth y < E.forest.birth z → E.g z ≠ P

theorem second (G : E.forest.Fan x y) (hx : E.g x = P) (hy : E.g y = S)
    (ps : P < S) (pp : E.h P P = 2) (cross : E.h P S = 2)
    (late : ∀ z, E.graph.Adj y z → E.forest.birth y < E.forest.birth z → E.g z ≠ P) :
    E.Second P S x y G := by
  have p := E.edge G.edge hx hy
  have q : E.pos P P := E.pos_iff.mpr (by omega)
  have := E.nestL p q le_rfl ps
  have := E.h_le_w q
  have := E.w_le p
  have m := E.fullMax p ps.ne (by omega)
  have heads (i) : E.g (G.h i) = S := by
    obtain ⟨a,b⟩ := G.common i
    rcases E.maximality ps m hx hy G.edge a b with e|e|mid
    · exact (late _ b (G.old_right i) e).elim
    · exact e
    exact E.onlyRight pp ps cross mid.1 (E.edge a hx rfl)
  have two := E.fourPaired G.swap hy 0 (fun i _ => by rw [G.swap_h]; exact heads i)
  exact ⟨hx,hy,ps,le_antisymm (E.internalTwo S) two,cross,heads,late⟩

variable {E} {G : E.forest.Fan x y}

theorem Second.right (H : E.Second P S x y G) {z : E.V}
    (e : E.graph.Adj y z) (l : E.forest.birth y < E.forest.birth z)
    (ne : E.g z ≠ S) : S < E.g z := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (H.late z e l (E.onlyLeft H.ss H.ps ((E.h_comm _ _).trans H.cross)
      lt (E.edge e H.hy rfl))).elim
  exact lt

end Five.OrderedExpansion

/-! ## Three consecutive side faces (lem:no-internal-two, lines 928–935) -/
namespace Five.Forest.Fan
variable {V : Type} {L : SimpleGraph V} {T : Forest L} {x y : V} (G : T.Fan x y)

/-- Lines 928–932. The middle face gives m, the outer two give the fans
at the separate ends. Indices 3i and 3i+1 name the two heads. -/
def m (n : ℕ) := T.head (G.sideY (3*n+1))
def triangle (n : ℕ) := T.child (G.sideY (3*n+1)) G.j

def AtPair (n r : ℕ) := r = 3*n ∨ r = 3*n+1

theorem ym (n) : L.Adj y (G.m n) := T.touch (G.sideY_corners (3*n)).1
theorem later (n) : T.birth y < T.birth (G.m n) := T.older (G.sideY_corners (3*n)).1

theorem m_inj : Function.Injective G.m := by
  intro n k e
  have q : G.h (3*n+1) = G.h (3*k+1) :=
    congrArg T.head (congrArg Prod.fst
      (show (G.face (3*n+1),G.i) = (G.face (3*k+1),G.i) from T.child_inj (T.head_inj e)))
  have := G.injective q
  omega

theorem m_ne (i j) : G.m i ≠ G.h j :=
  fun e => G.side_avoids G.ik (3*i+1) j ⟨_,.refl,e⟩

theorem hm {i j} (h : AtPair i j) : L.Adj (G.h j) (G.m i) := by
  rcases h with rfl|rfl
  · exact T.touch (G.sideY_corners _).2.1
  exact T.touch (G.sideY_corners _).2.2

def InFace (i : ℕ) (v : V) := ∃ j, T.corner (G.triangle i) j = some v

theorem pair_corner {i j} (h : AtPair i j) : G.InFace i (G.h j) := by
  rcases h with rfl|rfl
  · exact ⟨G.k,by rw [triangle,T.replace,if_neg G.jk.symm]; exact (G.sideY_corners _).2.1⟩
  exact ⟨G.i,by rw [triangle,T.replace,if_neg G.ij]; exact (G.sideY_corners _).2.2⟩

theorem m_corner (i) : G.InFace i (G.m i) := ⟨G.j,by simp [triangle,T.replace,m]⟩

def wingIndex (n : ℕ) := if n % 3 = 0 then n else n+1

/-- Lines 929–931. The two available starting faces are indexed by 3i and 3i+2. -/
def wing (n : ℕ) : T.Fan y (G.h n) := by
  by_cases h : n % 3 = 0
  · exact ⟨G.sideY n,(G.common n).2,G.j,G.i,G.k,
      by rw [sideY,T.replace,if_neg G.ij.symm]; exact (G.base _).2,
      by simp [sideY,T.replace,Fan.h],G.ij.symm,G.jk,G.ik⟩
  exact G.branch n true

theorem wing_start (n) : (G.wing n).start = G.sideY (wingIndex n) := by
  unfold wing wingIndex
  split <;> rfl

/-- Lines 931–932. Disjointness includes the base heads themselves. -/
def patch (n : ℕ) := insert (G.h n) (T.descendants (G.sideY (wingIndex n)))

theorem wing_mem (n k) : (G.wing n).h k ∈ G.patch n :=
  .inr (G.wing_start n ▸ (G.wing n).mem k)

theorem patch_disjoint {i j r s} (p : AtPair i r) (q : AtPair j s) (ne : r ≠ s) :
    Disjoint (G.patch r) (G.patch s) := by
  have diff : wingIndex r ≠ wingIndex s := by
    unfold wingIndex
    unfold AtPair at *
    split <;> split <;> omega
  have dis : Disjoint (T.descendants (G.sideY (wingIndex r)))
      (T.descendants (G.sideY (wingIndex s))) :=
    G.side_disjoint G.ik G.ik (fun e => diff (congrArg Prod.fst e))
  rw [Set.disjoint_left]
  rintro z (e|h) (f|g)
  · exact ne (G.injective (e.symm.trans f))
  · exact G.side_avoids G.ik _ _ (e ▸ g)
  · exact G.side_avoids G.ik _ _ (f ▸ h)
  exact Set.disjoint_left.mp dis h g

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

/-! ## Choosing eight triples (lem:no-internal-two, lines 928–944) -/
namespace Five.OrderedExpansion
open Forest.Fan
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {P S : E.I} {x y : E.V} {G : E.forest.Fan x y}

/-- Lines 928–935. Each selected pair is written in vertex order. -/
structure Triples (G : E.forest.Fan x y) where
  f : Fin 8 → ℕ
  p : Fin 8 → ℕ
  q : Fin 8 → ℕ
  inj : Function.Injective f
  mp : StrictMono (G.h ∘ p)
  mq : StrictMono (G.h ∘ q)
  lt : ∀ i, G.h (p i) < G.h (q i)
  pair : ∀ i, (p i = 3*f i ∧ q i = 3*f i+1) ∨ (p i = 3*f i+1 ∧ q i = 3*f i)
  gp : ∀ i j, G.h (p i) < y ↔ G.h (p j) < y
  gq : ∀ i j, G.h (q i) < y ↔ G.h (q j) < y
  gm : ∀ i j, G.m (f i) < y ↔ G.m (f j) < y
  group : ∀ i j, E.g (G.m (f i)) = E.g (G.m (f j))

theorem Second.triples (H : E.Second P S x y G) : Nonempty (Triples (E := E) G) := by
  let color (i p q : ℕ) := (decide (G.h p < y),decide (G.h q < y),
    decide (G.m i < y),E.g (G.m i))
  let D := (Set.univ : Set Bool) ×ˢ ((Set.univ : Set Bool) ×ˢ
    ((Set.univ : Set Bool) ×ˢ {M | E.pos S M}))
  have fin : D.Finite := Set.finite_univ.prod (Set.finite_univ.prod
    (Set.finite_univ.prod (E.lemNine S).1))
  obtain ⟨f,p,q,inj,mp,mq,l,r,u⟩ := orderedPairs (E.internal S) G.h G.injective
    (fun i => 3*i) (fun i => 3*i+1) (fun _ _ h => by dsimp at h; omega)
    (fun _ _ h => by dsimp at h; omega)
    (fun i => ⟨G.consecutive _,.inl ⟨H.heads _,H.heads _⟩⟩)
    color D fin (fun i _ _ _ => ⟨trivial,trivial,trivial,E.edge (G.ym i) H.hy rfl⟩) 8
  simp only [color,Prod.mk.injEq,decide_eq_decide] at u
  exact ⟨⟨f,p,q,inj,mp,mq,l,r,fun i j => (u i j).1,fun i j => (u i j).2.1,
    fun i j => (u i j).2.2.1,fun i j => (u i j).2.2.2⟩⟩

namespace Triples
variable (D : Triples (E := E) G)

theorem pp (i) : AtPair (D.f i) (D.p i) := (D.pair i).imp And.left And.left
theorem qq (i) : AtPair (D.f i) (D.q i) := (D.pair i).symm.imp And.right And.right
theorem pq (i) : E.graph.Adj (G.h (D.p i)) (G.h (D.q i)) := by
  rcases D.pair i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
  · exact G.consecutive _
  exact (G.consecutive _).symm

/-- Lines 940–944. Increasing m gives decreasing S ends q,y,p.
The inversion proof is independent of the order of the two groups. -/
theorem sameGroup (H : E.Second P S x y G) (left : ∀ i, G.h (D.p i) < y)
    (right : ∀ i, y < G.h (D.q i)) (i) : E.g (G.m (D.f i)) = S := by
  by_contra ne
  let T := E.g (G.m (D.f i))
  have g (j) : E.g (G.m (D.f j)) = T := D.group j i
  have two : E.h T S ≤ 2 := by
    have z := E.crossCap (Ne.symm ne) (E.edge (G.ym (D.f i)) H.hy rfl)
      (E.pos_iff.mpr (by rw [H.ss]; decide))
    rw [E.h_comm,H.ss] at z
    exact Nat.le_of_add_le_add_right z
  let a := G.m ∘ D.f
  let R := Finset.univ.image a
  have size : 3 ≤ R.card := by
    unfold R
    rw [Finset.card_image_of_injective _ (G.m_inj.comp D.inj)]
    simp
  let r := R.orderEmbOfCardLe size
  have pre (j) : ∃ k, a k = r j := by
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp (R.orderEmbOfCardLe_mem size j)
    exact ⟨k,e⟩
  choose v w using pre
  have inc : StrictMono (a ∘ v) := by
    intro j k l
    simp only [Function.comp_apply,w]
    exact r.strictMono l
  apply (by decide : ¬ 3 ≤ 2)
  apply E.of_height two
  exact Groups.inversion₃ E.consecutive ne (g (v 0)) (H.heads _) (g (v 1)) H.hy
    (g (v 2)) (H.heads _) (G.hm (D.qq _)).symm (G.ym _).symm
    (G.hm (D.pp _)).symm (inc (by decide)) (inc (by decide)) (left _) (right _)

end Triples
end Five.OrderedExpansion

/-! ## An edge inside six edges (lem:no-internal-two, lines 936–951) -/
namespace Five.OrderedExpansion
open Forest.Fan QueueProof
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {P S : E.I} {x y : E.V} {G : E.forest.Fan x y}

/-- Lines 947–951. Keep the triangle of the inner edge and the indices
of six separate wings. In each comparison only the outer order may vary. -/
structure Six (S : E.I) (G : E.forest.Fan x y) where
  a : E.V
  b : E.V
  ha : E.g a = S
  hb : E.g b = S
  edge : E.graph.Adj a b
  t : ℕ
  u : G.InFace t a
  v : G.InFace t b
  r : Fin 6 → ℕ
  inj : Function.Injective r
  pair : ∀ i, ∃ j, AtPair j (r i)
  nest : ∀ i, Nests (· < ·) y (G.h (r i)) a b ∨ Nests (· < ·) (G.h (r i)) y a b

theorem sixOf {a b : E.V} {t : ℕ} (ha : E.g a = S) (hb : E.g b = S)
    (e : E.graph.Adj a b) (u : G.InFace t a) (v : G.InFace t b) (r : Fin 6 → ℕ)
    (inj : Function.Injective r) (pair : ∀ i, ∃ j, AtPair j (r i))
    (l : ∀ i, (y < a ∧ y < b ∧ a < G.h (r i) ∧ b < G.h (r i)) ∨
      (G.h (r i) < a ∧ G.h (r i) < b ∧ a < y ∧ b < y)) :
    Nonempty (Six (E := E) S G) := by
  rcases lt_or_gt_of_ne e.ne with o|o
  · exact ⟨⟨a,b,ha,hb,e,t,u,v,r,inj,pair,fun i => (l i).imp
      (fun h => ⟨h.1,o,h.2.2.2⟩) (fun h => ⟨h.1,o,h.2.2.2⟩)⟩⟩
  exact ⟨⟨b,a,hb,ha,e.symm,t,v,u,r,inj,pair,fun i => (l i).imp
    (fun h => ⟨h.2.1,o,h.2.2.1⟩) (fun h => ⟨h.2.1,o,h.2.2.1⟩)⟩⟩

namespace Triples
variable (D : Triples (E := E) G)

def mid (i : Fin 6) : Fin 8 := ⟨i.val+1,by omega⟩
theorem mid_inj : Function.Injective mid := by
  intro i j e
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))

/-- Lines 943–947. Only the comparison with m₈ is required. -/
theorem sixLeft (H : E.Second P S x y G) (left : ∀ i, G.h (D.p i) < y)
    (right : ∀ i, y < G.h (D.q i)) (my : G.m (D.f 7) < y) :
    Nonempty (Six (E := E) S G) := by
  have g := D.sameGroup H left right 7
  refine sixOf (H.heads _) g (G.hm (D.pp 7)) (G.pair_corner (D.pp 7)) (G.m_corner _)
    (D.p ∘ mid) ((Function.Injective.of_comp D.mp.injective).comp mid_inj)
    (fun i => ⟨_,D.pp _⟩) ?_
  intro i
  have l : 0 < mid i := by change 0 < i.val + 1; omega
  have r : mid i < 7 := by change i.val+1 < 7; omega
  refine .inr ⟨D.mp r,?_,left _,my⟩
  rcases lt_or_gt_of_ne (G.m_ne (D.f 7) (D.p (mid i))) with bad|ok
  · apply False.elim
    apply (by decide : ¬ 3 ≤ 2)
    apply E.of_height H.ss.le
    exact threeBow ⟨(G.hm (D.qq 7)).symm,.inl ⟨g,H.heads _⟩⟩
      ⟨D.pq (mid i),.inl ⟨H.heads _,H.heads _⟩⟩
      ⟨(G.common (D.q 0)).2,.inl ⟨H.hy,H.heads _⟩⟩ bad (left _) (right _) (D.mq l) (D.mq r)
  exact ok

/-- Lines 943–947. Unwind within-group reversal explicitly. The reversed
indices 8, j, 1 give (p₁,m₁) ⊃ (pⱼ,qⱼ) ⊃ (p₈,y) in the original order. -/
theorem sixRight (H : E.Second P S x y G) (left : ∀ i, G.h (D.p i) < y)
    (right : ∀ i, y < G.h (D.q i)) (ym : y < G.m (D.f 0)) :
    Nonempty (Six (E := E) S G) := by
  have g := D.sameGroup H left right 0
  refine sixOf (H.heads _) g (G.hm (D.qq 0)) (G.pair_corner (D.qq 0)) (G.m_corner _)
    (D.q ∘ mid) ((Function.Injective.of_comp D.mq.injective).comp mid_inj)
    (fun i => ⟨_,D.qq _⟩) ?_
  intro i
  have l : 0 < mid i := by change 0 < i.val + 1; omega
  have r : mid i < 7 := by change i.val+1 < 7; omega
  refine .inl ⟨right _,ym,D.mq l,?_⟩
  rcases lt_or_gt_of_ne (G.m_ne (D.f 0) (D.q (mid i))) with ok|bad
  · exact ok
  apply False.elim
  apply (by decide : ¬ 3 ≤ 2)
  apply E.of_height H.ss.le
  exact threeBow ⟨G.hm (D.pp 0),.inl ⟨H.heads _,g⟩⟩
    ⟨D.pq (mid i),.inl ⟨H.heads _,H.heads _⟩⟩
    ⟨(G.common (D.p 7)).2.symm,.inl ⟨H.heads _,H.hy⟩⟩ (D.mp l) (D.mp r) (left _) (right _) bad

/-- Lines 936–951. In the two one-sided cases, take the seventh pair
from the relevant end of the order. -/
theorem six (H : E.Second P S x y G) (D : Triples (E := E) G) :
    Nonempty (Six (E := E) S G) := by
  by_cases q : G.h (D.q 6) < y
  · let a (i : Fin 6) : Fin 8 := ⟨i.val,by omega⟩
    have inj : Function.Injective a := fun _ _ e => Fin.ext (congrArg (@Fin.val 8) e)
    refine sixOf (H.heads _) (H.heads _) (D.pq 6) (G.pair_corner (D.pp 6))
      (G.pair_corner (D.qq 6)) (D.p ∘ a) ((Function.Injective.of_comp D.mp.injective).comp inj)
      (fun i => ⟨_,D.pp _⟩) ?_
    intro i
    have l := D.mp (show a i < 6 by exact i.isLt)
    exact .inr ⟨l,l.trans (D.lt _),(D.lt _).trans q,q⟩
  rcases lt_or_gt_of_ne (G.common (D.p 1)).2.ne with p|p
  · let a (i : Fin 6) : Fin 8 := ⟨i.val+2,by omega⟩
    have inj : Function.Injective a := fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    refine sixOf (H.heads _) (H.heads _) (D.pq 1) (G.pair_corner (D.pp 1))
      (G.pair_corner (D.qq 1)) (D.q ∘ a) ((Function.Injective.of_comp D.mq.injective).comp inj)
      (fun i => ⟨_,D.qq _⟩) ?_
    intro i
    have l := D.mq (show 1 < a i by change 1 < i.val+2; omega)
    exact .inl ⟨p,p.trans (D.lt _),(D.lt _).trans l,l⟩
  have left (i) := (D.gp 1 i).mp p
  have right (i) : y < G.h (D.q i) :=
    lt_of_le_of_ne (le_of_not_gt fun h => q ((D.gq i 6).mp h)) (G.common _).2.ne
  rcases lt_or_gt_of_ne (G.ym (D.f 0)).ne with l|l
  · exact D.sixRight H left right l
  exact D.sixLeft H left right ((D.gm 0 7).mp l)
end Triples
end Five.OrderedExpansion

/-! ## Six fans stay in S (lem:no-internal-two, lines 952–965) -/
namespace Five.OrderedExpansion
open Forest.Fan QueueProof
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {P S : E.I} {x y : E.V} {G : E.forest.Fan x y}

namespace Six
variable (D : Six (E := E) S G)

/-- Lines 952–955. The inner fan starts in the indicated triangle,
with freshness supplied by the tail in Shortcuts.rich. -/
theorem further (H : E.Second P S x y G) :
    ∃ T, T ≠ S ∧ E.h S T = 2 ∧
      {z | E.g z = T ∧ E.graph.Adj z D.a ∧ E.graph.Adj z D.b}.Infinite := by
  obtain ⟨i,u⟩ := D.u
  obtain ⟨j,v⟩ := D.v
  obtain ⟨F,_⟩ := E.forest.fanIn D.edge u v
  have outer : (E.block S S).Adj y (G.h (D.r 0)) :=
    ⟨(G.common _).2,.inl ⟨H.hy,H.heads _⟩⟩
  have good : ∃ T, T ≠ S ∧ (F.groupHeads E.groups T).Infinite ∧ E.h S T = 2 := by
    rcases D.nest 0 with l|l
    · obtain ⟨T,n,h,t,_⟩ := Shortcuts.rich E F outer l D.ha D.hb
      exact ⟨_,n,h,t⟩
    obtain ⟨T,n,h,t,_⟩ := Shortcuts.rich E F outer.symm l D.ha D.hb
    exact ⟨_,n,h,t⟩
  obtain ⟨T,n,h,t⟩ := good
  exact ⟨T,n,t,h.mono (fun _ m => ⟨m.2,E.headsAdj F m⟩)⟩

/-- Lines 955–965. x and every wing head have two S neighbours around
the inner edge. None belongs to T. -/
theorem stay (H : E.Second P S x y G) (i : Fin 6) (n : ℕ) :
    E.g ((G.wing (D.r i)).h n) = S := by
  obtain ⟨T,ne,h,inf⟩ := D.further H
  have no (z) (j : Fin 6) (a : E.graph.Adj z y) (b : E.graph.Adj z (G.h (D.r j))) :
      E.g z ≠ T := by
    intro gz
    have ht : E.h T S ≤ 2 := (E.h_comm T S).trans_le h.le
    apply inf
    rcases D.nest j with l|l
    · exact Set.Finite.of_finite_image (Set.toFinite _)
        (Groups.twoSpoke E.consecutive ne (E.of_height ht) gz H.hy D.ha D.hb (H.heads _) a b l.1 l.2.1 l.2.2)
    exact Set.Finite.of_finite_image (Set.toFinite _)
      (Groups.twoSpoke E.consecutive ne (E.of_height ht) gz (H.heads _) D.ha D.hb H.hy b a l.1 l.2.1 l.2.2)
  have tp : T ≠ P := fun e => no x i G.edge (G.common _).1 (H.hx.trans e.symm)
  have st : S < T := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact (tp (E.onlyLeft H.ss H.ps ((E.h_comm _ _).trans H.cross) l
        (E.pos_iff.mpr (by omega)))).elim
    exact l
  let W := G.wing (D.r i)
  obtain ⟨a,b⟩ := W.common n
  by_contra bad
  exact no _ i a.symm b.symm (E.onlyRight H.ss st h
    (H.right a (W.old_left n) bad) (E.edge a H.hy rfl))

end Six
end Five.OrderedExpansion

/-! ## The six two-rainbows (lem:no-internal-two and lem:internal, lines 907–976) -/
namespace Five
open QueueProof
variable {V : Type} [LinearOrder V] {L : SimpleGraph V}

/-- Lines 965–968. Mark each edge with membership and adjacency so
that the two-rainbow returned by starFour retains both properties. -/
theorem supportedStar (x : V) (a b : Fin 4 → V) (ap : Apart a b)
    (edges : ∀ i, L.Adj (a i) (b i)) (star : ∀ i, L.Adj x (a i) ∧ L.Adj x (b i))
    (P : V → Prop) (px : P x) (p : ∀ i, P (a i) ∧ P (b i)) :
    ∃ u v : Fin 2 → V, Rainbow L (· < ·) u v ∧ ∀ z ∈ Ends u v, P z := by
  let K : SimpleGraph V :=
    { Adj := fun i j => L.Adj i j ∧ P i ∧ P j
      symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
      loopless := fun _ h => h.1.ne rfl }
  obtain ⟨u,v,e,m⟩ := starFour (G := K) x a b ap (fun i => ⟨edges i,p i⟩)
    (fun i => ⟨⟨(star i).1,px,(p i).1⟩,⟨(star i).2,px,(p i).2⟩⟩)
  refine ⟨u,v,⟨fun i => ⟨(e i).1.1,(e i).2⟩,m⟩,?_⟩
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (e i).1.2.1
  exact (e i).1.2.2

theorem nestedPair (h : Has L (· < ·) 2) :
    ∃ c d a b, L.Adj c d ∧ L.Adj a b ∧ Nests (· < ·) c d a b := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨B,_⟩ := Bow.sort h
  exact ⟨_,_,_,_,B.edge 0,B.edge 1,B.nest (by decide)⟩

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable {E : OrderedExpansion} {P S : E.I} {x y : E.V} {G : E.forest.Fan x y}

theorem Six.rainbow (D : Six (E := E) S G) (H : E.Second P S x y G) (i : Fin 6) :
    ∃ u v : Fin 2 → E.V, Rainbow (E.block S S) (· < ·) u v ∧
      ∀ z ∈ Ends u v, z ∈ G.patch (D.r i) ∧ (E.block S S).Adj y z := by
  let W := G.wing (D.r i)
  have g (n) : E.g (W.h n) = S := D.stay H i n
  have z (n) : W.h n ∈ G.patch (D.r i) ∧ (E.block S S).Adj y (W.h n) :=
    ⟨G.wing_mem _ _,(W.common n).1,.inl ⟨H.hy,g _⟩⟩
  have r (n) : (E.block S S).Adj (G.h (D.r i)) (W.h n) :=
    ⟨(W.common n).2,.inl ⟨H.heads _,g _⟩⟩
  exact supportedStar (L := E.block S S) (G.h (D.r i)) (fun j => W.h (2*j.val)) (fun j => W.h (2*j.val+1))
    (fun _ _ ne => W.paired_disjoint (fun e => ne (Fin.ext e)))
    (fun j => ⟨W.consecutive _,.inl ⟨g _,g _⟩⟩) (fun _ => ⟨r _,r _⟩)
    (fun t => t ∈ G.patch (D.r i) ∧ (E.block S S).Adj y t)
    ⟨.inl rfl,(G.common _).2,.inl ⟨H.hy,H.heads _⟩⟩ (fun _ => ⟨z _,z _⟩)

/-- Lines 965–968. Apply lem:nesting to the six disjoint patches. -/
theorem Second.contra (H : E.Second P S x y G) : False := by
  obtain ⟨C⟩ := H.triples
  obtain ⟨D⟩ := C.six H
  choose a b r s using D.rainbow H
  have dis (i j) (n : i ≠ j) : Disjoint (Ends (a i) (b i)) (Ends (a j) (b j)) := by
    obtain ⟨_,p⟩ := D.pair i
    obtain ⟨_,q⟩ := D.pair j
    exact (G.patch_disjoint p q (D.inj.ne n)).mono
      (fun _ m => (s i _ m).1) (fun _ m => (s j _ m).1)
  obtain ⟨_,_,_,_,_,_,_,_,z,_⟩ := lemNesting (r := 2) (by decide) a b y r
    (fun i _ m => (s i _ m).2) dis
  exact (by decide : ¬ 3 ≤ 2) (E.of_height H.ss.le ⟨_,_,z⟩)

variable (E)

/-- lem:no-internal-two, lines 907–969. Choose a central head in a
fan. Its first side fan is the one based at xyhₖ₊₁. -/
theorem noInternalTwo (P : E.I) : E.h P P ≠ 2 := by
  intro pp
  have h : Has (E.block P P) (· < ·) 2 := pp ▸ (E.bound P P).attained
  obtain ⟨c,d,x,b,o,e,l⟩ := nestedPair h
  obtain ⟨hx,hb⟩ := e.2.elim id id
  obtain ⟨F⟩ := E.forest.hasFan e.1
  obtain ⟨S,ne,inf,cross,only⟩ := Shortcuts.rich E F o l hx hb
  obtain ⟨y,cy⟩ := centralExists inf
  obtain ⟨⟨k,rfl⟩,hy⟩ := cy.1
  have late (z) (a : E.graph.Adj (F.h k) z)
      (t : E.forest.birth (F.h k) < E.forest.birth z) : E.g z ≠ P := by
    intro hz
    rcases only _ cy _ hz a with rfl|rfl
    · exact lt_asymm (F.old_left _) t
    exact lt_asymm (F.old_right _) t
  let G : E.forest.Fan x (F.h k) := F.branch k false
  rcases lt_or_gt_of_ne ne with ps|ps
  · exact (E.reflect.second G hx hy ps ((E.h_reflect _ _).trans pp)
      ((E.h_reflect _ _).trans cross) late).contra
  exact (E.second G hx hy ps pp cross late).contra

/-- lem:internal, lines 971–976. All internal classes have height at most one. -/
theorem internalOne (P : E.I) : E.h P P ≤ 1 :=
  Nat.le_of_lt_succ (lt_of_le_of_ne (E.internalTwo P) (E.noInternalTwo P))

end OrderedExpansion
end Five
