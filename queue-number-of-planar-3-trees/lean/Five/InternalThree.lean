import Five.ChainBound
import Five.FanTools
import Mathlib.Tactic.DeriveFintype

/-! ## Chain tests with shared vertices (lem:marked-edge, lines 803–830) -/
namespace Five.Grouped
attribute [local instance] groupOrder
variable {W : Type} {H : SimpleGraph W} {S : Set W} {k : ℕ} (D : Grouped H S k)

abbrev g := D.groups.group
abbrev priv := D.groups.priv
abbrev pos (A B : D.I) := D.groups.Positive H (A,B)
noncomputable abbrev score (A B : D.I) := D.groups.weight H D.order.lt D.groupOrder.lt (A,B)
noncomputable abbrev h (A B : D.I) := D.groups.h H D.order.lt (A,B)
def reflect : Grouped H S k where
  I := D.I
  order := LinearOrder.swap _ D.order
  groupOrder := LinearOrder.swap _ D.groupOrder
  groups := D.groups
  consecutive := D.consecutive.reflect
  private_iff := D.private_iff
  chains := Groups.reflect_chainBound D.chains
  internal U p _ b := D.internal U p (reflect_has.mp b)

variable {A B C M : D.I}
theorem edge {x y} (e : H.Adj x y) : D.pos (D.g x) (D.g y) := ⟨x,y,e,.inl ⟨rfl,rfl⟩⟩
theorem height_pos (p : D.pos A B) : 0 < D.h A B := by
  letI := D.order
  exact (D.groups.positive_iff H (D.groups.classBound H _ _ D.chains A B)).mp p

theorem h_le_score (p : D.pos A B) : D.h A B ≤ D.score A B :=
  le_csSup (D.chains.bdd (A,B)) ⟨[],p.single,by simp [h]⟩
theorem score_pos (p : D.pos A B) : 0 < D.score A B :=
  (D.height_pos p).trans_le (D.h_le_score p)
theorem score_le (p : D.pos A B) : D.score A B ≤ k := by
  obtain ⟨L,c,e⟩ := D.chains.attain p
  exact e.ge.trans (D.groups.sum_heights H _ _ D.chains c)

theorem strict (p : D.pos A B) (q : D.pos C M) (l : A < C) (m : C ≤ M) (r : M < B) :
    D.score C M < D.score A B := by
  have above : D.groups.Above H (· < ·) (A,B) (C,M) := by
    refine ⟨p,q,?_,?_⟩
    · have ab := (l.le.trans m).trans r.le
      rw [Groups.interval_eq ab,Groups.interval_eq m]
      exact Set.Icc_ssubset_Icc_left ab l r.le
    · rintro X (rfl|rfl) (e|e)
      · exact (l.ne e).elim
      · exact ((l.trans_le m).ne e).elim
      · exact ((m.trans_lt r).ne' e).elim
      exact (r.ne' e).elim
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left (D.height_pos p)) (D.chains.step above)

theorem left (p : D.pos A B) (q : D.pos A C) (priv : D.priv A) (l : A ≤ C) (r : C < B) :
    D.score A C < D.score A B := by
  have above : D.groups.Above H (· < ·) (A,B) (A,C) := by
    refine ⟨p,q,?_,?_⟩
    · rw [Groups.interval_eq (l.trans r.le),Groups.interval_eq l]
      exact Set.Icc_ssubset_Icc_right (l.trans r.le) le_rfl r
    · rintro X (rfl|rfl) e
      · exact priv
      · exact (e.elim (l.trans_lt r).ne' r.ne').elim
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left (D.height_pos p)) (D.chains.step above)

theorem right (p : D.pos A B) (q : D.pos C B) (priv : D.priv B) (l : A < C) (r : C ≤ B) :
    D.score C B < D.score A B := by
  have above : D.groups.Above H (· < ·) (A,B) (C,B) := by
    refine ⟨p,q,?_,?_⟩
    · rw [Groups.interval_eq (l.le.trans r),Groups.interval_eq r]
      exact Set.Icc_ssubset_Icc_left (l.le.trans r) l le_rfl
    · rintro X (rfl|rfl) e
      · exact (e.elim l.ne (l.trans_le r).ne).elim
      · exact priv
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left (D.height_pos p)) (D.chains.step above)

/-- Lines 815–817. Distinct left groups yield distinct sums at a private right end. -/
theorem right_ne (p : D.pos A B) (q : D.pos C B) (priv : D.priv B)
    (a : A ≤ B) (c : C ≤ B) (ne : A ≠ C) : D.score A B ≠ D.score C B := by
  rcases lt_or_gt_of_ne ne with l|l
  · exact (D.right p q priv l c).ne'
  exact (D.right q p priv l a).ne

end Five.Grouped

/-! ## F₁ and the sides of a marked edge (lines 780–801)

F_N is used via N copies of this graph sharing just the two poles.
This lets us apply lem:marked-edge to subgraphs without making any
assumption about the order of the remaining vertices.
-/
namespace Five.Marked

inductive Vertex where
  | pole (side : Bool)
  | s | t
  | tip (side : Bool) (i : Fin 7)
  deriving DecidableEq, Fintype

open Vertex

/-- Lines 782–785. The zeroth entry is t. The remaining seven are heads. -/
def w (c : Bool) : Fin 8 → Vertex := Fin.cons t (tip c)

/-- Lines 780–787. List each required edge of F₁ once. -/
inductive Link : Vertex → Vertex → Prop
  | base : Link (pole false) (pole true)
  | center (v) (n : v ≠ s) : Link s v
  | side (c i) : Link (pole c) (w c i)
  | path (c) (i : Fin 7) : Link (w c i.castSucc) (w c i.succ)

def H := SimpleGraph.fromRel Link

def poles : Set Vertex := {v | ∃ c, v = pole c}

theorem center {v} (n : v ≠ s) : H.Adj s v := ⟨n.symm,.inl (.center v n)⟩
theorem side (c i) : H.Adj (pole c) (w c i) := by
  refine ⟨?_,.inl (.side c i)⟩
  cases i using Fin.cases <;> simp [w]

theorem wPrivate (c i) : w c i ∉ poles := by
  cases i using Fin.cases <;> simp [w,poles]

theorem wCenter (c i) : H.Adj s (w c i) := by
  apply center
  cases i using Fin.cases <;> simp [w]

theorem path (c) (i : Fin 7) : H.Adj (w c i.castSucc) (w c i.succ) := by
  refine ⟨?_,.inl (.path c i)⟩
  fin_cases i <;> cases c <;> decide

/-- Lines 799–801. Both connectivity hypotheses follow from the common centre s. -/
theorem connected (D : Set Vertex) (inS : s ∈ D) : ConnectedOn H D := by
  intro P step x hx px y hy
  have ps : P s := by
    by_cases e : x = s
    · exact e ▸ px
    exact step x hx s inS (center e).symm px
  by_cases e : y = s
  · exact e.symm ▸ ps
  exact step s inS y hy (center e) ps

def left (i : Fin 4) : Fin 7 := ⟨2*i.val,by omega⟩

/-- Lines 787–789. The four alternating path edges in a side have disjoint ends. -/
theorem sidePairs (c : Bool) :
    Apart (fun i => w c (left i).castSucc) (fun i => w c (left i).succ) := by
  cases c <;> unfold Apart <;> decide

/-- Lines 787–789. The side contains a two-rainbow in every order.
The conclusion is localized to any group that contains the entire side. -/
theorem sideBow [LinearOrder Vertex] {I : Type} (P : Groups Vertex I) (c : Bool)
    (all : ∀ i, P.group (w c i) = P.group s) :
    Has (P.block H (P.group s) (P.group s)) (· < ·) 2 :=
  starFour s _ _ (sidePairs c) (fun i => ⟨path c (left i),.inl ⟨all _,all _⟩⟩)
    (fun _ => ⟨⟨wCenter _ _,.inl ⟨rfl,all _⟩⟩,⟨wCenter _ _,.inl ⟨rfl,all _⟩⟩⟩)

end Five.Marked

/-! ## The three placements of a misplaced pair (lines 813–830)

We assume the later marked group T is after both pole groups. The
reflected argument will exclude a marked group before both poles.
-/
namespace Five.Marked
attribute [local instance] Grouped.groupOrder
abbrev Data := Grouped H poles 3

/-- Lines 803–811. A,B are shared singleton groups. S,T and the extra
groups supplied by the sides are private. -/
structure Bad (D : Data) (A B S T : D.I) : Prop where
  ab : A < B
  bt : B < T
  st : S ≤ T
  pa : ¬ D.priv A
  pb : ¬ D.priv B
  ps : D.priv S
  pt : D.priv T
  as' : D.pos A S
  bs : D.pos B S
  at' : D.pos A T
  bt' : D.pos B T
  st' : D.pos S T

namespace Bad
variable {D : Data} {A B S T : D.I} (h : Bad D A B S T)
include h

theorem sa : S ≠ A := fun e => h.pa (e ▸ h.ps)
theorem sb : S ≠ B := fun e => h.pb (e ▸ h.ps)

/-- Lines 815–817 and 827–828. This includes the case Z=T when S<T.
The classes AT,BT,ST use all three possible chain sums ending at T. -/
theorem noFourth {Z} (pz : D.priv Z) (zt : D.pos Z T) (ne : Z ≠ S) (l : Z ≤ T) :
    False := by
  have za : Z ≠ A := fun e => h.pa (e ▸ pz)
  have zb : Z ≠ B := fun e => h.pb (e ▸ pz)
  have ba := D.right h.at' h.bt' h.pt h.ab h.bt.le
  have sa' := D.right_ne h.st' h.at' h.pt h.st (h.ab.trans h.bt).le h.sa
  have sb' := D.right_ne h.st' h.bt' h.pt h.st h.bt.le h.sb
  have za' := D.right_ne zt h.at' h.pt l (h.ab.trans h.bt).le za
  have zb' := D.right_ne zt h.bt' h.pt l h.bt.le zb
  have zs := D.right_ne zt h.st' h.pt l h.st ne
  have := D.score_le h.at'
  have := D.score_pos h.bt'
  have := D.score_le h.st'
  have := D.score_pos h.st'
  have := D.score_le zt
  have := D.score_pos zt
  omega

/-- Lines 817–819. If S<T, the case Z=S gives an SS edge. The three
placements give ST>SB>SA>SS, AT>ST>SB>SS and AT>BT>ST>SS. -/
theorem noSS (st : S < T) (ss : D.pos S S) : False := by
  have hi := D.score_le h.at'
  have lo := D.score_pos ss
  rcases lt_or_gt_of_ne h.sa with sa|sa
  · have := D.score_le h.st'
    have := D.left h.st' h.bs.swap h.ps (sa.trans h.ab).le h.bt
    have := D.left h.bs.swap h.as'.swap h.ps sa.le h.ab
    have := D.left h.as'.swap ss h.ps le_rfl sa
    omega
  rcases lt_or_gt_of_ne h.sb with sb|sb
  · have := D.right h.at' h.st' h.pt sa st.le
    have := D.left h.st' h.bs.swap h.ps sb.le h.bt
    have := D.left h.bs.swap ss h.ps le_rfl sb
    omega
  have := D.right h.at' h.bt' h.pt h.ab h.bt.le
  have := D.right h.bt' h.st' h.pt sb st.le
  have := D.left h.st' ss h.ps le_rfl st
  omega

/-- Lines 813–820. Either first side head has to come after T. -/
theorem late (st : S < T) {Z} (pz : D.priv Z) (sz : D.pos S Z) (zt : D.pos Z T) : T < Z := by
  by_contra! l
  by_cases e : Z = S
  · exact h.noSS st (e ▸ sz)
  exact h.noFourth pz zt e l

/-- Lines 819–820. The chains SX>ST>AT>BT and AX>SX>ST>BT rule out
the first two placements. -/
theorem beyond (st : S < T) {X} (px : D.priv X) (tx : T < X)
    (ax : D.pos A X) (sx : D.pos S X) : B < S := by
  have := D.left sx h.st' h.ps st.le tx
  have := D.score_pos h.bt'
  have := D.score_le sx
  rcases lt_or_gt_of_ne h.sa with sa|sa
  · have := D.right h.st' h.at' h.pt sa (h.ab.trans h.bt).le
    have := D.right h.at' h.bt' h.pt h.ab h.bt.le
    omega
  rcases lt_or_gt_of_ne h.sb with sb|sb
  · have := D.right ax sx px sa (st.trans tx).le
    have := D.right h.st' h.bt' h.pt sb h.bt.le
    have := D.score_le ax
    omega
  exact sb

/-- Lines 822–824. The chains AJ>BK>SK>ST and BK>SK>SJ>ST cover
both possible comparisons of the two later groups. -/
theorem laterGroups (bs : B < S) {J K} (pj : D.priv J) (pk : D.priv K)
    (tj : T < J) (tk : T < K) (aj : D.pos A J) (sj : D.pos S J)
    (bk : D.pos B K) (sk : D.pos S K) : False := by
  have := D.right bk sk pk bs (h.st.trans tk.le)
  have := D.score_pos h.st'
  rcases le_or_gt K J with l|l
  · have lt : D.score B K < D.score A J := by
      rcases l.eq_or_lt with e|u
      · subst K
        exact D.right aj bk pj h.ab (h.bt.trans tj).le
      exact D.strict aj bk h.ab (h.bt.trans tk).le u
    have := D.left sk h.st' h.ps h.st tk
    have := D.score_le aj
    omega
  have := D.left sk sj h.ps (h.st.trans tj.le) l
  have := D.left sj h.st' h.ps h.st tj
  have := D.score_le bk
  omega

/-- Lines 826–828. If S=T then AU>BU>UU makes UU unit. -/
theorem same (e : S = T) : D.h S S ≤ 1 := by
  subst T
  have := D.right h.at' h.bt' h.pt h.ab h.bt.le
  have := D.right h.bt' h.st' h.pt h.bt le_rfl
  have := D.h_le_score h.st'
  have := D.score_le h.at'
  omega

end Bad
end Five.Marked

/-! ## The marked-edge lemma (lines 791–831) -/
namespace Five
namespace Marked
open Vertex
attribute [local instance] Grouped.groupOrder
variable (D : Data) {A B S T : D.I}

theorem shared (c : Bool) : ¬ D.priv (D.g (pole c)) :=
  fun p => (D.private_iff _).mp p ⟨c,rfl⟩

/-- Lines 813–830. Each side supplies a private group later than T.
In the equal case a vertex outside the group is already joined to s. -/
theorem findLater (h : Bad D A B S T)
    (names : (S = D.g s ∧ T = D.g t) ∨ (S = D.g t ∧ T = D.g s))
    (c : Bool) :
    ∃ Z, D.priv Z ∧ T < Z ∧ D.pos (D.g (pole c)) Z ∧ D.pos S Z := by
  rcases h.st.eq_or_lt with e|l
  · have se : S = D.g s := names.elim And.left (fun q => e.trans q.2)
    have outside : ∃ i, D.g (w c i) ≠ D.g s := by
      by_contra! inside
      letI := D.order
      have z : 2 ≤ D.h (D.g s) (D.g s) := (sideBow D.groups c inside).le_height
        (D.groups.classBound H _ _ D.chains _ _)
      rw [← se] at z
      exact (by decide : ¬ 2 ≤ 1) (z.trans (h.same e))
    obtain ⟨i,ne⟩ := outside
    have p := (D.private_iff _).mpr (wPrivate c i)
    have sz : D.pos S (D.g (w c i)) := by rw [se]; exact D.edge (wCenter c i)
    refine ⟨_,p,?_,D.edge (side c i),sz⟩
    exact lt_of_not_ge (h.noFourth p (e ▸ sz.swap) (by rwa [se]))
  · have p := (D.private_iff _).mpr (wPrivate c 1)
    have u := D.edge (wCenter c 1)
    have v : D.pos (D.g t) (D.g (w c 1)) := D.edge (path c 0)
    have q : D.pos S (D.g (w c 1)) ∧ D.pos T (D.g (w c 1)) := by
      rcases names with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u,v⟩
      · exact ⟨v,u⟩
    exact ⟨_,p,h.late l p q.1 q.2.swap,D.edge (side c 1),q.1⟩

/-- Lines 809–830. Orient the two marked group names, retaining the
actual hub of the constructed sides even if the names exchange. -/
theorem upperAux {a b : Bool} (ab : D.g (pole a) < D.g (pole b))
    (names : (S = D.g s ∧ T = D.g t) ∨ (S = D.g t ∧ T = D.g s))
    (l : S ≤ T) : T < D.g (pole b) := by
  have spoke (c) : D.pos (D.g (pole c)) S ∧ D.pos (D.g (pole c)) T := by
    have u := D.edge (center (v := pole c) (by simp)).symm
    have v : D.pos (D.g (pole c)) (D.g t) := D.edge (side c 0)
    rcases names with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u,v⟩
    · exact ⟨v,u⟩
  have tools : D.priv S ∧ D.priv T ∧ D.pos S T := by
    have u := (D.private_iff s).mpr (by simp [poles])
    have v := (D.private_iff t).mpr (by simp [poles])
    have st := D.edge (center (v := t) (by simp))
    rcases names with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u,v,st⟩
    · exact ⟨v,u,st.swap⟩
  by_contra! bad
  have bt := lt_of_le_of_ne bad (fun e => shared D b (e.symm ▸ tools.2.1))
  have h : Bad D (D.g (pole a)) (D.g (pole b)) S T :=
    ⟨ab,bt,l,shared D a,shared D b,tools.1,tools.2.1,(spoke a).1,(spoke b).1,
      (spoke a).2,(spoke b).2,tools.2.2⟩
  obtain ⟨J,pj,tj,aj,sj⟩ := findLater D h names a
  obtain ⟨K,pk,tk,bk,sk⟩ := findLater D h names b
  have bs : D.g (pole b) < S := by
    rcases l.eq_or_lt with e|st
    · exact e.symm ▸ bt
    exact h.beyond st pj tj aj sj
  exact h.laterGroups bs pj pk tj tk aj sj bk sk

theorem upper {a b} (ab : D.order.lt (pole a) (pole b)) :
    D.order.lt s (pole b) ∧ D.order.lt t (pole b) := by
  have l : D.g (pole a) < D.g (pole b) := by
    rcases lt_trichotomy (D.g (pole a)) (D.g (pole b)) with p|p|p
    · exact p
    · letI := D.order
      exact (ab.ne (D.groups.singleton p (shared D a))).elim
    letI := D.order
    exact (lt_asymm ab (D.consecutive p)).elim
  rcases le_total (D.g s) (D.g t) with e|e
  · have h := upperAux D l (.inl ⟨rfl,rfl⟩) e
    exact ⟨D.consecutive (e.trans_lt h),D.consecutive h⟩
  have h := upperAux D l (.inr ⟨rfl,rfl⟩) e
  exact ⟨D.consecutive h,D.consecutive (e.trans_lt h)⟩

/-- Lines 791–804. The Ramsey bound stays symbolic throughout the proof. -/
def N := Copies.needed Vertex 3

end Marked

open Marked Marked.Vertex
variable {V : Type} [LinearOrder V] {G : SimpleGraph V}

/-- lem:marked-edge, lines 791–831. Any graph containing these N copies
inherits the conclusion. The ordered endpoints can be named either way. -/
theorem markedEdge (F : Copies Marked.H G Marked.poles Marked.N)
    (bound : Bounded G (· < ·) 3) (a b : V)
    (polesAt : ∀ i, F.atC i (pole false) = a ∧ F.atC i (pole true) = b) (ab : a < b) :
    ∃ i, a < F.atC i s ∧ F.atC i s < b ∧ a < F.atC i t ∧ F.atC i t < b := by
  obtain ⟨i,D,ord⟩ := chainBound (S := Marked.poles) (k := 3) (by decide)
    (Marked.connected _ (Set.mem_univ _)) ⟨pole false,false,rfl⟩
    (Marked.connected _ (by simp [Marked.poles])) F bound
  obtain ⟨pa,pb⟩ := polesAt i
  have l := (ord (pole false) (pole true)).mpr (by rwa [pa,pb])
  obtain ⟨u,v⟩ := Marked.upper D l
  obtain ⟨p,q⟩ := Marked.upper D.reflect (a := true) (b := false) l
  exact ⟨i,pa ▸ (ord _ _).mp p,pb ▸ (ord _ _).mp u,pa ▸ (ord _ _).mp q,pb ▸ (ord _ _).mp v⟩

end Five

/-! ## Realizing the marked copies (lines 780–787, 856–862) -/
namespace Five.Forest.Fan
open Marked Marked.Vertex
variable {V : Type} {G : SimpleGraph V} {T : Forest G} {x y : V}
variable (F : T.Fan x y)

/-- Lines 780–783. False selects the x side and true selects the y side. -/
def endAt (x y : V) (c : Bool) := if c then y else x
def sideSlot (c : Bool) := if c then F.i else F.j

theorem slot_ne (c) : F.sideSlot c ≠ F.k := by
  cases c
  · exact F.jk
  · exact F.ik

theorem slot_inj : Function.Injective F.sideSlot := by
  intro c d
  cases c <;> cases d <;> simp [sideSlot,F.ij,F.ij.symm]

/-- Lines 782–784. The side fan starts at c,s,t and keeps the slots c,s. -/
def branch (n : ℕ) (c : Bool) : T.Fan (endAt x y c) (F.h n) := by
  cases c
  · exact ⟨F.sideX (n+1),(F.common n).1,F.i,F.k,F.j,
      (F.sideX_corners n).1,(F.sideX_corners n).2.1,F.ik,F.ij,F.jk.symm⟩
  · exact ⟨F.sideY (n+1),(F.common n).2,F.j,F.k,F.i,
      (F.sideY_corners n).1,(F.sideY_corners n).2.1,F.jk,F.ij.symm,F.ik.symm⟩

theorem branch_start (n c) :
    (F.branch n c).start = T.child (F.face (n+1)) (F.sideSlot c) := by cases c <;> rfl

theorem branch_first (n c) : G.Adj (F.h (n+1)) ((F.branch n c).h 0) := by
  apply first
  cases c
  · exact (F.sideX_corners n).2.2
  · exact (F.sideY_corners n).2.2

theorem branch_mem (n c r) :
    (F.branch n c).h r ∈ T.descendants (T.child (F.face (n+1)) (F.sideSlot c)) :=
  F.branch_start n c ▸ (F.branch n c).mem r

theorem notHead (n c r m) : F.h m ≠ (F.branch n c).h r :=
  fun e => F.side_avoids (F.slot_ne c) (n+1) m (e.symm ▸ F.branch_mem n c r)

theorem end_ne_head (c n) : endAt x y c ≠ F.h n := by
  cases c
  · exact (F.common n).1.ne
  · exact (F.common n).2.ne

theorem end_ne_branch (c n d r) : endAt x y c ≠ (F.branch n d).h r := by
  have l : T.birth (endAt x y c) < T.birth (F.h n) := by
    cases c
    · exact F.old_left n
    · exact F.old_right n
  exact fun e => (l.trans ((F.branch n d).old_right r)).ne (congrArg T.birth e)

theorem branch_inj {n m c d r u}
    (e : (F.branch n c).h r = (F.branch m d).h u) : n = m ∧ c = d ∧ r = u := by
  have eq : (n+1,F.sideSlot c) = (m+1,F.sideSlot d) := by
    by_contra ne
    exact Set.disjoint_left.mp (F.side_disjoint (F.slot_ne c) (F.slot_ne d) ne)
      (F.branch_mem n c r) (e.symm ▸ F.branch_mem m d u)
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  obtain rfl := Nat.succ.inj a
  obtain rfl := F.slot_inj b
  exact ⟨rfl,rfl,(F.branch _ _).injective e⟩

/-- Lines 780–787. Embed the nth marked pair and the seven heads of each side. -/
def marked (n : ℕ) : Vertex → V
  | pole c => endAt x y c
  | s => F.h (2*n)
  | t => F.h (2*n+1)
  | tip c i => (F.branch (2*n) c).h i.val

theorem marked_eq (n m : ℕ) (a b : Vertex) :
    F.marked n a = F.marked m b ↔ a = b ∧ (n = m ∨ a ∈ poles) := by
  have inj : Function.Injective (endAt x y) := by
    intro c d
    cases c <;> cases d <;> simp [endAt,F.edge.ne,F.edge.ne.symm]
  cases a <;> cases b <;>
    simp [marked,poles,inj.eq_iff,F.injective.eq_iff,F.end_ne_head,
      fun c n => (F.end_ne_head c n).symm,F.notHead,fun n c r m => (F.notHead n c r m).symm,
      F.end_ne_branch,fun c n d r => (F.end_ne_branch c n d r).symm] <;> try omega
  constructor
  · intro e
    obtain ⟨h,rfl,p⟩ := F.branch_inj e
    exact ⟨⟨rfl,Fin.ext p⟩,by omega⟩
  · rintro ⟨⟨rfl,rfl⟩,rfl⟩; rfl

theorem marked_link (n) {a b} (l : Marked.Link a b) :
    G.Adj (F.marked n a) (F.marked n b) := by
  cases l with
  | base => exact F.edge
  | center _ ne =>
    cases b with
    | pole c =>
      cases c
      · exact (F.common _).1.symm
      · exact (F.common _).2.symm
    | s => exact (ne rfl).elim
    | t => exact F.consecutive _
    | tip c i => exact ((F.branch _ c).common i.val).2
  | side c i =>
    cases i using Fin.cases with
    | zero =>
      cases c
      · exact (F.common _).1
      · exact (F.common _).2
    | succ j => exact ((F.branch _ c).common j.val).1
  | path c i =>
    cases i using Fin.cases with
    | zero => exact F.branch_first _ c
    | succ j => exact (F.branch _ c).consecutive j.val

theorem marked_edge (n) {a b} (e : Marked.H.Adj a b) :
    G.Adj (F.marked n a) (F.marked n b) :=
  e.2.elim (F.marked_link n) (fun l => (F.marked_link n l).symm)

end Five.Forest.Fan

/-! ## Isolating a group of internal height three (lines 833–844) -/
namespace Five.OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {U : E.I} {x : E.V}

theorem h_reflect (P Q : E.I) : E.reflect.h P Q = E.h P Q :=
  reflect_height (G := E.block P Q) (lt := E.order.lt)

def exceptional (x : E.V) (U : E.I) :=
  {z | E.g z ≠ U ∧ E.graph.Adj x z ∧ ¬ E.groups.Frozen E.graph z x}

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

/-- Lines 856–860. Charge a spoiled copy to a private vertex. -/
theorem avoidCopies {V W : Type} {S : Set V} {P : Set W} {m : ℕ}
    (small : AtMost S m) (a : ℕ → W → V)
    (sep : ∀ i j x y, a i x = a j y ↔ x = y ∧ (i = j ∨ x ∈ P)) (n : ℕ) :
    ∃ f : Fin n → ℕ, StrictMono f ∧ ∀ i, f i < n+m ∧ ∀ v, v ∉ P → a (f i) v ∉ S := by
  classical
  let R := Finset.range (n+m)
  let B := R.filter (fun i => ∃ v, v ∉ P ∧ a i v ∈ S)
  have sub : B ⊆ R := Finset.filter_subset _ _
  let r := B.orderEmbOfFin (rfl : B.card = B.card)
  have bad (i) : ∃ v, v ∉ P ∧ a (r i) v ∈ S :=
    (Finset.mem_filter.mp (B.orderEmbOfFin_mem rfl i)).2
  choose v p q using bad
  have l : B.card ≤ m := by
    apply small.limit (a := fun i => a (r i) (v i)) _ q
    intro i j e
    exact r.injective (((sep _ _ _ _).mp e).2.resolve_right (p i))
  have h : n ≤ (R \ B).card := by
    rw [Finset.card_sdiff sub,show R.card = n+m from Finset.card_range _]
    omega
  refine ⟨_,((R \ B).orderEmbOfCardLe h).strictMono,fun i => ?_⟩
  obtain ⟨s,t⟩ := Finset.mem_sdiff.mp ((R \ B).orderEmbOfCardLe_mem h i)
  exact ⟨Finset.mem_range.mp s,fun z u e => t (Finset.mem_filter.mpr ⟨s,z,u,e⟩)⟩

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion) {U : E.I} {x y : E.V}

theorem forced {z : E.V} (hx : E.g x = U) (hy : E.g y = U) (ne : x ≠ y)
    (e : E.graph.Adj x z) (d : E.graph.Adj y z) (ok : z ∉ E.exceptional x U) :
    E.g z = U := by
  by_contra h
  exact ok ⟨h,e,fun f => ne (f.2.2 _ (hy.trans hx.symm) d.symm).symm⟩

/-- Lines 855–864. Membership of s is established before the tips. -/
theorem insideMarked (F : E.forest.Fan x y) (hx : E.g x = U) (hy : E.g y = U)
    (n : ℕ) (ok : ∀ v, v ∉ poles → F.marked n v ∉ E.exceptional x U ∪ E.exceptional y U)
    (v) : E.g (F.marked n v) = U := by
  have heads (u) (nu : u ∉ poles) (c : E.graph.Adj x (F.marked n u))
      (d : E.graph.Adj y (F.marked n u)) :=
    E.forced hx hy F.edge.ne c d (fun h => ok u nu (.inl h))
  have hs := heads s (by simp [poles]) (F.common _).1 (F.common _).2
  cases v with
  | pole c => cases c; exact hx; exact hy
  | s => exact hs
  | t => exact heads t (by simp [poles]) (F.common _).1 (F.common _).2
  | tip c i =>
    have h := (F.branch (2*n) c).common i.val
    have a := ok (tip c i) (by simp [poles])
    cases c
    · exact E.forced hx hs (F.common _).1.ne h.1 h.2 (fun w => a (.inl w))
    exact E.forced hy hs (F.common _).2.ne h.1 h.2 (fun w => a (.inr w))

/-- Lines 855–865. Given any bound on the exceptions, select a
clean copy whose marked edge lies strictly inside the base edge.
The paper uses eight. The one-step argument uses the finite cardinality. -/
theorem cleanMarked (F : E.forest.Fan x y) (hx : E.g x = U) (hy : E.g y = U)
    (l : x < y) {m : ℕ} (small : AtMost (E.exceptional x U ∪ E.exceptional y U) m) :
    ∃ i, E.g (F.marked i s) = U ∧ E.g (F.marked i t) = U ∧
      x < F.marked i s ∧ F.marked i s < y ∧ x < F.marked i t ∧ F.marked i t < y := by
  obtain ⟨f,mono,ok⟩ := avoidCopies small F.marked F.marked_eq Marked.N
  have g (i) := E.insideMarked F hx hy (f i) (ok i).2
  let C : Copies H (E.block U U) poles Marked.N :=
    { atC := fun i => F.marked (f i)
      eq := fun i j v w => by rw [F.marked_eq,mono.injective.eq_iff]
      edge := fun i {_ _} e => ⟨F.marked_edge _ e,.inl ⟨g i _,g i _⟩⟩ }
  obtain ⟨i,xs,sy,xt,ty⟩ := markedEdge C (E.internal U) x y (fun _ => ⟨rfl,rfl⟩) l
  exact ⟨f i,g i s,g i t,xs,sy,xt,ty⟩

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
