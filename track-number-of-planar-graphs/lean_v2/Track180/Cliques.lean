import Track180.Forest
import Track180.Pairs

/-!
# Ordering the clique classes in the product (`lem:upper`)

Within a matching, order word edges by the sum of the ranks of their
endpoints. On any shared colour, both ranks increase together.
-/
namespace Track180.Board
open Classical
noncomputable section

variable {A B P K : Type} [LinearOrder P] [LinearOrder K] {t c : ℕ}
  (L : Board A B P K t c)

def group (b : Joint c K B) : Fin ((c+1)*c) :=
  finProdFinEquiv (matching (hue b.path) (hue (L.upper b)),L.col b.high)

def score (b : Joint c K B) := Words.rank c (word b.path) + Words.rank c (word (L.upper b))
def order (b : Joint c K B) : ℚ ×ₗ Index c K ×ₗ K :=
  toLex (L.score b,toLex (idx (L.upper b),L.key b.high))

variable {L} {x y : Point c K A} {a b : Joint c K B}

theorem ahead (lt : L.place x < L.place y) :
    Words.rank c (word x.1) ≤ Words.rank c (word y.1) := by
  simp only [place,idx,Prod.Lex.lt_iff,ofLex_toLex,toLex_inj,Prod.mk.injEq] at lt
  exact lt.elim (fun a => a.elim le_of_lt fun t => t.1.le) fun a => a.1.1.le

private theorem compareEdges (even : c % 2 = 0) {i j m n : ℕ}
    (e : Words.Edge c i j) (f : Words.Edge c m n)
    (p : matching (Words.color c i) (Words.color c j) =
         matching (Words.color c m) (Words.color c n))
    (q : Words.color c i = Words.color c m)
    (l : Words.rank c i ≤ Words.rank c m) :
    Words.rank c i + Words.rank c j < Words.rank c m + Words.rank c n ∨
    (i = m ∧ j = n) := by
  have t := partner even _ _ _ _ e.diff f.diff p q
  rcases l.lt_or_eq with lt|eq
  · exact .inl (add_lt_add lt ((e.mono f q t).mp lt))
  · obtain rfl := Words.inj eq
    exact .inr ⟨rfl,e.matching f t⟩

theorem upper_edge (L : Board A B P K t c) (a : Joint c K B) :
    Words.Edge c (word a.path) (word (L.upper a)) := L.edge _ _ _

theorem upper_lt (L : Board A B P K t c) (a : Joint c K B) :
    word a.path < word (L.upper a) := by
  rw [upper,step]; exact Words.grows _ _

private theorem scores (even : c % 2 = 0) (u : L.covers a x) (v : L.covers b y)
    (e : L.group a = L.group b) (h : L.track x = L.track y) (lt : L.place x < L.place y) :
    L.score a < L.score b ∨ (word a.path = word b.path ∧ word (L.upper a) = word (L.upper b)) := by
  have p := (Prod.mk.inj (finProdFinEquiv.injective e)).1
  change matching (hue a.path) (hue (L.upper a)) = matching (hue b.path) (hue (L.upper b)) at p
  have q := (unpack h).1
  have l := ahead lt
  have ta := L.upper_lt a
  have tb := L.upper_lt b
  have g := L.upper_edge a
  have f := L.upper_edge b
  unfold score
  rcases u with ⟨r,_⟩|⟨r,_⟩ <;> rcases v with ⟨s,_⟩|⟨s,_⟩ <;> rw [r,s] at q l
  · exact compareEdges even g f p q l
  · rw [swap (hue b.path)] at p
    rw [add_comm (Words.rank c (word b.path))]
    exact (compareEdges even g f.flip p q l).imp_right fun k => by omega
  · rw [swap (hue a.path)] at p
    rw [add_comm (Words.rank c (word a.path))]
    exact (compareEdges even g.flip f p q l).imp_right fun k => by omega
  · rw [swap (hue a.path),swap (hue b.path)] at p
    rw [add_comm (Words.rank c (word a.path)),add_comm (Words.rank c (word b.path))]
    exact (compareEdges even g.flip f.flip p q l).imp_right And.symm

/-- Within a class, the clique order agrees with every shared track. -/
theorem joint_nice (even : c % 2 = 0) (u : L.covers a x) (v : L.covers b y)
    (e : L.group a = L.group b) (h : L.track x = L.track y) (lt : L.place x < L.place y) :
    L.order a < L.order b := by
  rcases scores even u v e h lt with l|⟨f,g⟩
  · exact Prod.Lex.left _ _ l
  apply rightLt (by unfold score; rw [f,g])
  have ca : hue a.path = hue b.path := congrArg (Words.color c) f
  have cb : hue (L.upper a) = hue (L.upper b) := congrArg (Words.color c) g
  have diff : hue a.path ≠ hue (L.upper a) := (L.upper_edge a).diff
  have ⟨p,q⟩ := unpack h
  rcases u with ⟨r,u⟩|⟨r,u⟩ <;> rcases v with ⟨s,v⟩|⟨s,v⟩ <;> rw [r,s] at p
  · have d : L.Across x (L.upper a,x.2) := ⟨_,_,u,by rw [r]; rfl⟩
    have m : L.Across y (L.upper b,y.2) := ⟨_,_,v,by rw [s]; rfl⟩
    exact Prod.Lex.left _ _ (d.mono m h cb lt)
  · exact (diff (p.trans cb.symm)).elim
  · exact (diff (ca.trans p.symm)).elim
  · rw [place,place,Prod.Lex.lt_iff] at lt
    simp only [ofLex_toLex,r,s] at lt
    rcases lt with before|⟨eq,less⟩
    · exact Prod.Lex.left _ _ before
    · exact rightLt eq (L.nice u v (Prod.mk.inj (finProdFinEquiv.injective e)).2 q less)

/-- Keep all product labels for the next application of the bound. -/
def iterate (L : Board A B P K t c) (even : c % 2 = 0) :
    Board (Point c K A) (Joint c K B) (Index c K ×ₗ P) (ℚ ×ₗ Index c K ×ₗ K) ((c+2)*t) ((c+1)*c) where
  tr := L.track
  pos := L.place
  inj := pinj
  has := L.covers
  col := L.group
  key := L.order
  nice := joint_nice even
  line := L.Link
  proper := Link.proper
  mono := Link.mono
end
end Track180.Board

