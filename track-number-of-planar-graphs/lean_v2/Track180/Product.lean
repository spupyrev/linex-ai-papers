import Track180.Words
import Track180.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Combining the layouts of the bags (`lem:upper`)

Combine local layouts along the tree of words. A label b represents a
set of points which can be used as a parent clique. The label order
is monotone on every shared track. Unused points and labels are allowed.
-/
namespace Track180
open Classical
noncomputable section

theorem rightLt {U V : Type} [LinearOrder U] [LinearOrder V] {a b : U} {x y : V}
    (e : a = b) (h : x < y) : toLex (a,x) < toLex (b,y) :=
  Prod.Lex.lt_iff.mpr (.inr ⟨e,h⟩)

/-- The local tracks, allowed contacts and ordered attachment classes
used in the product construction. -/
structure Board (A B P K : Type) [LinearOrder P] [LinearOrder K] (t c : ℕ) where
  tr : A → Fin t
  pos : A → P
  inj : ∀ {x y}, tr x = tr y → pos x = pos y → x = y
  has : B → A → Prop
  col : B → Fin c
  key : B → K
  nice : ∀ {b d x y}, has b x → has d y → col b = col d → tr x = tr y →
    pos x < pos y → key b < key d
  line : A → A → Prop
  proper : ∀ {x y}, line x y → tr x = tr y → x = y
  mono : ∀ {a b d e}, line a b → line d e → tr a = tr d → tr b = tr e →
    pos a < pos d → pos b ≤ pos e

namespace Board
variable {A B P K : Type} [LinearOrder P] [LinearOrder K] {t c : ℕ}
variable (L : Board A B P K t c)

def realize {V : Type} {G : SimpleGraph V} (f : V → A) (hf : Function.Injective f)
    (edges : ∀ {u v}, G.Adj u v → L.line (f u) (f v)) : TrackLayout G t := by
  let key (v) := toLex (L.tr (f v), L.pos (f v))
  have inj : Function.Injective key := by
    intro x y e
    simp only [key,toLex_inj,Prod.mk.injEq] at e
    exact hf (L.inj e.1 e.2)
  refine ⟨L.tr ∘ f,LinearOrder.lift' key inj,fun e h => e.ne (hf (L.proper (edges e) h)),?_⟩
  have less {a b} (eq : (L.tr ∘ f) a = (L.tr ∘ f) b) (lt : key a < key b) :
      L.pos (f a) < L.pos (f b) := by
    change L.tr (f a) = L.tr (f b) at eq
    simpa [key,Prod.Lex.lt_iff,eq] using lt
  intro a b d e h g x y l r
  exact not_lt_of_ge (L.mono (edges h) (edges g) x y (less x l)) (less y.symm r)

abbrev Token (c : ℕ) (K : Type) := Fin c ×ₗ K ×ₗ ℕ
abbrev Path (c : ℕ) (K : Type) := List (Token c K)
abbrev Point (c : ℕ) (K A : Type) := Path c K × A
abbrev Index (c : ℕ) (K : Type) := ℚ ×ₗ ℕ ×ₗ Path c K

def word (a : Path c K) := a.foldl (fun u s => Words.child u (ofLex s).1) 0
def hue (a : Path c K) := Words.color c (word a)
def idx (a : Path c K) : Index c K := toLex (Words.rank c (word a),toLex (a.length,a))
omit [LinearOrder K] in
theorem idx_inj {a b : Path c K} (h : idx a = idx b) : a = b := by
  simp only [idx,toLex_inj,Prod.mk.injEq] at h; exact h.2.2

def tok (b : B) (j : ℕ) : Token c K := toLex (L.col b,toLex (L.key b,j))
def next (a : Path c K) (b : B) (j : ℕ) := a ++ [L.tok b j]
theorem step (a : Path c K) (b : B) (j : ℕ) :
    word (L.next a b j) = Words.child (word a) (L.col b) := by
  simp [next,word,tok]
theorem edge (a : Path c K) (b : B) (j : ℕ) :
    Words.Edge c (word a) (word (L.next a b j)) := .inl ⟨_,L.step a b j⟩

private theorem lex_add {a b : Path c K} (eq : a.length = b.length)
    (h : List.Lex (· < ·) a b) (x y : Token c K) :
    List.Lex (· < ·) (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => simp at eq
  | rel r => exact .rel r
  | cons _ ih => exact .cons (ih (by simpa using eq))

variable {L} {x y z w : Point c K A}
def track (L : Board A B P K t c) (x : Point c K A) :=
  finProdFinEquiv (hue x.1, L.tr x.2)
def place (L : Board A B P K t c) (x : Point c K A) : Index c K ×ₗ P :=
  toLex (idx x.1,L.pos x.2)
theorem unpack (h : L.track x = L.track y) : hue x.1 = hue y.1 ∧ L.tr x.2 = L.tr y.2 :=
  Prod.mk.inj (finProdFinEquiv.injective h)

theorem pinj (h : L.track x = L.track y) (e : L.place x = L.place y) : x = y := by
  simp only [place,toLex_inj,Prod.mk.injEq] at e
  exact Prod.ext (idx_inj e.1) (L.inj (unpack h).2 e.2)

def Across (L : Board A B P K t c) (x y : Point c K A) :=
  ∃ b j, L.has b x.2 ∧ y.1 = L.next x.1 b j

theorem Across.edge (h : L.Across x y) : Words.Edge c (word x.1) (word y.1) := by
  obtain ⟨b,j,_,e⟩ := h
  rw [e]; exact L.edge _ _ _

/-- When both edges go from parent to child, the parent order and
the nice order of attachments determine the child order. -/
theorem Across.mono (h : L.Across x y) (g : L.Across z w)
    (a : L.track x = L.track z) (b : hue y.1 = hue w.1)
    (lt : L.place x < L.place z) : idx y.1 < idx w.1 := by
  obtain ⟨ac,at'⟩ := unpack a
  have m := h.edge.mono g.edge ac b
  obtain ⟨s,i,u,e⟩ := h
  obtain ⟨d,j,v,f⟩ := g
  simp only [place,idx,Prod.Lex.lt_iff,ofLex_toLex] at lt
  rcases lt with (p|⟨q,r⟩)|⟨p,r⟩
  · exact Prod.Lex.left _ _ (m.mp p)
  · have eq := Words.inj q
    have eq' := (L.edge x.1 s i).matching (by rw [eq]; exact L.edge z.1 d j)
      (by rw [← e,← f]; exact b)
    rw [e,f]
    apply rightLt (congrArg (Words.rank c) eq')
    rcases r with less|⟨len,l⟩
    · exact Prod.Lex.left _ _ (by simp [next,less])
    · apply rightLt (by simp [next,len])
      exact lex_add len l _ _
  · have eq := idx_inj p
    rw [e,f,eq]
    have cs : L.col s = L.col d := by
      unfold hue at b
      rw [e,f,eq,step,step] at b
      exact Words.siblings b
    apply rightLt (by rw [step,step,cs])
    apply rightLt (by simp [next])
    exact List.Lex.append_left _ (List.Lex.rel (rightLt cs
      (Prod.Lex.left _ _ (L.nice u v cs at' r)))) _

def Link (L : Board A B P K t c) (x y : Point c K A) :=
  (x.1 = y.1 ∧ L.line x.2 y.2) ∨ L.Across x y ∨ L.Across y x

theorem Link.proper (h : L.Link x y) (a : L.track x = L.track y) : x = y := by
  obtain ⟨b,d⟩ := unpack a
  rcases h with g|g|g
  · exact Prod.ext g.1 (L.proper g.2 d)
  · exact (g.edge.diff b).elim
  · exact (g.edge.diff b.symm).elim

theorem idx_lt (h : idx x.1 < idx y.1) : L.place x < L.place y := Prod.Lex.left _ _ h

theorem Across.grows (h : L.Across x y) : word x.1 < word y.1 := by
  obtain ⟨b,j,_,e⟩ := h
  rw [e,step]; exact Words.grows _ _

theorem opposed (h : Words.Edge c (word x.1) (word y.1))
    (g : Words.Edge c (word z.1) (word w.1))
    (dir : (word x.1 < word y.1 ∧ word w.1 < word z.1) ∨
           (word y.1 < word x.1 ∧ word z.1 < word w.1))
    (a : L.track x = L.track z) (b : L.track y = L.track w)
    (lt : L.place x < L.place z) (gt : L.place w < L.place y) : False := by
  have ac := (unpack a).1
  have bd := (unpack b).1
  have ne : word x.1 ≠ word z.1 := by
    intro e
    have f := h.matching (by rw [e]; exact g) bd
    omega
  have l : Words.rank c (word x.1) < Words.rank c (word z.1) := by
    simp only [place,idx,Prod.Lex.lt_iff,ofLex_toLex,toLex_inj,Prod.mk.injEq] at lt
    exact lt.elim (fun p => p.resolve_right (fun e => ne (Words.inj e.1)))
      (fun p => (ne (Words.inj p.1.1)).elim)
  exact lt_asymm gt (idx_lt (Prod.Lex.left _ _ ((h.mono g ac bd).mp l)))

/-- The product has no X-crossing, including when the two edges run
in opposite directions in the word tree. -/
theorem Link.mono (h : L.Link x y) (g : L.Link z w)
    (a : L.track x = L.track z) (b : L.track y = L.track w)
    (lt : L.place x < L.place z) : L.place y ≤ L.place w := by
  by_contra! gt
  obtain ⟨ac,at'⟩ := unpack a
  obtain ⟨bd,bt⟩ := unpack b
  rcases h with ⟨e,h⟩|h|h <;> rcases g with ⟨f,g⟩|g|g
  · rw [place,place,Prod.Lex.lt_iff] at lt gt
    simp only [ofLex_toLex,e,f] at lt gt
    rcases lt with l|⟨l,p⟩ <;> rcases gt with r|⟨r,q⟩
    · exact lt_asymm l r
    · exact l.ne r.symm
    · exact r.ne l.symm
    · exact not_lt_of_ge (L.mono h g at' bt p) q
  · exact g.edge.diff (ac.symm.trans ((congrArg _ e).trans bd))
  · exact g.edge.diff (bd.symm.trans ((congrArg _ e.symm).trans ac))
  · exact h.edge.diff (ac.trans ((congrArg _ f).trans bd.symm))
  · exact lt_asymm gt (idx_lt (h.mono g a bd lt))
  · exact opposed h.edge g.edge.flip (.inl ⟨h.grows,g.grows⟩) a b lt gt
  · exact h.edge.diff (bd.trans ((congrArg _ f.symm).trans ac.symm))
  · exact opposed h.edge.flip g.edge (.inr ⟨h.grows,g.grows⟩) a b lt gt
  · exact lt_asymm lt (idx_lt (g.mono h b.symm ac.symm gt))

/-- Export the product layout with no further clique labels. -/
def product (L : Board A B P K t c) :
    Board (Point c K A) Empty (Index c K ×ₗ P) ℕ ((c+2)*t) 0 where
  tr := L.track
  pos := L.place
  inj := pinj
  has _ _ := False
  col := Empty.elim
  key := Empty.elim
  nice h := h.elim
  line := L.Link
  proper := Link.proper
  mono := Link.mono
end Board
end
end Track180
