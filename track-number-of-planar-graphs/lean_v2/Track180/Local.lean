import Mathlib.Data.Nat.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Local intervals and height choices (`lem:base`)

A universal family of intervals for the local layout. A gap is an
open face with its pair of ends. Repeated ends mark an open face with
one corner in the component. A split leaves room between the two sides
for the face with one corner at the new vertex.
-/
namespace Track180
structure Pt where
  y : ℕ
  x : ℕ
  deriving DecidableEq

def Pt.b (p : Pt) := p.y % 5

structure Gap where
  a : Pt
  b : Pt
  lo : ℕ
  n : ℕ

def width (n : ℕ) := 4 ^ n
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; exact Nat.pow_pos (by decide)
theorem width_succ (n : ℕ) : width (n+1) = 4 * width n := by
  simp [width, Nat.pow_succ, Nat.mul_comm]

namespace Gap
variable (s : Gap)

def hi := s.lo + width s.n

/-- The height rule of DPW04, Lemma 22. Put the apex in the middle of
a span-two base and above the higher endpoint of a span-one base. -/
def apex (a b : ℕ) : ℕ :=
  if a + 2 = b then a + 1 else if b + 2 = a then b + 1 else max a b + 1

def up (a b : ℕ) : ℕ :=
  if a = b then a + (if a % 5 = 1 ∨ a % 5 = 3 then 1 else 2)
  else apex a b
def mid : Pt := ⟨up s.a.y s.b.y, s.lo + width (s.n - 1)⟩
def left : Gap := ⟨s.a, s.mid, s.lo, s.n-1⟩
def top : Gap := ⟨s.mid, s.mid, s.mid.x, s.n-1⟩
def right : Gap := ⟨s.mid, s.b, s.top.hi, s.n-1⟩

structure Ok : Prop where
  span : s.a.y ≤ s.b.y+2 ∧ s.b.y ≤ s.a.y+2
  equal : s.a.y = s.b.y → s.a = s.b
  lower : s.b.y < s.a.y → s.a.x ≤ s.lo
  upper : s.a.y < s.b.y → s.hi ≤ s.b.x

def Mem (p : Pt) := p = s.a ∨ p = s.b ∨
  (min s.a.y s.b.y < p.y ∧ s.lo < p.x ∧ p.x < s.hi)

theorem bounds (n : 0 < s.n) :
    s.lo < s.mid.x ∧ s.mid.x < s.top.hi ∧ s.top.hi < s.right.hi ∧ s.right.hi ≤ s.hi := by
  have := width_pos (s.n-1)
  have w : width s.n = 4 * width (s.n-1) := by
    rw [← width_succ, Nat.sub_add_cancel n]
  simp only [Gap.right, Gap.top, Gap.mid, hi]
  omega

theorem step (h : s.Ok) :
    min s.a.y s.b.y < s.mid.y ∧ s.a.y ≠ s.mid.y ∧ s.b.y ≠ s.mid.y ∧
    s.a.y ≤ s.mid.y+2 ∧ s.mid.y ≤ s.a.y+2 ∧
    s.b.y ≤ s.mid.y+2 ∧ s.mid.y ≤ s.b.y+2 := by
  have := h.span
  simp only [Gap.mid, up, apex]
  split_ifs <;> omega

theorem ok_left (h : s.Ok) : s.left.Ok := by
  have := s.step h
  refine ⟨⟨this.2.2.2.1, this.2.2.2.2.1⟩, fun e => (this.2.1 e).elim, ?_, fun _ => le_rfl⟩
  intro e
  exact h.lower (by change s.mid.y < s.a.y at e; omega)
theorem ok_top : s.top.Ok :=
  ⟨⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩, fun _ => rfl,
   fun e => (lt_irrefl _ e).elim, fun e => (lt_irrefl _ e).elim⟩
theorem ok_right (h : s.Ok) (n : 0 < s.n) : s.right.Ok := by
  have := s.step h
  refine ⟨⟨this.2.2.2.2.2.2, this.2.2.2.2.2.1⟩, fun e => (this.2.2.1 e.symm).elim, ?_, ?_⟩
  · exact fun _ => (s.bounds n).2.1.le
  · intro e
    exact (s.bounds n).2.2.2.trans (h.upper (by change s.mid.y < s.b.y at e; omega))

theorem climb (h : s.Ok) (n : 0 < s.n) :
    ∀ p, s.left.Mem p ∨ s.top.Mem p ∨ s.right.Mem p → s.Mem p := by
  have hb := s.bounds n
  have hs := s.step h
  intro p hp
  simp only [Mem, show s.left.hi = s.mid.x from rfl, show s.left.a = s.a from rfl,
    show s.left.b = s.mid from rfl, show s.left.lo = s.lo from rfl,
    show s.right.a = s.mid from rfl, show s.right.b = s.b from rfl,
    show s.right.lo = s.top.hi from rfl, show s.top.a = s.mid from rfl,
    show s.top.b = s.mid from rfl, show s.top.lo = s.mid.x from rfl] at hp
  unfold Mem
  rcases hp with (rfl|rfl|h')|((rfl|rfl|h')|(rfl|rfl|h')) <;> first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | right; right; omega

theorem sep (h : s.Ok) (n : 0 < s.n) {p q : Pt}
    (hy : p.y = q.y)
    (hm : (s.left.Mem p ∧ s.top.Mem q) ∨ (s.left.Mem p ∧ s.right.Mem q) ∨
      (s.top.Mem p ∧ s.right.Mem q)) : p.x ≤ q.x := by
  have t := s.step h
  have u := s.bounds n
  have hl := h.lower
  have hr := h.upper
  have e : s.a.y = s.b.y → s.a.x = s.b.x := fun he => congrArg Pt.x (h.equal he)
  simp only [Mem, show s.left.hi = s.mid.x from rfl, show s.left.a = s.a from rfl,
    show s.left.b = s.mid from rfl, show s.left.lo = s.lo from rfl,
    show s.right.a = s.mid from rfl, show s.right.b = s.b from rfl,
    show s.right.lo = s.top.hi from rfl, show s.top.a = s.mid from rfl,
    show s.top.b = s.mid from rfl, show s.top.lo = s.mid.x from rfl] at hm
  rcases hm with ⟨rfl|rfl|hp,rfl|rfl|hq⟩|⟨rfl|rfl|hp,rfl|rfl|hq⟩|⟨rfl|rfl|hp,rfl|rfl|hq⟩ <;> omega

/-- An ordered pair of ends of any edge in the subtree, in either direction.
The diagonal pair at a repeated end is included. -/
inductive Edge : Gap → Pt → Pt → Prop
  | base (g : Gap) : Edge g g.a g.b
  | rev (g : Gap) : Edge g g.b g.a
  | l {g p q} : 0 < g.n → Edge g.left p q → Edge g p q
  | t {g p q} : 0 < g.n → Edge g.top p q → Edge g p q
  | r {g p q} : 0 < g.n → Edge g.right p q → Edge g p q

variable {s} {p q u v : Pt}

theorem Edge.flip (e : s.Edge p q) : s.Edge q p := by
  induction e with
  | base => exact .rev _
  | rev => exact .base _
  | l n _ i => exact .l n i
  | t n _ i => exact .t n i
  | r n _ i => exact .r n i

theorem Edge.mem (e : s.Edge p q) (h : s.Ok) : s.Mem p := by
  induction e with
  | base => exact .inl rfl
  | rev => exact .inr (.inl rfl)
  | l n _ i => exact climb _ h n _ (.inl (i (ok_left _ h)))
  | t n _ i => exact climb _ h n _ (.inr (.inl (i (ok_top _))))
  | r n _ i => exact climb _ h n _ (.inr (.inr (i (ok_right _ h n))))

theorem Edge.span (e : s.Edge p q) (h : s.Ok) :
    p.y ≤ q.y + 2 ∧ q.y ≤ p.y + 2 ∧ (p.y = q.y → p = q) := by
  induction e with
  | base => exact ⟨h.span.1,h.span.2,h.equal⟩
  | rev => exact ⟨h.span.2,h.span.1, fun z => (h.equal z.symm).symm⟩
  | l n _ i => exact i (ok_left _ h)
  | t n _ i => exact i (ok_top _)
  | r n _ i => exact i (ok_right _ h n)

theorem fixed (ok : s.Ok) (m : s.Mem p) (e : p.y = min s.a.y s.b.y) :
    p = if s.a.y ≤ s.b.y then s.a else s.b := by
  rcases m with rfl|rfl|hm
  · rw [if_pos (by omega)]
  · split
    · exact (ok.equal (by omega)).symm
    · rfl
  · omega

theorem base_nx (ok : s.Ok) (h : s.Edge u v)
    (hp : s.a.y = u.y) (hq : s.b.y = v.y) : s.a = u ∨ s.b = v := by
  rcases le_total s.a.y s.b.y with e|e
  · left; exact (fixed ok (.inl rfl) (min_eq_left e).symm).trans
      (fixed ok (h.mem ok) (hp.symm.trans (min_eq_left e).symm)).symm
  · right; exact (fixed ok (.inr (.inl rfl)) (min_eq_right e).symm).trans
      (fixed ok (h.flip.mem ok) (hq.symm.trans (min_eq_right e).symm)).symm

theorem Edge.nx (e : s.Edge p q) (f : s.Edge u v) (ok : s.Ok)
    (h : p.y = u.y) (k : q.y = v.y) (x : p.x < u.x) (y : v.x < q.x) : False := by
  induction e generalizing u v with
  | base => rcases base_nx ok f h k with z|z <;> subst_vars <;> omega
  | rev => rcases base_nx ok f.flip k h with z|z <;> subst_vars <;> omega
  | @l g a b n ed ih | @t g a b n ed ih | @r g a b n ed ih =>
    have E : g.Edge a b := by first | exact .l n ed | exact .t n ed | exact .r n ed
    have L := ok_left _ ok
    have T := ok_top g
    have R := ok_right _ ok n
    cases f with
    | base => rcases base_nx ok E h.symm k.symm with z|z <;> subst_vars <;> omega
    | rev => rcases base_nx ok E.flip k.symm h.symm with z|z <;> subst_vars <;> omega
    | l _ F | t _ F | r _ F =>
      first
      | exact ih F (by assumption) h k x y
      | apply (not_le_of_gt y); apply g.sep ok n k;
        solve | exact .inl ⟨ed.flip.mem L,F.flip.mem T⟩
              | exact .inr (.inl ⟨ed.flip.mem L,F.flip.mem R⟩)
              | exact .inr (.inr ⟨ed.flip.mem T,F.flip.mem R⟩)
      | apply (not_le_of_gt x); apply g.sep ok n h.symm;
        solve | exact .inl ⟨F.mem L,ed.mem T⟩
              | exact .inr (.inl ⟨F.mem L,ed.mem R⟩)
              | exact .inr (.inr ⟨F.mem T,ed.mem R⟩)
end Gap
end Track180
