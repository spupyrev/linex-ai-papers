import Track180.Wrap
import Mathlib.Data.Fin.VecNotation

/-!
# The face invariant (`sec:levels`)

A reserved triangular face. Its three descendant regions have disjoint
sets of available sites. Only slots assigned to walks ending at a lower
corner need to be able to reach that level.
-/
namespace Track180
open Classical
abbrev Corners := Fin 3 → Site
abbrev Space := Site → Prop
abbrev Split := Fin 3 → Space
def Over (x : Site) (f : Corners) (i : Fin 3) := (f i).c.h < x.c.h

structure Insert (N : ℕ) (f : Corners) (x : Site) (rank : Fin 3 → Fin 3) : Prop where
  inj : Function.Injective rank
  link : ∀ (i j : Fin 3) (p : Port), p.site = f i →
    (Over x f i → Over x f j) → Port.Link N p ⟨x,rank j⟩

structure Apart (R : Space) (x : Site) (S : Split) : Prop where
  mem : R x
  sub : ∀ i y, S i y → R y
  fresh : ∀ i, ¬ S i x
  dis : ∀ i j y, S i y → S j y → i = j

def Fits (N : ℕ) : ℕ → Corners → Space → Prop
  | 0, _, _ => True
  | r+1, f, R => ∃ x rank S, Insert N f x rank ∧ Apart R x S ∧
      ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        Fits N r ![f i, f j, x] (S k)

variable {N r : ℕ} {f : Corners} {R : Space} {S : Split} {x : Site}

theorem Fits.map (h : Fits N r f R) (π : Fin 3 → Fin 3) (inj : Function.Injective π) :
    Fits N r (fun i => f (π i)) R := by
  cases r with
  | zero => trivial
  | succ r =>
    rw [Fits] at h ⊢
    obtain ⟨x,rk,T,e,s,a⟩ := h
    exact ⟨x, rk ∘ π, T ∘ π,
      ⟨e.inj.comp inj,fun i j => e.link (π i) (π j)⟩,
      ⟨s.mem,fun i => s.sub (π i),fun i => s.fresh (π i),
        fun i j v a b => inj (s.dis (π i) (π j) v a b)⟩,
      fun i j k u v w => a _ _ _ (inj.ne u) (inj.ne v) (inj.ne w)⟩

theorem Fits.swap {a b c : Site} (h : Fits N r ![a,b,c] R) : Fits N r ![b,a,c] R := by
  have t := h.map ![1,0,2] (by unfold Function.Injective; decide)
  convert t using 1
  funext i; fin_cases i <;> rfl

theorem Fits.last {a b c : Site} (h : Fits N r ![a,b,c] R) : Fits N r ![a,c,b] R := by
  have t := h.map ![0,2,1] (by unfold Function.Injective; decide)
  convert t using 1
  funext i; fin_cases i <;> rfl

theorem fits_step (a : Apart R x S) (h : Insert N f x id)
    (g0 : Fits N r ![f 1,f 2,x] (S 0))
    (g1 : Fits N r ![f 0,f 2,x] (S 1))
    (g2 : Fits N r ![f 0,f 1,x] (S 2)) : Fits N (r+1) f R := by
  rw [Fits]
  refine ⟨x,id,S,h,a,?_⟩
  intro i j k e1 e2 e3
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (e1 rfl).elim | exact (e2 rfl).elim | exact (e3 rfl).elim
          | exact g0 | exact g1 | exact g2 | exact g0.swap | exact g1.swap | exact g2.swap

/-- A fresh component identifier for each recursive branch. -/
def Block.tag (c : Block) := (((c.addr.getLast?).map fun s => (ofLex s).2).getD 0)
theorem Block.child_tag (c : Block) (n : ℕ) (t : Tri) (j : ℕ) :
    (c.child n t j).tag = j := by simp [Block.tag,Block.child]

def future (r z : ℕ) (p : Site) := z < p.c.tag ∧ p.c.tag ≤ z + width r
def zone (c : Block) (s : Gap) (p : Site) :=
  p.c = c ∧ s.lo < p.p.x ∧ p.p.x < s.hi
def room (r z : ℕ) (c : Block) (s : Gap) (p : Site) :=
  future r z p ∨ zone c s p
def start (r z : ℕ) (i : Fin 3) := z + 1 + i.val * width r

theorem start_props (r z : ℕ) (i : Fin 3) : z < start r z i ∧
    start r z i + width r ≤ z + width (r+1) := by
  have := Nat.mul_le_mul_right (width r) (show i.val ≤ 2 by omega)
  have := width_pos r
  rw [width_succ]; unfold start; omega

theorem start_dis {i j : Fin 3} {z : ℕ} {p : Site}
    (a : future r (start r z i) p) (b : future r (start r z j) p) : i = j := by
  unfold future start at *
  rcases lt_trichotomy i.val j.val with h|h|h
  · have := Nat.mul_le_mul_right (width r) (show i.val+1 ≤ j.val from h)
    rw [Nat.add_mul,one_mul] at this; omega
  · exact Fin.ext h
  · have := Nat.mul_le_mul_right (width r) (show j.val+1 ≤ i.val from h)
    rw [Nat.add_mul,one_mul] at this; omega

theorem apart {z : ℕ} (old : x.c.tag ≤ z+1) (m : R x)
    (big : ∀ p, future (r+1) z p → R p) (Z : Split)
    (side : ∀ i p, S i p → future r (start r z i) p ∨ Z i p)
    (sub : ∀ i p, Z i p → R p ∧ p.c = x.c ∧ p.p.x ≠ x.p.x)
    (dis : ∀ i j p, Z i p → Z j p → i = j) : Apart R x S := by
  have d (i : Fin 3) (p : Site) (h : future r (start r z i) p) : x.c ≠ p.c := by
    intro e; rw [e] at old; have := (start_props r z i).1; unfold future at h; omega
  refine ⟨m,?_,?_,?_⟩
  · intro i p t
    rcases side i p t with h|h
    · apply big; have := start_props r z i; unfold future at *; omega
    · exact (sub _ _ h).1
  · intro i t
    rcases side i x t with h|h
    · exact d i _ h rfl
    · exact (sub _ _ h).2.2 rfl
  · intro i j p t u
    rcases side i p t with a|a <;> rcases side j p u with b|b
    · exact start_dis a b
    · exact (d i _ a (sub _ _ b).2.1.symm).elim
    · exact (d j _ b (sub _ _ a).2.1.symm).elim
    · exact dis i j p a b
end Track180
