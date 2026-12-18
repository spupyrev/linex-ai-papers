import Track180.Local
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Prod.Lex

/-!
# Local edges and attachment triangles (`lem:labels`)

Three intervals share the root at height two. Ordering points by height
and then horizontal coordinate gives five tracks after reduction modulo
five. Every triangle has a unique vertex on its marked track.
-/
namespace Track180

def origin : Pt := ⟨2,0⟩
def seed (n : ℕ) (i : Fin 3) : Gap := ⟨origin,origin,i.val * width n,n⟩
theorem seed_ok (n i) : (seed n i).Ok :=
  ⟨by simp [seed], fun _ => rfl, fun e => (lt_irrefl _ e).elim, fun e => (lt_irrefl _ e).elim⟩

def LEg (n : ℕ) (p q : Pt) := ∃ i, (seed n i).Edge p q
abbrev Pair := ℕ ×ₗ ℕ
def Pt.pos (p : Pt) : Pair := toLex (p.y,p.x)
theorem Pt.pos_inj {p q : Pt} (e : p.pos = q.pos) : p = q := by
  cases p; cases q; simpa [pos] using e

variable {n : ℕ} {p q u v : Pt}
theorem LEg.flip (e : LEg n p q) : LEg n q p := by
  obtain ⟨i,e⟩ := e
  exact ⟨i,e.flip⟩
theorem LEg.sp (e : LEg n p q) :
    p.y ≤ q.y+2 ∧ q.y ≤ p.y+2 ∧ (p.y = q.y → p = q) := by
  obtain ⟨i,e⟩ := e
  exact e.span (seed_ok n i)

theorem LEg.bnd (e : LEg n p q) : p.x ≤ 3 * width n := by
  obtain ⟨i,e⟩ := e
  have h := e.mem (seed_ok n i)
  have l := Nat.mul_le_mul_right (width n) (show i.val ≤ 2 by omega)
  simp only [Gap.Mem, Gap.hi, seed, origin] at h
  rcases h with rfl|rfl|h <;> simp; omega

theorem sep_seed {i j : Fin 3} (ij : i < j) (e : (seed n i).Edge p q)
    (f : (seed n j).Edge u v) (h : p.y = u.y) : p.x ≤ u.x := by
  have a := e.mem (seed_ok n i)
  have b := f.mem (seed_ok n j)
  have z := Nat.mul_le_mul_right (width n) (show i.val+1 ≤ j.val from ij)
  rw [Nat.add_mul, one_mul] at z
  simp only [Gap.Mem, Gap.hi, seed, origin, min_self] at a b
  rcases a with rfl|rfl|a <;> rcases b with rfl|rfl|b <;> simp at * <;> omega

theorem LEg.nx (e : LEg n p q) (f : LEg n u v) (h : p.y = u.y) (k : q.y = v.y)
    (x : p.x < u.x) (y : v.x < q.x) : False := by
  obtain ⟨i,e⟩ := e
  obtain ⟨j,f⟩ := f
  rcases lt_trichotomy i j with less|rfl|more
  · exact (not_le_of_gt y) (sep_seed less e.flip f.flip k)
  · exact e.nx f (seed_ok _ _) h k x y
  · exact (not_le_of_gt x) (sep_seed more f e h.symm)

theorem LEg.mono (e : LEg n p q) (f : LEg n u v) (h : p.b = u.b) (k : q.b = v.b)
    (x : p.pos < u.pos) : q.pos ≤ v.pos := by
  by_contra! bad
  simp only [Pt.pos, Prod.Lex.lt_iff, ofLex_toLex] at x bad
  have a := e.sp
  have b := f.sp
  unfold Pt.b at h k
  exact e.nx f (by omega) (by omega) (by omega) (by omega)

abbrev Tri := Fin 3 → Pt
def Clique (n : ℕ) (t : Tri) : Prop :=
  ∀ i j, i ≠ j → LEg n (t i) (t j) ∧ t i ≠ t j
def Has (t : Tri) (p : Pt) := ∃ i, t i = p
def contains (t : Tri) (b : ℕ) := ∃ i, (t i).b = b
noncomputable def mark (t : Tri) : ℕ := open Classical in if contains t 2 then 2 else 4
noncomputable def anchor (t : Tri) : Pt := open Classical in
  if h : contains t (mark t) then t h.choose else t 0

namespace Clique
variable {t : Tri} (g : Clique n t)
include g
theorem edge (hp : Has t p) (hq : Has t q) (ne : p ≠ q) : LEg n p q := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  exact (g i j (fun e => ne (congrArg _ e))).1

theorem near (hp : Has t p) (hq : Has t q) : p.y ≤ q.y + 2 := by
  by_cases e : p = q
  · subst q; omega
  exact (g.edge hp hq e).sp.1

theorem uniq (hp : Has t p) (hq : Has t q) (h : p.b = q.b) : p = q := by
  by_contra ne
  have a := (g.edge hp hq ne).sp
  unfold Pt.b at h
  exact ne (a.2.2 (by omega))

theorem marked : contains t (mark t) := by
  classical
  unfold mark
  split
  · assumption
  rename_i h
  by_contra f
  have no (i : Fin 3) : (t i).y % 5 ≠ 2 ∧ (t i).y % 5 ≠ 4 :=
    ⟨fun e => h ⟨i,e⟩,fun e => f ⟨i,e⟩⟩
  have dif (i j : Fin 3) (ne : i ≠ j) :
      (t i).y ≤ (t j).y+2 ∧ (t j).y ≤ (t i).y+2 ∧ (t i).y ≠ (t j).y := by
    obtain ⟨a,b,c⟩ := (g i j ne).1.sp
    exact ⟨a,b,fun h => (g i j ne).2 (c h)⟩
  have := no 0
  have := no 1
  have := no 2
  have := dif 0 1 (by decide)
  have := dif 0 2 (by decide)
  have := dif 1 2 (by decide)
  omega

theorem anc : Has t (anchor t) ∧ (anchor t).b = mark t := by
  simp only [anchor, dif_pos g.marked]
  exact ⟨⟨_,rfl⟩,g.marked.choose_spec⟩
end Clique
end Track180
