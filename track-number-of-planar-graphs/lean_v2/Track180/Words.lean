import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

/-!
# Ordering the tree of words (`lem:words`)

Number each child after its parent. A state stores the previous and
current colours. Insert words in numerical order, using rational
positions so earlier orders stay fixed.
-/
namespace Track180.Words
open Classical
noncomputable section
variable {c : ℕ}

def child (p : ℕ) (i : Fin c) := c * p + i.val + 1

theorem grows (p : ℕ) (i : Fin c) : p < child p i := by
  have := Nat.mul_le_mul_right p (show 1 ≤ c by have := i.isLt; omega)
  unfold child; omega

theorem unpack {p q : ℕ} {i j : Fin c} (h : child p i = child q j) :
    p = q ∧ i = j := by
  have eq := Nat.succ.inj h
  have a := congrArg (· / c) eq
  have b := congrArg (· % c) eq
  have cp : 0 < c := by omega
  simp only [Nat.mul_add_div cp,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt,
    Nat.add_zero] at a
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at b
  exact ⟨a,Fin.ext b⟩

abbrev Hue (c : ℕ) := Fin (c+2)
abbrev State (c : ℕ) := {z : Hue c × Hue c // z.1 ≠ z.2}

def step (z : State c) (i : Fin c) : State c :=
  let k := (Fin.exists_succAbove_eq z.property).choose
  ⟨(z.val.2, z.val.2.succAbove (k.succAbove i)), (Fin.succAbove_ne _ _).symm⟩

def state (c : ℕ) (p : ℕ) : State c :=
  if h : ∃ q i, p = child (c := c) q i then
    step (state c h.choose) h.choose_spec.choose
  else ⟨(0,1),by simp⟩
termination_by p
decreasing_by
  have e := h.choose_spec.choose_spec
  exact lt_of_lt_of_eq (grows h.choose h.choose_spec.choose) e.symm

theorem down (p : ℕ) (i : Fin c) : state c (child p i) = step (state c p) i := by
  rw [state]; split
  · rename_i h
    obtain ⟨e,f⟩ := unpack h.choose_spec.choose_spec
    exact congr (congrArg (fun v => step (state c v)) e.symm) f.symm
  · rename_i h; exact (h ⟨p,i,rfl⟩).elim

def color (c p : ℕ) := (state c p).val.2

theorem distinct (p : ℕ) (i : Fin c) : color c p ≠ color c (child p i) := by
  unfold color; rw [down]; exact (Fin.succAbove_ne _ _).symm

theorem siblings {p : ℕ} {i j : Fin c} (h : color c (child p i) = color c (child p j)) :
    i = j := by
  simp only [color,down,step,Fin.succAbove_right_inj] at h
  exact h

theorem skip (p : ℕ) (i j : Fin c) : color c p ≠ color c (child (child p i) j) := by
  let z := state c (child p i)
  have e : color c p = z.val.1 := by simp [z,color,down,step]
  rw [e]
  unfold color; rw [down]
  exact fun h => (Fin.succAbove_ne _ j)
    (Fin.succAbove_right_inj.mp (h.symm.trans (Fin.exists_succAbove_eq z.property).choose_spec.symm))

def Edge (c u v : ℕ) := (∃ i : Fin c, v = child u i) ∨ ∃ i : Fin c, u = child v i

variable {a b d e : ℕ}
theorem Edge.flip (h : Edge c a b) : Edge c b a := h.symm

/-- Between any two colours, each word has at most one partner. -/
theorem Edge.matching (h : Edge c a b) (g : Edge c a d) (eq : color c b = color c d) :
    b = d := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases g with ⟨j,rfl⟩|⟨j,g⟩
  · rw [siblings eq]
  · exact (skip d j i (by rw [← g]; exact eq.symm)).elim
  · exact (skip b i j eq).elim
  · exact (unpack g).1

theorem Edge.lower (h : Edge c a b) (le : b ≤ a) : ∃ i : Fin c, a = child b i :=
  h.resolve_left (by rintro ⟨i,rfl⟩; exact not_le_of_gt (grows a i) le)

private theorem cut (n : ℕ) (r : ℕ → ℚ) (lo hi : ℕ → Prop)
    (sep : ∀ a ≤ n, lo a → ∀ b ≤ n, hi b → r a < r b) :
    ∃ x : ℚ, (∀ a ≤ n, r a ≠ x) ∧ (∀ a ≤ n, lo a → r a < x) ∧
      ∀ a ≤ n, hi a → x < r a := by
  let s := Finset.range (n+1)
  have mem (a) : a ∈ s ↔ a ≤ n := by simp [s,Nat.lt_succ_iff]
  obtain ⟨l,hl,hh⟩ : ∃ l : ℚ, (∀ a ≤ n, lo a → r a ≤ l) ∧ ∀ a ≤ n, hi a → l < r a := by
    by_cases h : (s.filter lo).Nonempty
    · obtain ⟨a,t,m⟩ := Finset.exists_max_image _ r h
      obtain ⟨ha,b⟩ := Finset.mem_filter.mp t
      exact ⟨r a,fun d hd e => m d (Finset.mem_filter.mpr ⟨(mem d).mpr hd,e⟩),
        sep a ((mem a).mp ha) b⟩
    obtain ⟨a,_,m⟩ := Finset.exists_min_image s r ⟨0,(mem 0).mpr (by omega)⟩
    obtain ⟨z,hz⟩ := exists_lt (r a)
    exact ⟨z,fun d hd e => (h ⟨d,Finset.mem_filter.mpr ⟨(mem d).mpr hd,e⟩⟩).elim,
      fun d hd _ => lt_of_lt_of_le hz (m d ((mem d).mpr hd))⟩
  obtain ⟨x,hx,k⟩ : ∃ x, l < x ∧ ∀ a ≤ n, l < r a → x < r a := by
    by_cases h : (s.filter fun a => l < r a).Nonempty
    · obtain ⟨a,t,m⟩ := Finset.exists_min_image _ r h
      obtain ⟨x,hx,u⟩ := exists_between (Finset.mem_filter.mp t).2
      exact ⟨x,hx,fun d hd e => lt_of_lt_of_le u (m d (Finset.mem_filter.mpr ⟨(mem d).mpr hd,e⟩))⟩
    obtain ⟨x,u⟩ := exists_gt l
    exact ⟨x,u,fun a ha e => (h ⟨a,Finset.mem_filter.mpr ⟨(mem a).mpr ha,e⟩⟩).elim⟩
  exact ⟨x,fun a ha e => (k a ha (e.symm ▸ hx)).ne e.symm,
    fun a ha h => lt_of_le_of_lt (hl a ha h) hx, fun a ha h => k a ha (hh a ha h)⟩

structure Good (c n : ℕ) (r : ℕ → ℚ) : Prop where
  inj : ∀ {a b}, a ≤ n → b ≤ n → r a = r b → a = b
  mono : ∀ {a b d e}, a ≤ n → b ≤ n → d ≤ n → e ≤ n → Edge c a b → Edge c d e →
    color c a = color c d → color c b = color c e → (r a < r d ↔ r b < r e)

variable {n : ℕ} {r : ℕ → ℚ}
/-- Insert word `n + 1` in the order prescribed by its parent. The new
position avoids the finitely many ranks already in use. -/
private theorem insertRank (h : Good c n r) :
    ∃ x : ℚ, (∀ a ≤ n, r a ≠ x) ∧
      ∀ {p d e}, p ≤ n → d ≤ n → e ≤ n → Edge c (n+1) p → Edge c d e →
      color c (n+1) = color c d → color c p = color c e →
      (x < r d ↔ r p < r e) ∧ (r d < x ↔ r e < r p) := by
  let pair (a b : ℕ) := ∃ p ≤ n, b ≤ n ∧ Edge c (n+1) p ∧ Edge c a b ∧
    color c (n+1) = color c a ∧ color c p = color c b
  let lo (a : ℕ) := ∃ b, pair a b ∧ ∃ p ≤ n, Edge c (n+1) p ∧ r b < r p
  let hi (a : ℕ) := ∃ b, pair a b ∧ ∃ p ≤ n, Edge c (n+1) p ∧ r p < r b
  have uniq {p q} (u : p ≤ n) (v : q ≤ n) (a : Edge c (n+1) p) (b : Edge c (n+1) q) : p = q := by
    obtain ⟨_,l⟩ := a.lower (by omega)
    obtain ⟨_,k⟩ := b.lower (by omega)
    exact (unpack (l.symm.trans k)).1
  have sep : ∀ a ≤ n, lo a → ∀ b ≤ n, hi b → r a < r b := by
    rintro a ha ⟨u,⟨p,hp,hu,f,g,x,y⟩,i,hi',fi,lt⟩ b hb ⟨v,⟨q,hq,hv,s,t,j,k⟩,m,hm,fm,gt⟩
    rw [← uniq hp hi' f fi] at lt
    rw [← uniq hp hm f fm] at gt
    rw [← uniq hp hq f s] at k
    exact (h.mono ha hu hb hv g t (x.symm.trans j) (y.symm.trans k)).mpr (lt_trans lt gt)
  obtain ⟨x,hx,l,u⟩ := cut n r lo hi sep
  refine ⟨x,hx,?_⟩
  intro p d e hp hd he f g a b
  have z : pair d e := ⟨p,hp,he,f,g,a,b⟩
  rcases lt_trichotomy (r p) (r e) with t|t|t
  · have j := u d hd ⟨e,z,p,hp,f,t⟩
    exact ⟨iff_of_true j t,iff_of_false (not_lt_of_ge j.le) (not_lt_of_ge t.le)⟩
  · obtain rfl := h.inj hp he t
    have := f.flip.matching g.flip a
    omega
  · have j := l d hd ⟨e,z,p,hp,f,t⟩
    exact ⟨iff_of_false (not_lt_of_ge j.le) (not_lt_of_ge t.le),iff_of_true j t⟩

theorem Edge.diff (h : Edge c a b) : color c a ≠ color c b := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact distinct a i
  · exact (distinct b i).symm

private theorem extend (h : Good c n r) :
    ∃ s : ℕ → ℚ, Good c (n+1) s ∧ ∀ a ≤ n, s a = r a := by
  obtain ⟨x,ne,f⟩ := insertRank h
  let s (a : ℕ) := if a = n+1 then x else r a
  have old (a) (ha : a ≤ n) : s a = r a := if_neg (by omega)
  have new : s (n+1) = x := if_pos rfl
  have fresh (a) (ha : a ≤ n) : s a ≠ s (n+1) := by rw [old a ha,new]; exact ne a ha
  have first {b d e} (hb : b ≤ n+1) (hd : d ≤ n+1) (he : e ≤ n+1)
      (t : Edge c (n+1) b) (u : Edge c d e)
      (j : color c (n+1) = color c d) (k : color c b = color c e) :
      (s (n+1) < s d ↔ s b < s e) ∧ (s d < s (n+1) ↔ s e < s b) := by
    have hb' : b ≤ n := by have : n+1 ≠ b := fun eq => t.diff (congrArg _ eq); omega
    have he' : e ≤ n := by have : n+1 ≠ e := fun eq => t.diff ((congrArg _ eq).trans k.symm); omega
    rcases hd.eq_or_lt with rfl|hd
    · rw [t.matching u k]; simp
    have hd' : d ≤ n := by omega
    rw [new,old b hb',old d hd',old e he']
    exact f hb' hd' he' t u j k
  refine ⟨s,⟨?_,?_⟩,old⟩
  · intro a b ha hb eq
    rcases ha.eq_or_lt with rfl|ha <;> rcases hb.eq_or_lt with rfl|hb
    · rfl
    · exact (fresh b (by omega) eq.symm).elim
    · exact (fresh a (by omega) eq).elim
    rw [old a (by omega),old b (by omega)] at eq
    exact h.inj (by omega) (by omega) eq
  · intro a b d e ha hb hd he t u j k
    rcases ha.eq_or_lt with rfl|ha
    · exact (first hb hd he t u j k).1
    rcases hb.eq_or_lt with rfl|hb
    · exact (first ha.le he hd t.flip u.flip k j).1.symm
    rcases hd.eq_or_lt with rfl|hd
    · exact (first he ha.le hb.le u t j.symm k.symm).2
    rcases he.eq_or_lt with rfl|he
    · exact (first hd.le hb.le ha.le u.flip t.flip k.symm j.symm).2.symm
    rw [old a (by omega),old b (by omega),old d (by omega),old e (by omega)]
    exact h.mono (by omega) (by omega) (by omega) (by omega) t u j k

private def stage (c : ℕ) : (n : ℕ) → {r // Good c n r}
  | 0 => ⟨fun _ => 0,fun a b _ => by omega,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | n+1 => ⟨_,(extend (stage c n).property).choose_spec.1⟩

def rank (c a : ℕ) := (stage c a).val a
private theorem stable (c : ℕ) (h : a ≤ n) : (stage c n).val a = rank c a := by
  induction h with
  | refl => rfl
  | @step n h ih => exact ((extend (stage c n).property).choose_spec.2 a h).trans ih

theorem inj (h : rank c a = rank c b) : a = b := by
  rw [← stable c (show a ≤ a+b by omega), ← stable c (show b ≤ a+b by omega)] at h
  exact (stage c (a+b)).property.inj (by omega) (by omega) h

/-- The two orders on a matching agree (`lem:words`, part (b)). -/
theorem Edge.mono (g : Edge c a b) (h : Edge c d e)
    (x : color c a = color c d) (y : color c b = color c e) :
    rank c a < rank c d ↔ rank c b < rank c e := by
  have t := (stage c (a+b+d+e)).property.mono (by omega) (by omega) (by omega) (by omega) g h x y
  rwa [stable c (by omega : a ≤ a+b+d+e),stable c (by omega : b ≤ a+b+d+e),
    stable c (by omega : d ≤ a+b+d+e),stable c (by omega : e ≤ a+b+d+e)] at t
end
end Track180.Words
