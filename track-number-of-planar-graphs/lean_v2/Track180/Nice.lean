import Track180.Faces
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.FinCases

/-!
# The two nice triangle orders (`lem:base`)

Monotone order of all triangles with the same marked track.
At a tied anchor, merge the orders one height below and above it.
Triangles with only an upper neighbour take the rank of the last
lower neighbour paired with an upper endpoint no farther right.
-/
namespace Track180
open Classical

def AtY (t : Tri) (d : ℕ) := ∃ p, Has t p ∧ p.y + 2 = (anchor t).y + d
noncomputable def col (t : Tri) (d : ℕ) : ℕ :=
  if h : AtY t d then h.choose.x else 0

def prior (n : ℕ) (a : Pt) (b x : ℕ) := ∃ p q : Pt, LEg n p q ∧
  p.y+1 = a.y ∧ q.y = a.y+1 ∧ q.x ≤ b ∧ p.x = x
noncomputable def cut (n : ℕ) (a : Pt) (b : ℕ) :=
  ((Finset.range (3 * width n + 1)).filter (prior n a b)).sup id

noncomputable def low (n : ℕ) (t : Tri) :=
  if AtY t 1 then col t 1 else cut n (anchor t) (col t 3)

abbrev FaceKey := Pair ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ
noncomputable def faceKey (n : ℕ) (t : Tri) : FaceKey :=
  toLex ((anchor t).pos,toLex (low n t,toLex (col t 3,toLex (col t 0,col t 4))))

variable {n : ℕ} {t u : Tri} {p q : Pt} {d : ℕ}

theorem cut_mono (a : Pt) {b b' : ℕ} (le : b ≤ b') : cut n a b ≤ cut n a b' := by
  apply Finset.sup_le
  intro x hx
  obtain ⟨hx,p,q,e,l,r,h,z⟩ := Finset.mem_filter.mp hx
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hx,p,q,e,l,r,h.trans le,z⟩)

theorem le_cut {a : Pt} {b : ℕ} (e : LEg n p q) (l : p.y+1 = a.y)
    (r : q.y = a.y+1) (h : q.x ≤ b) : p.x ≤ cut n a b := by
  apply Finset.le_sup (f := id) (b := p.x)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le e.bnd),p,q,e,l,r,h,rfl⟩

theorem cut_le {a : Pt} {b : ℕ} (e : LEg n p q) (l : p.y+1 = a.y)
    (r : q.y = a.y+1) (h : b < q.x) : cut n a b ≤ p.x := by
  apply Finset.sup_le
  intro x hx
  obtain ⟨-,v,w,f,j,k,g,rfl⟩ := Finset.mem_filter.mp hx
  exact le_of_not_gt (fun lt => e.nx f (by omega) (by omega) lt (g.trans_lt h))

namespace Clique

theorem col_eq (g : Clique n t) (hp : Has t p)
    (hy : p.y + 2 = (anchor t).y + d) : col t d = p.x := by
  have h : AtY t d := ⟨p,hp,hy⟩
  rw [col,dif_pos h]
  have a := h.choose_spec
  exact congrArg Pt.x (g.uniq a.1 hp (by unfold Pt.b; omega))

theorem other (g : Clique n t) (hp : Has t p) (ne : p.y ≠ (anchor t).y) :
    ∃ q, Has t q ∧ q.y ≠ p.y ∧ q.y ≠ (anchor t).y := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,hj⟩ := g.anc.1
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨t k, ⟨_,rfl⟩,fun e => (g k i ki).2 ((g k i ki).1.sp.2.2 e), ?_⟩
  rw [← hj]
  exact fun e => (g k j kj).2 ((g k j kj).1.sp.2.2 e)

theorem low_eq (g : Clique n t) (hp : Has t p) (hy : p.y+1 = (anchor t).y) :
    low n t = p.x := by
  have h : AtY t 1 := ⟨p,hp,by omega⟩
  rw [low,if_pos h,g.col_eq hp (by omega)]

theorem at_low (g : Clique n t) (h : AtY t 1) :
    ∃ p, Has t p ∧ p.y+1 = (anchor t).y ∧ low n t = p.x := by
  obtain ⟨p,hp,hy⟩ := h
  exact ⟨p,hp,by omega,g.low_eq hp (by omega)⟩

theorem high_mono (g : Clique n t) (f : Clique n u) (eq : anchor t = anchor u)
    (hp : Has t p) (hq : Has u q) (a : p.y = (anchor t).y+1) (b : q.y = (anchor u).y+1)
    (lt : p.x < q.x) : low n t ≤ low n u := by
  have y := congrArg Pt.y eq
  by_cases l : AtY t 1
  · obtain ⟨v,hv,lv,ev⟩ := g.at_low l
    have e := g.edge hv hp (by intro j; subst v; omega)
    rw [ev]
    by_cases r : AtY u 1
    · obtain ⟨w,hw,lw,ew⟩ := f.at_low r
      have d := f.edge hw hq (by intro j; subst w; omega)
      rw [ew]
      exact le_of_not_gt (fun h => e.flip.nx d.flip (by omega) (by omega) lt h)
    · rw [low,if_neg r,f.col_eq hq (by omega)]
      exact le_cut e (by omega) (by omega) lt.le
  · rw [low,if_neg l,eq,g.col_eq hp (by omega)]
    by_cases r : AtY u 1
    · obtain ⟨w,hw,lw,ew⟩ := f.at_low r
      have d := f.edge hw hq (by intro j; subst w; omega)
      rw [ew]
      exact cut_le d lw b lt
    · rw [low,if_neg r,f.col_eq hq (by omega)]
      exact cut_mono _ lt.le

theorem low_pair (g : Clique n t) (hp : Has t p) (h : p.y+2 = (anchor t).y) :
    AtY t 1 ∧ col t 3 = 0 := by
  obtain ⟨q,hq,y,z⟩ := g.other hp (by omega)
  have := g.near hq hp
  have := g.near g.anc.1 hq
  refine ⟨⟨q,hq,by omega⟩, ?_⟩
  apply dif_neg
  rintro ⟨v,hv,e⟩
  have := g.near hv hp
  omega

theorem high_pair (g : Clique n t) (hp : Has t p) (h : p.y = (anchor t).y+2) :
    AtY t 3 ∧ col t 0 = 0 := by
  obtain ⟨q,hq,y,z⟩ := g.other hp (by omega)
  have := g.near hp hq
  have := g.near hq g.anc.1
  refine ⟨⟨q,hq,by omega⟩, ?_⟩
  apply dif_neg
  rintro ⟨v,hv,e⟩
  have := g.near hp hv
  omega

theorem tied (g : Clique n t) (f : Clique n u) (eq : anchor t = anchor u)
    (hp : Has t p) (hq : Has u q) (y : p.y = q.y) (lt : p.x < q.x) :
    faceKey n t < faceKey n u := by
  have ha := congrArg Pt.y eq
  simp only [faceKey,Prod.Lex.lt_iff,ofLex_toLex,eq,lt_self_iff_false,false_or,true_and]
  have := g.near hp g.anc.1
  have := g.near g.anc.1 hp
  rcases (show p.y + 2 = (anchor t).y ∨ p.y + 1 = (anchor t).y ∨ p.y = (anchor t).y ∨
      p.y = (anchor t).y + 1 ∨ p.y = (anchor t).y + 2 by omega) with h|h|h|h|h
  · obtain ⟨l,a⟩ := g.low_pair hp h
    obtain ⟨r,b⟩ := f.low_pair hq (by omega)
    obtain ⟨v,hv,lv,ev⟩ := g.at_low l
    obtain ⟨w,hw,lw,ew⟩ := f.at_low r
    have e := g.edge hp hv (by intro j; subst v; omega)
    have d := f.edge hq hw (by intro j; subst w; omega)
    have le := le_of_not_gt (fun z => e.nx d y (by omega) lt z)
    have := g.col_eq (d := 0) hp (by omega)
    have := f.col_eq (d := 0) hq (by omega)
    omega
  · exact .inl (by rw [g.low_eq hp h,f.low_eq hq (by omega)]; exact lt)
  · have a := g.uniq hp g.anc.1 (by unfold Pt.b; omega)
    have b := f.uniq hq f.anc.1 (by unfold Pt.b; omega)
    rw [a,eq,← b] at lt
    exact (lt_irrefl _ lt).elim
  · have := g.high_mono f eq hp hq h (by omega) lt
    have := g.col_eq (d := 3) hp (by omega)
    have := f.col_eq (d := 3) hq (by omega)
    omega
  · obtain ⟨⟨v,hv,lv⟩,a⟩ := g.high_pair hp h
    obtain ⟨⟨w,hw,lw⟩,b⟩ := f.high_pair hq (by omega)
    have e := g.edge hp hv (by intro j; subst v; omega)
    have d := f.edge hq hw (by intro j; subst w; omega)
    have le := le_of_not_gt (fun z => e.nx d y (by omega) lt z)
    have := g.col_eq (d := 3) hv lv
    have := f.col_eq (d := 3) hw lw
    have := g.col_eq (d := 4) hp (by omega)
    have := f.col_eq (d := 4) hq (by omega)
    have ll : low n t ≤ low n u := by
      have l : ¬ AtY t 1 := by
        rintro ⟨z,hz,h'⟩
        have := g.near hp hz
        omega
      have r : ¬ AtY u 1 := by
        rintro ⟨z,hz,h'⟩
        have := f.near hq hz
        omega
      rw [low, if_neg l,low,if_neg r,eq]
      exact cut_mono _ (by omega)
    omega

/-- The face key is strictly increasing in every shared track. -/
theorem nice (g : Clique n t) (f : Clique n u) (eq : mark t = mark u)
    (hp : Has t p) (hq : Has u q) (b : p.b = q.b) (lt : p.pos < q.pos) :
    faceKey n t < faceKey n u := by
  have k := g.anc.2.trans (eq.trans f.anc.2.symm)
  rcases lt_trichotomy (anchor t).pos (anchor u).pos with l|e|l
  · exact Prod.Lex.left _ _ l
  · have z := Pt.pos_inj e
    have := g.near hp g.anc.1
    have := g.near g.anc.1 hp
    have := f.near hq f.anc.1
    have := f.near f.anc.1 hq
    have := congrArg Pt.y z
    unfold Pt.b at b
    simp only [Pt.pos,Prod.Lex.lt_iff,ofLex_toLex] at lt
    exact g.tied f z hp hq (by omega) (by omega)
  · by_cases c : p.b = (anchor t).b
    · rw [g.uniq hp g.anc.1 c, f.uniq hq f.anc.1 (b.symm.trans (c.trans k))] at lt
      exact (lt_asymm lt l).elim
    have e := g.edge hp g.anc.1 (fun z => c (congrArg Pt.b z))
    have d := f.edge hq f.anc.1 (fun z => c (b.trans ((congrArg Pt.b z).trans k.symm)))
    exact (not_le_of_gt l (e.mono d b k lt)).elim
end Clique
end Track180
