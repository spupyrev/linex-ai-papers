import Track180.Nice
import Mathlib.Data.List.Lex

/-!
# Ordering components (`sec:wrapping`)

A component address records the successive attachment triangles and
tie breakers. Compare addresses by length, then lexicographically. At
equal endpoint heights, the nice order controls edges to child components.
-/
namespace Track180
open Classical
abbrev Stamp := FaceKey ×ₗ ℕ
abbrev Addr := List Stamp
def addrKey (a : Addr) : ℕ ×ₗ Addr := toLex (a.length,a)

private theorem lex_add {a b : Addr} (eq : a.length = b.length)
    (h : List.Lex (· < ·) a b) (x y : Stamp) :
    List.Lex (· < ·) (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => simp at eq
  | rel r => exact .rel r
  | cons _ ih => exact .cons (ih (by simpa using eq))

theorem addr_add {a b : Addr} (h : addrKey a < addrKey b) (x y : Stamp) :
    addrKey (a ++ [x]) < addrKey (b ++ [y]) := by
  simp only [addrKey,Prod.Lex.lt_iff,ofLex_toLex,List.length_append,List.length_singleton] at *
  rcases h with h|⟨e,h⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega,lex_add e h x y⟩

theorem addr_last (a : Addr) {x y : Stamp} (h : x < y) :
    addrKey (a ++ [x]) < addrKey (a ++ [y]) := by
  rw [Prod.Lex.lt_iff]; right; refine ⟨by simp [addrKey], ?_⟩
  exact List.Lex.append_left _ (List.Lex.rel h) a

structure Block where
  h : ℕ
  addr : Addr
structure Site where
  c : Block
  p : Pt

abbrev SiteOrder := (ℕ ×ₗ Addr) ×ₗ Pair
def Site.pos (v : Site) : SiteOrder := toLex (addrKey v.c.addr,v.p.pos)

noncomputable def advance (t : Tri) : ℕ := if contains t 2 then 1 else 2
noncomputable def Block.child (c : Block) (n : ℕ) (t : Tri) (j : ℕ) : Block :=
  ⟨c.h + advance t, c.addr ++ [toLex (faceKey n t,j)]⟩

def Same (n : ℕ) (a b : Site) := a.c = b.c ∧ LEg n a.p b.p
def Up (n : ℕ) (a b : Site) :=
  ∃ t j, Clique n t ∧ Has t a.p ∧ b.c = a.c.child n t j

variable {a b c d : Site} {n : ℕ}

theorem Same.flip (e : Same n a b) : Same n b a := ⟨e.1.symm,e.2.flip⟩

theorem Same.mono (e : Same n a b) (f : Same n c d) (ac : a.p.b = c.p.b)
    (bd : b.p.b = d.p.b) (h : a.pos < c.pos) : b.pos ≤ d.pos := by
  rw [Prod.Lex.lt_iff] at h; rw [Prod.Lex.le_iff]; simp only [Site.pos, ← e.1, ← f.1, ofLex_toLex] at h ⊢
  exact h.imp_right fun z => ⟨z.1,e.2.mono f.2 ac bd z.2⟩

theorem Up.bounds (e : Up n a b) :
    a.c.h < b.c.h ∧ b.c.h ≤ a.c.h + 2 ∧ (a.p.b = 2 → b.c.h = a.c.h+1) := by
  obtain ⟨t,j,g,⟨i,hi⟩,e⟩ := e
  rw [e]
  simp only [Block.child,advance]
  split
  · omega
  · rename_i h
    exact ⟨by omega,le_rfl,fun b => (h ⟨i,hi ▸ b⟩).elim⟩

theorem Up.mono (e : Up n a b) (f : Up n c d) (ac : a.p.b = c.p.b)
    (s : a.c.h = c.c.h) (z : b.c.h = d.c.h) (h : a.pos < c.pos) : b.pos < d.pos := by
  obtain ⟨t,i,g,p,e⟩ := e
  obtain ⟨u,j,f,q,r⟩ := f
  have jump : advance t = advance u := by rw [e,r] at z; simp [Block.child,s] at z; exact z
  have m : mark t = mark u := by
    unfold advance at jump
    unfold mark
    split_ifs at * <;> simp_all
  rw [Prod.Lex.lt_iff] at h; simp only [Site.pos,ofLex_toLex] at h
  unfold Site.pos
  rw [e,r]
  apply Prod.Lex.left
  rcases h with less|⟨eq,less⟩
  · exact addr_add less _ _
  · have ee : a.c.addr = c.c.addr := congrArg (fun x => (ofLex x).2) eq
    simp only [Block.child,ee]
    exact addr_last _ (Prod.Lex.left _ _ (g.nice f m p q ac less))

theorem site_inj (h : a.c.h = b.c.h) (e : a.pos = b.pos) : a = b := by
  simp only [Site.pos,addrKey,toLex_inj,Prod.mk.injEq] at e
  have w := Pt.pos_inj e.2
  obtain ⟨⟨-,x⟩,-⟩ := e
  obtain ⟨⟨_,_⟩,_⟩ := a; obtain ⟨⟨_,_⟩,_⟩ := b; simp_all
end Track180
