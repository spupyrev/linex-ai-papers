import Track180.Host
import Track180.Partition
import Track180.Basic

/-!
# Wrapping the ports into 60 tracks (`lem:quotient`)

A port consists of a tripod site and a slot. The relation `Link` lists
the allowed contacts. The period of a slot depends on its label and
whether it can meet a preceding level (`tab:periods`).
-/
namespace Track180

/-- Slots are numbered from zero. -/
structure Port where
  site : Site
  s : Fin 3

namespace Port
variable {n : ℕ} {a b c d : Port}

def back (a : Port) : Prop := a.site.p.b = 2 ∨ a.s = 0 ∨
    (a.s = 1 ∧ (a.site.p.b = 1 ∨ a.site.p.b = 4))

def Link (n : ℕ) (a b : Port) :=
  a.site = b.site ∨ Same n a.site b.site ∨
  (Up n a.site b.site ∧ b.back) ∨ (Up n b.site a.site ∧ a.back)

theorem Link.flip (e : Link n a b) : Link n b a := by
  rcases e with e|e|e|e
  · exact .inl e.symm
  · exact .inr (.inl e.flip)
  · exact .inr (.inr (.inr e))
  · exact .inr (.inr (.inl e))

def H (a : Port) := a.site.c.h
def B (a : Port) := a.site.p.b
def key (a : Port) : ℕ ×ₗ SiteOrder := toLex (a.H,a.site.pos)

theorem Link.sameH (e : Link n a b) (h : a.H = b.H) :
    a.site = b.site ∨ Same n a.site b.site := by
  rcases e with e|e|e|e
  · exact .inl e
  · exact .inr e
  · exact (e.1.bounds.1.ne h).elim
  · exact (e.1.bounds.1.ne h.symm).elim

theorem Link.upH (e : Link n a b) (h : a.H < b.H) : Up n a.site b.site ∧ b.back := by
  rcases e with e|e|e|e
  · exact (h.ne (congrArg (fun s => s.c.h) e)).elim
  · exact (h.ne (congrArg Block.h e.1)).elim
  · exact e
  · exact (lt_asymm h e.1.bounds.1).elim

theorem Link.sameB (e : Link n a b) (h : a.H = b.H) (k : a.B = b.B) :
    a.site = b.site := by
  rcases e.sameH h with eq|⟨z,f⟩
  · exact eq
  have v := f.sp
  unfold B Pt.b at k
  have w := v.2.2 (by omega)
  obtain ⟨⟨_,_⟩,_⟩ := a; obtain ⟨⟨_,_⟩,_⟩ := b; simp_all

theorem Link.nx (e : Link n a b) (f : Link n c d) (h : a.H = c.H) (k : b.H = d.H)
    (l : a.B = c.B) (r : b.B = d.B) (x : a.site.pos < c.site.pos)
    (y : d.site.pos < b.site.pos) : False := by
  rcases lt_trichotomy a.H b.H with less|eq|more
  · exact lt_asymm ((e.upH less).1.mono (f.upH (by omega)).1 l h k x) y
  · have z : c.H = d.H := by omega
    by_cases t : a.B = b.B
    · rw [e.sameB eq t, f.sameB z (l.symm.trans (t.trans r))] at x
      exact lt_asymm x y
    have g : Same n a.site b.site :=
      (e.sameH eq).resolve_left (fun w => t (congrArg (fun i => i.p.b) w))
    have j : Same n c.site d.site :=
      (f.sameH z).resolve_left (fun w => t (l.trans ((congrArg (fun i => i.p.b) w).trans r.symm)))
    exact not_le_of_gt y (g.mono j l r x)
  · exact lt_asymm ((f.flip.upH (by omega)).1.mono (e.flip.upH more).1 r.symm k.symm h.symm y) x

def period (l i : ℕ) : ℕ :=
  if l = 2 then 4 else
  if i = 0 ∨ (i = 1 ∧ (l = 1 ∨ l = 4)) then 5 else 3

def off (l i : ℕ) : ℕ :=
  (if l = 0 then 0 else if l = 1 then 11 else if l = 2 then 24 else
   if l = 3 then 36 else 47) +
  (if i = 0 then 0 else if i = 1 then period l 0 else period l 0 + period l 1)

theorem pack_bound (l : Fin 5) (i : Fin 3) : off l i + period l i ≤ 60 := by
  fin_cases l <;> fin_cases i <;> decide

theorem pack_disjoint (l m : Fin 5) (i j : Fin 3) :
    l = m ∧ i = j ∨ off l i + period l i ≤ off m j ∨ off m j + period m j ≤ off l i := by
  revert l m i j; decide

theorem bound (a : Port) : a.B < 5 := Nat.mod_lt _ (by decide)
theorem sizes (l i : ℕ) : period l i = 3 ∨ period l i = 4 ∨ period l i = 5 := by
  unfold period; split_ifs <;> decide

def code (a : Port) : Fin 60 := ⟨off a.B a.s + a.H % period a.B a.s, by
  have e : off a.B a.s + period a.B a.s ≤ 60 := pack_bound ⟨_,a.bound⟩ a.s
  have := sizes a.B a.s
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) _) e⟩

theorem unpack (e : a.code = c.code) :
    a.B = c.B ∧ a.s = c.s ∧ a.H % period a.B a.s = c.H % period a.B a.s := by
  have h := congrArg Fin.val e
  simp only [code] at h
  have u := sizes a.B a.s
  have v := sizes c.B c.s
  have j := Nat.mod_lt a.H (show 0 < period a.B a.s by omega)
  have k := Nat.mod_lt c.H (show 0 < period c.B c.s by omega)
  have z : (a.B = c.B ∧ a.s = c.s) ∨ off a.B a.s + period a.B a.s ≤ off c.B c.s ∨
      off c.B c.s + period c.B c.s ≤ off a.B a.s := by
    simpa only [Fin.mk.injEq] using pack_disjoint ⟨_,a.bound⟩ ⟨_,c.bound⟩ a.s c.s
  rcases z with ⟨l,m⟩|w|w
  · rw [←l,←m] at h
    exact ⟨l,m,Nat.add_left_cancel h⟩
  · omega
  · omega


theorem Link.bds (e : Link n a b) : a.H ≤ b.H + 2 ∧ b.H ≤ a.H+2 ∧
    (a.B = 2 → b.H ≤ a.H+1) ∧ (b.H < a.H → a.back) := by
  rcases lt_trichotomy a.H b.H with h|h|h
  · obtain ⟨-,le,u⟩ := (e.upH h).1.bounds
    exact ⟨by omega,le,fun z => (u z).le, fun x => (lt_asymm x h).elim⟩
  · exact ⟨by omega,by omega,fun _ => by omega,fun x => (x.ne h.symm).elim⟩
  · exact ⟨(e.flip.upH h).1.bounds.2.1,by omega,fun _ => by omega,fun _ => (e.flip.upH h).2⟩

theorem apart (e : a.code = c.code) (lt : a.H < c.H) :
    a.H + period a.B a.s ≤ c.H := by
  have eq := (unpack e).2.2
  rcases sizes a.B a.s with p|p|p <;> rw [p] at eq ⊢ <;> omega

theorem Link.advanceH (e : Link n a b) (f : Link n c d) (ac : a.code = c.code)
    (lt : a.H < c.H) : b.H < d.H := by
  have z := apart ac lt
  obtain ⟨l,r,-⟩ := unpack ac
  obtain ⟨_,u,x,_⟩ := e.bds
  obtain ⟨v,_,_,y⟩ := f.bds
  have back' : d.H < c.H → a.B = 2 ∨ a.s.val = 0 ∨
      a.s.val = 1 ∧ (a.B = 1 ∨ a.B = 4) := by
    rw [l,r]
    simpa only [back,B,Fin.ext_iff,Fin.val_zero,Fin.val_one] using y
  unfold period at z
  split_ifs at z <;> omega

theorem Link.key_lt (e : Link n a b) (f : Link n c d) (ac : a.code = c.code)
    (bd : b.code = d.code) (x : a.key < c.key) (y : d.key < b.key) : False := by
  rw [Prod.Lex.lt_iff] at x y
  simp only [key,ofLex_toLex] at x y
  rcases x with h|⟨h,x⟩
  · have := e.advanceH f ac h; omega
  rcases y with k|⟨k,y⟩
  · have := f.flip.advanceH e.flip bd.symm k; omega
  exact e.nx f h k.symm (unpack ac).1 (unpack bd).1 x y

theorem Link.code_eq (e : Link n a b) (h : a.code = b.code) : a = b := by
  have eq : a.H = b.H := by
    obtain ⟨u,v,-⟩ := e.bds
    rcases lt_trichotomy a.H b.H with l|l|l
    · have := apart h l; have := sizes a.B a.s; omega
    · exact l
    · have := apart h.symm l; have := sizes b.B b.s; omega
  have w := e.sameB eq (unpack h).1
  have s := (unpack h).2.1
  cases a; cases b; simp_all

theorem key_inj (h : a.code = b.code) (e : a.key = b.key) : a = b := by
  simp only [key,toLex_inj,Prod.mk.injEq] at e
  have w := site_inj e.1 e.2
  have s := (unpack h).2.1
  cases a; cases b; simp_all

end Port

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

/-- Realize the quotient on the nonempty ports with exactly the edges
induced from the triangulation. -/
noncomputable def quotientLayout (P : LayeredPartition G Port)
    (edges : ∀ {u v}, G.Adj u v → Port.Link n (P.part u) (P.part v)) :
    TrackLayout P.quotient 60 := by
  let key (a : Set.range P.part) := toLex (a.val.code,a.val.key)
  have inj : Function.Injective key := by
    intro a b e
    simp only [key,toLex_inj,Prod.mk.injEq] at e
    exact Subtype.ext (Port.key_inj e.1 e.2)
  have link : ∀ {a b}, P.quotient.Adj a b → Port.Link n a.val b.val := by
    rintro a b ⟨-,u,v,e,rfl,rfl⟩
    exact edges e
  refine ⟨fun a => a.val.code, LinearOrder.lift' key inj, ?_, ?_⟩
  · intro a b e h
    exact e.1 (Subtype.ext ((link e).code_eq h))
  · intro a b c d e f ac bd x y
    change key a < key c at x
    change key d < key b at y
    rw [Prod.Lex.lt_iff] at x y
    simp only [key, ofLex_toLex, ac, bd, lt_self_iff_false, true_and, false_or] at x y
    exact (link e).key_lt (link f) ac bd x y
end Track180
