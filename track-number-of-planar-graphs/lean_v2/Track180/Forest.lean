import Track180.Extend

/-!
# Three tracks and two clique classes for trees (`lem:base`)

The universal rooted tree. Vertices are addresses. An edge is specified
by its parent address and the last letter of its child. Depth modulo
three gives the tracks. Order edges of types 1–2 and 2–0 together by
their endpoint on track 2, breaking ties by the other endpoint.
-/
namespace Track180.Forest
open Classical
noncomputable section
abbrev Node := List ℕ
abbrev Twig := Node × ℕ
abbrev Pos := ℕ ×ₗ Node
def tip (b : Twig) := b.1 ++ [b.2]
def tr (a : Node) : Fin 3 := ⟨a.length % 3,by omega⟩
def pos (a : Node) : Pos := toLex (a.length,a)
def has (b : Twig) (a : Node) := a = b.1 ∨ a = tip b
def col (b : Twig) : Fin 2 := if tr b.1 = 0 then 0 else 1
def key (b : Twig) : Pos ×ₗ Pos :=
  if tr b.1 = 1 then toLex (pos (tip b),pos b.1)
  else toLex (pos b.1,pos (tip b))
def line (x y : Node) := ∃ b, has b x ∧ has b y
variable {a b : Twig} {x y : Node}

theorem shift (a : Twig) : (tr (tip a)).val = ((tr a.1).val + 1) % 3 := by
  simp only [tip,tr,List.length_append,List.length_singleton]; omega

theorem diff (a : Twig) : tr a.1 ≠ tr (tip a) := by
  intro e
  have := shift a
  rw [← e] at this; omega

private theorem lex_add {p q : Node} (eq : p.length = q.length)
    (h : List.Lex (· < ·) p q) (i j : ℕ) :
    List.Lex (· < ·) (p ++ [i]) (q ++ [j]) := by
  induction h with
  | nil => simp at eq
  | rel r => exact .rel r
  | cons _ ih => exact .cons (ih (by simpa using eq))

theorem follow (l : pos a.1 < pos b.1) : pos (tip a) < pos (tip b) := by
  rw [pos,pos,Prod.Lex.lt_iff] at l
  simp only [ofLex_toLex] at l
  rcases l with h|⟨e,h⟩
  · exact Prod.Lex.left _ _ (by simp [tip,h])
  · exact rightLt (by simp [tip,e]) (lex_add e h _ _)

theorem atParent (e : tr a.1 = tr b.1) (lt : pos a.1 < pos b.1) : key a < key b := by
  unfold key; rw [e]; split
  · exact Prod.Lex.left _ _ (follow lt)
  · exact Prod.Lex.left _ _ lt

theorem mixed (h : col a = col b) (e : tr a.1 = tr (tip b)) :
    tr a.1 = 2 ∧ tr b.1 = 1 := by
  have u := shift b
  rw [← e] at u
  unfold col at h
  split_ifs at h <;> omega

theorem nice (ha : has a x) (hb : has b y) (h : col a = col b)
    (e : tr x = tr y) (lt : pos x < pos y) : key a < key b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact atParent e lt
  · obtain ⟨u,v⟩ := mixed h e
    unfold key; rw [u,v,if_neg (by decide : (2 : Fin 3) ≠ 1),if_pos rfl]
    exact Prod.Lex.left _ _ lt
  · obtain ⟨u,v⟩ := mixed h.symm e.symm
    unfold key; rw [u,v,if_neg (by decide : (2 : Fin 3) ≠ 1),if_pos rfl]
    exact Prod.Lex.left _ _ lt
  · have t := shift a; have s := shift b
    rw [e] at t
    have k : tr a.1 = tr b.1 := by omega
    rcases lt_trichotomy (pos a.1) (pos b.1) with l|l|l
    · exact atParent k l
    · unfold key; rw [k]; split
      · exact Prod.Lex.left _ _ lt
      · exact rightLt l lt
    · exact (lt_asymm lt (follow l)).elim

theorem mono {u v} (h : line x y) (g : line u v) (e : tr x = tr u) (f : tr y = tr v)
    (l : pos x < pos u) : pos y ≤ pos v := by
  obtain ⟨a,ax,ay⟩ := h
  obtain ⟨b,bu,bv⟩ := g
  have s := shift a; have t := shift b
  rcases ax with rfl|rfl <;> rcases ay with rfl|rfl <;>
    rcases bu with rfl|rfl <;> rcases bv with rfl|rfl <;>
    first | exact l.le | exact (follow l).le | omega | skip
  exact le_of_not_gt fun gt => lt_asymm l (follow gt)

def base : Board Node Twig Pos (Pos ×ₗ Pos) 3 2 where
  tr := tr
  pos := pos
  inj := by intro x y _ e; simp only [pos,toLex_inj,Prod.mk.injEq] at e; exact e.2
  has := has
  col := col
  key := key
  nice := nice
  line := line
  proper := by
    rintro _ _ ⟨a,h,g⟩ e
    rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> first
      | rfl | exact (diff a e).elim | exact (diff a e.symm).elim
  mono := mono

theorem complete : Board.Complete base.has base.line := fun h g => ⟨_,h,g⟩

theorem supply : Supply base.has 1 := by
  refine ⟨⟨([],0),[],.inl rfl⟩,?_⟩
  intro b s used sz _
  obtain ⟨x,hx⟩ : ∃ x : Node, ∀ y ∈ s, y = x := by
    by_cases h : s.Nonempty
    · obtain ⟨x,hs⟩ := h
      exact ⟨x,fun y hy => Finset.card_le_one.mp sz y hy x hs⟩
    exact ⟨[],fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨i,hi⟩ := (used.image fun a => a.getLast?.getD 0).exists_not_mem
  refine ⟨(x,i),tip (x,i),?_,.inr rfl,fun y hy => .inl (hx y hy)⟩
  intro t
  exact hi (Finset.mem_image.mpr ⟨_,t,by simp [tip]⟩)

end
end Track180.Forest
