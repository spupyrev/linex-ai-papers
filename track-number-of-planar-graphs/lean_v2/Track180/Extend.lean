import Track180.Product
import Mathlib.Data.Fintype.Powerset

/-!
# Inserting a vertex into a k-tree (`sec:upper`)

An infinite supply of points for each insertion. A label covers a set
of vertices which are allowed to form a clique. It may cover additional
points as well. Each insertion can avoid any finite set of occupied sites.
-/
namespace Track180
open Classical
noncomputable section

structure Supply {A B : Type} (H : B → A → Prop) (k : ℕ) : Prop where
  seed : ∃ b x, H b x
  grow : ∀ (b : B) (s used : Finset A), s.card ≤ k → (∀ x ∈ s, H b x) →
    ∃ d y, y ∉ used ∧ H d y ∧ ∀ x ∈ s, H d x

namespace Board
variable {A B P K : Type} [LinearOrder P] [LinearOrder K] {t c k : ℕ}
  (L : Board A B P K t c)

/-- A label in the product spans a parent clique and a child clique. -/
structure Joint (c : ℕ) (K B : Type) where
  path : Path c K
  low : B
  tag : ℕ
  high : B

def upper (b : Joint c K B) := L.next b.path b.low b.tag
def covers (b : Joint c K B) (x : Point c K A) :=
  (x.1 = b.path ∧ L.has b.low x.2) ∨ (x.1 = L.upper b ∧ L.has b.high x.2)

def Complete {X Y : Type} (H : Y → X → Prop) (line : X → X → Prop) :=
  ∀ {b x y}, H b x → H b y → line x y

theorem complete (h : Complete L.has L.line) : Complete L.covers L.Link := by
  intro b x y e f
  rcases e with ⟨a,u⟩|⟨a,u⟩ <;> rcases f with ⟨d,v⟩|⟨d,v⟩
  · exact .inl ⟨a.trans d.symm,h u v⟩
  · exact .inr (.inl ⟨_,_,u,by rw [a]; exact d⟩)
  · exact .inr (.inr ⟨_,_,v,by rw [d]; exact a⟩)
  · exact .inl ⟨a.trans d.symm,h u v⟩

/-- A set of at most `k + 1` points either lies in the child bag or
uses at most `k` points there. These give the two insertion cases. -/
theorem supply (h : Supply L.has k) : Supply L.covers (k+1) := by
  obtain ⟨d,z,dz⟩ := h.seed
  refine ⟨⟨⟨[],d,0,d⟩,([],z),.inl ⟨rfl,dz⟩⟩,?_⟩
  intro b s used card mem
  have flat (p : Path c K) (e : B) (hs : ∀ x ∈ s, x.1 = p ∧ L.has e x.2) :
      ∃ f y, y ∉ used ∧ L.covers f y ∧ ∀ x ∈ s, L.covers f x := by
    let last (x : Point c K A) := ((x.1.getLast?).map fun t => (ofLex (ofLex t).2).2).getD 0
    obtain ⟨j,hj⟩ := (used.image last).exists_not_mem
    refine ⟨⟨p,e,j,d⟩,(L.next p e j,z),?_,.inr ⟨rfl,dz⟩,fun x hx => .inl (hs x hx)⟩
    intro a
    exact hj (Finset.mem_image.mpr ⟨_,a,by simp [last,next,tok]⟩)
  by_cases m : ∀ x ∈ s, x.1 = L.upper b ∧ L.has b.high x.2
  · exact flat _ _ m
  let u := s.filter fun x => x.1 = L.upper b ∧ L.has b.high x.2
  have sub : u ⊂ s :=
    ⟨Finset.filter_subset _ _,fun e => m fun x hx => (Finset.mem_filter.mp (e hx)).2⟩
  have small : (u.image Prod.snd).card ≤ k :=
    Finset.card_image_le.trans (by have := Finset.card_lt_card sub; omega)
  obtain ⟨f,y,fresh,hy,all⟩ := h.grow b.high _ (used.image Prod.snd) small (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hx).2.2)
  refine ⟨{b with high := f},(L.upper b,y),fun e => fresh (Finset.mem_image_of_mem _ e),
    .inr ⟨rfl,hy⟩,?_⟩
  intro x hx
  rcases mem x hx with l|r
  · exact .inl l
  · exact .inr ⟨r.1,all _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,r⟩))⟩
end Board

variable {V : Type} {G : SimpleGraph V} {k : ℕ}
def CliqueOn (G : SimpleGraph V) (s : Finset V) :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

/-- The first k vertices build a clique. Each subsequent vertex has
exactly the vertices of a previous k-clique as its earlier neighbours. -/
inductive KTreeOn (G : SimpleGraph V) (k : ℕ) : Finset V → Prop
  | empty : KTreeOn G k ∅
  | add {s} (prev : KTreeOn G k s) (v : V) (fresh : v ∉ s)
      (C : Finset V) (sub : C ⊆ s) (size : C.card = min k s.card)
      (cl : CliqueOn G C) (adj : ∀ u ∈ s, G.Adj v u ↔ u ∈ C) :
      KTreeOn G k (insert v s)

def KTree [Fintype V] (G : SimpleGraph V) (k : ℕ) :=
  k ≤ Fintype.card V ∧ KTreeOn G k Finset.univ

/-- Maintain an attachment label covering each clique throughout the
construction of the k-tree. -/
theorem KTreeOn.embed {A B : Type} {H : B → A → Prop} (h : Supply H k)
    {s : Finset V} (g : KTreeOn G k s) :
    ∃ p : V → A, (∀ u ∈ s, ∀ v ∈ s, p u = p v → u = v) ∧
      ∀ C ⊆ s, CliqueOn G C → ∃ b, ∀ u ∈ C, H b (p u) := by
  induction g with
  | empty =>
    obtain ⟨b,x,_⟩ := h.seed
    exact ⟨fun _ => x,by simp,fun _ sub _ => ⟨b,fun _ hu => (Finset.not_mem_empty _ (sub hu)).elim⟩⟩
  | @add s _ v fresh C sub size cl adj ih =>
    obtain ⟨p,inj,ok⟩ := ih
    obtain ⟨b,hb⟩ := ok C sub cl
    have sz : (C.image p).card ≤ k := Finset.card_image_le.trans (by omega)
    obtain ⟨d,x,n,hx,hc⟩ := h.grow b _ (s.image p) sz (by
      intro y hy; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy; exact hb u hu)
    let q (u : V) := if u = v then x else p u
    have val : q v = x := if_pos rfl
    have stay (u) (hu : u ∈ s) : q u = p u := if_neg (by rintro rfl; contradiction)
    have diff (u) (hu : u ∈ s) : q u ≠ q v := by
      rw [stay u hu,val]
      exact fun e => n (Finset.mem_image.mpr ⟨_,hu,e⟩)
    refine ⟨q,?_,?_⟩
    · intro u hu w hw e
      rcases Finset.mem_insert.mp hu with rfl|a <;> rcases Finset.mem_insert.mp hw with rfl|b'
      · rfl
      · exact (diff _ b' e.symm).elim
      · exact (diff _ a e).elim
      rw [stay _ a,stay _ b'] at e; exact inj _ a _ b' e
    · intro T ts ct
      by_cases vt : v ∈ T
      · refine ⟨d,?_⟩
        intro u hu
        rcases Finset.mem_insert.mp (ts hu) with e|a
        · rw [e,val]; exact hx
        have ne : v ≠ u := by rintro rfl; contradiction
        rw [stay _ a]
        exact hc _ (Finset.mem_image_of_mem _ ((adj u a).mp (ct v vt u hu ne)))
      have small : T ⊆ s := fun u hu => (Finset.mem_insert.mp (ts hu)).resolve_left
        (by rintro rfl; contradiction)
      obtain ⟨e,he⟩ := ok T small ct
      exact ⟨e,fun u hu => by rw [stay _ (small hu)]; exact he u hu⟩

/-- A linear order on cliques whose restriction to each class is nice.
Whenever two vertices on a common track are strictly ordered, every
same-class pair of cliques containing them is ordered the same way. -/
def CliqueClasses {t : ℕ} (L : TrackLayout G t) (c : ℕ) : Prop :=
  ∃ color : Finset V → Fin c, ∃ order : LinearOrder (Finset V),
    ∀ C D, CliqueOn G C → CliqueOn G D → color C = color D →
      ∀ x ∈ C, ∀ y ∈ D, L.track x = L.track y → L.ord.lt x y → order.lt C D

/-- Restrict the layout and the order of the labels to the embedded graph. -/
theorem KTree.layout {A B P K : Type} [LinearOrder P] [LinearOrder K] {t c : ℕ}
    [Fintype V] (g : KTree G k) (L : Board A B P K t c)
    (h : Supply L.has k) (good : Board.Complete L.has L.line) :
    ∃ T : TrackLayout G t, CliqueClasses T c := by
  obtain ⟨p,inj,ok⟩ := g.2.embed h
  have edges : ∀ {u v}, G.Adj u v → L.line (p u) (p v) := by
    intro u v e
    have cl : CliqueOn G {u,v} := by
      intro x hx y hy ne
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first
        | exact (ne rfl).elim | exact e | exact e.symm
    obtain ⟨_,a⟩ := ok _ (Finset.subset_univ _) cl
    exact good (a _ (by simp : u ∈ ({u,v} : Finset V))) (a _ (by simp : v ∈ ({u,v} : Finset V)))
  obtain ⟨b,_,_⟩ := h.seed
  have tags (C : Finset V) : ∃ d, CliqueOn G C → ∀ u ∈ C, L.has d (p u) := by
    by_cases a : CliqueOn G C
    · obtain ⟨d,t⟩ := ok C (Finset.subset_univ _) a; exact ⟨d,fun _ => t⟩
    · exact ⟨b,fun e => (a e).elim⟩
  choose tag covers using tags
  let r := Fintype.equivFin (Finset V)
  let key (C) := toLex (L.key (tag C),r C)
  have ki : Function.Injective key := by
    intro C D eq
    simp only [key,toLex_inj,Prod.mk.injEq] at eq
    exact r.injective eq.2
  refine ⟨L.realize p (fun _ _ => inj _ (Finset.mem_univ _) _ (Finset.mem_univ _)) edges,
    L.col ∘ tag,LinearOrder.lift' key ki,?_⟩
  intro C D hc hd e x hx y hy a lt
  change L.tr (p x) = L.tr (p y) at a
  change toLex (L.tr (p x),L.pos (p x)) < toLex (L.tr (p y),L.pos (p y)) at lt
  have l : L.pos (p x) < L.pos (p y) := by simpa [Prod.Lex.lt_iff,a] using lt
  exact Prod.Lex.left _ _ (L.nice (covers C hc x hx) (covers D hd y hy) e a l)
end
end Track180
