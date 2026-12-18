import Q33.PhaseC.Owners
import Track180.Reserve

/-!
# Disk recursion and gluing (`sec:partition`)

A solution fixes all exterior and boundary vertices. The recursive
invariant requires the edge condition for every edge incident to the
interior. `Cut.glue` combines the three solutions using disjoint sites.
-/
namespace Track180
open Q33 Q33.PhaseC SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V}
abbrev Region (G : SimpleGraph V) := G.Dart → F2
abbrev Paint (V : Type) := V → Port

/-- A port consists of a single vertical path. The step condition
gives a predecessor at every layer above any vertex of the port. -/
structure Vertical (G : SimpleGraph V) (dep : V → ℕ) (U : V → Prop) (w : Paint V) : Prop where
  one : ∀ {u v}, U u → U v → w u = w v → dep u = dep v → u = v
  step : ∀ {u v}, U u → U v → w u = w v → dep u < dep v →
    ∃ p, U p ∧ G.Adj v p ∧ w p = w v ∧ dep p + 1 = dep v

variable {U : V → Prop} {w w' : Paint V} {dep : V → ℕ}

theorem Vertical.congr (h : Vertical G dep U w) (e : ∀ v, U v → w' v = w v) :
    Vertical G dep U w' := by
  constructor
  · intro u v hu hv eq
    rw [e u hu,e v hv] at eq
    exact h.one hu hv eq
  · intro u v hu hv eq lt
    rw [e u hu,e v hv] at eq
    obtain ⟨p,t,a,b,c⟩ := h.step hu hv eq lt
    exact ⟨p,t,a,by rw [e p t,e v hv,b],c⟩

variable [Fintype V]
structure MapData (G : SimpleGraph V) [Fintype V] where
  R : Rotation G
  conn : G.Connected
  eul : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R
  tri : ∀ e, (R.face ^ 3) e = e
  deg : ∀ v : V, ∃ e : G.Dart, e.fst = v
  o : G.Dart
  N : ℕ

namespace MapData
variable (M : MapData G) {s : Region G}
noncomputable def depth (v : V) := G.dist M.o.fst v

structure Disk (s : Region G) (L : List G.Dart) : Prop where
  inv : s ∈ Inv M.R
  out : s M.o = 0
  cl : Closed L
  bd : D2 s = listChain L

/-- The old ports outside the region are frozen. -/
structure Done (s : Region G) (R : Space) (old w : Paint V) : Prop where
  stay : ∀ u, ¬ Interior s u → w u = old u
  uses : ∀ u, Interior s u → R (w u).site
  path : Vertical G M.depth (Interior s) w
  edge : ∀ {u v}, Interior s u → G.Adj u v → Port.Link M.N (w u) (w v)

def Solves (s : Region G) (R : Space) (old : Paint V) := ∃ w, M.Done s R old w

theorem empty {R : Space} {old : Paint V} (h : ∀ v, ¬ Interior s v) :
    M.Solves s R old :=
  ⟨old,fun _ _ => rfl,fun v e => (h v e).elim,
   ⟨fun e => (h _ e).elim,fun e => (h _ e).elim⟩,fun e => (h _ e).elim⟩

theorem zero {R : Space} {old : Paint V} : M.Solves 0 R old := by
  apply M.empty
  intro v e
  obtain ⟨d,a⟩ := M.deg v
  exact absurd (e d a) (show (0 : F2) ≠ 1 by decide)

def Arc (w : Paint V) (x : Site) (L : List G.Dart) :=
  ∀ e ∈ L, (w e.fst).site = x

def Boundary (w : Paint V) (f : Corners) (A B C : List G.Dart) :=
  Arc w (f 0) A ∧ Arc w (f 1) B ∧ Arc w (f 2) C

def Solve (r : ℕ) := ∀ (s : Region G) (A B C : List G.Dart),
  M.Disk s (A ++ B ++ C) → size s ≤ r → A ≠ [] →
  ∀ (f : Corners) (R : Space), Fits M.N r f R →
  ∀ w, Boundary w f A B C → M.Solves s R w

theorem Disk.outRoot {M : MapData G} {L : List G.Dart} (h : M.Disk s L) :
    ¬ Interior s M.o.fst := fun hv => by have := hv M.o rfl; rw [h.out] at this; contradiction

theorem Disk.restrict {M : MapData G} {L : List G.Dart} (h : M.Disk s L)
    {t : Region G} (a : ∀ d, t d = 1 → s d = 1) : t M.o = 0 := by
  rcases F2_cases (t M.o) with z|z
  · exact z
  · have := a _ z; rw [h.out] at this; contradiction

/-- A cut separates the newly assigned paths from the recursive interiors. -/
structure Cut (s : Region G) (U : V → Prop) (Z : Fin 3 → Region G) : Prop where
  main : ∀ v, U v → Interior s v
  sub : ∀ i e, Z i e = 1 → s e = 1
  dis : ∀ i j e, Z i e = 1 → Z j e = 1 → i = j
  off : ∀ i v, U v → ¬ Interior (Z i) v
  cover : ∀ v, Interior s v → U v ∨ ∃ i, Interior (Z i) v
  inv : ∀ i, Z i ∈ Inv M.R

variable {Z : Fin 3 → Region G} {M : MapData G}
theorem Cut.inside (g : M.Cut s U Z) {i : Fin 3} {v : V} (hv : Interior (Z i) v) :
    Interior s v := fun e a => g.sub i e (hv e a)

theorem Cut.unique (g : M.Cut s U Z) {i j : Fin 3} {v : V}
    (a : Interior (Z i) v) (b : Interior (Z j) v) : i = j := by
  obtain ⟨d,h⟩ := M.deg v
  exact g.dis i j d (a d h) (b d h)

theorem Cut.glue {R : Space} {x : Site} {S : Split} {old base : Paint V}
    (g : M.Cut s U Z) (ap : Apart R x S)
    (fix : ∀ u, ¬ Interior s u → base u = old u) (new : ∀ u, U u → (base u).site = x)
    (path : Vertical G M.depth U base)
    (edge : ∀ u v, U u → ¬ Interior s v → G.Adj u v → Port.Link M.N (base u) (base v))
    (sol : ∀ i, M.Solves (Z i) (S i) base) : M.Solves s R old := by
  choose p hp using sol
  let w (u : V) := if h : ∃ i, Interior (Z i) u then p h.choose u else base u
  have stay (u : V) (h : ∀ i, ¬ Interior (Z i) u) : w u = base u :=
    dif_neg (fun ⟨i,hi⟩ => h i hi)
  have prev (u) (h : ¬ Interior s u) : w u = base u :=
    stay u fun _ a => h (g.inside a)
  have sel (u) (h : U u) : w u = base u := stay u fun i => g.off i u h
  have main (u) (h : U u) : (w u).site = x := by rw [sel u h,new u h]
  have sub (i u) (h : Interior (Z i) u) : w u = p i u := by
    have t : ∃ j, Interior (Z j) u := ⟨i,h⟩
    unfold w; rw [dif_pos t,g.unique t.choose_spec h]
  have uses (i u) (h : Interior (Z i) u) : S i (w u).site := by
    rw [sub i u h]; exact (hp i).uses _ h
  have loc (u v) (hu : Interior s u) (hv : Interior s v) (eq : w u = w v) :
      U u ∧ U v ∨ ∃ i, Interior (Z i) u ∧ Interior (Z i) v := by
    have e := congrArg Port.site eq
    rcases g.cover u hu with a|⟨i,a⟩ <;> rcases g.cover v hv with b|⟨j,b⟩
    · exact .inl ⟨a,b⟩
    · exact (ap.fresh j ((e.symm.trans (main u a)) ▸ uses j _ b)).elim
    · exact (ap.fresh i ((e.trans (main v b)) ▸ uses i _ a)).elim
    · have hij := ap.dis i j _ (uses i _ a) (by rw [eq]; exact uses j _ b)
      subst j; exact .inr ⟨i,a,b⟩
  have cases (u v) (hu : Interior s u) (hv : Interior s v) (eq : w u = w v) :
      ∃ D, D u ∧ D v ∧ (∀ z, D z → Interior s z) ∧ Vertical G M.depth D w := by
    rcases loc u v hu hv eq with ⟨a,b⟩|⟨i,a,b⟩
    · exact ⟨U,a,b,g.main,path.congr sel⟩
    · exact ⟨_,a,b,fun _ e => g.inside e,(hp i).path.congr (sub i)⟩
  have child_edge (i u v) (hu : Interior (Z i) u) (e : G.Adj u v) :
      Port.Link M.N (w u) (w v) := by
    have b : w v = p i v := by
      by_cases h : Interior (Z i) v
      · exact sub i _ h
      rw [(hp i).stay v h]
      apply stay
      intro j t
      have z := g.dis i j _ (interior_nbr M.R (g.inv i) hu e.symm) (t _ rfl)
      exact h (z.symm ▸ t)
    rw [sub i _ hu,b]
    exact (hp i).edge hu e
  refine ⟨w,fun u h => (prev u h).trans (fix u h),?_,⟨?_,?_⟩,?_⟩
  · intro u hu
    rcases g.cover u hu with a|⟨i,a⟩
    · rw [main _ a]; exact ap.mem
    · exact ap.sub i _ (uses i _ a)
  · intro u v hu hv eq
    obtain ⟨D,a,b,_,p⟩ := cases u v hu hv eq
    exact p.one a b eq
  · intro u v hu hv eq lt
    obtain ⟨D,a,b,c,p⟩ := cases u v hu hv eq
    obtain ⟨j,t,e,l,m⟩ := p.step a b eq lt
    exact ⟨j,c _ t,e,l,m⟩
  · intro u v hu e
    rcases g.cover u hu with a|⟨i,a⟩
    · by_cases hv : Interior s v
      · rcases g.cover v hv with b|⟨j,b⟩
        · left; exact (main u a).trans (main v b).symm
        · exact (child_edge j _ _ b e.symm).flip
      rw [sel u a,prev v hv]; exact edge u v a hv e
    · exact child_edge i _ _ a e

end MapData
end Track180
