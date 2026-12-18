import Track180.Reserve

/-!
# Face insertion for planar 3-trees (`thm:upper`)

Stacked triangulations on an arbitrary finite vertex type. The state
records the vertices already placed and the available bounded faces.
Stacking consumes one face and introduces its three children.
-/
namespace Track180
open Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}
abbrev Face (V : Type) := Fin 3 → V

def subface (f : Face V) (v : V) (k : Fin 3) : Face V :=
  ![![f 1,f 2,v], ![f 0,f 2,v], ![f 0,f 1,v]] k

def replaceFace (F : Set (Face V)) (f : Face V) (v : V) : Set (Face V) :=
  {g | (g ∈ F ∧ g ≠ f) ∨ ∃ k, g = subface f v k}

/-- The vertices and available bounded faces after a sequence of insertions. -/
inductive Stacking (G : SimpleGraph V) : Finset V → Set (Face V) → Prop
  | triangle (f : Face V) (inj : Function.Injective f)
      (edges : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
      Stacking G (Finset.univ.image f) {f}
  | stack {D F} (h : Stacking G D F) (f : Face V) (live : f ∈ F)
      (v : V) (new : v ∉ D) (adj : ∀ u ∈ D, G.Adj v u ↔ ∃ i, f i = u) :
      Stacking G (insert v D) (replaceFace F f v)

def PlanarThreeTree [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ F, Stacking G Finset.univ F

theorem Fits.shrink {N r : ℕ} {f : Corners} {R : Space}
    (h : Fits N (r+1) f R) : Fits N r f R := by
  induction r generalizing f R with
  | zero => trivial
  | succ r ih =>
    rw [Fits] at h ⊢
    obtain ⟨x,k,S,i,a,t⟩ := h
    exact ⟨x,k,S,i,a,fun u v w p q s => ih (t u v w p q s)⟩

theorem Fits.limit {N r m : ℕ} {f : Corners} {R : Space}
    (h : Fits N m f R) (le : r ≤ m) : Fits N r f R := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.shrink

namespace Stacking
variable {D : Finset V} {F : Set (Face V)} {N r : ℕ}

structure Placed (G : SimpleGraph V) (D : Finset V) (F : Set (Face V))
    (N r : ℕ) (p : V → Site) (R : Face V → Space) : Prop where
  inj : ∀ u ∈ D, ∀ v ∈ D, p u = p v → u = v
  edge : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → Port.Link N ⟨p u,0⟩ ⟨p v,0⟩
  old : ∀ f ∈ F, ∀ i, f i ∈ D
  fit : ∀ f ∈ F, Fits N r (p ∘ f) (R f)
  fresh : ∀ f ∈ F, ∀ u ∈ D, ¬ R f (p u)
  dis : ∀ f ∈ F, ∀ g ∈ F, ∀ y, R f y → R g y → f = g

private theorem start (f : Face V) (inj : Function.Injective f) (big : 2 ≤ N) (le : r ≤ N) :
    ∃ p R, Placed G (Finset.univ.image f) {f} N r p R := by
  obtain ⟨a,h,sep,ai,link⟩ := initial N big
  let p := a ∘ Function.invFun f
  have val (i) : p (f i) = a i := congrArg a (Function.leftInverse_invFun inj i)
  refine ⟨p,fun _ => future N 0,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro u hu v hv e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    rw [val,val] at e
    exact congrArg f (ai e)
  · intro u hu v hv _
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    rw [val,val]; exact link _ _
  · intro g hg i; have e : g = f := hg; subst g; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  · intro g hg; have e : g = f := hg; subst g
    rw [show p ∘ f = a from funext val]; exact h.limit le
  · rintro _ rfl u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    rw [val]; exact sep i
  · rintro _ rfl _ rfl _ _ _; rfl

private theorem add {p : V → Site} {R : Face V → Space} (h : Placed G D F N (r+1) p R)
    (f : Face V) (live : f ∈ F) (v : V) (new : v ∉ D)
    (adj : ∀ u ∈ D, G.Adj v u ↔ ∃ i, f i = u) :
    ∃ q T, Placed G (insert v D) (replaceFace F f v) N r q T := by
  have t := h.fit f live
  rw [Fits] at t
  obtain ⟨x,rk,S,ins,ap,kids⟩ := t
  let q (u : V) := if u = v then x else p u
  have val : q v = x := if_pos rfl
  have stay (u) (hu : u ∈ D) : q u = p u := if_neg (by rintro rfl; contradiction)
  have prev (g) (hg : g ∈ F) : q ∘ g = p ∘ g := funext fun i => stay _ (h.old g hg i)
  have diff (u) (hu : u ∈ D) : q u ≠ q v := by
    rw [stay u hu,val]; exact fun e => h.fresh f live u hu (e.symm ▸ ap.mem)
  have contact (u) (hu : u ∈ D) (e : G.Adj v u) : Port.Link N ⟨q u,0⟩ ⟨q v,0⟩ := by
    obtain ⟨i,rfl⟩ := (adj u hu).mp e
    rw [stay _ hu,val]
    exact ins.link i 0 ⟨p (f i),0⟩ rfl
  let T (g : Face V) : Space := if a : ∃ i, g = subface f v i then S a.choose else R g
  have cases (g) (hg : g ∈ replaceFace F f v) :
      (g ∈ F ∧ g ≠ f ∧ T g = R g) ∨ ∃ i, g = subface f v i ∧ T g = S i := by
    unfold T
    split
    · rename_i a; exact .inr ⟨_,a.choose_spec,rfl⟩
    · rename_i a
      obtain ⟨b,c⟩ := Or.resolve_right hg a
      exact .inl ⟨b,c,rfl⟩
  have off (g) (hg : g ∈ F) (ne : g ≠ f) (i y) (a : R g y) (b : S i y) : False :=
    ne (h.dis g hg f live y a (ap.sub i y b))
  refine ⟨q,T,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro u hu w hw e
    rcases Finset.mem_insert.mp hu with rfl|hu1 <;> rcases Finset.mem_insert.mp hw with rfl|hw1
    · rfl
    · exact (diff w hw1 e.symm).elim
    · exact (diff u hu1 e).elim
    rw [stay u hu1,stay w hw1] at e
    exact h.inj u hu1 w hw1 e
  · intro u hu w hw e
    rcases Finset.mem_insert.mp hu with rfl|hu1 <;> rcases Finset.mem_insert.mp hw with rfl|hw1
    · exact (e.ne rfl).elim
    · exact (contact w hw1 e).flip
    · exact contact u hu1 e.symm
    rw [stay u hu1,stay w hw1]
    exact h.edge u hu1 w hw1 e
  · intro g hg j
    rcases cases g hg with ⟨a,_,_⟩|⟨i,rfl,_⟩
    · exact Finset.mem_insert_of_mem (h.old _ a j)
    fin_cases i <;> fin_cases j <;> first
      | exact Finset.mem_insert_self _ _
      | exact Finset.mem_insert_of_mem (h.old f live 0)
      | exact Finset.mem_insert_of_mem (h.old f live 1)
      | exact Finset.mem_insert_of_mem (h.old f live 2)
  · intro g hg
    rcases cases g hg with ⟨a,_,e⟩|⟨i,rfl,e⟩
    · rw [prev g a,e]; exact (h.fit g a).shrink
    rw [e,show q ∘ subface f v i = subface (p ∘ f) x i by
      funext j; fin_cases i <;> fin_cases j <;> first
        | exact val
        | exact stay _ (h.old f live 0) | exact stay _ (h.old f live 1) | exact stay _ (h.old f live 2)]
    fin_cases i
    · exact kids 1 2 0 (by decide) (by decide) (by decide)
    · exact kids 0 2 1 (by decide) (by decide) (by decide)
    · exact kids 0 1 2 (by decide) (by decide) (by decide)
  · intro g hg u hu
    rcases cases g hg with ⟨a,n,e⟩|⟨i,_,e⟩ <;> rw [e] <;> rcases Finset.mem_insert.mp hu with rfl|hu
    · rw [val]; exact fun b => n (h.dis _ a _ live _ b ap.mem)
    · rw [stay u hu]; exact h.fresh g a u hu
    · rw [val]; exact ap.fresh i
    · rw [stay u hu]; exact fun b => h.fresh f live u hu (ap.sub i _ b)
  · intro g hg l hl y a b
    rcases cases g hg with ⟨u,m,e⟩|⟨i,t,e⟩ <;> rw [e] at a <;>
      rcases cases l hl with ⟨w,n,d⟩|⟨j,s,d⟩ <;> rw [d] at b
    · exact h.dis _ u _ w _ a b
    · exact (off _ u m _ _ a b).elim
    · exact (off _ w n _ _ b a).elim
    · rw [t,s,ap.dis i j y a b]

/-- Reserve enough sites for `r` further insertions in each available face. -/
theorem place (h : Stacking G D F) (big : 2 ≤ N) (room : D.card + r ≤ N) :
    ∃ p R, Placed G D F N r p R := by
  induction h generalizing r with
  | triangle f inj _ => exact start f inj big (by omega)
  | stack h f live v new adj ih =>
    rw [Finset.card_insert_of_not_mem new] at room
    obtain ⟨_,_,g⟩ := ih (r := r+1) (by omega)
    exact add g f live v new adj
end Stacking

/-- Theorem 1(c), with the initial triangle allowed. -/
theorem planar_three_tracks [Fintype V] (h : PlanarThreeTree G) :
    Nonempty (TrackLayout G 20) := by
  obtain ⟨_,g⟩ := h
  obtain ⟨p,_,t⟩ := g.place (N := Fintype.card V + 2) (r := 0) (by omega) (by simp)
  exact ⟨siteLayout (n := Fintype.card V + 2) p
    (fun _ _ => t.inj _ (Finset.mem_univ _) _ (Finset.mem_univ _))
    (fun e => t.edge _ (Finset.mem_univ _) _ (Finset.mem_univ _) e)⟩
end
end Track180
