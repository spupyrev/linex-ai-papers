import Track180.Nice
import Track180.Product

/-!
# The common 20-track layout (`thm:upper`, part (c), and `cor:planar`)

Combine five local tracks with four word colours. A site specifies
a bag and a point in its local layout. A stacked vertex occupies one
site. In the planar partition each site holds up to three paths.
-/
namespace Track180
open Classical
noncomputable section

def label (t : Tri) : Fin 2 := if contains t 2 then 0 else 1

def localBoard (n : ℕ) : Board Pt Tri Pair FaceKey 5 2 where
  tr p := ⟨p.b,Nat.mod_lt _ (by decide)⟩
  pos := Pt.pos
  inj _ e := Pt.pos_inj e
  has t p := Clique n t ∧ Has t p
  col := label
  key := faceKey n
  nice := by
    intro t u p q a b e f l
    apply a.1.nice b.1 _ a.2 b.2 (congrArg Fin.val f) l
    unfold label at e; unfold mark; split_ifs at * <;> simp_all
  line := LEg n
  proper := by
    intro p q h eq
    have e : p.b = q.b := congrArg Fin.val eq
    have s := h.sp
    unfold Pt.b at e
    exact s.2.2 (by omega)
  mono h g a b l := h.mono g (congrArg Fin.val a) (congrArg Fin.val b) l

structure Block where
  addr : Board.Path 2 FaceKey
structure Site where
  c : Block
  p : Pt
def Site.point (x : Site) : Board.Point 2 FaceKey Pt := (x.c.addr,x.p)
theorem Site.inj : Function.Injective Site.point := by
  rintro ⟨⟨a⟩,p⟩ ⟨⟨b⟩,q⟩ e
  simp_all [point]
def Block.child (c : Block) (n : ℕ) (t : Tri) (j : ℕ) : Block :=
  ⟨(localBoard n).next c.addr t j⟩

def Same (n : ℕ) (a b : Site) := a.c = b.c ∧ LEg n a.p b.p
def Up (n : ℕ) (a b : Site) :=
  ∃ t j, Clique n t ∧ Has t a.p ∧ b.c = a.c.child n t j

structure Port where
  site : Site
  s : Fin 3
def Port.Link (n : ℕ) (a b : Port) :=
  a.site = b.site ∨ Same n a.site b.site ∨ Up n a.site b.site ∨ Up n b.site a.site

variable {n : ℕ} {a b : Port}
theorem Port.Link.flip (e : Link n a b) : Link n b a := by
  rcases e with e|e|e|e
  · exact .inl e.symm
  · exact .inr (.inl ⟨e.1.symm,e.2.flip⟩)
  · exact .inr (.inr (.inr e))
  · exact .inr (.inr (.inl e))

theorem Up.across {x y : Site} (h : Up n x y) :
    (localBoard n).Across x.point y.point := by
  obtain ⟨t,j,g,a,e⟩ := h
  exact ⟨t,j,⟨g,a⟩,congrArg Block.addr e⟩

theorem Port.Link.project (e : Link n a b) (ne : a.site ≠ b.site) :
    (localBoard n).Link a.site.point b.site.point := by
  rcases e with e|e|e|e
  · contradiction
  · exact .inl ⟨congrArg Block.addr e.1,e.2⟩
  · exact .inr (.inl e.across)
  · exact .inr (.inr e.across)

/-- The common 20-track bound for graphs represented by distinct sites. -/
def siteLayout {V : Type} {G : SimpleGraph V} (f : V → Site) (inj : Function.Injective f)
    (edges : ∀ {u v}, G.Adj u v → Port.Link n ⟨f u,0⟩ ⟨f v,0⟩) :
    TrackLayout G 20 :=
  (localBoard n).product.realize (Site.point ∘ f) (Site.inj.comp inj)
    (fun e => (edges e).project (inj.ne e.ne))
end
end Track180
