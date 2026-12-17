import QueueProof.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Layouts, ranks and the rainbow obstruction

The public results use linear orders. For the local order arguments we
transport a layout to integer positions once, so that omega can check each
inequality. Both descriptions work for every finite simple graph.
-/
namespace QueueProof

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- Pull an order and its edge colors back along a subgraph inclusion. -/
def QueueLayout.pull (L : QueueLayout G k) (f : W → V) (hf : Function.Injective f)
    (he : ∀ {a b}, H.Adj a b → G.Adj (f a) (f b)) : QueueLayout H k :=
  letI := L.ord
  { ord := LinearOrder.lift' f hf
    queue a b e := L.queue (f a) (f b) (he e)
    queue_symm _ _ e := L.queue_symm _ _ (he e)
    no_nest _ _ _ _ e g h := L.no_nest _ _ _ _ (he e) (he g) h }

/-- The easy direction of Lemma 1 for any number of queues. -/
theorem QueueLayout.noRainbow (L : QueueLayout G k) {a b : Fin (k+1) → V}
    (h : Rainbow G L.ord.lt a b) : False := by
  have inj : Function.Injective (fun i => L.queue _ _ (h.1 i).1) := by
    intro i j eq
    by_contra ne
    rcases h.2 i j ne with nest|nest
    · exact L.no_nest _ _ _ _ (h.1 i).1 (h.1 j).1 nest eq
    · exact L.no_nest _ _ _ _ (h.1 j).1 (h.1 i).1 nest eq.symm
  have hcard := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Integer ranks can represent every linear order on a finite type. -/
theorem finiteRanks (V : Type) [Fintype V] [LinearOrder V] :
    ∃ p : V → ℤ, StrictMono p := by
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  exact ⟨fun v => (e v).val, fun _ _ h => Int.ofNat_lt.mpr (e.strictMono h)⟩

/-- Either directed nesting, with both edges oriented left to right. -/
def Nested (a b c d : ℤ) : Prop :=
  (a < c ∧ c < d ∧ d < b) ∨ (c < a ∧ a < b ∧ b < d)

/-- The internal form of a layout, used for integer arithmetic. -/
structure PosLayout (G : SimpleGraph V) (k : ℕ) where
  pos : V → ℤ
  inj : Function.Injective pos
  color : ∀ {a b}, G.Adj a b → Fin k
  symm : ∀ {a b} (e : G.Adj a b), color e = color e.symm
  valid : ∀ {a b c d} (e : G.Adj a b) (f : G.Adj c d),
    Nested (pos a) (pos b) (pos c) (pos d) → color e ≠ color f

/-- Convert an arbitrary finite linear order to ranks, preserving every
color and both possible directions of nesting. -/
noncomputable def QueueLayout.toPos [Fintype V] (L : QueueLayout G k) : PosLayout G k := by
  letI := L.ord
  let p := Classical.choose (finiteRanks V)
  have m : StrictMono p := Classical.choose_spec (finiteRanks V)
  refine ⟨p,m.injective,fun {_ _} => L.queue _ _,fun e => (L.queue_symm _ _ e).symm,?_⟩
  intro a b c d e f h
  rcases h with ⟨x,y,z⟩ | ⟨x,y,z⟩
  · exact L.no_nest a b c d e f ⟨m.lt_iff_lt.mp x,m.lt_iff_lt.mp y,m.lt_iff_lt.mp z⟩
  · exact (L.no_nest c d a b f e ⟨m.lt_iff_lt.mp x,m.lt_iff_lt.mp y,m.lt_iff_lt.mp z⟩).symm

/-- The rank conversion reflects as well as preserves strict comparisons. -/
theorem QueueLayout.toPos_lt [Fintype V] (L : QueueLayout G k) {a b : V} :
    L.toPos.pos a < L.toPos.pos b ↔ L.ord.lt a b := by
  letI := L.ord
  have m : StrictMono (Classical.choose (finiteRanks V)) := Classical.choose_spec (finiteRanks V)
  exact m.lt_iff_lt

def PosLayout.toLayout (L : PosLayout G k) : QueueLayout G k where
  ord := LinearOrder.lift' L.pos L.inj
  queue _ _ e := L.color e
  queue_symm _ _ e := (L.symm e).symm
  no_nest _ _ _ _ e f h := L.valid e f (.inl h)

theorem layout_iff_positions [Fintype V] :
    Nonempty (QueueLayout G k) ↔ Nonempty (PosLayout G k) :=
  ⟨fun ⟨L⟩ => ⟨L.toPos⟩, fun ⟨L⟩ => ⟨L.toLayout⟩⟩

def PosLayout.pull (L : PosLayout G k) (f : W → V) (hf : Function.Injective f)
    (he : ∀ {a b}, H.Adj a b → G.Adj (f a) (f b)) : PosLayout H k where
  pos := L.pos ∘ f
  inj := L.inj.comp hf
  color e := L.color (he e)
  symm e := L.symm (he e)
  valid h g := L.valid (he h) (he g)

theorem Nested.reverse {a b c d : ℤ} (h : Nested a b c d) : Nested (-b) (-a) (-d) (-c) := by
  unfold Nested at *
  omega

def PosLayout.reverse (L : PosLayout G k) : PosLayout G k where
  pos a := -L.pos a
  inj _ _ e := L.inj (neg_injective e)
  color := L.color
  symm := L.symm
  valid h g n := by
    rw [L.symm h, L.symm g]
    apply L.valid h.symm g.symm
    simpa using n.reverse

theorem Rainbow.reverse {lt : V → V → Prop} {a b : Fin k → V} (h : Rainbow G lt a b) :
    Rainbow G (fun u v => lt v u) b a := by
  refine ⟨fun i => ⟨(h.1 i).1.symm,(h.1 i).2⟩,?_⟩
  intro i j ne
  rcases h.2 i j ne with ⟨l,m,r⟩|⟨l,m,r⟩
  · exact .inl ⟨r,m,l⟩
  · exact .inr ⟨r,m,l⟩

def Twist (a b : Fin k → ℤ) := StrictMono a ∧ StrictMono b ∧ ∀ i j, a i < b j
def Necklace (a b : Fin k → ℤ) := (∀ i, a i < b i) ∧ ∀ i j, i < j → b i < a j
def Pattern (a b : Fin k → ℤ) := Twist a b ∨ Necklace a b
def reflect (a : Fin k → ℤ) (i : Fin k) := -a i.rev

theorem Twist.reverse {a b : Fin k → ℤ} (h : Twist a b) : Twist (reflect b) (reflect a) :=
  ⟨fun _ _ l => Int.neg_lt_neg (h.2.1 (Fin.rev_lt_rev.mpr l)),
   fun _ _ l => Int.neg_lt_neg (h.1 (Fin.rev_lt_rev.mpr l)),
   fun _ _ => Int.neg_lt_neg (h.2.2 _ _)⟩

theorem Necklace.reverse {a b : Fin k → ℤ} (h : Necklace a b) :
    Necklace (reflect b) (reflect a) :=
  ⟨fun _ => Int.neg_lt_neg (h.1 _), fun _ _ l => Int.neg_lt_neg (h.2 _ _ (Fin.rev_lt_rev.mpr l))⟩

/-- A convenient four-edge presentation. The innermost edge can face either way. -/
def Four (G : SimpleGraph V) (p : V → ℤ) : Prop :=
  ∃ a b c d e f g h, G.Adj a b ∧ G.Adj c d ∧ G.Adj e f ∧ G.Adj g h ∧
    p a < p c ∧ p c < p e ∧ p e < p g ∧ p e < p h ∧
    p g < p f ∧ p h < p f ∧ p f < p d ∧ p d < p b

theorem Four.rainbow {p : V → ℤ} (inj : Function.Injective p) (h : Four G p) :
    ∃ a b : Fin 4 → V, Rainbow G (fun u v => p u < p v) a b := by
  obtain ⟨a,b,c,d,e,f,g,h,ab,cd,ef,gh,ac,ce,eg,eh,gf,hf,fd,db⟩ := h
  have ord : ∃ u v, G.Adj u v ∧ p e < p u ∧ p u < p v ∧ p v < p f := by
    rcases lt_or_gt_of_ne (inj.ne gh.ne) with l|l
    · exact ⟨g,h,gh,eg,l,hf⟩
    · exact ⟨h,g,gh.symm,eh,l,gf⟩
  obtain ⟨u,v,uv,eu,uv',vf⟩ := ord
  refine ⟨(fun i => [a,c,e,u][i.val]'(by simp)), (fun i => [b,d,f,v][i.val]'(by simp)), ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> constructor <;> first | assumption | omega
  · intro i j n
    fin_cases i <;> fin_cases j <;> simp [Nests] at * <;> omega

theorem PosLayout.noFour (L : PosLayout G 3) : ¬ Four G L.pos := by
  intro h
  obtain ⟨_,_,r⟩ := h.rainbow L.inj
  exact L.toLayout.noRainbow r

/-- Both ends of the inner edge are strictly between the outer endpoints.
Neither edge needs to be oriented. -/
def Inside (a b c e : ℤ) := (a < c ∧ c < b ∧ a < e ∧ e < b) ∨
  (b < c ∧ c < a ∧ b < e ∧ e < a)

/-- Orient one of the three outer edges from left to right. -/
theorem orient {V : Type} {G : SimpleGraph V} {a b : V} (e : G.Adj a b)
    (p : V → ℤ) {u v : ℤ} (h : Inside (p a) (p b) u v) :
    ∃ l r, G.Adj l r ∧ p l < u ∧ u < p r ∧ p l < v ∧ v < p r ∧
    ((l = a ∧ r = b) ∨ (l = b ∧ r = a)) := by
  rcases h with ⟨i,j,k,m⟩|⟨i,j,k,m⟩
  · exact ⟨a,b,e,i,j,k,m,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨b,a,e.symm,i,j,k,m,.inr ⟨rfl,rfl⟩⟩

/-- Three successive containments give a forbidden four-edge rainbow. -/
theorem PosLayout.no_rainbow4 (L : PosLayout G 3) {a b c d e f g h : V}
    (ab : G.Adj a b) (cd : G.Adj c d) (ef : G.Adj e f) (gh : G.Adj g h)
    (outer : Inside (L.pos a) (L.pos b) (L.pos c) (L.pos d))
    (middle : Inside (L.pos c) (L.pos d) (L.pos e) (L.pos f))
    (inner : Inside (L.pos e) (L.pos f) (L.pos g) (L.pos h)) : False := by
  apply L.noFour
  obtain ⟨u₀,v₀,h₀,l₀,r₀,m₀,n₀,_⟩ := orient ab L.pos outer
  obtain ⟨u₁,v₁,h₁,l₁,r₁,m₁,n₁,o₁⟩ := orient cd L.pos middle
  obtain ⟨u₂,v₂,h₂,l₂,r₂,m₂,n₂,o₂⟩ := orient ef L.pos inner
  refine ⟨u₀,v₀,u₁,v₁,u₂,v₂,g,h,h₀,h₁,h₂,gh,?_⟩
  rcases o₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases o₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

end QueueProof
