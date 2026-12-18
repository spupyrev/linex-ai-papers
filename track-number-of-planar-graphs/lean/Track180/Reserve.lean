import Track180.Frame

/-!
# Reserving the descendant faces (`sec:levels`, `lem:labels`)

The cases `FlatOK`, `LimbOK` and `WedgeOK` distinguish the number of
corners at the highest level of the face. Each insertion reserves
disjoint sets of sites for the three child faces.
-/
namespace Track180
open Classical

variable {N r z : ℕ} {c : Block} {s : Gap}

def Ground (N : ℕ) (s : Gap) := s.Ok ∧ ∀ {p q}, s.Edge p q → LEg N p q

namespace Ground
theorem left (g : Ground N s) (h : 0 < s.n) : Ground N s.left :=
  ⟨s.ok_left g.1,fun e => g.2 (.l h e)⟩
theorem right (g : Ground N s) (h : 0 < s.n) : Ground N s.right :=
  ⟨s.ok_right g.1 h,fun e => g.2 (.r h e)⟩
theorem top (g : Ground N s) (h : 0 < s.n) : Ground N s.top :=
  ⟨s.ok_top,fun e => g.2 (.t h e)⟩
theorem tri (g : Ground N s) (h : 0 < s.n) (ne : s.a ≠ s.b) :
    Clique N ![s.a,s.b,s.mid] := by
  have e := g.2 (.base _)
  have l : LEg N s.a s.mid := (g.left h).2 (.base _)
  have m : LEg N s.mid s.b := (g.right h).2 (.base _)
  have a : s.a ≠ s.mid := fun x => (s.step g.1).2.1 (congrArg Pt.y x)
  have b : s.b ≠ s.mid := fun x => (s.step g.1).2.2.1 (congrArg Pt.y x)
  intro i j ij
  fin_cases i <;> fin_cases j <;> first
    | exact (ij rfl).elim
    | exact ⟨e,ne⟩
    | exact ⟨e.flip,ne.symm⟩
    | exact ⟨l,a⟩
    | exact ⟨l.flip,a.symm⟩
    | exact ⟨m,b.symm⟩
    | exact ⟨m.flip,b⟩
end Ground

def Flat (c : Block) (t : Tri) : Corners := fun i => ⟨c,t i⟩
def Below (N : ℕ) (c : Block) (a : Site) := ∀ p, Up N a ⟨c,p⟩

theorem Below.lt {a : Site} (h : Below N c a) : a.c.h < c.h := (h origin).bounds.1

theorem low_child {t : Tri} (g : Clique N t) (c : Block) (k : ℕ) (i : Fin 3) :
    Below N (c.child N t k) (Flat c t i) :=
  fun _ => ⟨t,k,g,⟨i,rfl⟩,rfl⟩

theorem flat_insert {t : Tri} (g : Clique N t) (c : Block) (k : ℕ) :
    Insert N (Flat c t) ⟨c.child N t k,origin⟩ id := by
  refine ⟨Function.injective_id,?_⟩
  intro i j p eq _
  exact .inr (.inr (.inl ⟨eq.symm ▸ low_child g c k i origin, .inl rfl⟩))

theorem limb_insert {a b : Site} (la : Below N c a) (lb : Below N c b)
    (g : Ground N s) (h : 0 < s.n) (eq : s.a = s.b) :
    Insert N ![a,b,⟨c,s.a⟩] ⟨c,s.mid⟩ id := by
  refine ⟨Function.injective_id,?_⟩
  intro i j p ep hyp
  have step : s.mid.b = 1 ∨ s.mid.b = 2 ∨ s.mid.b = 4 := by
    simp only [Gap.mid,Pt.b,Gap.up,eq,if_true]
    split <;> omega
  have back (e : Over ⟨c,s.mid⟩ ![a,b,⟨c,s.a⟩] j) :
      (Port.mk ⟨c,s.mid⟩ (id j)).back := by
    fin_cases j
    · exact .inr (.inl rfl)
    · rcases step with t|t|t
      · exact .inr (.inr ⟨rfl,.inl t⟩)
      · exact .inl t
      · exact .inr (.inr ⟨rfl,.inr t⟩)
    · exact (lt_irrefl _ e).elim
  fin_cases i
  · exact .inr (.inr (.inl ⟨by rw [ep]; exact la _, back (hyp la.lt)⟩))
  · exact .inr (.inr (.inl ⟨by rw [ep]; exact lb _, back (hyp lb.lt)⟩))
  · right; left; rw [ep]; exact ⟨rfl,(g.left h).2 (.base _)⟩

theorem wedge_insert {a : Site} (la : Below N c a) (g : Ground N s) (h : 0 < s.n) :
    Insert N ![a,⟨c,s.a⟩,⟨c,s.b⟩] ⟨c,s.mid⟩ id := by
  refine ⟨Function.injective_id,?_⟩
  intro i j p ep hyp
  fin_cases i
  · have t := hyp la.lt
    have b : j = 0 := by fin_cases j <;> first | rfl | exact (lt_irrefl _ t).elim
    exact .inr (.inr (.inl ⟨by rw [ep]; exact la _,.inr (.inl b)⟩))
  · right; left; rw [ep]; exact ⟨rfl,(g.left h).2 (.base _)⟩
  · right; left; rw [ep]; exact ⟨rfl,(g.right h).2 (.rev _)⟩


def bands (s : Gap) : Fin 3 → Gap := ![s.top,s.right,s.left]

theorem bands_sub (h : 0 < s.n) (i : Fin 3) (p : Site) (e : zone c (bands s i) p) :
    zone c s p ∧ p.c = c ∧ p.p.x ≠ s.mid.x := by
  have := s.bounds h
  have he : s.left.hi = s.mid.x := rfl
  have hl : s.left.lo = s.lo := rfl
  have ht : s.top.lo = s.mid.x := rfl
  have hr : s.right.lo = s.top.hi := rfl
  unfold zone at *
  fin_cases i <;> simp [bands] at e <;> exact ⟨⟨e.1,by omega,by omega⟩,e.1,by omega⟩

theorem bands_dis (h : 0 < s.n) (i j : Fin 3) (p : Site)
    (a : zone c (bands s i) p) (b : zone c (bands s j) p) : i = j := by
  have := s.bounds h
  have he : s.left.hi = s.mid.x := rfl
  have ht : s.top.lo = s.mid.x := rfl
  have hr : s.right.lo = s.top.hi := rfl
  unfold zone at *
  fin_cases i <;> fin_cases j <;> first | rfl | simp [bands] at a b; omega

theorem local_apart (h : 0 < s.n) (ct : c.tag ≤ z) (π : Fin 3 → Fin 3)
    (inj : Function.Injective π) (S : Split)
    (sub : ∀ i p, S i p → room r (start r z i) c (bands s (π i)) p) :
    Apart (room (r+1) z c s) ⟨c,s.mid⟩ S := by
  have b := s.bounds h
  apply apart (Z := fun i => zone c (bands s (π i))) (by exact ct.trans (Nat.le_succ _))
    (.inr ⟨rfl,b.1,by change s.mid.x < s.hi; omega⟩)
    (fun _ m => .inl m) sub
  · intro i p e
    obtain ⟨a,w⟩ := bands_sub h _ _ e
    exact ⟨.inr a,w⟩
  · exact fun _ _ p a b => inj (bands_dis h _ _ p a b)

theorem seed_apart (N : ℕ) (h : c.tag = z+1) :
    Apart (future (r+1) z) ⟨c,origin⟩ (fun i => room r (start r z i) c (seed N i)) := by
  have w := width_pos (r+1)
  apply apart (Z := fun i => zone c (seed N i)) (by exact h.le)
    (by change z < c.tag ∧ c.tag ≤ _; omega) (fun _ a => a) (fun _ _ a => a)
  · intro i p a
    have : p.c.tag = z+1 := a.1 ▸ h
    exact ⟨⟨by omega,by omega⟩,a.1, (lt_of_le_of_lt (Nat.zero_le _) a.2.1).ne'⟩
  · intro i j p a b
    simp only [zone,seed,Gap.hi] at a b
    rcases lt_trichotomy i.val j.val with l|l|l
    · have := Nat.mul_le_mul_right (width N) (show i.val+1 ≤ j.val from l)
      rw [Nat.add_mul,one_mul] at this; omega
    · exact Fin.ext l
    · have := Nat.mul_le_mul_right (width N) (show j.val+1 ≤ i.val from l)
      rw [Nat.add_mul,one_mul] at this; omega

def FlatOK (N r : ℕ) := ∀ (c : Block) (t : Tri), Clique N t → ∀ z,
  Fits N r (Flat c t) (future r z)
def LimbOK (N r : ℕ) := ∀ (c : Block) (a b : Site), Below N c a → Below N c b →
  ∀ s : Gap, Ground N s → s.a = s.b → r ≤ s.n → ∀ z, c.tag ≤ z →
  Fits N r ![a,b,⟨c,s.a⟩] (room r z c s)
def WedgeOK (N r : ℕ) := ∀ (c : Block) (a : Site), Below N c a →
  ∀ s : Gap, Ground N s → s.a ≠ s.b → r ≤ s.n → ∀ z, c.tag ≤ z →
  Fits N r ![a,⟨c,s.a⟩,⟨c,s.b⟩] (room r z c s)


theorem reserve (N r : ℕ) (le : r ≤ N) : FlatOK N r ∧ LimbOK N r ∧ WedgeOK N r := by
  induction r with
  | zero =>
    unfold FlatOK LimbOK WedgeOK
    simp [Fits]
  | succ r ih =>
    obtain ⟨flat,limb,wedge⟩ := ih (by omega)
    refine ⟨?_,?_,?_⟩
    · intro c t g z
      let d := c.child N t (z+1)
      have j : d.tag = z+1 := Block.child_tag _ _ _ _
      have child (i k l : Fin 3) :
          Fits N r ![Flat c t i, Flat c t k, ⟨d,origin⟩] (room r (start r z l) d (seed N l)) :=
        limb d _ _ (low_child g _ _ i) (low_child g _ _ k) (seed N l)
          ⟨seed_ok N l,fun e => ⟨l,e⟩⟩ rfl (by change r ≤ N; omega) _
          (j.le.trans (start_props r z l).1)
      exact fits_step (seed_apart N j) (flat_insert g _ _) (child 1 2 0) (child 0 2 1) (child 0 1 2)
    · intro c a b la lb s g eq h z hz
      have hn : 0 < s.n := by omega
      have ha := (s.step g.1).2.1
      have hb := (s.step g.1).2.2.1
      let π : Fin 3 → Fin 3 := ![2,1,0]
      let F : Split := fun i => room r (start r z i) c (bands s (π i))
      have ap := local_apart hn hz π (by unfold Function.Injective π; decide) F (fun _ _ h => h)
      apply fits_step ap (limb_insert la lb g hn eq)
      · exact wedge c b lb s.left (g.left hn) (fun e => ha (congrArg Pt.y e))
          (Nat.le_sub_one_of_lt h) (start r z 0) (hz.trans (start_props _ _ _).1.le)
      · change Fits N r ![a,⟨c,s.a⟩,⟨c,s.mid⟩] (room r (start r z 1) c s.right)
        rw [eq]
        exact (wedge c a la s.right (g.right hn) (fun e => hb (congrArg Pt.y e.symm))
          (Nat.le_sub_one_of_lt h) _ (hz.trans (start_props _ _ _).1.le)).last
      · exact limb c a b la lb s.top (g.top hn) rfl (Nat.le_sub_one_of_lt h) (start r z 2)
          (hz.trans (start_props _ _ _).1.le)
    · intro c a la s g ne h z hz
      have hn : 0 < s.n := by omega
      have ha := (s.step g.1).2.1
      have hb := (s.step g.1).2.2.1
      let F : Split := ![future r (start r z 0),room r (start r z 1) c s.right,
        room r (start r z 2) c s.left]
      have ap := local_apart hn hz id Function.injective_id F (by
        intro i p e
        fin_cases i
        · exact .inl e
        · exact e
        · exact e)
      apply fits_step ap (wedge_insert la g hn)
      · have a' := flat c _ (g.tri hn ne) (start r z 0)
        have e : Flat c ![s.a,s.b,s.mid] = ![Site.mk c s.a,⟨c,s.b⟩,⟨c,s.mid⟩] := by
          funext i; fin_cases i <;> rfl
        rw [e] at a'
        exact a'
      · exact (wedge c a la s.right (g.right hn) (fun e => hb (congrArg Pt.y e.symm))
          (Nat.le_sub_one_of_lt h) (start r z 1) (hz.trans (start_props _ _ _).1.le)).last
      · exact wedge c a la s.left (g.left hn) (fun e => ha (congrArg Pt.y e))
          (Nat.le_sub_one_of_lt h) (start r z 2) (hz.trans (start_props _ _ _).1.le)

theorem initial (N : ℕ) (hN : 2 ≤ N) :
    ∃ f : Corners, Fits N N f (future N 0) ∧
      (∀ i, ¬ future N 0 (f i)) ∧ Function.Injective f ∧
      ∀ i j, Port.Link N ⟨f i,0⟩ ⟨f j,0⟩ := by
  let s := seed N 0
  have g : Ground N s := ⟨seed_ok _ _,fun e => ⟨0,e⟩⟩
  have h : 0 < s.n := by change 0 < N; omega
  have t := (g.left h).tri (by change 0 < N-1; omega)
    (fun e => (s.step g.1).2.1 (congrArg Pt.y e))
  let c : Block := ⟨0,[]⟩
  refine ⟨_, (reserve N N le_rfl).1 c _ t 0, fun _ a => (lt_irrefl 0 a.1), ?_, ?_⟩
  · intro i j e
    exact of_not_not (fun ne => (t i j ne).2 (congrArg Site.p e))
  · intro i j
    by_cases e : i = j
    · subst j; exact .inl rfl
    exact .inr (.inl ⟨rfl,(t i j e).1⟩)

end Track180
