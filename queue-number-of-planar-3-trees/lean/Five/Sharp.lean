import Five.Common

/-! ## Counterexamples to lowering 2r+2 (lem:nesting, line 455)

Each finite certificate supplies r lists of edges. In each list both
endpoints are nondecreasing. All star edges and all rainbow edges occur
in the lists. The graph therefore has height at most r. No enumeration
of vertex orders is used in this proof.
-/
namespace Five.Shortcuts
open QueueProof
variable {n r : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Lists (n r : ℕ) := Fin r → List (Edge n)

def Listed (Q : Lists n r) (a b : Fin n) := ∃ i, (a,b) ∈ Q i
instance (Q : Lists n r) (a b : Fin n) : Decidable (Listed Q a b) := by
  unfold Listed; infer_instance

def graph (Q : Lists n r) := SimpleGraph.fromRel (Listed Q)

/-- Line 455. The pairs are sorted by both coordinates, allowing ties. -/
def Good (Q : Lists n r) :=
  ∀ i, (∀ e ∈ Q i, e.1 < e.2) ∧ (Q i).Pairwise (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2)

theorem lists_bound {Q : Lists n r} (h : Good Q) : Bounded (graph Q) (· < ·) r := by
  rintro k ⟨a,b,z⟩
  have list (i) : Listed Q (a i) (b i) := by
    rcases (z.1 i).1.2 with l|⟨j,m⟩
    · exact l
    · exact (lt_asymm (z.1 i).2 ((h j).1 _ m)).elim
  unfold Listed at list
  choose f hf using list
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have same : (a j,b j) ∈ Q (f i) := e.symm ▸ hf j
    let comp (x y : Edge n) := (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∨ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)
    have step : (Q (f i)).Pairwise comp := (h _).2.imp (fun p => .inl p)
    have c := List.Pairwise.forall_of_forall (R := comp) (fun _ _ p => p.symm)
      (fun _ _ => .inl ⟨le_rfl,le_rfl⟩) step (hf i) same
    rcases z.2 i j ne with l|l
    · exact c.elim (fun p => (not_lt_of_ge p.2) l.2.2) (fun p => (not_lt_of_ge p.1) l.1)
    · exact c.elim (fun p => (not_lt_of_ge p.1) l.1) (fun p => (not_lt_of_ge p.2) l.2.2)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- Line 455. The proposed smaller threshold fails even on a finite graph. -/
def Sharp (r n : ℕ) :=
  ∃ (G : SimpleGraph (Fin n)) (y : Fin n) (R : Fin (2*r+1) → Bow G (· < ·) r),
    (∀ i, (R i).Joined y) ∧
    (∀ i j, i ≠ j → Disjoint (Ends (R i).a (R i).b) (Ends (R j).a (R j).b)) ∧
    Bounded G (· < ·) r

def Present (Q : Lists n r) (x y : Fin n) := x ≠ y ∧ (Listed Q x y ∨ Listed Q y x)
instance (Q : Lists n r) (x y : Fin n) : Decidable (Present Q x y) := by
  unfold Present; infer_instance

def DataOK (Q : Lists n r) (y : Fin n) (R : Fin (2*r+1) → Fin r → Edge n) :=
  (∀ i j, Listed Q (R i j).1 (R i j).2 ∧ (R i j).1 < (R i j).2 ∧
    Present Q y (R i j).1 ∧ Present Q y (R i j).2) ∧
  (∀ i j k, j < k → (R i j).1 < (R i k).1 ∧ (R i k).2 < (R i j).2) ∧
  ∀ i j, i ≠ j → ∀ a b, (R i a).1 ≠ (R j b).1 ∧ (R i a).1 ≠ (R j b).2 ∧
    (R i a).2 ≠ (R j b).1 ∧ (R i a).2 ≠ (R j b).2

theorem certificate (Q : Lists n r) (y : Fin n) (R : Fin (2*r+1) → Fin r → Edge n)
    (lists : Good Q) (ok : DataOK Q y R) : Sharp r n := by
  let B (i) : Bow (graph Q) (· < ·) r :=
    ⟨fun j => (R i j).1,fun j => (R i j).2,
      fun j => ⟨(ok.1 i j).2.1.ne,.inl (ok.1 i j).1⟩,fun j => (ok.1 i j).2.1,
      fun j k l => ⟨(ok.2.1 i j k l).1,(ok.1 i k).2.1,(ok.2.1 i j k l).2⟩⟩
  refine ⟨graph Q,y,B,fun i j => (ok.1 i j).2.2,?_,lists_bound lists⟩
  intro i j ne
  rw [Set.disjoint_left]
  have p := ok.2.2 i j ne
  rintro x (⟨a,rfl⟩|⟨a,rfl⟩) (⟨b,e⟩|⟨b,e⟩)
  · exact (p a b).1 e.symm
  · exact (p a b).2.1 e.symm
  · exact (p a b).2.2.1 e.symm
  · exact (p a b).2.2.2 e.symm

def q1 : Lists 7 1 := fun _ =>
  [(0,1),(0,3),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(5,6)]

def r1 (i : Fin 3) (_ : Fin 1) : Edge 7 :=
  [(5,6),(2,4),(0,1)][i.val]'(by simp)

/-- lem:nesting, line 455. Three disjoint edges do not suffice. -/
theorem sharp_one : Sharp 1 7 :=
  certificate q1 3 r1 (by unfold Good; decide) (by unfold DataOK; decide)

def q2 : Lists 21 2 := fun i => if i.val = 0 then
  [(1,2),(5,6),(5,10),(6,10),(7,10),(8,10),(9,10),(9,11),
   (10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(14,17),(15,19)]
  else [(0,3),(0,10),(1,10),(2,10),(3,10),(4,10),(4,13),(7,16),
    (8,18),(10,18),(10,19),(10,20),(12,20)]

def r2 (i : Fin 5) (j : Fin 2) : Edge 21 :=
  if j.val = 0 then [(12,20),(8,18),(7,16),(4,13),(0,3)][i.val]'(by simp)
  else [(15,19),(14,17),(9,11),(5,6),(1,2)][i.val]'(by simp)

set_option maxRecDepth 4000 in
/-- lem:nesting, line 455. Five disjoint two-rainbows do not suffice. -/
theorem sharp_two : Sharp 2 21 :=
  certificate q2 10 r2 (by unfold Good; decide) (by unfold DataOK; decide)

end Five.Shortcuts
