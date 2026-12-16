import Five.Expansion

/-! ## Consequences of the chain bound (lines 673–685)

A class has weight equal to the largest sum of heights of a chain
beginning with it. This abbreviates successive applications of the
paper's chain bound. It also gives distinct integers for nested spokes.
-/
namespace Five
namespace Groups
variable {V I : Type} {P : Groups V I} {G : SimpleGraph V}
  {lt : V → V → Prop} {before : I → I → Prop} {k : ℕ}

theorem Positive.swap {A B} (p : P.Positive G (A,B)) : P.Positive G (B,A) := by
  simpa only [Positive, P.block_comm G B A] using p

theorem h_swap (A B : I) : P.h G lt (A,B) = P.h G lt (B,A) := by
  simp only [h,P.block_comm G B A]

theorem interval_swap (A B : I) : interval before (A,B) = interval before (B,A) := by
  ext i
  simp only [interval,Set.mem_setOf_eq,Between]
  rw [or_left_comm]
  exact or_congr_right (or_congr_right or_comm)

theorem interval_eq [LinearOrder I] {A B : I} (l : A ≤ B) :
    interval (· < ·) (A,B) = Set.Icc A B := by
  ext M
  change (M = A ∨ M = B ∨ (A < M ∧ M < B) ∨ (B < M ∧ M < A)) ↔ A ≤ M ∧ M ≤ B
  constructor
  · rintro (rfl|rfl|⟨a,b⟩|⟨a,b⟩)
    · exact ⟨le_rfl,l⟩
    · exact ⟨l,le_rfl⟩
    · exact ⟨a.le,b.le⟩
    exact (not_lt_of_ge l (a.trans b)).elim
  · rintro ⟨a,b⟩
    rcases a.eq_or_lt with e|a
    · exact .inl e.symm
    exact .inr (b.eq_or_lt.imp_right fun b => .inl ⟨a,b⟩)

def sums (P : Groups V I) (G : SimpleGraph V) (lt : V → V → Prop)
    (before : I → I → Prop) (C : I × I) : Set ℕ :=
  {n | ∃ L, P.Chain G before (C :: L) ∧ (List.map (P.h G lt) (C :: L)).sum = n}

/-- Lines 673–674. The highest chain sum starting at C. -/
noncomputable def weight (P : Groups V I) (G : SimpleGraph V) (lt : V → V → Prop)
    (before : I → I → Prop) (C : I × I) := sSup (P.sums G lt before C)

variable {C D : I × I} {L : List (I × I)}
theorem Chain.cons (p : P.Above G before C D) (q : P.Chain G before (D :: L)) :
    P.Chain G before (C :: D :: L) :=
  ⟨List.forall_mem_cons.mpr ⟨p.1,q.1⟩,List.chain'_cons.mpr ⟨p,q.2⟩⟩

theorem Positive.single (p : P.Positive G C) : P.Chain G before [C] :=
  ⟨by simpa using p,List.chain'_singleton _⟩

theorem ChainBound.bdd (b : P.ChainBound G lt before k) (C) :
    BddAbove (P.sums G lt before C) := by
  refine ⟨k,?_⟩
  rintro _ ⟨L,c,rfl⟩
  exact P.sum_heights G lt before b c

theorem ChainBound.attain (b : P.ChainBound G lt before k) (p : P.Positive G C) :
    P.weight G lt before C ∈ P.sums G lt before C :=
  Nat.sSup_mem ⟨_,[],p.single,rfl⟩ (b.bdd C)

theorem ChainBound.step (b : P.ChainBound G lt before k) (l : P.Above G before C D) :
    P.h G lt C + P.weight G lt before D ≤ P.weight G lt before C := by
  obtain ⟨L,c,e⟩ := b.attain l.2.1
  exact le_csSup (b.bdd C) ⟨D :: L,c.cons l,by simp only [List.map_cons,List.sum_cons] at e ⊢; rw [e]⟩

/-- Lines 673–674. Inserting a positive term strictly increases the sum. -/
theorem sublist_gain {α : Type} {f : α → ℕ} {L M : List α} (s : L.Sublist M)
    (p : ∀ x ∈ M, 0 < f x) : (L.map f).sum + M.length ≤ (M.map f).sum + L.length := by
  induction s with
  | slnil => simp
  | cons x _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    have := ih b
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega
  | cons₂ x _ ih =>
    have := ih (List.forall_mem_cons.mp p).2
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega
end Groups

namespace OrderedExpansion
attribute [local instance] order groupOrder
variable (E : OrderedExpansion)
abbrev g := E.groups.group
abbrev block := E.groups.block E.graph
abbrev pos (A B : E.I) := E.groups.Positive E.graph (A,B)
noncomputable abbrev h (A B : E.I) := E.groups.h E.graph E.order.lt (A,B)
noncomputable abbrev w (A B : E.I) := E.groups.weight E.graph E.order.lt E.groupOrder.lt (A,B)
abbrev Max (A B : E.I) := E.groups.Maximal E.graph E.groupOrder.lt (A,B)
abbrev Mid := E.groups.Intermediate E.graph E.groupOrder.lt

variable {A B C D : E.I} {x y : E.V}

theorem bound (A B : E.I) : Bounded (E.block A B) (· < ·) 4 :=
  E.groups.classBound _ _ _ E.chains _ _

theorem pos_iff : E.pos A B ↔ 0 < E.h A B := E.groups.positive_iff _ (E.bound A B)
theorem edge (e : E.graph.Adj x y) (a : E.g x = A) (b : E.g y = B) : E.pos A B :=
  ⟨x,y,e,.inl ⟨a,b⟩⟩
theorem h_edge (e : E.graph.Adj x y) (a : E.g x = A) (b : E.g y = B) : 0 < E.h A B :=
  E.pos_iff.mp (E.edge e a b)
theorem h_comm (A B : E.I) : E.h A B = E.h B A := Groups.h_swap _ _

theorem h_le_w (p : E.pos A B) : E.h A B ≤ E.w A B :=
  le_csSup (E.chains.bdd (A,B)) ⟨[],p.single,by simp [h]⟩

theorem w_le (p : E.pos A B) : E.w A B ≤ 4 := by
  obtain ⟨L,c,e⟩ := E.chains.attain p
  exact e.ge.trans (E.sum_heights c)

theorem above (p : E.pos A B) (q : E.pos C D) (ab : A ≤ B) (cd : C ≤ D)
    (l : A ≤ C) (r : D ≤ B) (strict : A < C ∨ D < B) :
    E.groups.Above E.graph (· < ·) (A,B) (C,D) := by
  refine ⟨p,q,?_,fun M _ _ => E.allPrivate M⟩
  rw [Groups.interval_eq ab,Groups.interval_eq cd]
  exact strict.elim (fun t => Set.Icc_ssubset_Icc_left ab t r)
    (fun t => Set.Icc_ssubset_Icc_right ab l t)

theorem step (p : E.pos A B) (q : E.pos C D) (l : A ≤ C) (cd : C ≤ D)
    (r : D ≤ B) (strict : A < C ∨ D < B) :
    E.h A B + E.w C D ≤ E.w A B :=
  E.chains.step (E.above p q (l.trans (cd.trans r)) cd l r strict)

theorem nestL (p : E.pos A B) (q : E.pos A C) (l : A ≤ C) (r : C < B) :
    E.h A B + E.w A C ≤ E.w A B :=
  E.step p q le_rfl l r.le (.inr r)

theorem nestR (p : E.pos A B) (q : E.pos C B) (l : A < C) (r : C ≤ B) :
    E.h A B + E.w C B ≤ E.w A B :=
  E.step p q l.le r le_rfl (.inl l)

/-- Lines 673–674. Even insertions in the middle of a full chain are impossible. -/
theorem noExtension {L M} (full : (List.map (E.groups.h E.graph E.order.lt) L).sum = 4)
    (ext : E.groups.Extends E.graph E.groupOrder.lt L M) : False := by
  obtain ⟨_,c,s,l⟩ := ext
  have b := E.sum_heights c
  have t := Groups.sublist_gain (f := E.groups.h E.graph E.order.lt) s
    (fun ⟨_,_⟩ m => E.pos_iff.mp (c.1 _ m))
  omega

/-- Lines 673–674. A cross class starting a full chain is maximal. -/
theorem fullMax (p : E.pos A B) (ne : A ≠ B) (full : E.w A B = 4) : E.Max A B := by
  refine ⟨ne,p,?_⟩
  rintro ⟨U,W⟩ above
  have l : E.h U W + E.w A B ≤ E.w U W := E.chains.step above
  have t : 0 < E.h U W := E.pos_iff.mp above.1
  have b : E.w U W ≤ 4 := E.w_le above.1
  omega

/-- Lines 674–678. A common neighbour lies at an end or strictly between. -/
theorem maximality (ab : A < B) (m : E.Max A B) {z : E.V}
    (a : E.g x = A) (b : E.g y = B) (xy : E.graph.Adj x y)
    (xz : E.graph.Adj x z) (yz : E.graph.Adj y z) :
    E.g z = A ∨ E.g z = B ∨ E.Mid A B (E.g z) := by
  rcases lt_trichotomy (E.g z) A with l|e|l
  · exact (m.2.2 _ (E.above (E.edge yz.symm rfl b) m.2.1 (l.trans ab).le ab.le
      l.le le_rfl (.inl l))).elim
  · exact .inl e
  rcases lt_trichotomy (E.g z) B with r|e|r
  · exact .inr (.inr ⟨l,r,x,y,z,a,b,rfl,xy,xz,yz⟩)
  · exact .inr (.inl e)
  exact (m.2.2 _ (E.above (E.edge xz a rfl) m.2.1 (ab.trans r).le ab.le
    le_rfl r.le (.inr r))).elim
end OrderedExpansion
end Five
