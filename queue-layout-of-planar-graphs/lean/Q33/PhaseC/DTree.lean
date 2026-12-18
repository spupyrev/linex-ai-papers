import Q33.PhaseC.Labels

/-!
# The decomposition tree as data (`sec:tripod-decomposition`, step A5)

`DTree` records the tripod recursion. A node is a region (its face chain and
its boundary in three segments) together with the dart of its tricoloured
face and the three children; a leaf is a region without interior vertices.
`Good` ties a tree to the geometry: the boundary facts of every region, the
labelled tripod step at every node (`StepAt`), and the absence of interior
vertices at leaves.

`exists_good` builds a good tree for every region whose boundary comes in at
most three segments, by strong induction on the number of darts.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Decomposition trees. Segments are listed as three lists. -/
inductive DTree (G : SimpleGraph V)
  | leaf (s : G.Dart → F2) (P : Fin 3 → List G.Dart)
  | node (s : G.Dart → F2) (P : Fin 3 → List G.Dart) (d : G.Dart) (ch : Fin 3 → DTree G)

namespace DTree

/-- The region of a tree. -/
def reg : DTree G → G.Dart → F2
  | leaf s _ => s
  | node s _ _ _ => s

/-- The boundary segments of a tree. -/
def seg : DTree G → Fin 3 → List G.Dart
  | leaf _ P => P
  | node _ P _ _ => P

/-- The boundary list of a tree. -/
def bdry (t : DTree G) : List G.Dart := t.seg 0 ++ t.seg 1 ++ t.seg 2

end DTree

variable (R : Rotation G) {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- The boundary facts of a region with boundary segments `P`. -/
def RegOK (s : G.Dart → F2) (P : Fin 3 → List G.Dart) : Prop :=
  s ∈ Inv R ∧ D2 s = listChain (P 0 ++ P 1 ++ P 2) ∧ s d_out = 0 ∧ ¬ Interior s r ∧
    (listChain (P 0 ++ P 1 ++ P 2) ≠ 0 → Closed (P 0 ++ P 1 ++ P 2))

/-- The labelled tripod step at a region `s` with segments `P`, face dart `d`
and children with regions `Z j` and segments `Q j`. Child `0` is the part
bounded by the chord of `d`, child `1` by the chord of `φ d`, child `2` by the
chord of `φ² d`. Each child segment lies in a run (a piece of a segment of
`s`), or among the inner vertices of its chord. -/
def StepAt (s : G.Dart → F2) (hrs : ¬ Interior s r) (P : Fin 3 → List G.Dart) (d : G.Dart)
    (Z : Fin 3 → G.Dart → F2) (Q : Fin 3 → Fin 3 → List G.Dart) : Prop :=
  ∃ (A B' C : List G.Dart), A ≠ [] ∧ B' ≠ [] ∧ C ≠ [] ∧ P 0 ++ P 1 ++ P 2 = A ++ B' ++ C ∧
    (∃ j : Fin 3, ∀ x ∈ A, x ∈ P j) ∧ (∃ j : Fin 3, ∀ x ∈ B', x ∈ P j) ∧
    (∃ j : Fin 3, ∀ x ∈ C, x ∈ P j) ∧
    (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → A = P 0 ∧ B' = P 1 ∧ C = P 2) ∧
    s d = 1 ∧ Trichromatic R (runArc A B' ∘ hit hr0 hpar hrs) d ∧
    (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) ∧
    (∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
    (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
    ∃ (X Y T₀ : G.Dart → F2) (LX L₃ LY L₂ L₀ L₁ : List G.Dart),
      (∃ B : Bdry G, B.L = P 0 ++ P 1 ++ P 2 ∧
        SplitFacts R hr0 hpar s hrs B d X (Z 0) Y (Z 2) T₀ (Z 1) LX L₃ LY L₂ L₀ L₁) ∧
      Splits R s X (Z 0) LX L₃ ∧ Splits R X Y (Z 2) LY L₂ ∧ Splits R Y T₀ (Z 1) L₀ L₁ ∧
      T₀ = ind (orbit R d) ∧
      ∀ j : Fin 3, Closed (Q j 0 ++ Q j 1 ++ Q j 2) ∧ D2 (Z j) = listChain (Q j 0 ++ Q j 1 ++ Q j 2) ∧
        (∃ Rn ∈ [A, B', C], ∀ e ∈ Q j 0, e.fst ∈ Rn.map fun d => d.fst) ∧
        (∃ Rn ∈ [A, B', C], ∀ e ∈ Q j 1, e.fst ∈ Rn.map fun d => d.fst) ∧
        (∀ e ∈ Q j 2, e.fst ∈ ((chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d)).map fun d => d.fst).tail) ∧
        Q j 0 ≠ [] ∧ Q j 1 ≠ [] ∧
        (((∀ e ∈ Q j 0, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst)) ∧
           ∀ e ∈ Q j 1, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd)) ∨
         ((∀ e ∈ Q j 0, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd)) ∧
           ∀ e ∈ Q j 1, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst))) ∧
        (∃ k : Fin 3, (∀ e ∈ Q j 0, runArc A B' e.fst = k) ∧ ∀ e ∈ Q j 1, runArc A B' e.fst = k + 1) ∧
        ∃ (k : Fin 3) (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart) (hP : Q j 0 ≠ []) (hY : Y₂ ≠ []),
          ![A, B', C] k = X₁ ++ Q j 0 ∧ ![A, B', C] (k + 1) = Y₁ ++ Y₂ ∧ Q j 1 = Y₁ ++ [k₀] ∧
          ((k₀ :: Q j 2 = revWalk (chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d)) ∧
              ((Q j 0).head hP).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst ∧
              (Y₂.head hY).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd) ∨
            (k₀ :: Q j 2 = chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d) ∧
              ((Q j 0).head hP).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd ∧
              (Y₂.head hY).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst))

/-- Good trees. -/
def Good : DTree G → Prop
  | .leaf s P => RegOK R (r := r) d_out s P ∧ ¬ ∃ e, s e = 1
  | .node s P d ch => RegOK R (r := r) d_out s P ∧ (∃ e, s e = 1) ∧
      (∃ hrs : ¬ Interior s r, StepAt R hr0 hpar s hrs P d (fun j => (ch j).reg) (fun j => (ch j).seg)) ∧
      ∀ j, Good (ch j)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v)

omit [Fintype V] in
theorem vec3 (P : Fin 3 → List G.Dart) : ![P 0, P 1, P 2] = P := by
  funext j; fin_cases j <;> rfl

include hG euler tri3 in
/-- **Good decomposition trees exist.** -/
theorem exists_good : ∀ (n : ℕ) (s : G.Dart → F2) (P : Fin 3 → List G.Dart), size s ≤ n →
    RegOK R (r := r) d_out s P → ∃ t : DTree G, Good R hr0 hpar d_out t ∧ t.reg = s ∧ t.seg = P := by
  intro n
  induction n with
  | zero =>
    intro s P hn ok
    refine ⟨.leaf s P, ⟨ok, ?_⟩, rfl, rfl⟩
    rintro ⟨e, h1⟩
    have : e ∈ Finset.univ.filter (fun x => s x = 1) := by simp [h1]
    have := Finset.card_pos.mpr ⟨e, this⟩
    unfold size at hn; omega
  | succ n ih =>
    intro s P hn ok
    by_cases hint : ∃ e, s e = 1
    swap
    · exact ⟨.leaf s P, ⟨ok, hint⟩, rfl, rfl⟩
    obtain ⟨hs, hsB, hout, hrs, hcl⟩ := ok
    obtain ⟨e₀, he₀⟩ := hint
    have hM : listChain (P 0 ++ P 1 ++ P 2) ≠ 0 := by
      intro h0
      have kc := inv_ker_const R hG hs (LinearMap.mem_ker.mpr (by rw [hsB, h0]))
      have := kc e₀ d_out; rw [he₀, hout] at this; exact absurd this (by decide)
    have cM := hcl hM
    have len : 3 ≤ (P 0 ++ P 1 ++ P 2).length := by
      rcases closed_short cM with h|h
      · exact h
      · exact absurd h hM
    let B := Bdry.ofClosed cM len
    have hsB' : D2 s = listChain B.L := hsB
    obtain ⟨A, B', C, eR, hA, hB, hC, iA, iB, iC, hall⟩ : ∃ A B' C : List G.Dart,
        P 0 ++ P 1 ++ P 2 = A ++ B' ++ C ∧ A ≠ [] ∧ B' ≠ [] ∧ C ≠ [] ∧
        (∃ j : Fin 3, ∀ x ∈ A, x ∈ ![P 0, P 1, P 2] j) ∧ (∃ j : Fin 3, ∀ x ∈ B', x ∈ ![P 0, P 1, P 2] j) ∧
        (∃ j : Fin 3, ∀ x ∈ C, x ∈ ![P 0, P 1, P 2] j) ∧
        (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → A = P 0 ∧ B' = P 1 ∧ C = P 2) := by
      by_cases h3 : P 0 ≠ [] ∧ P 1 ≠ [] ∧ P 2 ≠ []
      · exact ⟨P 0, P 1, P 2, rfl, h3.1, h3.2.1, h3.2.2, ⟨0, fun x h => h⟩, ⟨1, fun x h => h⟩,
          ⟨2, fun x h => h⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨A, B', C, eR, hA, hB, hC, iA, iB, iC⟩ := refine_runs len
        exact ⟨A, B', C, eR, hA, hB, hC, iA, iB, iC, fun h0 h1 h2 => absurd ⟨h0, h1, h2⟩ h3⟩
    obtain ⟨d, hd, tri, d12, d23, d13, X, R₃, Y, R₂, T₀, R₁, LX, L₃, LY, L₂, L₀, L₁, hsf, sp₃, sp₂,
      sp₁, tf, ch₀, ch₁, ch₂⟩ :=
      labelled_step R hG euler hr0 hpar hrs hs B hsB' hout tri3 hA hB hC eR
    have t : T₀ d = 1 := by rw [tf]; simp [ind, mem_orbit, sameFace_refl]
    obtain ⟨z₃, z₂, z₁⟩ := split_sizes hd sp₃ sp₂ sp₁ t
    have sp₃' := sp₃; have sp₂' := sp₂; have sp₁' := sp₁
    obtain ⟨hX, h₃, -, -, sX, s₃, -, -, -, -⟩ := sp₃'
    obtain ⟨hY, h₂, -, -, sY, s₂, -, -, -, -⟩ := sp₂'
    obtain ⟨hT, h₁, -, -, sT, s₁, -, -, -, -⟩ := sp₁'
    have sub : ∀ {a b : G.Dart → F2}, (∀ e, a e = 1 → b e = 1) → b d_out = 0 → a d_out = 0 := by
      intro a b h hb
      rcases F2_cases (a d_out) with q|q; exact q; exact absurd (h _ q) (by rw [hb]; decide)
    have nint : ∀ {a b : G.Dart → F2}, (∀ e, a e = 1 → b e = 1) → ¬ Interior b r → ¬ Interior a r :=
      fun h hb ha => hb (fun e he => h e (ha e he))
    have s₂' : ∀ e, R₂ e = 1 → s e = 1 := fun e h => sX e (s₂ e h)
    have s₁' : ∀ e, R₁ e = 1 → s e = 1 := fun e h => sX e (sY e (s₁ e h))
    -- the children
    have child : ∀ {Z : G.Dart → F2} {c : List G.Dart} {x y : V}, Z ∈ Inv R → (∀ e, Z e = 1 → s e = 1) →
        ChildSeg A B' C Z c x y → size Z < size s →
        ∃ t' : DTree G, Good R hr0 hpar d_out t' ∧ t'.reg = Z ∧ Closed (t'.seg 0 ++ t'.seg 1 ++ t'.seg 2) ∧
          D2 Z = listChain (t'.seg 0 ++ t'.seg 1 ++ t'.seg 2) ∧
          (∃ Rn ∈ [A, B', C], ∀ e ∈ t'.seg 0, e.fst ∈ Rn.map fun d => d.fst) ∧
          (∃ Rn ∈ [A, B', C], ∀ e ∈ t'.seg 1, e.fst ∈ Rn.map fun d => d.fst) ∧
          (∀ e ∈ t'.seg 2, e.fst ∈ (c.map fun d => d.fst).tail) ∧ t'.seg 0 ≠ [] ∧ t'.seg 1 ≠ [] ∧
          (((∀ e ∈ t'.seg 0, runArc A B' e.fst = runArc A B' x) ∧
              ∀ e ∈ t'.seg 1, runArc A B' e.fst = runArc A B' y) ∨
           ((∀ e ∈ t'.seg 0, runArc A B' e.fst = runArc A B' y) ∧
              ∀ e ∈ t'.seg 1, runArc A B' e.fst = runArc A B' x)) ∧
          (∃ k : Fin 3, (∀ e ∈ t'.seg 0, runArc A B' e.fst = k) ∧ ∀ e ∈ t'.seg 1, runArc A B' e.fst = k + 1) ∧
          ∃ (k : Fin 3) (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart) (hP : t'.seg 0 ≠ []) (hY : Y₂ ≠ []),
            ![A, B', C] k = X₁ ++ t'.seg 0 ∧ ![A, B', C] (k + 1) = Y₁ ++ Y₂ ∧ t'.seg 1 = Y₁ ++ [k₀] ∧
            ((k₀ :: t'.seg 2 = revWalk c ∧ ((t'.seg 0).head hP).fst = x ∧ (Y₂.head hY).fst = y) ∨
              (k₀ :: t'.seg 2 = c ∧ ((t'.seg 0).head hP).fst = y ∧ (Y₂.head hY).fst = x)) := by
      intro Z c x y hZ sZ cs hz
      obtain ⟨M, Q₁, Q₂, Q₃, cMZ, dMZ, eMZ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := cs
      rw [eMZ] at cMZ dMZ
      obtain ⟨t', g', r', q'⟩ := ih Z ![Q₁, Q₂, Q₃] (by omega)
        ⟨hZ, by simpa using dMZ, sub sZ hout, nint sZ hrs, fun _ => by simpa using cMZ⟩
      refine ⟨t', g', r', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [q'] <;> simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · exact cMZ
      · exact dMZ
      · exact a1
      · exact a2
      · exact a3
      · exact a4
      · exact a5
      · exact a6
      · exact a7
      · exact a8
    obtain ⟨t₀, g₀, r₀, c₀, d₀, a₀₁, a₀₂, a₀₃, a₀₄, a₀₅, a₀₆, a₀₇, a₀₈⟩ := child h₃ s₃ ch₀ z₃
    obtain ⟨t₁, g₁, r₁, c₁, d₁, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈⟩ := child h₁ s₁' ch₁ z₁
    obtain ⟨t₂, g₂, r₂, c₂, d₂, a₂₁, a₂₂, a₂₃, a₂₄, a₂₅, a₂₆, a₂₇, a₂₈⟩ := child h₂ s₂' ch₂ z₂
    have conv : ∀ {Xr : List G.Dart}, (∃ j : Fin 3, ∀ x ∈ Xr, x ∈ ![P 0, P 1, P 2] j) →
        ∃ j : Fin 3, ∀ x ∈ Xr, x ∈ P j := by
      intro Xr ⟨j, h⟩; exact ⟨j, by rw [vec3] at h; exact h⟩
    refine ⟨.node s P d ![t₀, t₁, t₂], ⟨⟨hs, hsB, hout, hrs, hcl⟩, ⟨e₀, he₀⟩, ⟨hrs, ?_⟩, ?_⟩,
      rfl, rfl⟩
    · refine ⟨A, B', C, hA, hB, hC, eR, conv iA, conv iB, conv iC, hall, hd, tri, d12, d23, d13,
        X, Y, T₀, LX, L₃, LY, L₂, L₀, L₁, ⟨B, rfl, by
          show SplitFacts R hr0 hpar s hrs B d X t₀.reg Y t₂.reg T₀ t₁.reg LX L₃ LY L₂ L₀ L₁
          rw [r₀, r₁, r₂]; exact hsf⟩, ?_, ?_, ?_, tf, ?_⟩
      · show Splits R s X t₀.reg LX L₃; rw [r₀]; exact sp₃
      · show Splits R X Y t₂.reg LY L₂; rw [r₂]; exact sp₂
      · show Splits R Y T₀ t₁.reg L₀ L₁; rw [r₁]; exact sp₁
      · intro j
        fin_cases j
        · show Closed _ ∧ D2 t₀.reg = _ ∧ _
          rw [r₀]
          refine ⟨c₀, d₀, a₀₁, a₀₂, by simpa using a₀₃, a₀₄, a₀₅, by simpa using a₀₆, a₀₇, by simpa using a₀₈⟩
        · show Closed _ ∧ D2 t₁.reg = _ ∧ _
          rw [r₁]
          have f1 : (R.face d).fst = d.snd := face_fst' R d
          refine ⟨c₁, d₁, a₁₁, a₁₂, by simpa using a₁₃, a₁₄, a₁₅, by simpa [f1] using a₁₆, a₁₇, by simpa [f1] using a₁₈⟩
        · show Closed _ ∧ D2 t₂.reg = _ ∧ _
          rw [r₂]
          have e2 : (R.face ^ 2) d = R.face (R.face d) := by rw [pow_two, Equiv.Perm.mul_apply]
          have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
          have s3 : (R.face (R.face d)).snd = d.fst := by
            have := face_fst' R (R.face (R.face d))
            rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
            exact this.symm
          refine ⟨c₂, d₂, a₂₁, a₂₂, by simpa [e2] using a₂₃, a₂₄, a₂₅, by simpa [e2, f2, s3] using a₂₆, a₂₇, by simpa [e2, f2, s3] using a₂₈⟩
    · intro j
      fin_cases j
      · exact g₀
      · exact g₁
      · exact g₂

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (R : Rotation G)

/-- The corners of the face of `d`, naming the three paths of its tripod. -/
def corner (d : G.Dart) : Fin 3 → V := ![d.fst, d.snd, (R.face d).snd]

namespace DTree

/-- The tripod of a vertex interior to the region of a tree: the face dart of the
node whose paths contain it (`none` outside). -/
noncomputable def tid : DTree G → V → Option G.Dart
  | leaf _ _, _ => none
  | node s _ d ch, u =>
    if h : ¬ Interior s r then
      if ∃ j, OnPath hr0 hpar h (corner R d j) u then some d
      else if Interior (ch 0).reg u then tid (ch 0) u
      else if Interior (ch 1).reg u then tid (ch 1) u
      else if Interior (ch 2).reg u then tid (ch 2) u
      else none
    else none

/-- The path of a vertex in its tripod (`0` outside). -/
noncomputable def pid : DTree G → V → Fin 3
  | leaf _ _, _ => 0
  | node s _ d ch, u =>
    if h : ¬ Interior s r then
      if h' : ∃ j, OnPath hr0 hpar h (corner R d j) u then Classical.choose h'
      else if Interior (ch 0).reg u then pid (ch 0) u
      else if Interior (ch 1).reg u then pid (ch 1) u
      else if Interior (ch 2).reg u then pid (ch 2) u
      else 0
    else 0

end DTree
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v)

namespace DTree

/-- The nodes of a tree: region and face dart. -/
def nodes : DTree G → List ((G.Dart → F2) × G.Dart)
  | leaf _ _ => []
  | node s _ d ch => (s, d) :: ((ch 0).nodes ++ (ch 1).nodes ++ (ch 2).nodes)

end DTree

include hG tri3 hdeg in
/-- **The tripods of a good tree partition the interior.** Every interior
vertex lies on a path of the tripod named by `tid`, at the node of that
tripod. -/
theorem tid_spec : ∀ t : DTree G, Good R hr0 hpar d_out t → ∀ u, Interior t.reg u →
    ∃ (s' : G.Dart → F2) (hrs' : ¬ Interior s' r) (d' : G.Dart), (s', d') ∈ t.nodes ∧
      t.tid hr0 hpar R u = some d' ∧
      OnPath hr0 hpar hrs' (corner R d' (t.pid hr0 hpar R u)) u
  | .leaf s P, ⟨_, hni⟩, u, hu => absurd (let ⟨e, he⟩ := hdeg u; ⟨e, hu e he⟩) hni
  | .node s P d ch, ⟨ok, _, ⟨hrs, step⟩, gch⟩, u, hu => by
    obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
      L₁, ⟨B, eB, hsf⟩, sp₃, sp₂, sp₁, tf, kids⟩ := step
    obtain ⟨-, -, -, t, -, VX, -, VY, -, V0, -⟩ := hsf
    have hsB : D2 s = listChain B.L := by rw [eB]; exact ok.2.1
    simp only [DTree.reg] at hu
    by_cases hp : ∃ j, OnPath hr0 hpar hrs (corner R d j) u
    · refine ⟨s, hrs, d, List.mem_cons_self, ?_, ?_⟩
      · simp only [DTree.tid, dif_pos hrs, if_pos hp]
      · simp only [DTree.pid, dif_pos hrs, dif_pos hp]
        exact Classical.choose_spec hp
    · push_neg at hp
      have n1 := hp 0; have n2 := hp 1; have n3 := hp 2
      simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] at n1 n2 n3
      have part := step_partition R hG hr0 hpar hrs ok.1 B hsB ok.2.2.1 tri3 sp₃ sp₂ sp₁ t tf VX VY V0
        hu (hdeg u) n1 n2 n3
      -- disjoint children
      have d01 : ¬ (Interior (ch 0).reg u ∧ Interior (ch 1).reg u) := by
        rintro ⟨h0, h1⟩
        obtain ⟨e, he⟩ := hdeg u
        exact sp₃.2.2.2.1 e ⟨sp₂.2.2.2.2.1 e (sp₁.2.2.2.2.2.1 e (h1 e he)), h0 e he⟩
      have d02 : ¬ (Interior (ch 0).reg u ∧ Interior (ch 2).reg u) := by
        rintro ⟨h0, h2⟩
        obtain ⟨e, he⟩ := hdeg u
        exact sp₃.2.2.2.1 e ⟨sp₂.2.2.2.2.2.1 e (h2 e he), h0 e he⟩
      have d12' : ¬ (Interior (ch 1).reg u ∧ Interior (ch 2).reg u) := by
        rintro ⟨h1, h2⟩
        obtain ⟨e, he⟩ := hdeg u
        exact sp₂.2.2.2.1 e ⟨sp₁.2.2.2.2.2.1 e (h1 e he), h2 e he⟩
      have mono : ∀ j, (∀ x, (x ∈ (ch j).nodes) → x ∈ (DTree.node s P d ch).nodes) := by
        intro j x hx
        simp only [DTree.nodes, List.mem_cons, List.mem_append]
        fin_cases j
        · exact .inr (.inl (.inl hx))
        · exact .inr (.inl (.inr hx))
        · exact .inr (.inr hx)
      have hpn : ¬ ∃ j, OnPath hr0 hpar hrs (corner R d j) u := by
        rintro ⟨j, hj⟩; exact hp j hj
      rcases part with h|h|h
      · obtain ⟨s', hrs', d', hm, ht, hpth⟩ := tid_spec (ch 0) (gch 0) u h
        refine ⟨s', hrs', d', mono 0 _ hm, ?_, ?_⟩
        · simp only [DTree.tid, dif_pos hrs, if_neg hpn, if_pos h]; exact ht
        · simp only [DTree.pid, dif_pos hrs, dif_neg hpn, if_pos h]; exact hpth
      · have h0 : ¬ Interior (ch 0).reg u := fun h0 => d02 ⟨h0, h⟩
        have h1 : ¬ Interior (ch 1).reg u := fun h1 => d12' ⟨h1, h⟩
        obtain ⟨s', hrs', d', hm, ht, hpth⟩ := tid_spec (ch 2) (gch 2) u h
        refine ⟨s', hrs', d', mono 2 _ hm, ?_, ?_⟩
        · simp only [DTree.tid, dif_pos hrs, if_neg hpn, if_neg h0, if_neg h1, if_pos h]; exact ht
        · simp only [DTree.pid, dif_pos hrs, dif_neg hpn, if_neg h0, if_neg h1, if_pos h]; exact hpth
      · have h0 : ¬ Interior (ch 0).reg u := fun h0 => d01 ⟨h0, h⟩
        obtain ⟨s', hrs', d', hm, ht, hpth⟩ := tid_spec (ch 1) (gch 1) u h
        refine ⟨s', hrs', d', mono 1 _ hm, ?_, ?_⟩
        · simp only [DTree.tid, dif_pos hrs, if_neg hpn, if_neg h0, if_pos h]; exact ht
        · simp only [DTree.pid, dif_pos hrs, dif_neg hpn, if_neg h0, if_pos h]; exact hpth

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v)

omit [Fintype V] in
/-- A vertex with a boundary dart of a region is not interior to it. -/
theorem not_int_of_bdry {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {c : G.Dart} (h : D2 Z c ≠ 0) :
    ¬ Interior Z c.fst := by
  intro hi
  have z1 : Z c = 1 := hi c rfl
  have z2 : Z (R.next c) = 1 := hi _ (R.fst_next c)
  rw [next_mem_eq R hZ] at z2
  apply h; change Z c + Z c.symm = 0; rw [z1, z2]; rfl

omit [Fintype V] in
/-- A vertex with a boundary dart of a region has a dart in it. -/
theorem dart_of_bdry {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {c : G.Dart} (h : D2 Z c ≠ 0) :
    ∃ e : G.Dart, e.fst = c.fst ∧ Z e = 1 := by
  change Z c + Z c.symm ≠ 0 at h
  rcases F2_cases (Z c) with q|q
  · refine ⟨R.next c, R.fst_next c, ?_⟩
    rw [next_mem_eq R hZ]
    rcases F2_cases (Z c.symm) with q'|q'
    · rw [q, q'] at h; exact absurd rfl h
    · exact q'
  · exact ⟨c, rfl, q⟩

variable (hG : G.Connected)

include hG hdeg in
/-- The paths of the tripod of a node are interior to none of its children. -/
theorem path_not_child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs' : ¬ Interior s r) (k : Fin 3) (v : V)
    (hv : ∃ i, OnPath hr0 hpar hrs' (corner R d i) v) : ¬ Interior (ch k).reg v := by
  obtain ⟨ok, _, ⟨hrs, step⟩, _⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, ⟨B, eB, hsf⟩, sp₃, sp₂, sp₁, tf, kids⟩ := step
  have hsB : D2 s = listChain B.L := by rw [eB]; exact ok.2.1
  obtain ⟨-, -, -, t, -, VX, -, VY, -, V0, -, mc2, mc1, -⟩ := hsf
  obtain ⟨hX, h₃, -, dis₃, sX, s₃, dL₃, cL₃, dLX, cLX⟩ := sp₃
  obtain ⟨hY, h₂, -, dis₂, sY, s₂, dL₂, cL₂, dLY, cLY⟩ := sp₂
  obtain ⟨hT, h₁, -, dis₁, sT, s₁, dL₁, cL₁, dL₀, cL₀⟩ := sp₁
  have Yd : Y d = 1 := sT d t
  have Xd : X d = 1 := sY d Yd
  have zout : ∀ {Z : G.Dart → F2}, (∀ e, Z e = 1 → s e = 1) → Z d_out = 0 := by
    intro Z h; rcases F2_cases (Z d_out) with q|q; exact q
    exact absurd (h _ q) (by rw [ok.2.2.1]; decide)
  have nz : ∀ {Z : G.Dart → F2} {L : List G.Dart}, Z ∈ Inv R → D2 Z = listChain L →
      Z d = 1 → Z d_out = 0 → listChain L ≠ 0 := by
    intro Z L hZ hZL h1 h0 hl
    have kc := inv_ker_const R hG hZ (LinearMap.mem_ker.mpr (by rw [hZL, hl]))
    have := kc d d_out; rw [h1, h0] at this; exact absurd this (by decide)
  have nX := nz hX dLX Xd (zout sX)
  have nY := nz hY dLY Yd (zout (fun e h => sX e (sY e h)))
  -- a vertex on the boundary of `X` (or of `Y`) is interior to no child
  have offX : ∀ {c : G.Dart}, (c ∈ LX ∨ c.symm ∈ LX) → ∀ k : Fin 3, ¬ Interior (ch k).reg c.fst := by
    intro c hc k hk
    have hb : D2 X c ≠ 0 := by rw [dLX, closed_chain_one' cLX nX hc]; decide
    have nXi := not_int_of_bdry R hX hb
    obtain ⟨e, he, xe⟩ := dart_of_bdry R hX hb
    fin_cases k
    · exact dis₃ e ⟨xe, hk e he⟩
    · exact nXi (fun e' he' => sY e' (s₁ e' (hk e' he')))
    · exact nXi (fun e' he' => s₂ e' (hk e' he'))
  have offY : ∀ {c : G.Dart}, (c ∈ LY ∨ c.symm ∈ LY) → ¬ Interior (ch 1).reg c.fst ∧
      ¬ Interior (ch 2).reg c.fst := by
    intro c hc
    have hb : D2 Y c ≠ 0 := by rw [dLY, closed_chain_one' cLY nY hc]; decide
    have nYi := not_int_of_bdry R hY hb
    obtain ⟨e, he, ye⟩ := dart_of_bdry R hY hb
    exact ⟨fun hk => nYi (fun e' he' => s₁ e' (hk e' he')), fun hk => dis₂ e ⟨ye, hk e he⟩⟩
  -- the paths of the new tripod are interior to no child
  have pathDart : ∀ {w v : V}, OnPath hr0 hpar hrs w v → ∃ e ∈ pathTo hr0 hpar hrs w, e.fst = v := by
    rintro w v ⟨k, hk, rfl⟩
    have hl : k < (pathTo hr0 hpar hrs w).length := by rw [pathTo_length]; exact hk
    exact ⟨_, List.getElem_mem hl, (upDarts_get hpar w _ _ k hl).1⟩
  have hCW : chordOf hr0 hpar hrs d = revWalk (pathTo hr0 hpar hrs d.fst) ++
      (d :: pathTo hr0 hpar hrs d.snd) := rfl
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have hch2 : chord2 hr0 hpar hrs ((R.face ^ 2) d) =
      revWalk (pathTo hr0 hpar hrs (R.face d).snd) ++ [(R.face ^ 2) d] := by
    show revWalk (pathTo hr0 hpar hrs ((R.face ^ 2) d).fst) ++ _ = _
    rw [show (R.face ^ 2) d = R.face (R.face d) from rfl, f2]
  have p3X := path3_interior R hG hr0 hpar hrs ok.1 B hsB ok.2.2.1 d13 d23 hX dLX cLX sX Xd VX
  have notInt : ∀ k : Fin 3, ∀ v, (∃ i, OnPath hr0 hpar hrs (corner R d i) v) → ¬ Interior (ch k).reg v := by
    intro k v ⟨i, hi⟩
    fin_cases i
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e.symm ∈ chordOf hr0 hpar hrs d := by
        rw [hCW]; exact List.mem_append_left _ (by rw [mem_revWalk, Dart.symm_symm]; exact he)
      exact offX ((mc1 _ this).elim (fun h => .inr h.1) (fun h => .inl (by simpa using h.1))) k
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e ∈ chordOf hr0 hpar hrs d := by
        rw [hCW]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      exact offX ((mc1 _ this).elim (fun h => .inl h.1) (fun h => .inr h.1)) k
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e.symm ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) := by
        rw [hch2]; exact List.mem_append_left _ (by rw [mem_revWalk, Dart.symm_symm]; exact he)
      have oY := offY ((mc2 _ this).elim (fun h => .inr h.1) (fun h => .inl (by simpa using h.1)))
      fin_cases k
      · intro hk
        have iX := p3X e.fst hi
        obtain ⟨e', he'⟩ := hdeg e.fst
        exact dis₃ e' ⟨iX e' he', hk e' he'⟩
      · exact oY.1
      · exact oY.2
  exact notInt k v hv

include hG hdeg in
/-- The tripod of a vertex interior to a child is computed in the child. -/
theorem tid_child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (j : Fin 3) {u : V} (hu : Interior (ch j).reg u) :
    (DTree.node s P d ch).tid hr0 hpar R u = (ch j).tid hr0 hpar R u ∧
      (DTree.node s P d ch).pid hr0 hpar R u = (ch j).pid hr0 hpar R u := by
  obtain ⟨ok, _, ⟨hrs, step⟩, _⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, ⟨B, eB, hsf⟩, sp₃, sp₂, sp₁, tf, kids⟩ := step
  have hsB : D2 s = listChain B.L := by rw [eB]; exact ok.2.1
  obtain ⟨-, -, -, t, -, VX, -, VY, -, V0, -, mc2, mc1, -⟩ := hsf
  obtain ⟨hX, h₃, -, dis₃, sX, s₃, dL₃, cL₃, dLX, cLX⟩ := sp₃
  obtain ⟨hY, h₂, -, dis₂, sY, s₂, dL₂, cL₂, dLY, cLY⟩ := sp₂
  obtain ⟨hT, h₁, -, dis₁, sT, s₁, dL₁, cL₁, dL₀, cL₀⟩ := sp₁
  have Yd : Y d = 1 := sT d t
  have Xd : X d = 1 := sY d Yd
  have zout : ∀ {Z : G.Dart → F2}, (∀ e, Z e = 1 → s e = 1) → Z d_out = 0 := by
    intro Z h; rcases F2_cases (Z d_out) with q|q; exact q
    exact absurd (h _ q) (by rw [ok.2.2.1]; decide)
  have nz : ∀ {Z : G.Dart → F2} {L : List G.Dart}, Z ∈ Inv R → D2 Z = listChain L →
      Z d = 1 → Z d_out = 0 → listChain L ≠ 0 := by
    intro Z L hZ hZL h1 h0 hl
    have kc := inv_ker_const R hG hZ (LinearMap.mem_ker.mpr (by rw [hZL, hl]))
    have := kc d d_out; rw [h1, h0] at this; exact absurd this (by decide)
  have nX := nz hX dLX Xd (zout sX)
  have nY := nz hY dLY Yd (zout (fun e h => sX e (sY e h)))
  -- a vertex on the boundary of `X` (or of `Y`) is interior to no child
  have offX : ∀ {c : G.Dart}, (c ∈ LX ∨ c.symm ∈ LX) → ∀ k : Fin 3, ¬ Interior (ch k).reg c.fst := by
    intro c hc k hk
    have hb : D2 X c ≠ 0 := by rw [dLX, closed_chain_one' cLX nX hc]; decide
    have nXi := not_int_of_bdry R hX hb
    obtain ⟨e, he, xe⟩ := dart_of_bdry R hX hb
    fin_cases k
    · exact dis₃ e ⟨xe, hk e he⟩
    · exact nXi (fun e' he' => sY e' (s₁ e' (hk e' he')))
    · exact nXi (fun e' he' => s₂ e' (hk e' he'))
  have offY : ∀ {c : G.Dart}, (c ∈ LY ∨ c.symm ∈ LY) → ¬ Interior (ch 1).reg c.fst ∧
      ¬ Interior (ch 2).reg c.fst := by
    intro c hc
    have hb : D2 Y c ≠ 0 := by rw [dLY, closed_chain_one' cLY nY hc]; decide
    have nYi := not_int_of_bdry R hY hb
    obtain ⟨e, he, ye⟩ := dart_of_bdry R hY hb
    exact ⟨fun hk => nYi (fun e' he' => s₁ e' (hk e' he')), fun hk => dis₂ e ⟨ye, hk e he⟩⟩
  -- the paths of the new tripod are interior to no child
  have pathDart : ∀ {w v : V}, OnPath hr0 hpar hrs w v → ∃ e ∈ pathTo hr0 hpar hrs w, e.fst = v := by
    rintro w v ⟨k, hk, rfl⟩
    have hl : k < (pathTo hr0 hpar hrs w).length := by rw [pathTo_length]; exact hk
    exact ⟨_, List.getElem_mem hl, (upDarts_get hpar w _ _ k hl).1⟩
  have hCW : chordOf hr0 hpar hrs d = revWalk (pathTo hr0 hpar hrs d.fst) ++
      (d :: pathTo hr0 hpar hrs d.snd) := rfl
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have hch2 : chord2 hr0 hpar hrs ((R.face ^ 2) d) =
      revWalk (pathTo hr0 hpar hrs (R.face d).snd) ++ [(R.face ^ 2) d] := by
    show revWalk (pathTo hr0 hpar hrs ((R.face ^ 2) d).fst) ++ _ = _
    rw [show (R.face ^ 2) d = R.face (R.face d) from rfl, f2]
  have p3X := path3_interior R hG hr0 hpar hrs ok.1 B hsB ok.2.2.1 d13 d23 hX dLX cLX sX Xd VX
  have notInt : ∀ k : Fin 3, ∀ v, (∃ i, OnPath hr0 hpar hrs (corner R d i) v) → ¬ Interior (ch k).reg v := by
    intro k v ⟨i, hi⟩
    fin_cases i
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e.symm ∈ chordOf hr0 hpar hrs d := by
        rw [hCW]; exact List.mem_append_left _ (by rw [mem_revWalk, Dart.symm_symm]; exact he)
      exact offX ((mc1 _ this).elim (fun h => .inr h.1) (fun h => .inl (by simpa using h.1))) k
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e ∈ chordOf hr0 hpar hrs d := by
        rw [hCW]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      exact offX ((mc1 _ this).elim (fun h => .inl h.1) (fun h => .inr h.1)) k
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e.symm ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) := by
        rw [hch2]; exact List.mem_append_left _ (by rw [mem_revWalk, Dart.symm_symm]; exact he)
      have oY := offY ((mc2 _ this).elim (fun h => .inr h.1) (fun h => .inl (by simpa using h.1)))
      fin_cases k
      · intro hk
        have iX := p3X e.fst hi
        obtain ⟨e', he'⟩ := hdeg e.fst
        exact dis₃ e' ⟨iX e' he', hk e' he'⟩
      · exact oY.1
      · exact oY.2
  have hpn : ¬ ∃ i, OnPath hr0 hpar hrs (corner R d i) u := fun h => notInt j u h hu
  have d01 : ¬ (Interior (ch 0).reg u ∧ Interior (ch 1).reg u) := by
    rintro ⟨h0, h1⟩
    obtain ⟨e, he⟩ := hdeg u
    exact dis₃ e ⟨sY e (s₁ e (h1 e he)), h0 e he⟩
  have d02 : ¬ (Interior (ch 0).reg u ∧ Interior (ch 2).reg u) := by
    rintro ⟨h0, h2⟩
    obtain ⟨e, he⟩ := hdeg u
    exact dis₃ e ⟨s₂ e (h2 e he), h0 e he⟩
  have d12' : ¬ (Interior (ch 1).reg u ∧ Interior (ch 2).reg u) := by
    rintro ⟨h1, h2⟩
    obtain ⟨e, he⟩ := hdeg u
    exact dis₂ e ⟨s₁ e (h1 e he), h2 e he⟩
  fin_cases j
  · have hu0 : Interior (ch 0).reg u := hu
    simp only [DTree.tid, DTree.pid, dif_pos hrs, if_neg hpn, dif_neg hpn, if_pos hu0]
    exact ⟨rfl, rfl⟩
  · have hu1 : Interior (ch 1).reg u := hu
    have h0 : ¬ Interior (ch 0).reg u := fun h0 => d01 ⟨h0, hu1⟩
    simp only [DTree.tid, DTree.pid, dif_pos hrs, if_neg hpn, dif_neg hpn, if_neg h0, if_pos hu1]
    exact ⟨rfl, rfl⟩
  · have hu2 : Interior (ch 2).reg u := hu
    have h0 : ¬ Interior (ch 0).reg u := fun h0 => d02 ⟨h0, hu2⟩
    have h1 : ¬ Interior (ch 1).reg u := fun h1 => d12' ⟨h1, hu2⟩
    simp only [DTree.tid, DTree.pid, dif_pos hrs, if_neg hpn, dif_neg hpn, if_neg h0, if_neg h1,
      if_pos hu2]
    exact ⟨rfl, rfl⟩

end Q33.PhaseC
