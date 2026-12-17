import Q33.PhaseC.Classes

/-!
# Orientation of the decomposition tree

Every region of the tree excludes the darts of its boundary list (the root
region is the inner side of the outer triangle, whose boundary list is the
outer face). Consequently each child's chord appears in the forward
orientation in the child's boundary list.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **The parts of a node**: the three children and the face `T₀`, pairwise
disjoint, cover the region. -/
theorem node_parts {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) :
    (∀ e, s e = 1 → (∃ j, (ch j).reg e = 1) ∨ ind (orbit R d) e = 1) ∧
    (∀ j e, (ch j).reg e = 1 → ind (orbit R d) e = 0) ∧
    (∀ i j e, (ch i).reg e = 1 → (ch j).reg e = 1 → i = j) ∧
    (∀ e, ind (orbit R d) e = 1 → s e = 1) := by
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, sp₃, sp₂, sp₁, hT, -⟩ := step
  obtain ⟨-, -, a3, dj3, sX, s₃, -⟩ := sp₃
  obtain ⟨-, -, a2, dj2, sY, s₂, -⟩ := sp₂
  obtain ⟨-, -, a1, dj1, sT, s₁, -⟩ := sp₁
  subst hT
  have f2 : ∀ x y : F2, x ≠ 1 → x = 0 := by decide
  have one : ∀ x y : F2, x + y = 1 → x = 1 ∨ y = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rw [← a3] at he
    rcases one _ _ he with h|h
    · rw [← congrFun a2 e] at h
      rcases one _ _ h with h|h
      · rw [← congrFun a1 e] at h
        rcases one _ _ h with h|h
        · exact .inr h
        · exact .inl ⟨1, h⟩
      · exact .inl ⟨2, h⟩
    · exact .inl ⟨0, h⟩
  · intro j e he
    apply f2 _ 0
    intro hT
    fin_cases j
    · exact dj3 e ⟨sY e (sT e hT), he⟩
    · exact dj1 e ⟨hT, he⟩
    · exact dj2 e ⟨sT e hT, he⟩
  · intro i j e hi hj
    have x0 : ∀ e, (ch 0).reg e = 1 → X e = 1 → False := fun e h h' => dj3 e ⟨h', h⟩
    have y2 : ∀ e, (ch 2).reg e = 1 → Y e = 1 → False := fun e h h' => dj2 e ⟨h', h⟩
    have c1X : ∀ e, (ch 1).reg e = 1 → X e = 1 := fun e h => sY e (s₁ e h)
    have c1Y : ∀ e, (ch 1).reg e = 1 → Y e = 1 := fun e h => s₁ e h
    have c2X : ∀ e, (ch 2).reg e = 1 → X e = 1 := fun e h => s₂ e h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (c1X e hj) (fun h => x0 e hi h)
    · exact absurd (c2X e hj) (fun h => x0 e hi h)
    · exact absurd (c1X e hi) (fun h => x0 e hj h)
    · rfl
    · exact absurd (c1Y e hi) (fun h => y2 e hj h)
    · exact absurd (c2X e hi) (fun h => x0 e hj h)
    · exact absurd (c1Y e hj) (fun h => y2 e hi h)
    · rfl
  · intro e he; exact sX e (sY e (sT e he))

/-- Regions excluding the darts of their boundary list. -/
def Excl (t : DTree G) : Prop := ∀ b ∈ t.bdry, t.reg b = 0

/-- **Orientation is inherited.** -/
theorem excl_child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (j : Fin 3) :
    Excl (ch j) := by
  have gj := g.2.2.2 j
  have f2 : ∀ x : F2, x ≠ 1 → x = 0 := by decide
  have csub := child_reg_sub R hr0 hpar d_out g j
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B'', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, -, -, -, -, kids⟩ := step
  obtain ⟨-, -, -, -, -, n0, -, -, -, k, X₁, Y₁, Y₂, k₀, hP, hY, hk, -⟩ := kids j
  have runs : ∀ k : Fin 3, ∀ x ∈ ![A, B'', C] k, x ∈ (DTree.node s P d ch).bdry := by
    have e : (DTree.node s P d ch).bdry = A ++ B'' ++ C := eR
    intro k x hx'
    rw [e]
    fin_cases k
    · exact List.mem_append_left _ (List.mem_append_left _ hx')
    · exact List.mem_append_left _ (List.mem_append_right _ hx')
    · exact List.mem_append_right _ hx'
  obtain ⟨q, hqm⟩ := List.exists_mem_of_ne_nil _ hP
  have hq : q ∈ (DTree.node s P d ch).bdry := by
    apply runs k; rw [hk]; exact List.mem_append_right _ hqm
  have hq0 : s q = 0 := hx _ hq
  have q0 : (ch j).reg q = 0 :=
    f2 _ fun h => by have := csub _ h; rw [hq0] at this; exact absurd this (by decide)
  have hqm' : q ∈ (ch j).bdry := List.mem_append_left _ (List.mem_append_left _ hqm)
  intro b hb
  cases hc : ch j with
  | leaf s' P' =>
    rw [hc] at gj
    exact f2 _ fun h => gj.2 ⟨b, h⟩
  | node s' P' d' ch' =>
    rw [hc] at gj hb q0 hqm'
    obtain ⟨⟨hs', hD, -, -, -⟩, -, ⟨hrs', step'⟩, -⟩ := gj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨B, eB, -⟩, -⟩ := step'
    have hDB : D2 s' = listChain B.L := by rw [eB]; exact hD
    have hq' : q ∈ B.L := by rw [eB]; exact hqm'
    apply f2
    intro hb1
    have hb' : b ∈ B.L := by rw [eB]; exact hb
    have := orient_coherent R hs' B hDB hb' hb1 _ hq'
    change s' _ = 0 at q0
    rw [q0] at this; exact absurd this (by decide)

/-- Nonempty regions have a boundary cycle. -/
theorem good_bdry {t : DTree G} (g : Good R hr0 hpar d_out t) (hne : ∃ e, t.reg e = 1) :
    ∃ B : Bdry G, B.L = t.bdry := by
  cases t with
  | leaf s P => exact absurd hne g.2
  | node s P d ch =>
    obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨B, eB, -⟩, -⟩ := step
    exact ⟨B, eB⟩

theorem excl_sub {t₀ t : DTree G} (g : Good R hr0 hpar d_out t₀) (h0 : Excl t₀) (h : t₀.Sub t) : Excl t := by
  induction h with
  | refl => exact h0
  | child j h ih => exact excl_child R hr0 hpar d_out (good_sub R hr0 hpar d_out g h) ih j

/-- **Chords are forward.** In a child with a nonempty region, the chord is
traversed from the hit of corner `j` to the hit of corner `j + 1`. -/
theorem node_arcs {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) :
    ∃ hrs : ¬ Interior s r, ∃ (A B' C : List G.Dart),
      (DTree.node s P d ch).bdry = A ++ B' ++ C ∧ A ≠ [] ∧ B' ≠ [] ∧ C ≠ [] ∧
      (∀ k : Fin 3, ∃ i : Fin 3, ∀ x ∈ ![A, B', C] k, x ∈ P i) ∧
      (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → A = P 0 ∧ B' = P 1 ∧ C = P 2) ∧
      ∀ j : Fin 3, Closed (ch j).bdry ∧ ∃ (k : Fin 3) (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart)
      (hP : (ch j).seg 0 ≠ []) (hY : Y₂ ≠ []),
      ![A, B', C] k = X₁ ++ (ch j).seg 0 ∧ ![A, B', C] (k + 1) = Y₁ ++ Y₂ ∧ (ch j).seg 1 = Y₁ ++ [k₀] ∧
      k₀ :: (ch j).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d) ∧
      (((ch j).seg 0).head hP).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd ∧
      (Y₂.head hY).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst := by
  have parts := node_parts R hr0 hpar d_out g
  have gch := g.2.2.2
  have xch := excl_child R hr0 hpar d_out g hx
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B'', C, hA, hB, hC, eR, iA, iB, iC, hall, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, -, -, -, -, kids⟩ := step
  refine ⟨hrs, A, B'', C, eR, hA, hB, hC, ?_, hall, ?_⟩
  · intro k; fin_cases k
    · exact iA
    · exact iB
    · exact iC
  intro j
  have gj := gch j
  have xj := xch j
  obtain ⟨clj, hD, -, -, -, -, -, -, -, k, X₁, Y₁, Y₂, k₀, hP, hY, hk, hk1, hq1, ori⟩ := kids j
  refine ⟨clj, k, X₁, Y₁, Y₂, k₀, hP, hY, hk, hk1, hq1, ?_⟩
  rcases ori with ⟨e, -, -⟩|h
  · exfalso
    set x := (R.face ^ (j : ℕ)) d
    -- the reversed face dart lies on the boundary of the child
    have hxm : x.symm ∈ (ch j).bdry := by
      have : x.symm ∈ revWalk (chordOf hr0 hpar hrs x) := by
        simp only [revWalk, List.mem_map, List.mem_reverse]
        exact ⟨x, by simp [chordOf], rfl⟩
      rw [← e] at this
      rcases List.mem_cons.mp this with h|h
      · rw [h]; have hq1' : (ch j).seg 1 = Y₁ ++ [k₀] := hq1
        exact List.mem_append_left _ (List.mem_append_right _ (by rw [hq1']; simp))
      · exact List.mem_append_right _ h
    have z0 := xj _ hxm
    have hT : ind (orbit R d) x = 1 := by
      simp only [ind, mem_orbit]; rw [if_pos]; exact ⟨(j : ℕ), rfl⟩
    by_cases hne : ∃ e, (ch j).reg e = 1
    · obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out gj hne
      have hD' : D2 (ch j).reg x.symm = 1 := by
        have : D2 (ch j).reg = listChain B.L := by rw [eB]; exact hD
        rw [this]; exact B.chain_one (by rw [eB]; exact hxm)
      change (ch j).reg x.symm + (ch j).reg x.symm.symm = 1 at hD'
      rw [z0, Dart.symm_symm, zero_add] at hD'
      have := parts.2.1 j x hD'
      rw [hT] at this; exact absurd this (by decide)
    · -- an empty child: its boundary is a two-cycle
      have z : ∀ e, (ch j).reg e = 0 := fun e => by
        by_contra h'; exact hne ⟨e, (by decide : ∀ t : F2, t ≠ 0 → t = 1) _ h'⟩
      have hl0 : listChain ((ch j).seg 0 ++ (ch j).seg 1 ++ (ch j).seg 2) = 0 := by
        have : D2 (ch j).reg = 0 := by funext e; change (ch j).reg e + (ch j).reg e.symm = 0; rw [z, z]; rfl
        rw [← hD]; exact this
      have cl : Closed ((ch j).seg 0 ++ (ch j).seg 1 ++ (ch j).seg 2) := (kids j).1
      have len : ((ch j).seg 0 ++ (ch j).seg 1 ++ (ch j).seg 2).length < 3 := by
        by_contra hl; push_neg at hl
        obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ cl.1
        have := (Bdry.ofClosed cl hl).chain_one (b := e₀) (by simpa [Bdry.ofClosed] using he₀)
        simp only [Bdry.ofClosed] at this
        rw [hl0] at this; simp at this
      have hq1' : (ch j).seg 1 = Y₁ ++ [k₀] := hq1
      have hc2 : (chordOf hr0 hpar hrs x).length = ((ch j).seg 2).length + 1 := by
        have := congrArg List.length e; simp [revWalk] at this; omega
      have hp0 : ((ch j).seg 0).length ≠ 0 := by simpa using hP
      rw [List.length_append, List.length_append, hq1'] at len
      simp only [List.length_append, List.length_singleton] at len
      have l0 : ((ch j).seg 0).length = 1 := by omega
      have l2 : ((ch j).seg 2) = [] := by apply List.eq_nil_of_length_eq_zero; omega
      have lY : Y₁ = [] := by apply List.eq_nil_of_length_eq_zero; omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp l0
      have hcx : chordOf hr0 hpar hrs x = [x] := by
        have hl : (chordOf hr0 hpar hrs x).length = 1 := by rw [hc2, l2]; rfl
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hl
        have : x ∈ chordOf hr0 hpar hrs x := by simp [chordOf]
        rw [hb, List.mem_singleton] at this; rw [hb, this]
      have e' : k₀ :: (ch j).seg 2 = revWalk (chordOf hr0 hpar hrs x) := e
      rw [hcx, l2] at e'
      simp only [revWalk, List.reverse_singleton, List.map_singleton, List.cons.injEq, and_true] at e'
      -- the two-cycle `[a, x.symm]`
      have cl' := cl
      rw [ha, hq1', lY, l2, e'] at cl'
      obtain ⟨_, -, wr, -⟩ := cl'
      simp only [List.nil_append, List.singleton_append, List.append_nil, List.getLast_cons_cons,
        List.getLast_singleton, List.head_cons, Dart.symm_toProd, Prod.snd_swap] at wr
      obtain ⟨_, ch', -⟩ := cl
      rw [ha, hq1', lY, l2, e'] at ch'
      simp only [List.nil_append, List.singleton_append, List.append_nil, List.chain'_cons,
        List.chain'_singleton, and_true, Dart.symm_toProd, Prod.fst_swap] at ch'
      have hax : a = x := Dart.ext _ _ (Prod.ext wr.symm ch')
      have hab : a ∈ (DTree.node s P d ch).bdry := by
        have e1 : (DTree.node s P d ch).bdry = A ++ B'' ++ C := eR
        have hk' : ![A, B'', C] k = X₁ ++ (ch j).seg 0 := hk
        have : a ∈ ![A, B'', C] k := by rw [hk', ha]; simp
        rw [e1]
        fin_cases k
        · exact List.mem_append_left _ (List.mem_append_left _ this)
        · exact List.mem_append_left _ (List.mem_append_right _ this)
        · exact List.mem_append_right _ this
      have h0 := hx a hab
      rw [hax] at h0
      have := parts.2.2.2 x hT
      change s x = 0 at h0
      rw [h0] at this; exact absurd this (by decide)
  · exact h

/-- **Chords are forward.** -/
theorem chord_fwd {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (j : Fin 3) :
    ∃ hrs : ¬ Interior s r, ∃ (A B' C : List G.Dart) (k : Fin 3) (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart)
      (hP : (ch j).seg 0 ≠ []) (hY : Y₂ ≠ []),
      (DTree.node s P d ch).bdry = A ++ B' ++ C ∧
      ![A, B', C] k = X₁ ++ (ch j).seg 0 ∧ ![A, B', C] (k + 1) = Y₁ ++ Y₂ ∧ (ch j).seg 1 = Y₁ ++ [k₀] ∧
      k₀ :: (ch j).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d) ∧
      (((ch j).seg 0).head hP).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd ∧
      (Y₂.head hY).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst := by
  obtain ⟨hrs, A, B', C, eR, -, -, -, -, -, H⟩ := node_arcs R hr0 hpar d_out g hx
  obtain ⟨-, k, X₁, Y₁, Y₂, k₀, hP, hY, h1, h2, h3, h4, h5, h6⟩ := H j
  exact ⟨hrs, A, B', C, k, X₁, Y₁, Y₂, k₀, hP, hY, eR, h1, h2, h3, h4, h5, h6⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A split of a list with distinct starts is determined by the start of its second part. -/
theorem split_unique {X S X' S' : List G.Dart} (h : X ++ S = X' ++ S') (hS : S ≠ []) (hS' : S' ≠ [])
    (hv : (S.head hS).fst = (S'.head hS').fst) (nd : ((X ++ S).map fun e => e.fst).Nodup) :
    X = X' ∧ S = S' := by
  have hl : X.length = X'.length := by
    have i1 : ((X ++ S).map fun e => e.fst)[X.length]'(by simp; exact List.length_pos_of_ne_nil hS) =
        (S.head hS).fst := by
      simp only [List.map_append, List.getElem_append_right (by simp : (X.map fun e => e.fst).length ≤ X.length)]
      simp [List.head_eq_getElem]
    have i2 : ((X ++ S).map fun e => e.fst)[X'.length]'(by
        rw [h]; simp; exact List.length_pos_of_ne_nil hS') = (S'.head hS').fst := by
      have : ((X ++ S).map fun e => e.fst) = ((X' ++ S').map fun e => e.fst) := by rw [h]
      simp only [this, List.map_append, List.getElem_append_right (by simp : (X'.map fun e => e.fst).length ≤ X'.length)]
      simp [List.head_eq_getElem]
    rw [← hv] at i2
    exact (List.Nodup.getElem_inj_iff nd).mp (i1.trans i2.symm)
  exact List.append_inj h hl

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **The arcs of the children** partition the boundary in cyclic order: the run
`k c` is the end of the arc of child `c + 1` followed by the start of the arc
of child `c`, and `k (c + 1) + 1 = k c`. -/
theorem node_cyc (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) :
    ∃ hrs : ¬ Interior s r, ∃ (A B' C : List G.Dart) (k : Fin 3 → Fin 3) (Y₁ : Fin 3 → List G.Dart)
      (k₀ : Fin 3 → G.Dart),
      (DTree.node s P d ch).bdry = A ++ B' ++ C ∧ A ≠ [] ∧ B' ≠ [] ∧ C ≠ [] ∧
      (∀ k : Fin 3, ∃ i : Fin 3, ∀ x ∈ ![A, B', C] k, x ∈ P i) ∧
      (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → A = P 0 ∧ B' = P 1 ∧ C = P 2) ∧
      (∀ c, ![A, B', C] (k c) = Y₁ (c + 1) ++ (ch c).seg 0) ∧ (∀ c, k (c + 1) + 1 = k c) ∧
      (∀ c, (ch c).seg 1 = Y₁ c ++ [k₀ c]) ∧
      (∀ c, k₀ c :: (ch c).seg 2 = chordOf hr0 hpar hrs ((R.face ^ (c : ℕ)) d)) ∧
      (∀ c, (ch c).seg 0 ≠ []) ∧
      (∀ c (h : (ch c).seg 0 ≠ []), (((ch c).seg 0).head h).fst = hit hr0 hpar hrs ((R.face ^ (c : ℕ)) d).snd) ∧
      (∀ c, Closed (ch c).bdry) := by
  obtain ⟨hrs, A, B', C, eR, hA, hB, hC, hin, hall, H⟩ := node_arcs R hr0 hpar d_out g hx
  choose clc k X₁ Y₁ Y₂ k₀ hP hY h1 h2 h3 h4 h5 h6 using H
  have nd : ((A ++ B' ++ C).map fun e => e.fst).Nodup := by
    obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g ⟨_, (node_parts R hr0 hpar d_out g).2.2.2 d
      (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩
    rw [← eR, ← eB]; exact B.nd
  have runs : ∀ k : Fin 3, ((![A, B', C] k).map fun e => e.fst).Nodup := by
    intro k
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at nd
    fin_cases k
    · exact nd.1.1
    · exact nd.1.2.1
    · exact nd.2.1
  have disj : ∀ k k' : Fin 3, ∀ v, v ∈ (![A, B', C] k).map (fun e => e.fst) →
      v ∈ (![A, B', C] k').map (fun e => e.fst) → k = k' := by
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at nd
    obtain ⟨⟨-, -, d01⟩, -, d2⟩ := nd
    intro k k' v hk hk'
    fin_cases k <;> fin_cases k'
    all_goals first
      | rfl
      | (exfalso; simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.reduceFinMk] at hk hk'
         first
          | exact d01 hk hk'
          | exact d01 hk' hk
          | exact d2 (List.mem_append_left _ hk) hk'
          | exact d2 (List.mem_append_left _ hk') hk
          | exact d2 (List.mem_append_right _ hk) hk'
          | exact d2 (List.mem_append_right _ hk') hk)
  -- the hit of corner `c + 1` starts the arc of `c` and ends the run piece of `c + 1`
  have shift : ∀ c : Fin 3, ((R.face ^ ((c + 1 : Fin 3) : ℕ)) d).fst = ((R.face ^ (c : ℕ)) d).snd := by
    intro c
    fin_cases c
    · show (R.face d).fst = d.snd; exact face_fst' R d
    · show (R.face (R.face d)).fst = (R.face d).snd; exact face_fst' R _
    · show d.fst = (R.face (R.face d)).snd
      have := face_fst' R (R.face (R.face d))
      rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
      exact this
  have key : ∀ c : Fin 3, k (c + 1) + 1 = k c ∧ X₁ c = Y₁ (c + 1) ∧ (ch c).seg 0 = Y₂ (c + 1) := by
    intro c
    have hv : (((ch c).seg 0).head (hP c)).fst = ((Y₂ (c + 1)).head (hY (c + 1))).fst := by
      rw [h5 c, h6 (c + 1), shift c]
    have m1 : (((ch c).seg 0).head (hP c)).fst ∈ (![A, B', C] (k c)).map (fun e => e.fst) := by
      rw [h1 c]; exact List.mem_map_of_mem (List.mem_append_right _ (List.head_mem _))
    have m2 : (((ch c).seg 0).head (hP c)).fst ∈ (![A, B', C] (k (c + 1) + 1)).map (fun e => e.fst) := by
      rw [h2 (c + 1), hv]; exact List.mem_map_of_mem (List.mem_append_right _ (List.head_mem _))
    have ek := disj _ _ _ m2 m1
    refine ⟨ek, ?_⟩
    have e1 := h1 c
    have e2 := h2 (c + 1)
    rw [ek] at e2
    have := split_unique (e1.symm.trans e2) (hP c) (hY (c + 1)) hv (by rw [← e1]; exact runs _)
    exact this
  refine ⟨hrs, A, B', C, k, Y₁, k₀, eR, hA, hB, hC, hin, hall, fun c => ?_, fun c => (key c).1, h3, h4, hP, fun c _ => h5 c, clc⟩
  rw [h1 c, (key c).2.1]

end Q33.PhaseC
