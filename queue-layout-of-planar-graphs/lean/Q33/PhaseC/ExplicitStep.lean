import Q33.PhaseC.Explicit

/-!
# Explicit boundaries of the three parts of a tripod step

With hits `w₁, w₂, w₃` of the corners of the tricoloured face, the parts
`R₃, R₁, R₂` of `tripod_split_at` are bounded by `A₃ ++ revWalk c₁`,
`A₁ ++ revWalk c₂`, `A₂ ++ revWalk c₃`, where `A₃ : w₁ → w₂`, `A₁ : w₂ → w₃`,
`A₂ : w₃ → w₁` are the arcs of the parent boundary and `c_j` is the chord of
the rotated face dart `φ^{j-1} d` (`explicit_step`).

Bookkeeping uses hits: every end of an edge of the tree path of `v` has hit
`hit v` (`pathTo_ends_hit`), and the three hits are distinct.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (R : Rotation G)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

theorem hit_hit (v : V) : hit hr0 hpar hrs (hit hr0 hpar hrs v) = hit hr0 hpar hrs v :=
  hit_self hr0 hpar hrs (hit_not_interior hr0 hpar hrs v)

/-- Both ends of an edge of a tree path have the hit of the path. -/
theorem pathTo_ends_hit {v : V} {e : G.Dart} (he : e ∈ pathTo hr0 hpar hrs v) :
    hit hr0 hpar hrs e.fst = hit hr0 hpar hrs v ∧ hit hr0 hpar hrs e.snd = hit hr0 hpar hrs v := by
  obtain ⟨h1, h2⟩ := pathTo_mem hr0 hpar hrs he
  refine ⟨onPath_hit hr0 hpar hrs h1, ?_⟩
  rcases h2 with h|h
  · exact onPath_hit hr0 hpar hrs h
  · rw [h]; exact hit_hit hr0 hpar hrs v

/-- Ends of the darts of a chord have the hit of one of its corners. -/
theorem chordOf_ends_hit {d e : G.Dart} (he : e ∈ chordOf hr0 hpar hrs d) :
    (hit hr0 hpar hrs e.fst = hit hr0 hpar hrs d.fst ∨ hit hr0 hpar hrs e.fst = hit hr0 hpar hrs d.snd) ∧
    (hit hr0 hpar hrs e.snd = hit hr0 hpar hrs d.fst ∨ hit hr0 hpar hrs e.snd = hit hr0 hpar hrs d.snd) := by
  have hC : chordOf hr0 hpar hrs d = revWalk (pathTo hr0 hpar hrs d.fst) ++
      (d :: pathTo hr0 hpar hrs d.snd) := rfl
  rw [hC, List.mem_append, List.mem_cons, mem_revWalk] at he
  rcases he with h|rfl|h
  · have := pathTo_ends_hit hr0 hpar hrs h
    simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap] at this
    exact ⟨.inl this.2, .inl this.1⟩
  · exact ⟨.inl rfl, .inr rfl⟩
  · have := pathTo_ends_hit hr0 hpar hrs h
    exact ⟨.inr this.1, .inr this.2⟩

/-- An edge whose end has a hit different from both corners is not an edge
of the chord. -/
theorem chordOf_chain_zero {d e : G.Dart} {z : V} (hz : z = e.fst ∨ z = e.snd)
    (n1 : hit hr0 hpar hrs z ≠ hit hr0 hpar hrs d.fst) (n2 : hit hr0 hpar hrs z ≠ hit hr0 hpar hrs d.snd) :
    listChain (chordOf hr0 hpar hrs d) e = 0 := by
  apply listChain_zero
  · intro h
    have := chordOf_ends_hit hr0 hpar hrs h
    rcases hz with rfl|rfl
    · rcases this.1 with q|q
      · exact n1 q
      · exact n2 q
    · rcases this.2 with q|q
      · exact n1 q
      · exact n2 q
  · intro h
    have := chordOf_ends_hit hr0 hpar hrs h
    simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap] at this
    rcases hz with rfl|rfl
    · rcases this.2 with q|q
      · exact n1 q
      · exact n2 q
    · rcases this.1 with q|q
      · exact n1 q
      · exact n2 q

/-- A chord with distinct hits is a path: its chain is `1` on its darts. -/
theorem chordOf_chain_one {d e : G.Dart}
    (disj : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (hw : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs d.snd) (he : e ∈ chordOf hr0 hpar hrs d) :
    listChain (chordOf hr0 hpar hrs d) e = 1 := by
  apply listChain_path (chordOf_chain hr0 hpar hrs d) (chordOf_ne hr0 hpar hrs d)
    (chordOf_nodup hr0 hpar hrs disj) _ he
  rw [chordOf_last]
  intro hm
  obtain ⟨c, hc, hcf⟩ := List.mem_map.mp hm
  have := (chordOf_ends_hit hr0 hpar hrs hc).1
  rw [hcf, hit_hit] at this
  rcases this with q|q
  · exact hw q.symm
  · -- `hit d.snd` is the first vertex of a dart of the chord: it is `hit d.fst`, a corner, or interior
    rw [chordOf_fsts] at hm
    rcases List.mem_append.mp hm with h|h
    · rw [List.mem_reverse] at h
      rcases (snd_mem hr0 hpar hrs h).1 with o|o
      · exact hit_not_interior hr0 hpar hrs d.snd (onPath_interior hr0 hpar hrs o)
      · exact hw o.symm
    · rcases List.mem_cons.mp h with h|h
      · apply hw
        have ni : ¬ Interior s d.fst := h ▸ hit_not_interior hr0 hpar hrs d.snd
        rw [hit_self hr0 hpar hrs ni, h]
      · obtain ⟨c', hc', hc'f⟩ := List.mem_map.mp h
        have := (pathTo_mem hr0 hpar hrs hc').1
        rw [hc'f] at this
        exact hit_not_interior hr0 hpar hrs d.snd (onPath_interior hr0 hpar hrs this)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (R : Rotation G)

/-- A closed list is long or has zero chain (a back-and-forth edge). -/
theorem closed_short {L : List G.Dart} (h : Closed L) : 3 ≤ L.length ∨ listChain L = 0 := by
  obtain ⟨hne, ch, wr, nd⟩ := h
  match L, hne, ch, wr, nd with
  | [a], _, _, wr, _ =>
    exfalso; simp only [List.getLast_singleton, List.head_cons] at wr; exact a.adj.ne wr.symm
  | [a, b], _, ch, wr, _ =>
    right
    simp only [List.chain'_cons, List.chain'_singleton, and_true] at ch
    simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons] at wr
    have : b = a.symm := (Dart.ext_iff _ _).mpr (Prod.ext ch.symm wr)
    subst this
    unfold listChain
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pairf_symm]
    funext x; simp only [Pi.add_apply, Pi.zero_apply]; exact F2_self _
  | _ :: _ :: _ :: _, _, _, _, _ => left; simp

/-- For a closed list with nonzero chain, the chain is `1` on its darts. -/
theorem closed_chain_one {L : List G.Dart} (h : Closed L) (hz : listChain L ≠ 0) {c : G.Dart}
    (hc : c ∈ L) : listChain L c = 1 := by
  rcases closed_short h with l|l
  · exact (Bdry.ofClosed h l).chain_one hc
  · exact absurd l hz

theorem closed_chain_one' {L : List G.Dart} (h : Closed L) (hz : listChain L ≠ 0) {c : G.Dart}
    (hc : c ∈ L ∨ c.symm ∈ L) : listChain L c = 1 := by
  rcases hc with hc|hc
  · exact closed_chain_one h hz hc
  · rw [← listChain_symm_eq]; exact closed_chain_one h hz hc

variable [Fintype V]

/-- The boundary chain of a triangular face is the chain of its three darts. -/
theorem D2_face_chain (tri3 : ∀ e, (R.face ^ 3) e = e) (d : G.Dart) :
    D2 (ind (orbit R d)) = listChain [d, R.face d, R.face (R.face d)] := by
  have f1 : (R.face d).fst = d.snd := face_fst' R d
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have s3 : (R.face (R.face d)).snd = d.fst := by
    have := face_fst' R (R.face (R.face d))
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
    exact this.symm
  have n12 : d ≠ R.face d := fun h => by
    have := congrArg (·.fst) h; simp only at this; rw [f1] at this; exact d.adj.ne this
  have n23 : R.face d ≠ R.face (R.face d) := fun h => by
    have := congrArg (·.fst) h; simp only at this; rw [f2] at this; exact (R.face d).adj.ne (f1 ▸ this)
  have n13 : d ≠ R.face (R.face d) := fun h => by
    have := congrArg (·.snd) h; simp only at this; rw [s3] at this; exact d.adj.ne this.symm
  have nd : [d, R.face d, R.face (R.face d)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true]
    exact ⟨⟨n12, n13⟩, n23, not_false⟩
  funext c
  rw [D2_face R tri3, listChain_count, List.count_eq_of_nodup nd, List.count_eq_of_nodup nd]
  split_ifs <;> rfl

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

omit [Fintype V] in
/-- Arcs of a closed list: walks with known ends, avoiding the third vertex. -/
theorem arc_facts {A₃ A₁ A₂ : List G.Dart} (k₃ : A₃ ≠ []) (k₁ : A₁ ≠ []) (k₂ : A₂ ≠ [])
    (cl : Closed (A₃ ++ A₁ ++ A₂)) :
    A₃.Chain' (fun a b : G.Dart => a.snd = b.fst) ∧ A₁.Chain' (fun a b : G.Dart => a.snd = b.fst) ∧
    A₂.Chain' (fun a b : G.Dart => a.snd = b.fst) ∧
    (A₃.getLast k₃).snd = (A₁.head k₁).fst ∧ (A₁.getLast k₁).snd = (A₂.head k₂).fst ∧
    (A₂.getLast k₂).snd = (A₃.head k₃).fst ∧
    (∀ a ∈ A₃, a.fst ≠ (A₂.head k₂).fst ∧ a.snd ≠ (A₂.head k₂).fst) ∧
    (∀ a ∈ A₁, a.fst ≠ (A₃.head k₃).fst ∧ a.snd ≠ (A₃.head k₃).fst) ∧
    (∀ a ∈ A₂, a.fst ≠ (A₁.head k₁).fst ∧ a.snd ≠ (A₁.head k₁).fst) := by
  obtain ⟨hne, ch, wr, nd⟩ := cl
  rw [List.append_assoc, List.chain'_append] at ch
  obtain ⟨c3, c12, j3⟩ := ch
  rw [List.chain'_append] at c12
  obtain ⟨c1, c2, j1⟩ := c12
  have e3 : (A₃.getLast k₃).snd = (A₁.head k₁).fst :=
    j3 _ (by rw [List.getLast?_eq_getLast k₃]; rfl) _
      (by rw [List.head?_append, List.head?_eq_head k₁]; rfl)
  have e1 : (A₁.getLast k₁).snd = (A₂.head k₂).fst :=
    j1 _ (by rw [List.getLast?_eq_getLast k₁]; rfl) _ (by rw [List.head?_eq_head k₂]; rfl)
  have e2 : (A₂.getLast k₂).snd = (A₃.head k₃).fst := by
    rw [List.getLast_append_of_ne_nil _ k₂, List.head_append_of_ne_nil
      (List.append_ne_nil_of_left_ne_nil k₃ _), List.head_append_of_ne_nil k₃] at wr
    exact wr
  -- vertex sets
  rw [List.map_append, List.map_append] at nd
  have nd' := nd
  rw [List.nodup_append, List.nodup_append] at nd'
  obtain ⟨⟨n3, n1, d31⟩, n2, d312⟩ := nd'
  have snds : ∀ {A : List G.Dart} (k : A ≠ []), A.Chain' (fun a b : G.Dart => a.snd = b.fst) →
      ∀ a ∈ A, a.snd ∈ A.map (fun d => d.fst) ∨ a.snd = (A.getLast k).snd := by
    intro A k cA a ha
    have hs := chain_snds_eq cA k
    have : a.snd ∈ A.map (fun d => d.snd) := List.mem_map_of_mem ha
    rw [hs] at this
    rcases List.mem_append.mp this with h|h
    · exact .inl (List.mem_of_mem_tail h)
    · exact .inr (List.mem_singleton.mp h)
  have m3 := List.mem_map_of_mem (f := fun d : G.Dart => d.fst) (List.head_mem k₃)
  have m1 := List.mem_map_of_mem (f := fun d : G.Dart => d.fst) (List.head_mem k₁)
  have m2 := List.mem_map_of_mem (f := fun d : G.Dart => d.fst) (List.head_mem k₂)
  have h3 : ∀ x ∈ A₃.map (fun d => d.fst), x ≠ (A₂.head k₂).fst := fun x hx h =>
    d312 (List.mem_append_left _ hx) (h ▸ m2)
  have h1 : ∀ x ∈ A₁.map (fun d => d.fst), x ≠ (A₃.head k₃).fst := fun x hx h =>
    d31 (h ▸ m3) hx
  have h2 : ∀ x ∈ A₂.map (fun d => d.fst), x ≠ (A₁.head k₁).fst := fun x hx h =>
    d312 (List.mem_append_right _ m1) (by simp only []; rw [← h]; exact hx)
  have h2' : ∀ x ∈ A₂.map (fun d => d.fst), x ≠ (A₃.head k₃).fst := fun x hx h =>
    d312 (List.mem_append_left _ m3) (by simp only []; rw [← h]; exact hx)
  have h1' : ∀ x ∈ A₁.map (fun d => d.fst), x ≠ (A₂.head k₂).fst := fun x hx h =>
    d312 (List.mem_append_right _ hx) (h ▸ m2)
  refine ⟨c3, c1, c2, e3, e1, e2, fun a ha => ⟨h3 _ (List.mem_map_of_mem ha), ?_⟩,
    fun a ha => ⟨h1 _ (List.mem_map_of_mem ha), ?_⟩, fun a ha => ⟨h2 _ (List.mem_map_of_mem ha), ?_⟩⟩
  · rcases snds k₃ c3 a ha with h|h
    · exact h3 _ h
    · rw [h, e3]; exact fun e => h1' _ m1 e
  · rcases snds k₁ c1 a ha with h|h
    · exact h1 _ h
    · rw [h, e1]; exact fun e => h2' _ m2 e
  · rcases snds k₂ c2 a ha with h|h
    · exact h2 _ h
    · rw [h, e2]; exact fun e => h1 _ m1 e.symm

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

omit [Fintype V] in
/-- A boundary-region argument: if all darts of `Z ⊆ s` at a vertex `w` of `∂s`
that are boundary darts of `Z` are boundary darts of `s`, and some dart of
`s` at `w` is not in `Z`, then some dart of `B` at `w` is not on `∂Z`. -/
theorem free_dart {Z : G.Dart → F2} (hZ : Z ∈ Inv R) (hs : s ∈ Inv R) (B : Bdry G)
    (hsB : D2 s = listChain B.L) (sub : ∀ e, Z e = 1 → s e = 1) {w : V} (hw : w ∈ B.verts)
    (onB : ∀ c : G.Dart, c.fst = w → D2 Z c ≠ 0 → listChain B.L c ≠ 0)
    {c₀ : G.Dart} (hc₀ : c₀.fst = w) (sc₀ : s c₀ = 1) (zc₀ : Z c₀ = 0) :
    ∃ b ∈ B.L, (b.fst = w ∨ b.snd = w) ∧ D2 Z b = 0 := by
  obtain ⟨a, ha, b, hb, fa, sb, hab⟩ := B.at_vert hw
  by_cases za : D2 Z a = 0
  · exact ⟨a, ha, .inl fa, za⟩
  by_cases zb : D2 Z b = 0
  · exact ⟨b, hb, .inr sb, zb⟩
  exfalso
  have zb' : D2 Z b.symm ≠ 0 := by rw [D2_mem_sym]; exact zb
  have bs : b.symm.fst = w := sb
  have two : ∀ c : G.Dart, c.fst = w → listChain B.L c ≠ 0 → c = a ∨ c = b.symm := by
    intro c hc h
    obtain ⟨e, he, rfl|rfl⟩ := listChain_supp h
    · exact B.cycle_two fa bs hc (.inl ha) (.inr (by rw [Dart.symm_symm]; exact hb)) (.inl he) hab
    · exact B.cycle_two fa bs hc (.inl ha) (.inr (by rw [Dart.symm_symm]; exact hb))
        (.inr (by rw [Dart.symm_symm]; exact he)) hab
  have one : ∀ {c : G.Dart}, D2 Z c ≠ 0 → D2 Z c = 1 := fun {c} h => by
    rcases F2_cases (D2 Z c) with q|q; exact absurd q h; exact q
  have agree : ∀ c : G.Dart, c.fst = w → D2 Z c = D2 s c := by
    intro c hc
    rw [hsB]
    by_cases h : listChain B.L c = 0
    · rw [h]
      by_contra hz
      exact onB c hc hz h
    · rcases two c hc h with rfl|rfl
      · rw [one za, B.chain_one ha]
      · rw [one zb', B.chain_one_symm hb]
  have hin : ∃ c : G.Dart, c.fst = w ∧ Z c = 1 :=
    in_dart R hZ (fun off => za (off a fa))
  have := wedge R hZ hs sub agree hin hc₀ sc₀
  rw [zc₀] at this
  exact absurd this (by decide)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG euler in
/-- **Explicit boundaries of a tripod step.** -/
theorem explicit_step (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e) (arc : V → Fin 3)
    {d : G.Dart} (hd : s d = 1) (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) :
    ∃ (X R₃ Y R₂ T₀ R₁ : G.Dart → F2) (LX L₃ LY L₂ L₀ L₁ A₃ A₁ A₂ : List G.Dart),
      SplitFacts R hr0 hpar s hrs B d X R₃ Y R₂ T₀ R₁ LX L₃ LY L₂ L₀ L₁ ∧
      Splits R s X R₃ LX L₃ ∧ Splits R X Y R₂ LY L₂ ∧ Splits R Y T₀ R₁ L₀ L₁ ∧
      T₀ = ind (orbit R d) ∧
      ∃ (k₃ : A₃ ≠ []) (k₁ : A₁ ≠ []) (k₂ : A₂ ≠ []),
      Closed (A₃ ++ A₁ ++ A₂) ∧ listChain (A₃ ++ A₁ ++ A₂) = listChain B.L ∧
      (∀ e ∈ A₃ ++ A₁ ++ A₂, e ∈ B.L ∨ e.symm ∈ B.L) ∧
      (A₃.head k₃).fst = hit hr0 hpar hrs d.fst ∧ (A₁.head k₁).fst = hit hr0 hpar hrs d.snd ∧
      (A₂.head k₂).fst = hit hr0 hpar hrs (R.face d).snd ∧
      D2 R₃ = listChain (A₃ ++ revWalk (chordOf hr0 hpar hrs d)) ∧
      D2 R₁ = listChain (A₁ ++ revWalk (chordOf hr0 hpar hrs (R.face d))) ∧
      D2 R₂ = listChain (A₂ ++ revWalk (chordOf hr0 hpar hrs (R.face (R.face d)))) := by
  obtain ⟨X, R₃, Y, R₂, T₀, R₁, LX, L₃, LY, L₂, L₀, L₁, hsf⟩ :=
    tripod_split_facts R hG euler hr0 hpar hrs hs B hsB hout tri3 arc hd tri d12 d23 d13
  have hsf' := hsf
  obtain ⟨sp₃, sp₂, sp₁, t, tf, VX, V3, VY, V2, V0, V1, mc2, mc1, DX, D3, DY, D2', D0, D1'⟩ := hsf'
  have hw : ∀ {x y : V}, arc (hit hr0 hpar hrs x) ≠ arc (hit hr0 hpar hrs y) →
      hit hr0 hpar hrs x ≠ hit hr0 hpar hrs y := fun h e => h (by rw [e])
  have ext1 := ext_R1 R hG hr0 hpar hrs tri3 hs B hsB hout (hw tri.1) (hw tri.2.2) d12 d13
    sp₃ sp₂ sp₁ t tf mc1 mc2 DY
  have ext2 := ext_R2 R hG hr0 hpar hrs tri3 hs B hsB hout hd (hw tri.1) d12 d23 sp₃ sp₂ sp₁ t
    mc1 DY
  refine ⟨X, R₃, Y, R₂, T₀, R₁, LX, L₃, LY, L₂, L₀, L₁, ?_⟩
  have sp₃' := sp₃; have sp₂' := sp₂; have sp₁' := sp₁
  obtain ⟨hX, h₃, sum₃, dis₃, sX, s₃, dL₃, cL₃, dLX, cLX⟩ := sp₃'
  obtain ⟨hY, h₂, sum₂, dis₂, sY, s₂, dL₂, cL₂, dLY, cLY⟩ := sp₂'
  obtain ⟨hT, h₁, sum₁, dis₁, sT, s₁, dL₁, cL₁, dL₀, cL₀⟩ := sp₁'
  -- corners, hits and paths
  have f1 : (R.face d).fst = d.snd := face_fst' R d
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have s3 : (R.face (R.face d)).snd = d.fst := by
    have := face_fst' R (R.face (R.face d))
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
    exact this.symm
  set v₁ := d.fst
  set v₂ := d.snd
  set v₃ := (R.face d).snd
  set w₁ := hit hr0 hpar hrs v₁
  set w₂ := hit hr0 hpar hrs v₂
  set w₃ := hit hr0 hpar hrs v₃
  have n12 : w₁ ≠ w₂ := hw tri.1
  have n23 : w₂ ≠ w₃ := hw tri.2.1
  have n13 : w₁ ≠ w₃ := hw tri.2.2
  have ww : ∀ {v : V}, hit hr0 hpar hrs (hit hr0 hpar hrs v) = hit hr0 hpar hrs v :=
    fun {v} => hit_hit hr0 hpar hrs v
  have m1 : w₁ ∈ B.verts := hit_mem R hr0 hpar hrs hs B hsB rfl hd
  have m2 : w₂ ∈ B.verts := hit_mem R hr0 hpar hrs hs B hsB f1 (by rw [hs]; exact hd)
  have m3 : w₃ ∈ B.verts := hit_mem R hr0 hpar hrs hs B hsB f2 (by rw [hs, hs]; exact hd)
  obtain ⟨A₃, A₁, A₂, k₃, k₁, k₂, cl, lc, onA, e₃, e₁, e₂⟩ := three_arcs B m1 m2 m3 n12 n23 n13
  refine ⟨A₃, A₁, A₂, hsf, sp₃, sp₂, sp₁, tf, k₃, k₁, k₂, cl, lc, onA, e₃, e₁, e₂, ?_⟩
  obtain ⟨c3, c1, c2, j3, j1, j2, av3, av1, av2⟩ := arc_facts k₃ k₁ k₂ cl
  rw [e₁] at j3; rw [e₂] at j1; rw [e₃] at j2
  rw [e₂] at av3; rw [e₃] at av1; rw [e₁] at av2
  -- the chords
  set c₁ := chordOf hr0 hpar hrs d
  set c₂ := chordOf hr0 hpar hrs (R.face d)
  set c₃ := chordOf hr0 hpar hrs (R.face (R.face d))
  have hc₁ : c₁ = revWalk (pathTo hr0 hpar hrs v₁) ++ (d :: pathTo hr0 hpar hrs v₂) := rfl
  have hc₂ : c₂ = revWalk (pathTo hr0 hpar hrs v₂) ++ (R.face d :: pathTo hr0 hpar hrs v₃) := by
    show revWalk (pathTo hr0 hpar hrs (R.face d).fst) ++ _ = _; rw [f1]
  have hc₃ : c₃ = revWalk (pathTo hr0 hpar hrs v₃) ++ (R.face (R.face d) :: pathTo hr0 hpar hrs v₁) := by
    show revWalk (pathTo hr0 hpar hrs (R.face (R.face d)).fst) ++ (_ :: pathTo hr0 hpar hrs
      (R.face (R.face d)).snd) = _
    rw [f2, s3]
  -- chains of the arcs vanish off `∂s`
  have arcB : ∀ {A : List G.Dart}, (∀ e ∈ A, e ∈ A₃ ++ A₁ ++ A₂) → ∀ e, listChain B.L e = 0 →
      listChain A e = 0 := by
    intro A hA e he
    apply listChain_zero
    · intro h
      rcases onA e (hA e h) with q|q
      · rw [B.chain_one q] at he; exact absurd he (by decide)
      · rw [← listChain_symm_eq, B.chain_one q] at he; exact absurd he (by decide)
    · intro h
      rcases onA _ (hA _ h) with q|q
      · rw [← listChain_symm_eq, B.chain_one q] at he; exact absurd he (by decide)
      · rw [Dart.symm_symm] at q; rw [B.chain_one q] at he; exact absurd he (by decide)
  have in3 : ∀ e ∈ A₃, e ∈ A₃ ++ A₁ ++ A₂ := fun e h => by simp [h]
  have in1 : ∀ e ∈ A₁, e ∈ A₃ ++ A₁ ++ A₂ := fun e h => by simp [h]
  have in2 : ∀ e ∈ A₂, e ∈ A₃ ++ A₁ ++ A₂ := fun e h => by simp [h]
  -- chain identities
  have dsum3 : ∀ e, D2 s e = D2 X e + D2 R₃ e := fun e => by rw [← sum₃, map_add]; rfl
  have dsum2 : ∀ e, D2 X e = D2 Y e + D2 R₂ e := fun e => by rw [← sum₂, map_add]; rfl
  have dsum1 : ∀ e, D2 Y e = D2 T₀ e + D2 R₁ e := fun e => by rw [← sum₁, map_add]; rfl
  have Bne : listChain B.L ≠ 0 := by
    intro h
    have hb : B.L ≠ [] := by intro h'; have := B.hm; simp [h'] at this
    have := B.chain_one (List.head_mem hb)
    rw [h] at this; simp at this
  have Yd : Y d = 1 := sT d t
  have Xd : X d = 1 := sY d Yd
  -- the walk around `R₃`
  set M₃ := A₃ ++ revWalk c₁
  have lM₃ : ∀ e, listChain M₃ e = listChain A₃ e + listChain c₁ e := fun e => by
    simp only [M₃, listChain_append, listChain_rev, Pi.add_apply]
  -- `∂R₃` off `∂s` is the chord `c₁`
  have offB3 : ∀ e, listChain B.L e = 0 → D2 R₃ e = listChain c₁ e := by
    intro e he
    by_cases z3 : listChain L₃ = 0
    · -- degenerate: then `∂X = ∂s`, and the chord lies on `∂s`
      have dX : listChain LX = listChain B.L := by
        rw [← dLX, ← hsB]; funext x
        rw [dsum3 x, dL₃, z3]; simp
      have zX : listChain LX ≠ 0 := by rw [dX]; exact Bne
      have onBc : ∀ c ∈ c₁, listChain B.L c = 1 := by
        intro c hc
        rw [← dX]
        exact closed_chain_one' cLX zX ((mc1 c hc).elim (fun h => .inl h.1) (fun h => .inr h.1))
      rw [dL₃, z3]
      symm
      apply listChain_zero
      · intro h; rw [onBc e h] at he; exact absurd he (by decide)
      · intro h; rw [← listChain_symm_eq, onBc _ h] at he; exact absurd he (by decide)
    · by_cases hc : e ∈ c₁ ∨ e.symm ∈ c₁
      · rw [dL₃]
        have hL : e ∈ L₃ ∨ e.symm ∈ L₃ := by
          rcases hc with h|h
          · exact (mc1 e h).elim (fun q => .inr q.2) (fun q => .inl q.2)
          · rcases mc1 _ h with q|q
            · exact .inl (by rw [Dart.symm_symm] at q; exact q.2)
            · exact .inr q.2
        rw [closed_chain_one' cL₃ z3 hL]
        rcases hc with h|h
        · exact (chordOf_chain_one hr0 hpar hrs d12 n12 h).symm
        · rw [← listChain_symm_eq]; exact (chordOf_chain_one hr0 hpar hrs d12 n12 h).symm
      · rw [listChain_zero (not_or.mp hc).1 (not_or.mp hc).2, dL₃]
        have nB : ∀ x, (x = e ∨ x = e.symm) → x ∉ B.L := by
          rintro x (rfl|rfl) h
          · rw [B.chain_one h] at he; exact absurd he (by decide)
          · rw [← listChain_symm_eq, B.chain_one h] at he; exact absurd he (by decide)
        apply listChain_zero
        · intro h
          rcases D3 e h with q|q|q
          · exact nB e (.inl rfl) q
          · exact hc (.inl q)
          · rw [mem_revWalk] at q; exact hc (.inr q)
        · intro h
          rcases D3 _ h with q|q|q
          · exact nB _ (.inr rfl) q
          · exact hc (.inr q)
          · rw [mem_revWalk, Dart.symm_symm] at q; exact hc (.inl q)
  -- a dart of `X` at `w₃`
  have p3X := path3_interior R hG hr0 hpar hrs hs B hsB hout d13 d23 hX dLX cLX sX Xd VX
  have dartX : ∀ (w : V), w = w₃ → ∃ c₀ : G.Dart, c₀.fst = w ∧ s c₀ = 1 ∧ X c₀ = 1 := by
    rintro w rfl
    by_cases hp : hitN hr0 hpar hrs v₃ = 0
    · refine ⟨R.face (R.face d), ?_, by rw [hs, hs]; exact hd, sY _ (sT _ (by
        rw [tf]; simp [ind, mem_orbit, sameFace_tri R tri3]))⟩
      rw [f2]
      show v₃ = hit hr0 hpar hrs v₃
      unfold hit; rw [hp]; rfl
    · set top := par^[hitN hr0 hpar hrs v₃ - 1] v₃
      have ot : OnPath hr0 hpar hrs v₃ top := ⟨_, by omega, rfl⟩
      have hpt : par top = w₃ := by
        show par (par^[hitN hr0 hpar hrs v₃ - 1] v₃) = par^[hitN hr0 hpar hrs v₃] v₃
        rw [← Function.iterate_succ_apply' par]; congr 1; omega
      have adj : G.Adj top w₃ := by
        rw [← hpt]
        exact (hpar top (fun h => hrs (h ▸ onPath_interior hr0 hpar hrs ot))).1
      exact ⟨⟨(w₃, top), adj.symm⟩, rfl, interior_nbr R hs (onPath_interior hr0 hpar hrs ot) adj.symm,
        interior_nbr R hX (p3X top ot) adj.symm⟩
  -- the boundary of `R₃`
  have D3eq : D2 R₃ = listChain M₃ := by
    obtain ⟨c₀, hc₀, sc₀, xc₀⟩ := dartX w₃ rfl
    have rc₀ : R₃ c₀ = 0 := by
      rcases F2_cases (R₃ c₀) with q|q; exact q; exact absurd ⟨xc₀, q⟩ (dis₃ c₀)
    obtain ⟨b, hb, hbw, zb⟩ := free_dart R h₃ hs B hsB s₃ m3 (fun c hc hz hB => by
      apply hz
      rw [offB3 c hB]
      exact chordOf_chain_zero hr0 hpar hrs (z := w₃) (.inl hc.symm) (by rw [ww]; exact n13.symm)
        (by rw [ww]; exact n23.symm)) hc₀ sc₀ rc₀
    have hbM : listChain M₃ b = 0 := by
      rw [lM₃]
      have a0 : listChain A₃ b = 0 := by
        apply listChain_zero
        · intro h; rcases hbw with q|q
          · exact (av3 b h).1 q
          · exact (av3 b h).2 q
        · intro h; rcases hbw with q|q
          · exact (av3 _ h).2 q
          · exact (av3 _ h).1 q
      rw [a0, zero_add]
      rcases hbw with q|q
      · exact chordOf_chain_zero hr0 hpar hrs (z := w₃) (.inl q.symm) (by rw [ww]; exact n13.symm)
          (by rw [ww]; exact n23.symm)
      · exact chordOf_chain_zero hr0 hpar hrs (z := w₃) (.inr q.symm) (by rw [ww]; exact n13.symm)
          (by rw [ww]; exact n23.symm)
    have hMne : M₃ ≠ [] := List.append_ne_nil_of_left_ne_nil k₃ _
    apply explicit_bdry R h₃ B hMne
    · refine List.chain'_append.mpr ⟨c3, revWalk_chain (chordOf_chain hr0 hpar hrs d), ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_getLast k₃, Option.mem_some_iff] at hx
      rw [List.head?_eq_head (revWalk_ne (chordOf_ne hr0 hpar hrs d)), Option.mem_some_iff] at hy
      subst hx hy
      rw [j3, revWalk_head (chordOf_ne hr0 hpar hrs d)]
      simp only [Dart.symm_toProd, Prod.fst_swap]
      rw [chordOf_last]
    · simp only [M₃]
      rw [List.getLast_append_of_ne_nil _ (revWalk_ne (chordOf_ne hr0 hpar hrs d)),
        revWalk_getLast (chordOf_ne hr0 hpar hrs d), List.head_append_of_ne_nil k₃]
      simp only [Dart.symm_toProd, Prod.snd_swap]
      rw [chordOf_head, e₃]
    · intro e he
      rw [lM₃, arcB in3 e he, zero_add]
      exact offB3 e he
    · exact hb
    · rw [zb, hbM]
  -- edges of tree paths, and the darts at their ends
  have pend : ∀ {v : V} {e : G.Dart}, (e ∈ pathTo hr0 hpar hrs v ∨ e.symm ∈ pathTo hr0 hpar hrs v) →
      hit hr0 hpar hrs e.fst = hit hr0 hpar hrs v ∧ hit hr0 hpar hrs e.snd = hit hr0 hpar hrs v := by
    intro v e h
    rcases h with h|h
    · exact pathTo_ends_hit hr0 hpar hrs h
    · have := pathTo_ends_hit hr0 hpar hrs h
      simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap] at this
      exact ⟨this.2, this.1⟩
  have pzero : ∀ {Z : G.Dart → F2}, Z ∈ Inv R → ∀ {v : V},
      (∀ u, OnPath hr0 hpar hrs v u → ∀ c : G.Dart, c.fst = u → Z c = 0) →
      ∀ {e : G.Dart}, (e ∈ pathTo hr0 hpar hrs v ∨ e.symm ∈ pathTo hr0 hpar hrs v) → D2 Z e = 0 := by
    intro Z hZ v ext e h
    have key : ∀ {x : G.Dart}, x ∈ pathTo hr0 hpar hrs v → Z x = 0 ∧ Z x.symm = 0 := by
      intro x hx
      have o := (pathTo_mem hr0 hpar hrs hx).1
      refine ⟨ext _ o x rfl, ?_⟩
      rw [← next_mem_eq R hZ]; exact ext _ o _ (R.fst_next x)
    change Z e + Z e.symm = 0
    rcases h with h|h
    · rw [(key h).1, (key h).2]; rfl
    · have := key h; rw [Dart.symm_symm] at this; rw [this.1, this.2]; rfl
  -- the face chain vanishes on tree path edges
  have T0path : ∀ {v : V} {e : G.Dart}, (e ∈ pathTo hr0 hpar hrs v ∨ e.symm ∈ pathTo hr0 hpar hrs v) →
      (hit hr0 hpar hrs v = w₁ ∨ hit hr0 hpar hrs v = w₂ ∨ hit hr0 hpar hrs v = w₃) → D2 T₀ e = 0 := by
    intro v e h hv
    obtain ⟨hf, hs'⟩ := pend h
    rw [tf, D2_face_chain R tri3]
    apply listChain_zero
    · intro hm
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl
      · -- `d`: ends of hits `w₁, w₂`
        exact n12 (hf.trans hs'.symm)
      · have : w₂ = w₃ := by
          have a := hf; have b := hs'
          rw [f1] at a
          exact a.trans b.symm
        exact n23 this
      · have : w₃ = w₁ := by
          have a := hf; have b := hs'
          rw [f2] at a; rw [s3] at b
          exact a.trans b.symm
        exact n13 this.symm
    · intro hm
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
      rcases hm with h'|h'|h' <;>
        (have a := hf; have b := hs'; rw [← Dart.symm_symm e, h'] at a b;
         simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap] at a b)
      · exact n12 (b.trans a.symm)
      · rw [f1] at b; exact n23 (b.trans a.symm)
      · rw [f2] at b; rw [s3] at a; exact n13 (a.trans b.symm)
  -- the second chord and the third chord
  have hch2 : chord2 hr0 hpar hrs (R.face (R.face d)) =
      revWalk (pathTo hr0 hpar hrs v₃) ++ [R.face (R.face d)] := by
    show revWalk (pathTo hr0 hpar hrs (R.face (R.face d)).fst) ++ _ = _; rw [f2]
  have d31 : ∀ u, ¬ (OnPath hr0 hpar hrs (R.face (R.face d)).fst u ∧
      OnPath hr0 hpar hrs (R.face (R.face d)).snd u) := fun u h =>
    d13 u ⟨by rw [← s3]; exact h.2, by rw [← f2]; exact h.1⟩
  have n31 : hit hr0 hpar hrs (R.face (R.face d)).fst ≠ hit hr0 hpar hrs (R.face (R.face d)).snd := by
    rw [f2, s3]; exact n13.symm
  have c3one : ∀ {e : G.Dart}, (e ∈ c₃ ∨ e.symm ∈ c₃) → listChain c₃ e = 1 := by
    intro e h
    rcases h with h|h
    · exact chordOf_chain_one hr0 hpar hrs d31 n31 h
    · rw [← listChain_symm_eq]; exact chordOf_chain_one hr0 hpar hrs d31 n31 h
  have c1one : ∀ {e : G.Dart}, (e ∈ c₁ ∨ e.symm ∈ c₁) → listChain c₁ e = 1 := by
    intro e h
    rcases h with h|h
    · exact chordOf_chain_one hr0 hpar hrs d12 n12 h
    · rw [← listChain_symm_eq]; exact chordOf_chain_one hr0 hpar hrs d12 n12 h
  have p1c3 : ∀ {e : G.Dart}, (e ∈ pathTo hr0 hpar hrs v₁ ∨ e.symm ∈ pathTo hr0 hpar hrs v₁) →
      (e ∈ c₃ ∨ e.symm ∈ c₃) := by
    intro e h; rw [hc₃]
    rcases h with h|h
    · exact .inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have p1c1 : ∀ {e : G.Dart}, (e ∈ pathTo hr0 hpar hrs v₁ ∨ e.symm ∈ pathTo hr0 hpar hrs v₁) →
      (e ∈ c₁ ∨ e.symm ∈ c₁) := by
    intro e h; rw [hc₁]
    rcases h with h|h
    · exact .inr (List.mem_append_left _ (by rw [mem_revWalk, Dart.symm_symm]; exact h))
    · exact .inl (List.mem_append_left _ (by rw [mem_revWalk]; exact h))
  have ch2c3 : ∀ {e : G.Dart}, e ∈ chord2 hr0 hpar hrs (R.face (R.face d)) → e ∈ c₃ := by
    intro e h; rw [hch2] at h; rw [hc₃]
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton] at h; subst h; exact List.mem_append_right _ List.mem_cons_self
  -- ends of the second chord: one has hit `w₃`
  have ch2end : ∀ {e : G.Dart}, e ∈ chord2 hr0 hpar hrs (R.face (R.face d)) →
      hit hr0 hpar hrs e.fst = w₃ := by
    intro e h; rw [hch2] at h
    rcases List.mem_append.mp h with h|h
    · rw [mem_revWalk] at h
      have := (pathTo_ends_hit hr0 hpar hrs h).2
      simpa using this
    · rw [List.mem_singleton] at h; subst h; rw [f2]
  have Y0 : Y d_out = 0 := by
    rcases F2_cases (Y d_out) with q|q; exact q
    exact absurd (sX _ (sY _ q)) (by rw [hout]; decide)
  have LYne : listChain LY ≠ 0 := by
    intro h
    have := inv_ker_const R hG hY (LinearMap.mem_ker.mpr (by rw [dLY, h])) d d_out
    rw [Yd, Y0] at this; exact absurd this (by decide)
  have faceD : listChain B.L d = 0 → D2 R₂ d = 0 := by
    intro dB
    have r3 : D2 R₃ d = 1 := by
      rw [offB3 d dB]; exact c1one (.inl (by rw [hc₁]; simp))
    have r30 : R₃ d = 0 := by
      rcases F2_cases (R₃ d) with q|q; exact q; exact absurd ⟨Xd, q⟩ (dis₃ d)
    have r3s : R₃ d.symm = 1 := by
      change R₃ d + R₃ d.symm = 1 at r3; rw [r30, zero_add] at r3; exact r3
    have xs : X d.symm = 0 := by
      rcases F2_cases (X d.symm) with q|q; exact q; exact absurd ⟨q, r3s⟩ (dis₃ _)
    change R₂ d + R₂ d.symm = 0
    have a : R₂ d = 0 := by
      rcases F2_cases (R₂ d) with q|q; exact q; exact absurd ⟨Yd, q⟩ (dis₂ d)
    have b' : R₂ d.symm = 0 := by
      rcases F2_cases (R₂ d.symm) with q|q; exact q
      exact absurd (s₂ _ q) (by rw [xs]; decide)
    rw [a, b']; rfl
  have faceE : ∀ {e : G.Dart}, listChain B.L e = 0 → (e = d ∨ e = d.symm) → D2 R₂ e = 0 := by
    intro e he h
    rcases h with rfl|rfl
    · exact faceD he
    · rw [D2_mem_sym]; exact faceD (by rw [← listChain_symm_eq]; exact he)
  -- `∂R₂` off `∂s` is the chord `c₃`
  have offB2 : ∀ e, listChain B.L e = 0 → D2 R₂ e = listChain c₃ e := by
    intro e he
    have nB : ∀ x, (x = e ∨ x = e.symm) → x ∉ B.L := by
      rintro x (rfl|rfl) h
      · rw [B.chain_one h] at he; exact absurd he (by decide)
      · rw [← listChain_symm_eq, B.chain_one h] at he; exact absurd he (by decide)
    have hs0 : D2 s e = 0 := by rw [hsB]; exact he
    by_cases h2 : e ∈ chord2 hr0 hpar hrs (R.face (R.face d)) ∨
        e.symm ∈ chord2 hr0 hpar hrs (R.face (R.face d))
    · rw [c3one (h2.imp ch2c3 ch2c3)]
      by_cases z2 : listChain L₂ = 0
      · exfalso
        -- then `∂Y = ∂X`, and the chord edge would be on `∂s` or on `c₁`
        have dYX : D2 X e = D2 Y e := by rw [dsum2, dL₂, z2]; simp
        have hY1 : D2 Y e = 1 := by
          rw [dLY]
          rcases h2 with h|h
          · exact closed_chain_one' cLY LYne ((mc2 e h).elim (fun q => .inl q.1) (fun q => .inr q.1))
          · rw [← listChain_symm_eq]
            exact closed_chain_one' cLY LYne ((mc2 _ h).elim (fun q => .inl q.1) (fun q => .inr q.1))
        have h3 : D2 R₃ e = 1 := by
          have := dsum3 e; rw [hs0, dYX, hY1] at this
          rcases F2_cases (D2 R₃ e) with q|q
          · rw [q] at this; exact absurd this (by decide)
          · exact q
        rw [offB3 e he] at h3
        have hz : hit hr0 hpar hrs (if e ∈ chord2 hr0 hpar hrs (R.face (R.face d)) then e.fst
            else e.snd) = w₃ := by
          split_ifs with q
          · exact ch2end q
          · have := ch2end (h2.resolve_left q); simpa using this
        rw [chordOf_chain_zero hr0 hpar hrs (d := d) (e := e)
          (z := if e ∈ chord2 hr0 hpar hrs (R.face (R.face d)) then e.fst else e.snd)
          (by split_ifs <;> simp) (by rw [hz]; exact n13.symm) (by rw [hz]; exact n23.symm)] at h3
        exact absurd h3 (by decide)
      · rw [dL₂]
        rcases h2 with h|h
        · exact closed_chain_one' cL₂ z2 ((mc2 e h).elim (fun q => .inr q.2) (fun q => .inl q.2))
        · rw [← listChain_symm_eq]
          exact closed_chain_one' cL₂ z2 ((mc2 _ h).elim (fun q => .inr q.2) (fun q => .inl q.2))
    by_cases h1 : e ∈ pathTo hr0 hpar hrs v₁ ∨ e.symm ∈ pathTo hr0 hpar hrs v₁
    · rw [c3one (p1c3 h1)]
      have t0 := T0path h1 (.inl rfl)
      have r1 := pzero h₁ (fun u hu c hc => ext1 u hu c hc) h1
      have r3 : D2 R₃ e = 1 := by rw [offB3 e he]; exact c1one (p1c1 h1)
      have := dsum3 e
      rw [dsum2, dsum1, hs0, t0, r1, r3] at this
      rcases F2_cases (D2 R₂ e) with q|q
      · rw [q] at this; exact absurd this (by decide)
      · exact q
    -- neither: both vanish
    have nc3 : listChain c₃ e = 0 := by
      apply listChain_zero
      · intro h; rw [hc₃] at h
        rcases List.mem_append.mp h with h|h
        · exact h2 (.inl (by rw [hch2]; exact List.mem_append_left _ h))
        · rcases List.mem_cons.mp h with h|h
          · subst h; exact h2 (.inl (by rw [hch2]; simp))
          · exact h1 (.inl h)
      · intro h; rw [hc₃] at h
        rcases List.mem_append.mp h with h|h
        · exact h2 (.inr (by rw [hch2]; exact List.mem_append_left _ h))
        · rcases List.mem_cons.mp h with h|h
          · exact h2 (.inr (by rw [hch2, h]; simp))
          · exact h1 (.inr h)
    rw [nc3]
    by_contra hz
    rw [dL₂] at hz
    obtain ⟨b, hb, hbe⟩ := listChain_supp hz
    have hbe' : (e = b ∨ e = b.symm) := hbe
    rcases D2' b hb with q|q|q
    · rcases DX b q with q'|q'|q'
      · exact nB b (hbe'.elim (fun h => .inl h.symm) (fun h => .inr (by rw [h, Dart.symm_symm]))) q'
      · -- `b` is a dart of `c₁`: a `p₁` edge, the face edge `d`, or a `p₂` edge
        rw [hc₁] at q'
        rcases List.mem_append.mp q' with q''|q''
        · rw [mem_revWalk] at q''
          exact h1 (hbe'.elim (fun h => .inr (by rw [h]; exact q''))
            (fun h => .inl (by rw [h]; exact q'')))
        · rcases List.mem_cons.mp q'' with q3|q3
          · -- the face edge `d`
            apply hz; rw [← dL₂]
            exact faceE he (by
              rcases hbe' with h|h
              · left; rw [h, q3]
              · right; rw [h, q3])
          · -- a `p₂` edge
            have r2 := pzero h₂ (fun u hu c hc => ext2 u hu c hc)
              (v := v₂) (e := e) (hbe'.elim (fun h => .inl (by rw [h]; exact q3))
                (fun h => .inr (by rw [h, Dart.symm_symm]; exact q3)))
            apply hz; rw [← dL₂]; exact r2
      · rw [mem_revWalk] at q'
        rw [hc₁] at q'
        rcases List.mem_append.mp q' with q''|q''
        · rw [mem_revWalk, Dart.symm_symm] at q''
          exact h1 (hbe'.elim (fun h => .inl (by rw [h]; exact q''))
            (fun h => .inr (by rw [h, Dart.symm_symm]; exact q'')))
        · rcases List.mem_cons.mp q'' with q3|q3
          · apply hz; rw [← dL₂]
            exact faceE he (by
              rcases hbe' with h|h
              · right; rw [h, ← q3, Dart.symm_symm]
              · left; rw [h, q3])
          · have r2 := pzero h₂ (fun u hu c hc => ext2 u hu c hc)
              (v := v₂) (e := e) (hbe'.elim (fun h => .inr (by rw [h]; exact q3))
                (fun h => .inl (by rw [h]; exact q3)))
            apply hz; rw [← dL₂]; exact r2
    · exact h2 (hbe'.elim (fun h => .inl (by rw [h]; exact q)) (fun h => .inr (by
        rw [h, Dart.symm_symm]; exact q)))
    · rw [mem_revWalk] at q
      exact h2 (hbe'.elim (fun h => .inr (by rw [h]; exact q)) (fun h => .inl (by rw [h]; exact q)))
  -- the boundary of `R₂`
  set M₂ := A₂ ++ revWalk c₃
  have lM₂ : ∀ e, listChain M₂ e = listChain A₂ e + listChain c₃ e := fun e => by
    simp only [M₂, listChain_append, listChain_rev, Pi.add_apply]
  have hz3 : ∀ {z : V}, z = w₂ → hit hr0 hpar hrs z ≠ hit hr0 hpar hrs (R.face (R.face d)).fst ∧
      hit hr0 hpar hrs z ≠ hit hr0 hpar hrs (R.face (R.face d)).snd := by
    rintro z rfl; rw [ww, f2, s3]; exact ⟨n23, n12.symm⟩
  have D2eq : D2 R₂ = listChain M₂ := by
    -- a dart of `s` at `w₂` outside `R₂`
    have dart2 : ∃ c₀ : G.Dart, c₀.fst = w₂ ∧ s c₀ = 1 ∧ R₂ c₀ = 0 := by
      by_cases hp : hitN hr0 hpar hrs v₂ = 0
      · have Tf : T₀ (R.face d) = 1 := by rw [tf]; simp [ind, mem_orbit, sameFace_tri R tri3]
        refine ⟨R.face d, ?_, by rw [hs]; exact hd, ?_⟩
        · rw [f1]; show v₂ = hit hr0 hpar hrs v₂; unfold hit; rw [hp]; rfl
        · rcases F2_cases (R₂ (R.face d)) with q|q; exact q
          exact absurd ⟨sT _ Tf, q⟩ (dis₂ _)
      · set top := par^[hitN hr0 hpar hrs v₂ - 1] v₂
        have ot : OnPath hr0 hpar hrs v₂ top := ⟨_, by omega, rfl⟩
        have hpt : par top = w₂ := by
          show par (par^[hitN hr0 hpar hrs v₂ - 1] v₂) = par^[hitN hr0 hpar hrs v₂] v₂
          rw [← Function.iterate_succ_apply' par]; congr 1; omega
        have adj : G.Adj top w₂ := by
          rw [← hpt]
          exact (hpar top (fun h => hrs (h ▸ onPath_interior hr0 hpar hrs ot))).1
        refine ⟨⟨(w₂, top), adj.symm⟩, rfl,
          interior_nbr R hs (onPath_interior hr0 hpar hrs ot) adj.symm, ?_⟩
        have := next_mem_eq R h₂ (⟨(top, w₂), adj⟩ : G.Dart)
        rw [ext2 top ot _ (R.fst_next _)] at this
        exact this.symm
    obtain ⟨c₀, hc₀, sc₀, rc₀⟩ := dart2
    obtain ⟨b, hb, hbw, zb⟩ := free_dart R h₂ hs B hsB (fun e h => sX e (s₂ e h)) m2
      (fun c hc hz hB => by
        apply hz
        rw [offB2 c hB]
        exact chordOf_chain_zero hr0 hpar hrs (z := w₂) (.inl hc.symm) (hz3 rfl).1 (hz3 rfl).2)
      hc₀ sc₀ rc₀
    have hbM : listChain M₂ b = 0 := by
      rw [lM₂]
      have a0 : listChain A₂ b = 0 := by
        apply listChain_zero
        · intro h; rcases hbw with q|q
          · exact (av2 b h).1 q
          · exact (av2 b h).2 q
        · intro h; rcases hbw with q|q
          · exact (av2 _ h).2 q
          · exact (av2 _ h).1 q
      rw [a0, zero_add]
      rcases hbw with q|q
      · exact chordOf_chain_zero hr0 hpar hrs (z := w₂) (.inl q.symm) (hz3 rfl).1 (hz3 rfl).2
      · exact chordOf_chain_zero hr0 hpar hrs (z := w₂) (.inr q.symm) (hz3 rfl).1 (hz3 rfl).2
    have hMne : M₂ ≠ [] := List.append_ne_nil_of_left_ne_nil k₂ _
    apply explicit_bdry R h₂ B hMne
    · refine List.chain'_append.mpr ⟨c2, revWalk_chain (chordOf_chain hr0 hpar hrs _), ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_getLast k₂, Option.mem_some_iff] at hx
      rw [List.head?_eq_head (revWalk_ne (chordOf_ne hr0 hpar hrs _)), Option.mem_some_iff] at hy
      subst hx hy
      rw [j2, revWalk_head (chordOf_ne hr0 hpar hrs _)]
      simp only [Dart.symm_toProd, Prod.fst_swap]
      rw [chordOf_last, s3]
    · simp only [M₂]
      rw [List.getLast_append_of_ne_nil _ (revWalk_ne (chordOf_ne hr0 hpar hrs _)),
        revWalk_getLast (chordOf_ne hr0 hpar hrs _), List.head_append_of_ne_nil k₂]
      simp only [Dart.symm_toProd, Prod.snd_swap]
      rw [chordOf_head, e₂, f2]
    · intro e he
      rw [lM₂, arcB in2 e he, zero_add]
      exact offB2 e he
    · exact hb
    · rw [zb, hbM]
  -- the boundary of `R₁`, from the chain identity
  refine ⟨D3eq, ?_, D2eq⟩
  have hT : D2 T₀ = listChain [d, R.face d, R.face (R.face d)] := by rw [tf]; exact D2_face_chain R tri3 d
  have lP : ∀ (L : List G.Dart) (x : G.Dart) (M : List G.Dart),
      listChain (revWalk L ++ (x :: M)) = listChain L + pairf x + listChain M := by
    intro L x M
    rw [listChain_append, listChain_rev]
    unfold listChain; simp only [List.map_cons, List.sum_cons]; abel
  have l3 : listChain [d, R.face d, R.face (R.face d)] = pairf d + pairf (R.face d) + pairf (R.face (R.face d)) := by
    unfold listChain; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; abel
  funext e
  have i := dsum3 e
  rw [dsum2, dsum1] at i
  rw [hsB, ← lc, hT, D3eq, D2eq] at i
  simp only [M₃, M₂, listChain_append, listChain_rev, hc₁, hc₂, hc₃, lP, l3, Pi.add_apply] at i ⊢
  generalize listChain A₃ e = a₃ at i ⊢
  generalize listChain A₁ e = a₁ at i ⊢
  generalize listChain A₂ e = a₂ at i ⊢
  generalize listChain (pathTo hr0 hpar hrs v₁) e = p₁ at i ⊢
  generalize listChain (pathTo hr0 hpar hrs v₂) e = p₂ at i ⊢
  generalize listChain (pathTo hr0 hpar hrs v₃) e = p₃ at i ⊢
  generalize pairf d e = x₁ at i ⊢
  generalize pairf (R.face d) e = x₂ at i ⊢
  generalize pairf (R.face (R.face d)) e = x₃ at i ⊢
  generalize D2 R₁ e = y at i ⊢
  revert i
  revert a₃ a₁ a₂ p₁ p₂ p₃ x₁ x₂ x₃ y
  decide

end Q33.PhaseC
