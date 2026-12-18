import Q33.PhaseC.DTree

/-!
# Owners of boundary segments (`sec:tripod-decomposition`)

Subtrees of a good decomposition tree are good, their regions are nested, and
the tripod of an interior vertex can be read in any subtree containing it
(`tid_sub`). The vertices of the chords of a node lie on the paths of its
tripod (`chord_tail_corner`). Consequently every boundary segment of every
region of the tree is *owned* by one label: all its vertices have the same
tripod, or are one outer vertex (`owned_sub`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace DTree

/-- `t'` is a subtree of `t`. -/
inductive Sub (t : DTree G) : DTree G → Prop
  | refl : Sub t t
  | child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
      (j : Fin 3) : Sub t (.node s P d ch) → Sub t (ch j)

end DTree

variable (R : Rotation G) {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)

theorem good_sub {t t' : DTree G} (g : Good R hr0 hpar d_out t) (h : t.Sub t') :
    Good R hr0 hpar d_out t' := by
  induction h with
  | refl => exact g
  | child j _ ih => exact ih.2.2.2 j

/-- Child regions are contained in the parent region. -/
theorem child_reg_sub {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch)) (j : Fin 3) :
    ∀ e, (ch j).reg e = 1 → s e = 1 := by
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, sp₃, sp₂, sp₁, -, -⟩ := step
  obtain ⟨-, -, -, -, sX, s₃, -⟩ := sp₃
  obtain ⟨-, -, -, -, sY, s₂, -⟩ := sp₂
  obtain ⟨-, -, -, -, -, s₁, -⟩ := sp₁
  intro e he
  fin_cases j
  · exact s₃ e he
  · exact sX e (sY e (s₁ e he))
  · exact sX e (s₂ e he)

theorem reg_sub {t t' : DTree G} (g : Good R hr0 hpar d_out t) (h : t.Sub t') :
    ∀ e, t'.reg e = 1 → t.reg e = 1 := by
  induction h with
  | refl => exact fun _ h => h
  | child j h ih =>
    intro e he
    exact ih e (child_reg_sub R hr0 hpar d_out (good_sub R hr0 hpar d_out g h) j e he)

include hdeg hG in
/-- The tripod and path of a vertex interior to a subtree are computed there. -/
theorem tid_sub {t t' : DTree G} (g : Good R hr0 hpar d_out t) (h : t.Sub t') {u : V}
    (hu : Interior t'.reg u) :
    t.tid hr0 hpar R u = t'.tid hr0 hpar R u ∧ t.pid hr0 hpar R u = t'.pid hr0 hpar R u := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @child s P d ch j h ih =>
    have gn := good_sub R hr0 hpar d_out g h
    have hu' : Interior (DTree.node s P d ch).reg u :=
      fun e he => child_reg_sub R hr0 hpar d_out gn j e (hu e he)
    obtain ⟨e1, e2⟩ := ih hu'
    obtain ⟨f1, f2⟩ := tid_child R hr0 hpar d_out hdeg hG gn j hu
    exact ⟨e1.trans f1, e2.trans f2⟩

variable {s : G.Dart → F2} (hrs : ¬ Interior s r)

omit [Fintype V] in
/-- Inner vertices of a chord lie on its two tree paths. -/
theorem chord_tail_onPath {d : G.Dart} {x : V}
    (hx : x ∈ ((chordOf hr0 hpar hrs d).map fun e => e.fst).tail) :
    OnPath hr0 hpar hrs d.fst x ∨ OnPath hr0 hpar hrs d.snd x := by
  have hi := chordOf_inner hr0 hpar hrs x hx
  rcases chordOf_vert hr0 hpar hrs (List.mem_of_mem_tail hx) with h|h|h|h
  · exact .inl h
  · exact absurd (h ▸ hi) (hit_not_interior hr0 hpar hrs d.fst)
  · subst h
    rcases self_onPath_or hr0 hpar hrs (v := d.fst) with o|⟨_, ni⟩
    · exact .inl o
    · exact absurd hi ni
  · exact .inr h

omit [Fintype V] in
/-- Inner vertices of the three chords of a tripod lie on its paths. -/
theorem chord_tail_corner (tri3 : ∀ e, (R.face ^ 3) e = e) {d : G.Dart} (j : Fin 3) {x : V}
    (hx : x ∈ ((chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d)).map fun e => e.fst).tail) :
    ∃ i, OnPath hr0 hpar hrs (corner R d i) x := by
  have c0 : corner R d 0 = d.fst := rfl
  have c1 : corner R d 1 = d.snd := rfl
  have c2 : corner R d 2 = (R.face d).snd := rfl
  rcases chord_tail_onPath hr0 hpar hrs hx with h|h <;> fin_cases j
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    have : ((R.face ^ 1) d).fst = d.snd := by rw [pow_one]; exact face_fst' R d
    rw [this] at h; exact h
  · refine ⟨2, ?_⟩
    have : ((R.face ^ 2) d).fst = (R.face d).snd := by
      rw [pow_two, Equiv.Perm.mul_apply]; exact face_fst' R _
    rw [this] at h; exact h
  · exact ⟨1, h⟩
  · refine ⟨2, ?_⟩
    have : ((R.face ^ 1) d).snd = (R.face d).snd := by rw [pow_one]
    rw [this] at h; exact h
  · refine ⟨0, ?_⟩
    have : ((R.face ^ 2) d).snd = d.fst := by
      rw [← face_fst' R, ← Equiv.Perm.mul_apply, ← pow_succ']; exact congrArg (fun e : G.Dart => e.fst) (tri3 d)
    rw [this] at h; exact h

omit [Fintype V] in
/-- A vertex on a path of the tripod of a node has that tripod. -/
theorem node_tid {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} {i : Fin 3}
    {x : V} (h : OnPath hr0 hpar hrs (corner R d i) x) :
    (DTree.node s P d ch).tid hr0 hpar R x = some d := by
  simp only [DTree.tid, dif_pos hrs, if_pos (⟨i, h⟩ : ∃ j, OnPath hr0 hpar hrs (corner R d j) x)]

/-- All vertices of each boundary segment have the same label. -/
def SegOwned {α : Type} (own : V → α) (t : DTree G) : Prop :=
  ∀ i : Fin 3, ∀ e ∈ t.seg i, ∀ e' ∈ t.seg i, own e.fst = own e'.fst

/-- The label of a vertex: its tripod in `t₀` if it is interior, else itself. -/
noncomputable def own (t₀ : DTree G) (x : V) : Option G.Dart ⊕ V :=
  if Interior t₀.reg x then .inl (t₀.tid hr0 hpar R x) else .inr x

include hdeg hG in
/-- **Owners.** If the segments of the root are owned, so are the segments of
every region of the tree. -/
theorem owned_sub (tri3 : ∀ e, (R.face ^ 3) e = e) {t₀ t : DTree G}
    (g : Good R hr0 hpar d_out t₀) (h0 : SegOwned (own R hr0 hpar t₀) t₀) (h : t₀.Sub t) :
    SegOwned (own R hr0 hpar t₀) t := by
  induction h with
  | refl => exact h0
  | @child s P d ch j h ih =>
    have gn := good_sub R hr0 hpar d_out g h
    have rs := reg_sub R hr0 hpar d_out g h
    obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := gn
    obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, -, -, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
      L₁, -, -, -, -, -, kids⟩ := step
    obtain ⟨-, -, q0, q1, q2, -⟩ := kids j
    -- segments inside a run of the parent
    have run : ∀ {Q : List G.Dart}, (∃ Rn ∈ [A, B', C], ∀ e ∈ Q, e.fst ∈ Rn.map fun d => d.fst) →
        ∀ e ∈ Q, ∀ e' ∈ Q, own R hr0 hpar t₀ e.fst = own R hr0 hpar t₀ e'.fst := by
      rintro Q ⟨Rn, hRn, hQ⟩ e he e' he'
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ x ∈ Rn, x ∈ P k := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hRn
        rcases hRn with rfl|rfl|rfl
        · exact iA
        · exact iB
        · exact iC
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp (hQ e he)
      obtain ⟨x', hx', ex'⟩ := List.mem_map.mp (hQ e' he')
      rw [← ex, ← ex']
      exact ih k x (hk x hx) x' (hk x' hx')
    intro i
    fin_cases i
    · exact run q0
    · exact run q1
    · -- the chord segment is owned by the new tripod
      have key : ∀ e ∈ (ch j).seg 2, own R hr0 hpar t₀ e.fst = .inl (some d) := by
        intro e he
        obtain ⟨c, hc⟩ := chord_tail_corner R hr0 hpar hrs tri3 j (q2 e he)
        have hi : Interior s e.fst := onPath_interior hr0 hpar hrs hc
        have hi0 : Interior t₀.reg e.fst := fun e' he' => rs e' (hi e' he')
        unfold own
        rw [if_pos hi0, (tid_sub R hr0 hpar d_out hdeg hG g h hi).1]
        exact congrArg _ (node_tid R hr0 hpar hrs hc)
      intro e he e' he'
      rw [key e he, key e' he']

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

omit [Fintype V] in
theorem DTree.Sub.trans {a b c : DTree G} (h1 : a.Sub b) (h2 : b.Sub c) : a.Sub c := by
  induction h2 with
  | refl => exact h1
  | child j _ ih => exact .child j ih

omit [Fintype V] in
theorem sub_of_nodes : ∀ (t : DTree G) {s : G.Dart → F2} {d : G.Dart}, (s, d) ∈ t.nodes →
    ∃ P ch, t.Sub (.node s P d ch)
  | .leaf _ _, _, _, h => by simp [DTree.nodes] at h
  | .node s P d ch, s', d', h => by
    simp only [DTree.nodes, List.mem_cons, List.mem_append] at h
    rcases h with h|(h|h)|h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨P, ch, .refl⟩
    · obtain ⟨P', ch', hs⟩ := sub_of_nodes (ch 0) h
      exact ⟨P', ch', (DTree.Sub.child 0 .refl).trans hs⟩
    · obtain ⟨P', ch', hs⟩ := sub_of_nodes (ch 1) h
      exact ⟨P', ch', (DTree.Sub.child 1 .refl).trans hs⟩
    · obtain ⟨P', ch', hs⟩ := sub_of_nodes (ch 2) h
      exact ⟨P', ch', (DTree.Sub.child 2 .refl).trans hs⟩

include hG hdeg tri3 in
/-- The node of the tripod of an interior vertex. -/
theorem node_of_interior {t : DTree G} (g : Good R hr0 hpar d_out t) {u : V} (hu : Interior t.reg u) :
    ∃ s P d ch, t.Sub (.node s P d ch) ∧ ∃ hrs : ¬ Interior s r,
      OnPath hr0 hpar hrs (corner R d (t.pid hr0 hpar R u)) u ∧ t.tid hr0 hpar R u = some d := by
  obtain ⟨s', hrs', d', hm, ht, hp⟩ := tid_spec R hG hr0 hpar d_out tri3 hdeg t g u hu
  obtain ⟨P, ch, hs⟩ := sub_of_nodes t hm
  exact ⟨s', P, d', ch, hs, hrs', hp, ht⟩

include hG in
/-- The boundary list of a node is closed and nonzero. -/
theorem node_closed {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) :
    Closed (P 0 ++ P 1 ++ P 2) ∧ listChain (P 0 ++ P 1 ++ P 2) ≠ 0 := by
  obtain ⟨⟨hs, hsB, hout, -, hcl⟩, ⟨e₀, he₀⟩, -, -⟩ := g
  have hM : listChain (P 0 ++ P 1 ++ P 2) ≠ 0 := by
    intro h0
    have kc := inv_ker_const R hG hs (LinearMap.mem_ker.mpr (by rw [hsB, h0]))
    have := kc e₀ d_out; rw [he₀, hout] at this; exact absurd this (by decide)
  exact ⟨hcl hM, hM⟩

omit [Fintype V] in
theorem closed_snd_mem {L : List G.Dart} (h : Closed L) {e : G.Dart} (he : e ∈ L) :
    e.snd ∈ L.map fun d => d.fst := by
  obtain ⟨hne, ch, wr, -⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  by_cases hl : i + 1 < L.length
  · have := List.chain'_iff_get.mp ch i (by omega)
    simp only [List.get_eq_getElem] at this
    rw [this]; exact List.mem_map_of_mem (List.getElem_mem hl)
  · have : L[i] = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
    rw [this, wr]; exact List.mem_map_of_mem (List.head_mem hne)

omit [Fintype V] in
/-- A non-interior neighbour of an interior vertex is on the boundary list. -/
theorem nbr_on_bdry {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {L : List G.Dart} (hZL : D2 Z = listChain L)
    (cl : Closed L) {a b : V} (hb : Interior Z b) (hab : G.Adj a b) (ha : ¬ Interior Z a) :
    a ∈ L.map fun d => d.fst := by
  by_contra hn
  have z1 : Z ⟨(a, b), hab⟩ = 1 := interior_nbr R hZ hb hab
  have all0 : ∀ c : G.Dart, c.fst = a → D2 Z c = 0 := by
    intro c hc
    by_contra h
    rw [hZL] at h
    obtain ⟨e, he, rfl|rfl⟩ := listChain_supp h
    · rw [← hc] at hn; exact hn (List.mem_map_of_mem he)
    · rw [← hc] at hn; exact hn (closed_snd_mem cl he)
  have := side_vertex R hZ (g := D2 Z) (fun d => rfl) all0
  exact ha fun c hc => (this c ⟨(a, b), hab⟩ hc rfl).trans z1

include hG hdeg tri3 in
/-- **Edges of the quotient.** An edge between two distinct labels joins the
tripod of a node to a vertex on the boundary of that node's region. -/
theorem edge_label {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {a b : V}
    (ha : Interior t₀.reg a) (hab : G.Adj a b)
    (hne : own R hr0 hpar t₀ a ≠ own R hr0 hpar t₀ b) :
    ∃ s P d ch, t₀.Sub (.node s P d ch) ∧
      ((own R hr0 hpar t₀ a = .inl (some d) ∧ (∃ hrs : ¬ Interior s r, ∃ i,
          OnPath hr0 hpar hrs (corner R d i) a) ∧ b ∈ (DTree.node s P d ch).bdry.map fun e => e.fst) ∨
       (own R hr0 hpar t₀ b = .inl (some d) ∧ (∃ hrs : ¬ Interior s r, ∃ i,
          OnPath hr0 hpar hrs (corner R d i) b) ∧ a ∈ (DTree.node s P d ch).bdry.map fun e => e.fst)) := by
  obtain ⟨s, P, d, ch, hsub, hrs, hp, ht⟩ := node_of_interior R hr0 hpar d_out hdeg hG tri3 g ha
  have gn := good_sub R hr0 hpar d_out g hsub
  have rs := reg_sub R hr0 hpar d_out g hsub
  have oa : own R hr0 hpar t₀ a = .inl (some d) := by unfold own; rw [if_pos ha, ht]
  have hsa : Interior s a := onPath_interior hr0 hpar hrs hp
  have hs : s ∈ Inv R := gn.1.1
  have hsL : D2 s = listChain (P 0 ++ P 1 ++ P 2) := gn.1.2.1
  obtain ⟨cl, -⟩ := node_closed R hr0 hpar d_out hG gn
  by_cases hbi : Interior s b
  · -- `b` lies in a child: the edge reaches the boundary of `b`'s node
    have hb0 : Interior t₀.reg b := fun e he => rs e (hbi e he)
    obtain ⟨s', hrs', d', hm, ht', hp'⟩ := tid_spec R hG hr0 hpar d_out tri3 hdeg _ gn b hbi
    have ob : own R hr0 hpar t₀ b = .inl (some d') := by
      unfold own; rw [if_pos hb0, (tid_sub R hr0 hpar d_out hdeg hG g hsub hbi).1, ht']
    simp only [DTree.nodes, List.mem_cons, List.mem_append] at hm
    have child : ∀ j : Fin 3, (s', d') ∈ (ch j).nodes → ∃ s P d ch, t₀.Sub (.node s P d ch) ∧
        ((own R hr0 hpar t₀ a = .inl (some d) ∧ (∃ hrs : ¬ Interior s r, ∃ i,
          OnPath hr0 hpar hrs (corner R d i) a) ∧ b ∈ (DTree.node s P d ch).bdry.map fun e => e.fst) ∨
         (own R hr0 hpar t₀ b = .inl (some d) ∧ (∃ hrs : ¬ Interior s r, ∃ i,
          OnPath hr0 hpar hrs (corner R d i) b) ∧ a ∈ (DTree.node s P d ch).bdry.map fun e => e.fst)) := by
      intro j hj
      obtain ⟨P', ch', hs'⟩ := sub_of_nodes (ch j) hj
      have gj : Good R hr0 hpar d_out (ch j) := gn.2.2.2 j
      have gN := good_sub R hr0 hpar d_out gj hs'
      have rs' := reg_sub R hr0 hpar d_out gj hs'
      have na : ¬ Interior s' a := fun h' =>
        path_not_child R hr0 hpar d_out hdeg hG gn hrs j a ⟨_, hp⟩ (fun e he => rs' e (h' e he))
      obtain ⟨cl', -⟩ := node_closed R hr0 hpar d_out hG gN
      refine ⟨s', P', d', ch', hsub.trans ((DTree.Sub.child j .refl).trans hs'), .inr ⟨ob, ⟨hrs', _, hp'⟩, ?_⟩⟩
      exact nbr_on_bdry R gN.1.1 gN.1.2.1 cl' (onPath_interior hr0 hpar hrs' hp') hab na
    rcases hm with h|(h|h)|h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact absurd (oa.trans ob.symm) hne
    · exact child 0 h
    · exact child 1 h
    · exact child 2 h
  · exact ⟨s, P, d, ch, hsub, .inl ⟨oa, ⟨hrs, _, hp⟩, nbr_on_bdry R hs hsL cl hsa hab.symm hbi⟩⟩

omit [Fintype V] in
/-- A non-interior vertex with a dart in a region is on its boundary list. -/
theorem on_bdry_of_dart {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {L : List G.Dart}
    (hZL : D2 Z = listChain L) (cl : Closed L) {e : G.Dart} (he : Z e = 1)
    (ha : ¬ Interior Z e.fst) : e.fst ∈ L.map fun d => d.fst := by
  by_contra hn
  have all0 : ∀ c : G.Dart, c.fst = e.fst → D2 Z c = 0 := by
    intro c hc
    by_contra h
    rw [hZL] at h
    obtain ⟨e', he', rfl|rfl⟩ := listChain_supp h
    · rw [← hc] at hn; exact hn (List.mem_map_of_mem he')
    · rw [← hc] at hn; exact hn (closed_snd_mem cl he')
  have := side_vertex R hZ (g := D2 Z) (fun d => rfl) all0
  exact ha fun c hc => (this c e hc rfl).trans he

include tri3 in
omit [Fintype V] in
theorem face2_snd (d : G.Dart) : ((R.face ^ 2) d).snd = d.fst := by
  rw [← face_fst' R, ← Equiv.Perm.mul_apply, ← pow_succ']
  exact congrArg (fun e : G.Dart => e.fst) (tri3 d)

include tri3 in
omit [Fintype V] in
/-- The corners of a face are pairwise adjacent. -/
theorem corner_adj (d : G.Dart) {i j : Fin 3} (h : i ≠ j) : G.Adj (corner R d i) (corner R d j) := by
  have a01 : G.Adj d.fst d.snd := d.adj
  have a12 : G.Adj d.snd (R.face d).snd := by
    have := (R.face d).adj; rwa [face_fst'] at this
  have a20 : G.Adj (R.face d).snd d.fst := by
    have := ((R.face ^ 2) d).adj
    rwa [face2_snd R tri3 d, pow_two, Equiv.Perm.mul_apply, face_fst'] at this
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact a01
  · exact a20.symm
  · exact a01.symm
  · exact absurd rfl h
  · exact a12
  · exact a20
  · exact a12.symm
  · exact absurd rfl h

theorem three_cover : ∀ a b c m : Fin 3, a ≠ b → b ≠ c → a ≠ c → m = a ∨ m = b ∨ m = c := by
  decide

include hG tri3 in
/-- **A nonempty tripod touches every label.** Every vertex of a segment of the
region of a node shares its label with a neighbour of the node's tripod. -/
theorem touch_labels {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) {α : Type} {own' : V → α}
    (ho : SegOwned own' (.node s P d ch)) (hrs : ¬ Interior s r)
    (hne : ∃ i v, OnPath hr0 hpar hrs (corner R d i) v) (k : Fin 3) {x : G.Dart} (hx : x ∈ P k) :
    ∃ a b, (∃ i, OnPath hr0 hpar hrs (corner R d i) a) ∧ G.Adj a b ∧ own' b = own' x.fst := by
  obtain ⟨cl, -⟩ := node_closed R hr0 hpar d_out hG g
  obtain ⟨ok, -, ⟨hrs', step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, -⟩ := step
  have hs : s ∈ Inv R := ok.1
  have hsL : D2 s = listChain (P 0 ++ P 1 ++ P 2) := ok.2.1
  set col : V → Fin 3 := runArc A B' ∘ hit hr0 hpar hrs with hcol
  have tri' : col (corner R d 0) ≠ col (corner R d 1) ∧ col (corner R d 1) ≠ col (corner R d 2) ∧
      col (corner R d 0) ≠ col (corner R d 2) := tri
  let m : Fin 3 := if x ∈ A then 0 else if x ∈ B' then 1 else 2
  obtain ⟨i, hi⟩ : ∃ i, col (corner R d i) = m := by
    rcases three_cover _ _ _ m tri'.1 tri'.2.1 tri'.2.2 with h|h|h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  set c := corner R d i with hc
  set h := hit hr0 hpar hrs c with hh
  -- the hit is on the boundary
  have dart_c : ∃ e : G.Dart, e.fst = c ∧ s e = 1 := by
    have e1 : s (R.face d) = 1 := by rw [hs d]; exact hd
    have e2 : s (R.face (R.face d)) = 1 := by rw [hs (R.face d)]; exact e1
    fin_cases i
    · exact ⟨d, rfl, hd⟩
    · exact ⟨R.face d, face_fst' R d, e1⟩
    · exact ⟨R.face (R.face d), face_fst' R _, e2⟩
  have hb : h ∈ (P 0 ++ P 1 ++ P 2).map fun e => e.fst := by
    by_cases hp : pathTo hr0 hpar hrs c = []
    · have : h = c := pathTo_nil_hit hr0 hpar hrs hp
      obtain ⟨e, he, se⟩ := dart_c
      have ni : ¬ Interior s e.fst := by rw [he, ← this]; exact hit_not_interior hr0 hpar hrs c
      rw [this, ← he]; exact on_bdry_of_dart R hs hsL cl se ni
    · set e := (pathTo hr0 hpar hrs c).getLast hp
      have es : e.snd = h := pathTo_last hr0 hpar hrs hp
      have ef := (pathTo_mem hr0 hpar hrs (List.getLast_mem hp)).1
      have := nbr_on_bdry R hs hsL cl (onPath_interior hr0 hpar hrs ef) e.adj.symm
        (by rw [es]; exact hit_not_interior hr0 hpar hrs c)
      rwa [es] at this
  rw [eR] at hb
  -- the hit lies in the run of `x`
  have hcol' : runArc A B' h = m := hi
  have hx' : x ∈ A ++ B' ++ C := by rw [← eR]; simp only [List.mem_append]; fin_cases k <;> simp_all
  have r0 : runArc A B' h = 0 → h ∈ A.map fun e => e.fst := by
    intro e; unfold runArc at e; by_contra hn; rw [if_neg hn] at e
    split_ifs at e <;> exact absurd e (by decide)
  have r1 : runArc A B' h = 1 → h ∈ B'.map fun e => e.fst := by
    intro e; unfold runArc at e
    by_cases h1 : h ∈ A.map fun e => e.fst
    · rw [if_pos h1] at e; exact absurd e (by decide)
    · rw [if_neg h1] at e; by_contra h2; rw [if_neg h2] at e; exact absurd e (by decide)
  have r2 : runArc A B' h = 2 → h ∉ A.map (fun e => e.fst) ∧ h ∉ B'.map fun e => e.fst := by
    intro e; unfold runArc at e
    by_cases h1 : h ∈ A.map fun e => e.fst
    · rw [if_pos h1] at e; exact absurd e (by decide)
    · rw [if_neg h1] at e
      refine ⟨h1, fun h2 => ?_⟩
      rw [if_pos h2] at e; exact absurd e (by decide)
  obtain ⟨Rn, hRn, xR, y, yR, yh⟩ : ∃ Rn : List G.Dart, (∃ k' : Fin 3, ∀ z ∈ Rn, z ∈ P k') ∧ x ∈ Rn ∧
      ∃ y ∈ Rn, y.fst = h := by
    simp only [List.map_append, List.mem_append] at hb
    by_cases xA : x ∈ A
    · have m0 : m = 0 := if_pos xA
      obtain ⟨y, hy, e⟩ := List.mem_map.mp (r0 (hcol'.trans m0)); exact ⟨A, iA, xA, y, hy, e⟩
    · by_cases xB : x ∈ B'
      · have m1 : m = 1 := by simp only [m, if_neg xA, if_pos xB]
        obtain ⟨y, hy, e⟩ := List.mem_map.mp (r1 (hcol'.trans m1)); exact ⟨B', iB, xB, y, hy, e⟩
      · have xC : x ∈ C := by simp only [List.mem_append] at hx'; tauto
        have m2 : m = 2 := by simp only [m, if_neg xA, if_neg xB]
        obtain ⟨h1, h2⟩ := r2 (hcol'.trans m2)
        rcases hb with (hb|hb)|hb
        · exact absurd hb h1
        · exact absurd hb h2
        · obtain ⟨y, hy, e⟩ := List.mem_map.mp hb; exact ⟨C, iC, xC, y, hy, e⟩
  obtain ⟨k', hk'⟩ := hRn
  have ow : own' h = own' x.fst := by rw [← yh]; exact ho k' y (hk' y yR) x (hk' x xR)
  -- a vertex of the tripod adjacent to the hit
  by_cases hp : pathTo hr0 hpar hrs c = []
  · have hc0 : h = c := pathTo_nil_hit hr0 hpar hrs hp
    obtain ⟨i', v, hv⟩ := hne
    have pos : 0 < hitN hr0 hpar hrs (corner R d i') := by obtain ⟨k, hk, -⟩ := hv; omega
    have hii : i' ≠ i := by
      rintro rfl
      have h0 : hitN hr0 hpar hrs c = 0 := by rw [← pathTo_length hr0 hpar hrs c, hp]; rfl
      change 0 < hitN hr0 hpar hrs c at pos
      omega
    refine ⟨corner R d i', h, ⟨i', 0, pos, rfl⟩, ?_, ow⟩
    rw [hc0]; exact corner_adj R tri3 d hii
  · set e := (pathTo hr0 hpar hrs c).getLast hp
    have es : e.snd = h := pathTo_last hr0 hpar hrs hp
    have ef := (pathTo_mem hr0 hpar hrs (List.getLast_mem hp)).1
    refine ⟨e.fst, h, ⟨i, ef⟩, ?_, ow⟩
    rw [← es]; exact e.adj

end Q33.PhaseC
