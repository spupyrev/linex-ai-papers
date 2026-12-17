import Q33.PhaseC.Levels
import Q33.P3T.GTower

/-!
# Slots of level components (`sec:new-assignment`)

A region of the decomposition tree whose boundary carries two levels `m` and
`m + 1` is a *slot* of the level component of its upper labels. Its children
are classified by the levels of their two run pieces (`ctype`): *left* (lower
then upper), *top* (both lower), *right* (upper then lower) and *face* (both
upper). `toGT` reads the general slot tree of `Q33.P3T.GT` off a region:
a nonempty tripod is a `node`, an empty one a `split`; `toGC` reads a
component from the node of its root.

`GT.child`, `GT.cmap`: the children of a slot tree and the maps of their ends
into the slot; edges of children are edges of the slot (`edges_child`).
-/
namespace Q33.P3T.GT

/-- The child slot `k` of a slot tree. -/
def child : GT → Fin 3 → GT
  | leaf, _ => leaf
  | split _ l _, 0 => l
  | split _ _ _, 1 => leaf
  | split _ _ r, 2 => r
  | node _ _ _ l _ _, 0 => l
  | node _ _ _ _ t _, 1 => t
  | node _ _ _ _ _ r, 2 => r

/-- The map of the ends of child `k` into the slot. -/
def cmap : GT → Fin 3 → E3 → E3
  | leaf, k => mE k (.inl false) (.inl true)
  | split _ _ _, 0 => mE 0 (.inl false) (.inl false)
  | split _ _ _, 1 => mE 1 (.inl false) (.inl true)
  | split _ _ _, 2 => mE 2 (.inl true) (.inl true)
  | node _ lτ _ _ _ _, 0 => mE 0 (.inl false) (if lτ then .inr [] else .inl false)
  | node _ _ _ _ _ _, 1 => mE 1 (.inr []) (.inr [])
  | node _ _ rτ _ _ _, 2 => mE 2 (if rτ then .inr [] else .inl true) (.inl true)

theorem edges_child (t : GT) (k : Fin 3) : ∀ e ∈ (t.child k).edges, mP (t.cmap k) e ∈ t.edges := by
  intro e he
  cases t with
  | leaf => simp [child, edges] at he
  | split two l r =>
    fin_cases k
    · simp only [edges, List.mem_append, List.mem_map]; exact .inl ⟨e, he, rfl⟩
    · simp [child, edges] at he
    · simp only [edges, List.mem_append, List.mem_map]; exact .inr ⟨e, he, rfl⟩
  | node two lτ rτ l t r =>
    simp only [edges, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false]
    fin_cases k
    · exact .inl (.inl (.inr ⟨e, he, rfl⟩))
    · exact .inl (.inr ⟨e, he, rfl⟩)
    · exact .inr ⟨e, he, rfl⟩

end Q33.P3T.GT

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- Level of a segment: of its first vertex. -/
def segLev (L : V → ℕ) : List G.Dart → ℕ
  | [] => 0
  | x :: _ => L x.fst

/-- Least level on the boundary of a tree. -/
def minLev (L : V → ℕ) (t : DTree G) : ℕ := lmin (t.bdry.map fun e => L e.fst)

/-- Types of children for the least parent level `m`: `0` left, `1` top,
`2` right, `3` face. -/
def ctype (L : V → ℕ) (m : ℕ) (c : DTree G) : Fin 4 :=
  if segLev L (c.seg 0) = m then (if segLev L (c.seg 1) = m then 1 else 0)
  else (if segLev L (c.seg 1) = m then 2 else 3)

/-- The child of a given type (the first one). -/
noncomputable def pick (L : V → ℕ) (m : ℕ) (ch : Fin 3 → DTree G) (k : Fin 4) : Fin 3 :=
  if ctype L m (ch 0) = k then 0 else if ctype L m (ch 1) = k then 1 else 2

/-- The slot tree of a region of a level component. -/
noncomputable def toGT (L : V → ℕ) : DTree G → P3T.GT
  | .leaf _ _ => .leaf
  | .node s P d ch =>
    if h : ¬ Interior s r then
      if ∃ i v, OnPath hr0 hpar h (corner R d i) v then
        .node (decide (∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3)) true true
          (if (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ []
            then toGT L (ch (pick L (minLev L (.node s P d ch)) ch 0))
            else .node false false false (toGT L (ch (pick L (minLev L (.node s P d ch)) ch 0))) .leaf .leaf)
          (if (¬ ∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3) ∧
              (ch (pick L (minLev L (.node s P d ch)) ch 1)).seg 2 ≠ []
            then toGT L (ch (pick L (minLev L (.node s P d ch)) ch 1)) else .leaf)
          (if (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ []
            then toGT L (ch (pick L (minLev L (.node s P d ch)) ch 2))
            else .node false false false .leaf .leaf (toGT L (ch (pick L (minLev L (.node s P d ch)) ch 2))))
      else .split (decide (∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3))
          (toGT L (ch (pick L (minLev L (.node s P d ch)) ch 0)))
          (toGT L (ch (pick L (minLev L (.node s P d ch)) ch 2)))
    else .leaf

/-- The level component rooted at a node: three pendant slots, one for each
child whose chord meets the new tripod. -/
noncomputable def toGC (L : V → ℕ) : DTree G → P3T.GC
  | .leaf _ _ => ⟨fun _ => .leaf⟩
  | .node _ _ _ ch => ⟨fun j => if (ch j).seg 2 ≠ [] then toGT R hr0 hpar L (ch j) else .leaf⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include tri3 in
/-- **Constant segments.** A vertex function constant on the tripod of every
node, and constant on the root segments, is constant on every segment. -/
theorem seg_const_sub {α : Type} (F : V → α) {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (hF : ∀ {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G},
      t₀.Sub (.node s P d ch) → ∀ hrs : ¬ Interior s r, ∀ x y : V, ∀ i j : Fin 3,
        OnPath hr0 hpar hrs (corner R d i) x → OnPath hr0 hpar hrs (corner R d j) y → F x = F y)
    (h0 : SegOwned F t₀) {t : DTree G} (h : t₀.Sub t) : SegOwned F t := by
  induction h with
  | refl => exact h0
  | @child s P d ch j h ih =>
    have gn := good_sub R hr0 hpar d_out g h
    obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := gn
    obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, -, -, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
      L₁, -, -, -, -, -, kids⟩ := step
    obtain ⟨-, -, q0, q1, q2, -⟩ := kids j
    have run : ∀ {Q : List G.Dart}, (∃ Rn ∈ [A, B', C], ∀ e ∈ Q, e.fst ∈ Rn.map fun d => d.fst) →
        ∀ e ∈ Q, ∀ e' ∈ Q, F e.fst = F e'.fst := by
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
    · intro e he e' he'
      obtain ⟨c, hc⟩ := chord_tail_corner R hr0 hpar hrs tri3 j (q2 e he)
      obtain ⟨c', hc'⟩ := chord_tail_corner R hr0 hpar hrs tri3 j (q2 e' he')
      exact hF h hrs _ _ c c' hc hc'

include hdeg hG tri3 in
/-- **Levels are constant on segments.** -/
theorem lev_seg {t₀ t : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) (h : t₀.Sub t) : SegOwned (levV R hr0 hpar t₀) t := by
  apply seg_const_sub R hr0 hpar d_out tri3 _ g _ h0 h
  intro s P d ch hsub hrs x y i j hx hy
  obtain ⟨envN, hE⟩ := subE_of_sub R hr0 hpar d_out levF g (fun _ => 0) hsub
  unfold levV
  rw [assign_subE R hr0 hpar d_out hdeg hG levF g hE (onPath_interior hr0 hpar hrs hx),
    assign_subE R hr0 hpar d_out hdeg hG levF g hE (onPath_interior hr0 hpar hrs hy),
    assign_path R hr0 hpar levF envN hrs hx, assign_path R hr0 hpar levF envN hrs hy]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

theorem kappa_inj : ∀ a b c k0 k1 k2 : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    ((k0 = a ∧ k0 + 1 = b) ∨ (k0 = b ∧ k0 + 1 = a)) →
    ((k1 = b ∧ k1 + 1 = c) ∨ (k1 = c ∧ k1 + 1 = b)) →
    ((k2 = c ∧ k2 + 1 = a) ∨ (k2 = a ∧ k2 + 1 = c)) → k0 ≠ k1 ∧ k1 ≠ k2 ∧ k0 ≠ k2 := by
  decide

include tri3 in
/-- **Runs of a node.** The children's two run pieces carry consecutive run
colours `κ j`, `κ j + 1`; distinct children have distinct `κ`; levels are
constant on runs (`lv`); with three nonempty segments, run `k` is segment `k`. -/
theorem node_runs {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) {L : V → ℕ} (hL : SegOwned L (.node s P d ch)) :
    ∃ (κ : Fin 3 → Fin 3) (lv : Fin 3 → ℕ), Function.Injective κ ∧
      (∀ j, ∀ e ∈ (ch j).seg 0, L e.fst = lv (κ j)) ∧ (∀ j, ∀ e ∈ (ch j).seg 1, L e.fst = lv (κ j + 1)) ∧
      (∀ x ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ∃ k, L x = lv k) ∧
      (∀ k, ∃ x ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), L x = lv k) ∧
      (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → ∀ k, ∀ e ∈ P k, L e.fst = lv k) ∧
      (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] →
        (∀ j, ∀ e ∈ (ch j).seg 0, e.fst ∈ (P (κ j)).map fun d => d.fst) ∧
        ∀ j, ∀ e ∈ (ch j).seg 1, e.fst ∈ (P (κ j + 1)).map fun d => d.fst) := by
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, hall, hd, tri, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, ⟨B, eB, -⟩, -, -, -, -, kids⟩ := step
  have hb : (DTree.node s P d ch).bdry = A ++ B' ++ C := eR
  -- runs and their colours
  let run : Fin 3 → List G.Dart := ![A, B', C]
  have inP : ∀ k, ∃ i : Fin 3, ∀ x ∈ run k, x ∈ P i := by
    intro k; fin_cases k
    · exact iA
    · exact iB
    · exact iC
  have ne : ∀ k, run k ≠ [] := by
    intro k; fin_cases k
    · exact hA
    · exact hB
    · exact hC
  have cl : Closed (A ++ B' ++ C) := by
    rw [← eR, ← eB]; exact ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩
  have nd := cl.2.2.2
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at nd
  obtain ⟨⟨-, -, dAB⟩, -, dABC⟩ := nd
  have colOf : ∀ v ∈ (A ++ B' ++ C).map (fun d => d.fst), v ∈ (run (runArc A B' v)).map fun d => d.fst := by
    intro v hv
    simp only [List.map_append, List.mem_append] at hv
    unfold runArc
    by_cases h1 : v ∈ A.map fun d => d.fst
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]
      by_cases h2 : v ∈ B'.map fun d => d.fst
      · rw [if_pos h2]; exact h2
      · rw [if_neg h2]; rcases hv with (h|h)|h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
  have colIn : ∀ k, ∀ v ∈ (run k).map (fun d => d.fst), runArc A B' v = k := by
    intro k v hv; fin_cases k
    · have hv' : v ∈ A.map (fun d => d.fst) := hv
      show runArc A B' v = 0; unfold runArc; rw [if_pos hv']
    · have hv' : v ∈ B'.map (fun d => d.fst) := hv
      show runArc A B' v = 1; unfold runArc; rw [if_neg (fun h => dAB h hv'), if_pos hv']
    · have hv' : v ∈ C.map (fun d => d.fst) := hv
      show runArc A B' v = 2; unfold runArc
      rw [if_neg (fun h => dABC (List.mem_append_left _ h) hv'),
        if_neg (fun h => dABC (List.mem_append_right _ h) hv')]
  -- levels of runs
  let lv : Fin 3 → ℕ := fun k => L ((run k).head (ne k)).fst
  have lvRun : ∀ k, ∀ x ∈ run k, L x.fst = lv k := by
    intro k x hx
    obtain ⟨i, hi⟩ := inP k
    exact hL i x (hi x hx) _ (hi _ (List.head_mem (ne k)))
  have lvV : ∀ k, ∀ v ∈ (run k).map (fun d => d.fst), L v = lv k := by
    intro k v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact lvRun k x hx
  -- colours of the children
  have kid : ∀ j, ∃ k : Fin 3, (∀ e ∈ (ch j).seg 0, runArc A B' e.fst = k) ∧
      (∀ e ∈ (ch j).seg 1, runArc A B' e.fst = k + 1) ∧ (ch j).seg 0 ≠ [] ∧ (ch j).seg 1 ≠ [] ∧
      (∀ e ∈ (ch j).seg 0, e.fst ∈ (A ++ B' ++ C).map fun d => d.fst) ∧
      (∀ e ∈ (ch j).seg 1, e.fst ∈ (A ++ B' ++ C).map fun d => d.fst) ∧
      (((∀ e ∈ (ch j).seg 0, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst)) ∧
           ∀ e ∈ (ch j).seg 1, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd)) ∨
         ((∀ e ∈ (ch j).seg 0, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).snd)) ∧
           ∀ e ∈ (ch j).seg 1, runArc A B' e.fst = runArc A B' (hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst))) := by
    intro j
    obtain ⟨-, -, q0, q1, -, n0, n1, hc, ⟨k, k0, k1⟩, -⟩ := kids j
    have inB : ∀ {Q : List G.Dart}, (∃ Rn ∈ [A, B', C], ∀ e ∈ Q, e.fst ∈ Rn.map fun d => d.fst) →
        ∀ e ∈ Q, e.fst ∈ (A ++ B' ++ C).map fun d => d.fst := by
      rintro Q ⟨Rn, hRn, hQ⟩ e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hRn
      have := hQ e he
      simp only [List.map_append, List.mem_append]
      rcases hRn with rfl|rfl|rfl
      · exact .inl (.inl this)
      · exact .inl (.inr this)
      · exact .inr this
    exact ⟨k, k0, k1, n0, n1, inB q0, inB q1, hc⟩
  choose κ hk0 hk1 hn0 hn1 hb0 hb1 hhc using kid
  refine ⟨κ, lv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity from the trichromatic corners
    have f1 : (R.face d).fst = d.snd := face_fst' R d
    have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
    have s3 : (R.face (R.face d)).snd = d.fst := by
      have := face_fst' R (R.face (R.face d))
      rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
      exact this.symm
    set col := fun v => runArc A B' (hit hr0 hpar hrs v)
    have pairOf : ∀ j : Fin 3, ∀ x y : V, x = ((R.face ^ (j : ℕ)) d).fst → y = ((R.face ^ (j : ℕ)) d).snd →
        (κ j = col x ∧ κ j + 1 = col y) ∨ (κ j = col y ∧ κ j + 1 = col x) := by
      intro j x y hx hy
      subst hx hy
      obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ (hn0 j)
      obtain ⟨e1, he1⟩ := List.exists_mem_of_ne_nil _ (hn1 j)
      rcases hhc j with ⟨c0, c1⟩|⟨c0, c1⟩
      · left; exact ⟨(hk0 j e0 he0).symm.trans (c0 e0 he0), (hk1 j e1 he1).symm.trans (c1 e1 he1)⟩
      · right; exact ⟨(hk0 j e0 he0).symm.trans (c0 e0 he0), (hk1 j e1 he1).symm.trans (c1 e1 he1)⟩
    have p0 := pairOf 0 d.fst d.snd (by simp) (by simp)
    have p1 := pairOf 1 d.snd (R.face d).snd (by simp [f1]) (by simp)
    have p2 := pairOf 2 (R.face d).snd d.fst (by simp [pow_two, f2]) (by simp [pow_two, s3])
    obtain ⟨n01, n12, n02⟩ := kappa_inj _ _ _ _ _ _ tri.1 tri.2.1 tri.2.2 p0 p1 p2
    intro a b hab
    by_contra hne
    fin_cases a <;> fin_cases b
    · exact hne rfl
    · exact n01 hab
    · exact n02 hab
    · exact n01 hab.symm
    · exact hne rfl
    · exact n12 hab
    · exact n02 hab.symm
    · exact n12 hab.symm
    · exact hne rfl
  · intro j e he
    have := colOf _ (hb0 j e he)
    rw [hk0 j e he] at this
    exact lvV _ _ this
  · intro j e he
    have := colOf _ (hb1 j e he)
    rw [hk1 j e he] at this
    exact lvV _ _ this
  · intro x hx
    rw [hb] at hx
    exact ⟨_, lvV _ _ (colOf x hx)⟩
  · intro k
    refine ⟨((run k).head (ne k)).fst, ?_, rfl⟩
    rw [hb]
    have hm := List.head_mem (ne k)
    simp only [List.map_append, List.mem_append]
    fin_cases k
    · exact .inl (.inl (List.mem_map_of_mem hm))
    · exact .inl (.inr (List.mem_map_of_mem hm))
    · exact .inr (List.mem_map_of_mem hm)
  · intro h0 h1 h2 k e he
    obtain ⟨rA, rB, rC⟩ := hall h0 h1 h2
    apply lvRun k e
    fin_cases k
    · show e ∈ A; rw [rA]; exact he
    · show e ∈ B'; rw [rB]; exact he
    · show e ∈ C; rw [rC]; exact he
  · intro h0 h1 h2
    obtain ⟨rA, rB, rC⟩ := hall h0 h1 h2
    have rk : ∀ k, run k = P k := by
      intro k; fin_cases k
      · exact rA
      · exact rB
      · exact rC
    refine ⟨fun j e he => ?_, fun j e he => ?_⟩
    · have := colOf _ (hb0 j e he)
      rw [hk0 j e he, rk] at this; exact this
    · have := colOf _ (hb1 j e he)
      rw [hk1 j e he, rk] at this; exact this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
/-- Levels on the boundary of every subtree differ by at most one. -/
theorem lev_within {t₀ N : DTree G} (g : Good R hr0 hpar d_out t₀) (h : t₀.Sub N) :
    Within (levV R hr0 hpar t₀) N := by
  obtain ⟨envN, hE⟩ := subE_of_sub R hr0 hpar d_out levF g (fun _ => 0) h
  have hw := within_subE R hr0 hpar d_out hdeg hG tri3 g (fun _ _ _ _ => Nat.le_succ 0) hE
  intro x hx y hy
  have e1 : levV R hr0 hpar t₀ x = envN x := (env_bdry R hr0 hpar d_out hdeg hG levF tri3 g hE hx).symm
  have e2 : levV R hr0 hpar t₀ y = envN y := (env_bdry R hr0 hpar d_out hdeg hG levF tri3 g hE hy).symm
  rw [e1, e2]
  exact hw x hx y hy

include hdeg hG tri3 in
/-- The tripod of a node lies one level above the least level of its boundary. -/
theorem lev_tri {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (h : t₀.Sub (.node s P d ch))
    (hrs : ¬ Interior s r) {i : Fin 3} {x : V} (hx : OnPath hr0 hpar hrs (corner R d i) x) :
    levV R hr0 hpar t₀ x = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1 := by
  obtain ⟨envN, hE⟩ := subE_of_sub R hr0 hpar d_out levF g (fun _ => 0) h
  unfold levV
  rw [assign_subE R hr0 hpar d_out hdeg hG levF g hE (onPath_interior hr0 hpar hrs hx),
    assign_path R hr0 hpar levF envN hrs hx]
  unfold levF minLev
  congr 1
  congr 1
  apply List.map_congr_left
  intro e he
  exact env_bdry R hr0 hpar d_out hdeg hG levF tri3 g hE (List.mem_map_of_mem he)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- The frame of a slot in its component: outer ends `eL`, `eR`, inner
addresses below `p`. -/
def frame (p : List (Fin 3)) (eL eR : E3) : E3 → E3
  | .inl false => eL
  | .inl true => eR
  | .inr q => .inr (p ++ q)

/-- Slots of components: `SlotRel L t₀ c N p eL eR iL iR` says that the subtree
`N` is the slot at address `p` of the component rooted at the node `c`, with
outer ends at the addresses `eL`, `eR`, carried by the segments `iL`, `iR`. -/
inductive SlotRel (L : V → ℕ) (t₀ : DTree G) :
    DTree G → DTree G → List (Fin 3) → E3 → E3 → Fin 3 → Fin 3 → Prop
  | root {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (j : Fin 3)
      (hsub : t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s r)
      (hroot : ∀ x ∈ (DTree.node s P d ch).bdry, L x.fst = minLev L (.node s P d ch))
      (hj : (ch j).seg 2 ≠ []) :
      SlotRel L t₀ (.node s P d ch) (ch j) [j] (.inr []) (.inr []) 2 2
  | left {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
      {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
      (h : SlotRel L t₀ c N p eL eR iL iR) (hN : N = .node s P d ch) (hrs : ¬ Interior s r) :
      SlotRel L t₀ c (ch (pick L (minLev L N) ch 0))
        (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 0)).seg 2 = []
          then [0, 0] else [0])) eL
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 0)).seg 2 ≠ []
          then .inr p else eL) 1
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 0)).seg 2 ≠ []
          then 2 else 1)
  | right {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
      {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
      (h : SlotRel L t₀ c N p eL eR iL iR) (hN : N = .node s P d ch) (hrs : ¬ Interior s r) :
      SlotRel L t₀ c (ch (pick L (minLev L N) ch 2))
        (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 2)).seg 2 = []
          then [2, 2] else [2]))
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 2)).seg 2 ≠ []
          then .inr p else eR) eR
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 2)).seg 2 ≠ []
          then 2 else 0) 0
  | top {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
      {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
      (h : SlotRel L t₀ c N p eL eR iL iR) (hN : N = .node s P d ch) (hrs : ¬ Interior s r)
      (hreal : ∃ i v, OnPath hr0 hpar hrs (corner R d i) v)
      (hnf : ¬ ∃ j, ctype L (minLev L N) (ch j) = 3) (hc : (ch (pick L (minLev L N) ch 1)).seg 2 ≠ []) :
      SlotRel L t₀ c (ch (pick L (minLev L N) ch 1)) (p ++ [1]) (.inr p) (.inr p) 2 2

/-- **The left child in the slot tree**: its address step, end map and heights. -/
theorem toGT_left {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (a b : ℕ) :
    (∀ e ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 0))).edges,
      mP (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) (.inl false)
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false)) e ∈
        (toGT R hr0 hpar L (.node s P d ch)).edges) ∧
    (∀ q, (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b
        ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) ++ q) =
      (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 0))).aug.hgt a (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then apex a b else a) q) ∧
    (∀ f ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 0))).ofaces a (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then apex a b else a),
      (mF (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) (.inl false)
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false)) f.1, f.2) ∈
        (toGT R hr0 hpar L (.node s P d ch)).ofaces a b) := by
  have f0 : ∀ pe qe : E3, frame [0] pe qe = mE 0 pe qe := by
    intro pe qe; funext x; rcases x with (_|_)|q <;> rfl
  have f00 : frame [0, 0] (.inl false) (.inl false) =
      fun x => mE 0 (.inl false) (.inr []) (mE 0 (.inl false) (.inl false) x) := by
    funext x; rcases x with (_|_)|q <;> rfl
  by_cases hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v)
  · rw [toGT, dif_pos hrs, if_pos hreal]
    by_cases hs : (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []
    · have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ []) := fun h => h.2 hs
      have c2 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] := ⟨hreal, hs⟩
      simp only [if_pos c2, if_neg c1, if_neg (not_not.mpr hs), f00]
      refine ⟨fun e he => ?_, fun q => ?_, fun f hf => ?_⟩
      · simp only [GT.edges, List.mem_append, List.mem_map]
        refine .inl (.inl (.inr ⟨mP (mE 0 (.inl false) (.inl false)) e, ?_, rfl⟩))
        first
          | exact .inl (.inl (.inr ⟨e, he, rfl⟩))
          | exact .inl (.inr ⟨e, he, rfl⟩)
          | exact .inr ⟨e, he, rfl⟩
          | (simp only [List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨e, he, rfl⟩)))
      · simp only [GT.aug, GT.hgt, List.cons_append, List.nil_append, if_true, Bool.false_eq_true, if_false]
      · simp only [GT.ofaces, List.mem_append, List.mem_map, Bool.false_eq_true, if_false, List.nil_append,
          if_true]
        refine .inl (.inl (.inr ⟨(mF (mE 0 (.inl false) (.inl false)) f.1, f.2), ?_, ?_⟩))
        · exact .inl (.inl ⟨f, hf, rfl⟩)
        · simp only [mF]
    · have c1 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] := ⟨hreal, hs⟩
      have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []) := fun h => hs h.2
      simp only [if_pos c1, if_neg c2, if_pos hs, f0]
      refine ⟨fun e he => ?_, fun q => ?_, fun f hf => ?_⟩
      · simp only [GT.edges, List.mem_append, List.mem_map]
        exact .inl (.inl (.inr ⟨e, he, rfl⟩))
      · simp only [GT.aug, GT.hgt, List.singleton_append, if_true]
      · simp only [GT.ofaces, List.mem_append, List.mem_map, if_true]
        exact .inl (.inl (.inr ⟨f, hf, rfl⟩))
  · rw [toGT, dif_pos hrs, if_neg hreal]
    have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ []) := fun h => hreal h.1
    have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []) := fun h => hreal h.1
    simp only [if_neg c1, if_neg c2, f0]
    refine ⟨fun e he => ?_, fun q => ?_, fun f hf => ?_⟩
    · simp only [GT.edges, List.mem_append, List.mem_map]
      exact .inl ⟨e, he, rfl⟩
    · simp only [GT.aug, GT.hgt, List.singleton_append, Bool.false_eq_true, if_false]
    · simp only [GT.ofaces, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨f, hf, rfl⟩)

/-- **The right child in the slot tree.** -/
theorem toGT_right {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (a b : ℕ) :
    (∀ e ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 2))).edges,
      mP (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) (.inl true)) e ∈
        (toGT R hr0 hpar L (.node s P d ch)).edges) ∧
    (∀ q, (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b
        ((if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]) ++ q) =
      (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 2))).aug.hgt (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then apex a b else b) b q) ∧
    (∀ f ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 2))).ofaces (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then apex a b else b) b,
      (mF (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) (.inl true)) f.1, f.2) ∈
        (toGT R hr0 hpar L (.node s P d ch)).ofaces a b) := by
  have f2 : ∀ pe qe : E3, frame [2] pe qe = mE 2 pe qe := by
    intro pe qe; funext x; rcases x with (_|_)|q <;> rfl
  have f22 : frame [2, 2] (.inl true) (.inl true) =
      fun x => mE 2 (.inr []) (.inl true) (mE 2 (.inl true) (.inl true) x) := by
    funext x; rcases x with (_|_)|q <;> rfl
  by_cases hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v)
  · rw [toGT, dif_pos hrs, if_pos hreal]
    by_cases hs : (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []
    · have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ []) := fun h => h.2 hs
      have c2 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] := ⟨hreal, hs⟩
      simp only [if_pos c2, if_neg c1, if_neg (not_not.mpr hs), f22]
      refine ⟨fun e he => ?_, fun q => ?_, fun f hf => ?_⟩
      · simp only [GT.edges, List.mem_append, List.mem_map]
        refine .inr ⟨mP (mE 2 (.inl true) (.inl true)) e, ?_, rfl⟩
        first
          | exact .inr ⟨e, he, rfl⟩
          | (simp only [List.mem_append, List.mem_map]; exact .inr ⟨e, he, rfl⟩)
      · simp only [GT.aug, GT.hgt, List.cons_append, List.nil_append, if_true, Bool.false_eq_true, if_false]
      · simp only [GT.ofaces, List.mem_append, List.mem_map, Bool.false_eq_true, if_false, List.nil_append,
          if_true]
        refine .inr ⟨(mF (mE 2 (.inl true) (.inl true)) f.1, f.2), ?_, ?_⟩
        · exact .inr ⟨f, hf, rfl⟩
        · simp only [mF]
    · have c1 : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] := ⟨hreal, hs⟩
      have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []) := fun h => hs h.2
      simp only [if_pos c1, if_neg c2, if_pos hs, f2]
      refine ⟨fun e he => ?_, fun q => ?_, fun f hf => ?_⟩
      · simp only [GT.edges, List.mem_append, List.mem_map]
        exact .inr ⟨e, he, rfl⟩
      · simp only [GT.aug, GT.hgt, List.singleton_append, if_true]
      · simp only [GT.ofaces, List.mem_append, List.mem_map, if_true]
        exact .inr ⟨f, hf, rfl⟩
  · rw [toGT, dif_pos hrs, if_neg hreal]
    have c1 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ []) := fun h => hreal h.1
    have c2 : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []) := fun h => hreal h.1
    simp only [if_neg c1, if_neg c2, f2]
    refine ⟨fun e he => ?_, fun q => ?_, fun f hf => ?_⟩
    · simp only [GT.edges, List.mem_append, List.mem_map]
      exact .inr ⟨e, he, rfl⟩
    · simp only [GT.aug, GT.hgt, List.singleton_append, Bool.false_eq_true, if_false]
    · simp only [GT.ofaces, List.mem_append, List.mem_map]
      exact .inr ⟨f, hf, rfl⟩

/-- **The top child in the slot tree.** -/
theorem toGT_top {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (hreal : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v))
    (hnf : ¬ ∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3) (hc : (ch (pick L (minLev L (.node s P d ch)) ch 1)).seg 2 ≠ []) (a b : ℕ) :
    (∀ e ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1))).edges,
      mP (mE 1 (.inr []) (.inr [])) e ∈ (toGT R hr0 hpar L (.node s P d ch)).edges) ∧
    (∀ q, (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b (1 :: q) =
      (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1))).aug.hgt (apex a b) (apex a b) q) ∧
    (∀ f ∈ (toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1))).ofaces (apex a b) (apex a b),
      (mF (mE 1 (.inr []) (.inr [])) f.1, f.2) ∈ (toGT R hr0 hpar L (.node s P d ch)).ofaces a b) := by
  rw [toGT, dif_pos hrs, if_pos hreal]
  have e : (if (¬ ∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 1)).seg 2 ≠ []
      then toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1)) else GT.leaf) = toGT R hr0 hpar L (ch (pick L (minLev L (.node s P d ch)) ch 1)) := if_pos ⟨hnf, hc⟩
  rw [e]
  refine ⟨fun e he => ?_, fun q => ?_, fun f hf => ?_⟩
  · simp only [GT.edges, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨e, he, rfl⟩)
  · simp only [GT.aug, GT.hgt]
  · simp only [GT.ofaces, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨f, hf, rfl⟩)

theorem frame_mE (p : List (Fin 3)) (eL eR : E3) (k : Fin 3) (pe qe : E3) :
    ∀ x, frame p eL eR (mE k pe qe x) = frame (p ++ [k]) (frame p eL eR pe) (frame p eL eR qe) x
  | .inl false => rfl
  | .inl true => rfl
  | .inr q => by simp [frame, mE]

theorem frame_frame (p A : List (Fin 3)) (eL eR pe qe : E3) :
    ∀ x, frame p eL eR (frame A pe qe x) = frame (p ++ A) (frame p eL eR pe) (frame p eL eR qe) x
  | .inl false => rfl
  | .inl true => rfl
  | .inr q => by simp [frame]

/-- **Slot edges are component edges.** -/
theorem slot_edges {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    ∀ e ∈ (toGT R hr0 hpar L N).edges, mP (frame p eL eR) e ∈ (toGC R hr0 hpar L c).edges := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    intro e he
    have hc : (toGC R hr0 hpar L (.node s P d ch)).c j = toGT R hr0 hpar L (ch j) := by
      simp only [toGC, ne_eq, hj, not_false_eq_true, if_true]
    have fr : frame [j] (.inr []) (.inr []) = mE j (.inr []) (.inr []) := by
      funext x; rcases x with (_|_)|q <;> rfl
    rw [fr]
    rw [← hc] at he
    simp only [GC.edges, List.mem_append, List.mem_map]
    fin_cases j
    · exact .inl (.inl ⟨e, he, rfl⟩)
    · exact .inl (.inr ⟨e, he, rfl⟩)
    · exact .inr ⟨e, he, rfl⟩
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    obtain ⟨E0, -, -⟩ := toGT_left R hr0 hpar (L := L) (P := P) (ch := ch) hrs 0 0
    intro e he
    have := ih _ (E0 e he)
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr p else eL) := by
      split_ifs <;> simp [frame]
    have key : ∀ x, frame (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0])) eL
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr p else eL) x =
        frame p eL eR (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) (.inl false)
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false) x) := by
      intro x; rw [frame_frame, hB]; rfl
    simp only [mP] at this ⊢
    rw [key, key]; exact this
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    obtain ⟨E2, -, -⟩ := toGT_right R hr0 hpar (L := L) (P := P) (ch := ch) hrs 0 0
    intro e he
    have := ih _ (E2 e he)
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr p else eR) := by
      split_ifs <;> simp [frame]
    have key : ∀ x, frame (p ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]))
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr p else eR) eR x =
        frame p eL eR (frame (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2])
          (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) (.inl true) x) := by
      intro x; rw [frame_frame, hB]; rfl
    simp only [mP] at this ⊢
    rw [key, key]; exact this
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    subst hN
    obtain ⟨E1, -, -⟩ := toGT_top R hr0 hpar (L := L) (P := P) (ch := ch) hrs hreal hnf hc 0 0
    intro e he
    have := ih _ (E1 e he)
    have key : ∀ x, frame (p ++ [1]) (.inr p) (.inr p) x = frame p eL eR (mE 1 (.inr []) (.inr []) x) := by
      intro x; rw [frame_mE]; simp [frame]
    simp only [mP] at this ⊢
    rw [key, key]; exact this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

theorem pick_spec {L : V → ℕ} {m : ℕ} {ch : Fin 3 → DTree G} {k : Fin 4}
    (h : ∃ j, ctype L m (ch j) = k) : ctype L m (ch (pick L m ch k)) = k := by
  unfold pick
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · obtain ⟨j, hj⟩ := h
    fin_cases j
    · exact absurd hj h0
    · exact absurd hj h1
    · exact hj

theorem cyc_up (lv : Fin 3 → ℕ) (m : ℕ) (hr : ∀ k, lv k = m ∨ lv k = m + 1)
    (lo : ∃ k, lv k = m) (hi : ∃ k, lv k = m + 1) : ∃ k, lv k = m ∧ lv (k + 1) = m + 1 := by
  rcases hr 0 with a|a <;> rcases hr 1 with b|b <;> rcases hr 2 with c|c
  · exfalso; obtain ⟨k, hk⟩ := hi; fin_cases k <;> simp_all
  · exact ⟨1, b, c⟩
  · exact ⟨0, a, b⟩
  · exact ⟨0, a, b⟩
  · exact ⟨2, c, a⟩
  · exact ⟨1, b, c⟩
  · exact ⟨2, c, a⟩
  · exfalso; obtain ⟨k, hk⟩ := lo; fin_cases k <;> simp_all

theorem cyc_down (lv : Fin 3 → ℕ) (m : ℕ) (hr : ∀ k, lv k = m ∨ lv k = m + 1)
    (lo : ∃ k, lv k = m) (hi : ∃ k, lv k = m + 1) : ∃ k, lv k = m + 1 ∧ lv (k + 1) = m := by
  rcases hr 0 with a|a <;> rcases hr 1 with b|b <;> rcases hr 2 with c|c
  · exfalso; obtain ⟨k, hk⟩ := hi; fin_cases k <;> simp_all
  · exact ⟨2, c, a⟩
  · exact ⟨1, b, c⟩
  · exact ⟨2, c, a⟩
  · exact ⟨0, a, b⟩
  · exact ⟨0, a, b⟩
  · exact ⟨1, b, c⟩
  · exfalso; obtain ⟨k, hk⟩ := lo; fin_cases k <;> simp_all

/-- `x` is a vertex of the tripod of the node `N`. -/
def OnTri (N : DTree G) (x : V) : Prop :=
  ∃ (s : G.Dart → F2) (P : Fin 3 → List G.Dart) (d : G.Dart) (ch : Fin 3 → DTree G)
    (hrs : ¬ Interior s r) (i : Fin 3), N = .node s P d ch ∧ OnPath hr0 hpar hrs (corner R d i) x

/-- The tripod of `x` lies at the address `e` of the component rooted at `c`. -/
def AtE (L : V → ℕ) (t₀ c : DTree G) (x : V) (e : E3) : Prop :=
  (OnTri R hr0 hpar c x ∧ e = .inr [] ∧ t₀.Sub c ∧ ∀ y ∈ c.bdry, L y.fst = minLev L c) ∨
    ∃ N p eL eR iL iR, SlotRel R hr0 hpar L t₀ c N p eL eR iL iR ∧ OnTri R hr0 hpar N x ∧ e = .inr p

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

theorem minLev_eq {L : V → ℕ} {N : DTree G} {m : ℕ}
    (hge : ∀ x ∈ N.bdry.map (fun e => e.fst), m ≤ L x) (hlo : ∃ x ∈ N.bdry.map (fun e => e.fst), L x = m) :
    minLev L N = m := by
  obtain ⟨x, hx, ex⟩ := hlo
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have h1 : minLev L N ≤ m := by
    rw [← ex]; exact lmin_le (List.mem_map_of_mem (f := fun e : G.Dart => L e.fst) he)
  have hne : N.bdry.map (fun e => L e.fst) ≠ [] := by simp; exact List.ne_nil_of_mem he
  obtain ⟨e', he', ee⟩ := List.mem_map.mp (lmin_mem hne)
  have h2 := hge e'.fst (List.mem_map_of_mem he')
  unfold minLev at h1 ⊢; simp only at ee h2; omega

include tri3 in
/-- The three segments of a child: two run pieces on the parent boundary and a
piece of the new tripod. -/
theorem child_segs {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r) (j : Fin 3) :
    (∀ e ∈ (ch j).seg 0, e.fst ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst)) ∧
    (∀ e ∈ (ch j).seg 1, e.fst ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst)) ∧
    (∀ e ∈ (ch j).seg 2, ∃ i, OnPath hr0 hpar hrs (corner R d i) e.fst) ∧
    (ch j).seg 0 ≠ [] ∧ (ch j).seg 1 ≠ [] := by
  obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, -, -, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, -, -, -, -, kids⟩ := step
  obtain ⟨-, -, q0, q1, q2, n0, n1, -⟩ := kids j
  have run : ∀ {Q : List G.Dart}, (∃ Rn ∈ [A, B', C], ∀ e ∈ Q, e.fst ∈ Rn.map fun d => d.fst) →
      ∀ e ∈ Q, e.fst ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) := by
    rintro Q ⟨Rn, hRn, hQ⟩ e he
    have hb : (DTree.node s P d ch).bdry = A ++ B' ++ C := eR
    rw [hb]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRn
    have := hQ e he
    simp only [List.map_append, List.mem_append]
    rcases hRn with rfl|rfl|rfl
    · exact .inl (.inl this)
    · exact .inl (.inr this)
    · exact .inr this
  exact ⟨run q0, run q1, fun e he => chord_tail_corner R hr0 hpar hrs tri3 j (q2 e he), n0, n1⟩

omit [Fintype V] in
theorem bdry_cases {N : DTree G} {x : V} (hx : x ∈ N.bdry.map (fun e => e.fst)) :
    x ∈ (N.seg 0).map (fun e => e.fst) ∨ x ∈ (N.seg 1).map (fun e => e.fst) ∨
      x ∈ (N.seg 2).map (fun e => e.fst) := by
  unfold DTree.bdry at hx; simp only [List.map_append, List.mem_append] at hx; tauto

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

theorem cyc_flat (lv : Fin 3 → ℕ) (m : ℕ) (hr : ∀ k, lv k = m ∨ lv k = m + 1)
    (lo : ∃ k, lv k = m) (hi : ∃ k, lv k = m + 1) (nf : ¬ ∃ k, lv k = m + 1 ∧ lv (k + 1) = m + 1) :
    ∃ k, lv k = m ∧ lv (k + 1) = m := by
  rcases hr 0 with a|a <;> rcases hr 1 with b|b <;> rcases hr 2 with c|c
  · exact ⟨0, a, b⟩
  · exact ⟨0, a, b⟩
  · exact ⟨2, c, a⟩
  · exact absurd ⟨1, b, c⟩ nf
  · exact ⟨1, b, c⟩
  · exact absurd ⟨2, c, a⟩ nf
  · exact absurd ⟨0, a, b⟩ nf
  · exfalso; obtain ⟨k, hk⟩ := lo; fin_cases k <;> simp_all

/-- The invariant of a slot: its least boundary level `m`, the upper boundary
vertices on the segments `iL`, `iR`, their tripods at the addresses `eL`, `eR`,
and, for distinct ends, the cyclic pattern lower, left, right of segments. -/
def SInv (L : V → ℕ) (t₀ c N : DTree G) (eL eR : E3) (iL iR : Fin 3) : Prop :=
  t₀.Sub N ∧
  (∀ x ∈ N.bdry.map (fun e => e.fst), minLev L N ≤ L x ∧ L x ≤ minLev L N + 1) ∧
  (∃ x ∈ N.bdry.map (fun e => e.fst), L x = minLev L N) ∧
  N.seg iL ≠ [] ∧ N.seg iR ≠ [] ∧
  (∀ x ∈ N.bdry.map (fun e => e.fst), L x = minLev L N + 1 →
    x ∈ (N.seg iL).map (fun e => e.fst) ∨ x ∈ (N.seg iR).map (fun e => e.fst)) ∧
  (∀ x ∈ (N.seg iL).map (fun e => e.fst), L x = minLev L N + 1 ∧ AtE R hr0 hpar L t₀ c x eL) ∧
  (∀ x ∈ (N.seg iR).map (fun e => e.fst), L x = minLev L N + 1 ∧ AtE R hr0 hpar L t₀ c x eR) ∧
  (iL ≠ iR → (∀ i, N.seg i ≠ []) ∧ ∃ ℓ : Fin 3, iL = ℓ + 1 ∧ iR = ℓ + 2 ∧
    ∀ x ∈ (N.seg ℓ).map (fun e => e.fst), L x = minLev L N) ∧
  minLev L N = minLev L c

include hdeg hG tri3 in
/-- **The slot invariant**, for root slots. -/
theorem slot_inv_root {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (j : Fin 3)
    (hsub : t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s r)
    (hroot : ∀ x ∈ (DTree.node s P d ch).bdry,
      levV R hr0 hpar t₀ x.fst = minLev (levV R hr0 hpar t₀) (.node s P d ch))
    (hj : (ch j).seg 2 ≠ []) :
    SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ (.node s P d ch) (ch j) (.inr []) (.inr []) 2 2 := by
  have gc := good_sub R hr0 hpar d_out g hsub
  obtain ⟨s0, s1, s2, n0, n1⟩ := child_segs R hr0 hpar d_out tri3 gc hrs j
  set L := levV R hr0 hpar t₀
  set mc := minLev L (.node s P d ch)
  have hroot' : ∀ x ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), L x = mc := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hroot e he
  have hb : ∀ x ∈ (ch j).bdry.map (fun e => e.fst), (L x = mc ∧
      (x ∈ ((ch j).seg 0).map (fun e => e.fst) ∨ x ∈ ((ch j).seg 1).map (fun e => e.fst))) ∨
      (L x = mc + 1 ∧ x ∈ ((ch j).seg 2).map (fun e => e.fst) ∧ ∃ i, OnPath hr0 hpar hrs (corner R d i) x) := by
    intro x hx
    rcases bdry_cases hx with h|h|h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact .inl ⟨hroot' _ (s0 e he), .inl h⟩
    · exact .inl ⟨hroot' _ (s1 e he), .inr h⟩
    · obtain ⟨i, hi⟩ := s2 e he
      exact .inr ⟨lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi, h, i, hi⟩
  have hlo : ∃ x ∈ (ch j).bdry.map (fun e => e.fst), L x = mc := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n0
    refine ⟨e.fst, ?_, hroot' _ (s0 e he)⟩
    unfold DTree.bdry; simp only [List.map_append, List.mem_append]
    exact .inl (.inl (List.mem_map_of_mem he))
  have hm : minLev L (ch j) = mc := minLev_eq (fun x hx => by
    rcases hb x hx with ⟨h, -⟩|⟨h, -⟩ <;> omega) hlo
  refine ⟨hsub.trans (.child j .refl), ?_, by rw [hm]; exact hlo, hj, hj, ?_, ?_, ?_, fun h => absurd rfl h, hm⟩
  · intro x hx; rw [hm]; rcases hb x hx with ⟨h, -⟩|⟨h, -⟩ <;> omega
  · intro x hx hl
    rw [hm] at hl
    rcases hb x hx with ⟨h, -⟩|⟨-, h, -⟩
    · omega
    · exact .inl h
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := s2 e he
    refine ⟨by rw [hm]; exact lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi, .inl ⟨?_, rfl, hsub, hroot⟩⟩
    exact ⟨s, P, d, ch, hrs, i, rfl, hi⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := s2 e he
    refine ⟨by rw [hm]; exact lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi, .inl ⟨?_, rfl, hsub, hroot⟩⟩
    exact ⟨s, P, d, ch, hrs, i, rfl, hi⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

theorem fin3_cases (a b : Fin 3) : a = b ∨ a = b + 1 ∨ a = b + 2 := by
  fin_cases a <;> fin_cases b <;> decide

include hdeg hG tri3 in
/-- Run data of a slot node: levels of runs are the two levels, both occur,
and the children's run pieces carry them. -/
theorem slot_runs {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c : DTree G} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G}
    (I : SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) eL eR iL iR) (hrs : ¬ Interior s r) :
    ∃ (κ : Fin 3 → Fin 3) (lv : Fin 3 → ℕ), Function.Surjective κ ∧
      (∀ j, segLev (levV R hr0 hpar t₀) ((ch j).seg 0) = lv (κ j)) ∧
      (∀ j, segLev (levV R hr0 hpar t₀) ((ch j).seg 1) = lv (κ j + 1)) ∧
      (∀ j, ∀ e ∈ (ch j).seg 0, levV R hr0 hpar t₀ e.fst = lv (κ j)) ∧
      (∀ j, ∀ e ∈ (ch j).seg 1, levV R hr0 hpar t₀ e.fst = lv (κ j + 1)) ∧
      (∀ k, lv k = minLev (levV R hr0 hpar t₀) (.node s P d ch) ∨
        lv k = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1) ∧
      (∃ k, lv k = minLev (levV R hr0 hpar t₀) (.node s P d ch)) ∧
      (∃ k, lv k = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1) ∧
      (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] → ∀ k, ∀ e ∈ P k, levV R hr0 hpar t₀ e.fst = lv k) ∧
      (P 0 ≠ [] → P 1 ≠ [] → P 2 ≠ [] →
        (∀ j, ∀ e ∈ (ch j).seg 0, e.fst ∈ (P (κ j)).map fun d => d.fst) ∧
        ∀ j, ∀ e ∈ (ch j).seg 1, e.fst ∈ (P (κ j + 1)).map fun d => d.fst) := by
  obtain ⟨hsub, hrange, hlo, hnL, -, -, hS2, -, -, -⟩ := I
  have gN := good_sub R hr0 hpar d_out g hsub
  have hseg := lev_seg R hr0 hpar d_out hdeg hG tri3 g h0 hsub
  obtain ⟨κ, lv, κinj, lv0, lv1, cov, ex, segk, memk⟩ := node_runs R hr0 hpar d_out tri3 gN hseg
  set L := levV R hr0 hpar t₀
  set m := minLev L (.node s P d ch)
  refine ⟨κ, lv, Finite.surjective_of_injective κinj, ?_, ?_, lv0, lv1, ?_, ?_, ?_, segk, memk⟩
  · intro j
    obtain ⟨-, -, -, n0, -⟩ := child_segs R hr0 hpar d_out tri3 gN hrs j
    obtain ⟨e, l, hl⟩ := List.exists_cons_of_ne_nil n0
    rw [hl]; exact lv0 j e (by rw [hl]; exact List.mem_cons_self)
  · intro j
    obtain ⟨-, -, -, -, n1⟩ := child_segs R hr0 hpar d_out tri3 gN hrs j
    obtain ⟨e, l, hl⟩ := List.exists_cons_of_ne_nil n1
    rw [hl]; exact lv1 j e (by rw [hl]; exact List.mem_cons_self)
  · intro k
    obtain ⟨x, hx, ex⟩ := ex k
    have := hrange x hx
    omega
  · obtain ⟨x, hx, ex⟩ := hlo
    obtain ⟨k, hk⟩ := cov x hx
    exact ⟨k, hk.symm.trans ex⟩
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnL
    have hx : e.fst ∈ ((DTree.node s P d ch).seg iL).map (fun e => e.fst) := List.mem_map_of_mem he
    have hb : e.fst ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) := by
      unfold DTree.bdry; simp only [List.map_append, List.mem_append]
      fin_cases iL
      · exact .inl (.inl hx)
      · exact .inl (.inr hx)
      · exact .inr hx
    obtain ⟨k, hk⟩ := cov _ hb
    exact ⟨k, hk.symm.trans (hS2 _ hx).1⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
/-- **The slot invariant** for left children. -/
theorem slot_inv_left {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hrel : SlotRel R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) p eL eR iL iR)
    (I : SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) eL eR iL iR) (hrs : ¬ Interior s r) :
    SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c
      (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 0)) eL
      (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 0)).seg 2 ≠ []
        then .inr p else eL) 1
      (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 0)).seg 2 ≠ []
        then 2 else 1) := by
  obtain ⟨κ, lv, κs, sl0, sl1, lv0, lv1, lvr, lo, hi, segk, memk⟩ :=
    slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
  obtain ⟨hsub, hrange, hlo, hnL, hnR, hS1, hS2, hS3, hS5, hmc⟩ := I
  have gN := good_sub R hr0 hpar d_out g hsub
  set L := levV R hr0 hpar t₀
  set m := minLev L (.node s P d ch)
  set jl := pick L m ch 0
  -- the left child exists, and is found by `pick`
  obtain ⟨k₀, a₀, b₀⟩ := cyc_up lv m lvr lo hi
  obtain ⟨j₀, hj₀⟩ := κs k₀
  have ct0 : ctype L m (ch j₀) = 0 := by
    unfold ctype; rw [sl0, sl1, hj₀, a₀, b₀]; simp
  have hp : ctype L m (ch jl) = 0 := pick_spec (L := L) (m := m) (ch := ch) ⟨j₀, ct0⟩
  have hk : lv (κ jl) = m ∧ lv (κ jl + 1) = m + 1 := by
    unfold ctype at hp; rw [sl0, sl1] at hp
    have r0 := lvr (κ jl); have r1 := lvr (κ jl + 1)
    by_cases q1 : lv (κ jl) = m <;> by_cases q2 : lv (κ jl + 1) = m <;> simp [q1, q2] at hp
    exact ⟨q1, by omega⟩
  obtain ⟨s0, s1, s2, n0, n1⟩ := child_segs R hr0 hpar d_out tri3 gN hrs jl
  -- levels on the child's boundary
  have hb : ∀ x ∈ (ch jl).bdry.map (fun e => e.fst),
      (L x = m ∧ x ∈ ((ch jl).seg 0).map (fun e => e.fst)) ∨
      (L x = m + 1 ∧ x ∈ ((ch jl).seg 1).map (fun e => e.fst)) ∨
      (L x = m + 1 ∧ x ∈ ((ch jl).seg 2).map (fun e => e.fst) ∧ ∃ i, OnPath hr0 hpar hrs (corner R d i) x) := by
    intro x hx
    rcases bdry_cases hx with h|h|h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact .inl ⟨(lv0 jl e he).trans hk.1, h⟩
    · exact .inr (.inl ⟨(lv1 jl e he).trans hk.2, h⟩)
    · obtain ⟨i, hi⟩ := s2 e he
      exact .inr (.inr ⟨lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi, h, i, hi⟩)
  have hlo' : ∃ x ∈ (ch jl).bdry.map (fun e => e.fst), L x = m := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n0
    refine ⟨e.fst, ?_, (lv0 jl e he).trans hk.1⟩
    unfold DTree.bdry; simp only [List.map_append, List.mem_append]
    exact .inl (.inl (List.mem_map_of_mem he))
  have hm : minLev L (ch jl) = m := minLev_eq (fun x hx => by
    rcases hb x hx with ⟨h, -⟩|⟨h, -⟩|⟨h, -⟩ <;> omega) hlo'
  -- orientation: the upper run piece lies on the left segment of the parent
  have orient : ∀ x ∈ ((ch jl).seg 1).map (fun e => e.fst),
      x ∈ ((DTree.node s P d ch).seg iL).map (fun e => e.fst) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    by_cases hLR : iL = iR
    · rcases hS1 _ (s1 e he) ((lv1 jl e he).trans hk.2) with q|q
      · exact q
      · rw [hLR]; exact q
    · obtain ⟨hall, ℓ, eiL, eiR, hlow⟩ := hS5 hLR
      have hall' : P 0 ≠ [] ∧ P 1 ≠ [] ∧ P 2 ≠ [] := ⟨hall 0, hall 1, hall 2⟩
      have lvseg : ∀ k, ∀ e ∈ P k, L e.fst = lv k := segk hall'.1 hall'.2.1 hall'.2.2
      have lℓ : lv ℓ = m := by
        obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (hall ℓ)
        rw [← lvseg ℓ e' he']; exact hlow _ (List.mem_map_of_mem he')
      have l1 : lv (ℓ + 1) = m + 1 := by
        obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (hall (ℓ + 1))
        rw [← lvseg _ e' he']; rw [← eiL] at he'; exact (hS2 _ (List.mem_map_of_mem he')).1
      have l2 : lv (ℓ + 2) = m + 1 := by
        obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (hall (ℓ + 2))
        rw [← lvseg _ e' he']; rw [← eiR] at he'; exact (hS3 _ (List.mem_map_of_mem he')).1
      have kℓ : κ jl = ℓ := by
        rcases fin3_cases (κ jl) ℓ with q|q|q
        · exact q
        · rw [q] at hk; omega
        · rw [q] at hk; omega
      have := (memk hall'.1 hall'.2.1 hall'.2.2).2 jl e he
      rw [kℓ, ← eiL] at this; exact this
  have hsubc : t₀.Sub (ch jl) := hsub.trans (.child jl .refl)
  have atτ : ∀ x ∈ ((ch jl).seg 2).map (fun e => e.fst), L x = m + 1 ∧ AtE R hr0 hpar L t₀ c x (.inr p) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := s2 e he
    exact ⟨lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi,
      .inr ⟨_, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, rfl, hi⟩, rfl⟩⟩
  have atL : ∀ x ∈ ((ch jl).seg 1).map (fun e => e.fst), L x = m + 1 ∧ AtE R hr0 hpar L t₀ c x eL := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ⟨(lv1 jl e he).trans hk.2, (hS2 _ (orient _ hx)).2⟩
  -- the invariant
  by_cases X : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch jl).seg 2 ≠ []
  · simp only [if_pos X]
    refine ⟨hsubc, ?_, by rw [hm]; exact hlo', n1, X.2, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hm]; rcases hb x hx with ⟨h, -⟩|⟨h, -⟩|⟨h, -⟩ <;> omega
    · intro x hx hl
      rw [hm] at hl
      rcases hb x hx with ⟨h, -⟩|⟨-, h⟩|⟨-, h, -⟩
      · omega
      · exact .inl h
      · exact .inr h
    · intro x hx; rw [hm]; exact atL x hx
    · intro x hx; rw [hm]; exact atτ x hx
    · refine ⟨fun _ => ⟨fun i => ?_, 0, rfl, rfl, ?_⟩, hm.trans hmc⟩
      · fin_cases i
        · exact n0
        · exact n1
        · exact X.2
      · intro x hx; rw [hm]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact (lv0 jl e he).trans hk.1
  · simp only [if_neg X]
    have no2 : ∀ x ∈ ((ch jl).seg 2).map (fun e => e.fst), False := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi⟩ := s2 e he
      exact X ⟨⟨i, e.fst, hi⟩, List.ne_nil_of_mem he⟩
    refine ⟨hsubc, ?_, by rw [hm]; exact hlo', n1, n1, ?_, ?_, ?_, fun h => absurd rfl h, hm.trans hmc⟩
    · intro x hx; rw [hm]; rcases hb x hx with ⟨h, -⟩|⟨h, -⟩|⟨h, -⟩ <;> omega
    · intro x hx hl
      rw [hm] at hl
      rcases hb x hx with ⟨h, -⟩|⟨-, h⟩|⟨-, h, -⟩
      · omega
      · exact .inl h
      · exact absurd (no2 x h) id
    · intro x hx; rw [hm]; exact atL x hx
    · intro x hx; rw [hm]; exact atL x hx

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
/-- **The slot invariant** for right children. -/
theorem slot_inv_right {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hrel : SlotRel R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) p eL eR iL iR)
    (I : SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) eL eR iL iR) (hrs : ¬ Interior s r) :
    SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c
      (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 2))
      (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 2)).seg 2 ≠ []
        then .inr p else eR) eR
      (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 2)).seg 2 ≠ []
        then 2 else 0) 0 := by
  obtain ⟨κ, lv, κs, sl0, sl1, lv0, lv1, lvr, lo, hi, segk, memk⟩ :=
    slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
  obtain ⟨hsub, hrange, hlo, hnL, hnR, hS1, hS2, hS3, hS5, hmc⟩ := I
  have gN := good_sub R hr0 hpar d_out g hsub
  set L := levV R hr0 hpar t₀
  set m := minLev L (.node s P d ch)
  set jr := pick L m ch 2
  obtain ⟨k₀, a₀, b₀⟩ := cyc_down lv m lvr lo hi
  obtain ⟨j₀, hj₀⟩ := κs k₀
  have ct0 : ctype L m (ch j₀) = 2 := by
    unfold ctype; rw [sl0, sl1, hj₀, a₀, b₀]; simp
  have hp : ctype L m (ch jr) = 2 := pick_spec (L := L) (m := m) (ch := ch) ⟨j₀, ct0⟩
  have hk : lv (κ jr) = m + 1 ∧ lv (κ jr + 1) = m := by
    unfold ctype at hp; rw [sl0, sl1] at hp
    have r0 := lvr (κ jr); have r1 := lvr (κ jr + 1)
    by_cases q1 : lv (κ jr) = m <;> by_cases q2 : lv (κ jr + 1) = m <;> simp [q1, q2] at hp
    exact ⟨by omega, q2⟩
  obtain ⟨s0, s1, s2, n0, n1⟩ := child_segs R hr0 hpar d_out tri3 gN hrs jr
  have hb : ∀ x ∈ (ch jr).bdry.map (fun e => e.fst),
      (L x = m + 1 ∧ x ∈ ((ch jr).seg 0).map (fun e => e.fst)) ∨
      (L x = m ∧ x ∈ ((ch jr).seg 1).map (fun e => e.fst)) ∨
      (L x = m + 1 ∧ x ∈ ((ch jr).seg 2).map (fun e => e.fst) ∧ ∃ i, OnPath hr0 hpar hrs (corner R d i) x) := by
    intro x hx
    rcases bdry_cases hx with h|h|h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact .inl ⟨(lv0 jr e he).trans hk.1, h⟩
    · exact .inr (.inl ⟨(lv1 jr e he).trans hk.2, h⟩)
    · obtain ⟨i, hi⟩ := s2 e he
      exact .inr (.inr ⟨lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi, h, i, hi⟩)
  have hlo' : ∃ x ∈ (ch jr).bdry.map (fun e => e.fst), L x = m := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n1
    refine ⟨e.fst, ?_, (lv1 jr e he).trans hk.2⟩
    unfold DTree.bdry; simp only [List.map_append, List.mem_append]
    exact .inl (.inr (List.mem_map_of_mem he))
  have hm : minLev L (ch jr) = m := minLev_eq (fun x hx => by
    rcases hb x hx with ⟨h, -⟩|⟨h, -⟩|⟨h, -⟩ <;> omega) hlo'
  have orient : ∀ x ∈ ((ch jr).seg 0).map (fun e => e.fst),
      x ∈ ((DTree.node s P d ch).seg iR).map (fun e => e.fst) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    by_cases hLR : iL = iR
    · rcases hS1 _ (s0 e he) ((lv0 jr e he).trans hk.1) with q|q
      · rw [← hLR]; exact q
      · exact q
    · obtain ⟨hall, ℓ, eiL, eiR, hlow⟩ := hS5 hLR
      have hall' : P 0 ≠ [] ∧ P 1 ≠ [] ∧ P 2 ≠ [] := ⟨hall 0, hall 1, hall 2⟩
      have lvseg : ∀ k, ∀ e ∈ P k, L e.fst = lv k := segk hall'.1 hall'.2.1 hall'.2.2
      have l1 : lv (ℓ + 1) = m + 1 := by
        obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (hall (ℓ + 1))
        rw [← lvseg _ e' he']; rw [← eiL] at he'; exact (hS2 _ (List.mem_map_of_mem he')).1
      have l2 : lv (ℓ + 2) = m + 1 := by
        obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (hall (ℓ + 2))
        rw [← lvseg _ e' he']; rw [← eiR] at he'; exact (hS3 _ (List.mem_map_of_mem he')).1
      have kℓ : κ jr = ℓ + 2 := by
        rcases fin3_cases (κ jr) ℓ with q|q|q
        · have : κ jr + 1 = ℓ + 1 := by rw [q]
          rw [this] at hk; omega
        · have : κ jr + 1 = ℓ + 2 := by rw [q]; abel
          rw [this] at hk; omega
        · exact q
      have := (memk hall'.1 hall'.2.1 hall'.2.2).1 jr e he
      rw [kℓ, ← eiR] at this; exact this
  have hsubc : t₀.Sub (ch jr) := hsub.trans (.child jr .refl)
  have atτ : ∀ x ∈ ((ch jr).seg 2).map (fun e => e.fst), L x = m + 1 ∧ AtE R hr0 hpar L t₀ c x (.inr p) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := s2 e he
    exact ⟨lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi,
      .inr ⟨_, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, rfl, hi⟩, rfl⟩⟩
  have atR : ∀ x ∈ ((ch jr).seg 0).map (fun e => e.fst), L x = m + 1 ∧ AtE R hr0 hpar L t₀ c x eR := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ⟨(lv0 jr e he).trans hk.1, (hS3 _ (orient _ hx)).2⟩
  by_cases X : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch jr).seg 2 ≠ []
  · simp only [if_pos X]
    refine ⟨hsubc, ?_, by rw [hm]; exact hlo', X.2, n0, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hm]; rcases hb x hx with ⟨h, -⟩|⟨h, -⟩|⟨h, -⟩ <;> omega
    · intro x hx hl
      rw [hm] at hl
      rcases hb x hx with ⟨-, h⟩|⟨h, -⟩|⟨-, h, -⟩
      · exact .inr h
      · omega
      · exact .inl h
    · intro x hx; rw [hm]; exact atτ x hx
    · intro x hx; rw [hm]; exact atR x hx
    · refine ⟨fun _ => ⟨fun i => ?_, 1, rfl, rfl, ?_⟩, hm.trans hmc⟩
      · fin_cases i
        · exact n0
        · exact n1
        · exact X.2
      · intro x hx; rw [hm]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact (lv1 jr e he).trans hk.2
  · simp only [if_neg X]
    have no2 : ∀ x ∈ ((ch jr).seg 2).map (fun e => e.fst), False := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi⟩ := s2 e he
      exact X ⟨⟨i, e.fst, hi⟩, List.ne_nil_of_mem he⟩
    refine ⟨hsubc, ?_, by rw [hm]; exact hlo', n0, n0, ?_, ?_, ?_, fun h => absurd rfl h, hm.trans hmc⟩
    · intro x hx; rw [hm]; rcases hb x hx with ⟨h, -⟩|⟨h, -⟩|⟨h, -⟩ <;> omega
    · intro x hx hl
      rw [hm] at hl
      rcases hb x hx with ⟨-, h⟩|⟨h, -⟩|⟨-, h, -⟩
      · exact .inl h
      · omega
      · exact absurd (no2 x h) id
    · intro x hx; rw [hm]; exact atR x hx
    · intro x hx; rw [hm]; exact atR x hx

include hdeg hG tri3 in
/-- **The slot invariant** for top children. -/
theorem slot_inv_top {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hrel : SlotRel R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) p eL eR iL iR)
    (I : SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) eL eR iL iR) (hrs : ¬ Interior s r)
    (hnf : ¬ ∃ j, ctype (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) (ch j) = 3)
    (hc : (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 1)).seg 2 ≠ []) :
    SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c
      (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 1))
      (.inr p) (.inr p) 2 2 := by
  obtain ⟨κ, lv, κs, sl0, sl1, lv0, lv1, lvr, lo, hi, -, -⟩ :=
    slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
  obtain ⟨hsub, -, -, -, -, -, -, -, -, hmc⟩ := I
  have gN := good_sub R hr0 hpar d_out g hsub
  set L := levV R hr0 hpar t₀
  set m := minLev L (.node s P d ch)
  set jt := pick L m ch 1
  have nf : ¬ ∃ k, lv k = m + 1 ∧ lv (k + 1) = m + 1 := by
    rintro ⟨k, a, b⟩
    obtain ⟨j, hj⟩ := κs k
    apply hnf
    refine ⟨j, ?_⟩
    unfold ctype; rw [sl0, sl1, hj, a, b]; simp
  obtain ⟨k₀, a₀, b₀⟩ := cyc_flat lv m lvr lo hi nf
  obtain ⟨j₀, hj₀⟩ := κs k₀
  have ct0 : ctype L m (ch j₀) = 1 := by
    unfold ctype; rw [sl0, sl1, hj₀, a₀, b₀]; simp
  have hp : ctype L m (ch jt) = 1 := pick_spec (L := L) (m := m) (ch := ch) ⟨j₀, ct0⟩
  have hk : lv (κ jt) = m ∧ lv (κ jt + 1) = m := by
    unfold ctype at hp; rw [sl0, sl1] at hp
    by_cases q1 : lv (κ jt) = m <;> by_cases q2 : lv (κ jt + 1) = m <;> simp [q1, q2] at hp
    exact ⟨q1, q2⟩
  obtain ⟨s0, s1, s2, n0, n1⟩ := child_segs R hr0 hpar d_out tri3 gN hrs jt
  have hb : ∀ x ∈ (ch jt).bdry.map (fun e => e.fst),
      (L x = m ∧ (x ∈ ((ch jt).seg 0).map (fun e => e.fst) ∨ x ∈ ((ch jt).seg 1).map (fun e => e.fst))) ∨
      (L x = m + 1 ∧ x ∈ ((ch jt).seg 2).map (fun e => e.fst) ∧ ∃ i, OnPath hr0 hpar hrs (corner R d i) x) := by
    intro x hx
    rcases bdry_cases hx with h|h|h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact .inl ⟨(lv0 jt e he).trans hk.1, .inl h⟩
    · exact .inl ⟨(lv1 jt e he).trans hk.2, .inr h⟩
    · obtain ⟨i, hi⟩ := s2 e he
      exact .inr ⟨lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi, h, i, hi⟩
  have hlo' : ∃ x ∈ (ch jt).bdry.map (fun e => e.fst), L x = m := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n0
    refine ⟨e.fst, ?_, (lv0 jt e he).trans hk.1⟩
    unfold DTree.bdry; simp only [List.map_append, List.mem_append]
    exact .inl (.inl (List.mem_map_of_mem he))
  have hm : minLev L (ch jt) = m := minLev_eq (fun x hx => by
    rcases hb x hx with ⟨h, -⟩|⟨h, -⟩ <;> omega) hlo'
  have atτ : ∀ x ∈ ((ch jt).seg 2).map (fun e => e.fst),
      L x = minLev L (ch jt) + 1 ∧ AtE R hr0 hpar L t₀ c x (.inr p) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := s2 e he
    exact ⟨by rw [hm]; exact lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi,
      .inr ⟨_, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, rfl, hi⟩, rfl⟩⟩
  refine ⟨hsub.trans (.child jt .refl), ?_, by rw [hm]; exact hlo', hc, hc, ?_, atτ, atτ,
    fun h => absurd rfl h, hm.trans hmc⟩
  · intro x hx; rw [hm]; rcases hb x hx with ⟨h, -⟩|⟨h, -⟩ <;> omega
  · intro x hx hl
    rw [hm] at hl
    rcases hb x hx with ⟨h, -⟩|⟨-, h, -⟩
    · omega
    · exact .inl h

include hdeg hG tri3 in
/-- **The slot invariant.** -/
theorem slot_inv {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar (levV R hr0 hpar t₀) t₀ c N p eL eR iL iR) :
    SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c N eL eR iL iR := by
  induction h with
  | root j hsub hrs hroot hj => exact slot_inv_root R hr0 hpar d_out hdeg hG tri3 g j hsub hrs hroot hj
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN; exact slot_inv_left R hr0 hpar d_out hdeg hG tri3 g h0 h ih hrs
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN; exact slot_inv_right R hr0 hpar d_out hdeg hG tri3 g h0 h ih hrs
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    subst hN; exact slot_inv_top R hr0 hpar d_out hdeg hG tri3 g h0 h ih hrs hnf hc

end Q33.PhaseC

namespace Q33.PhaseC

theorem cyc_unique (lv : Fin 3 → ℕ) {a b : ℕ} (hab : a ≠ b) {k k' : Fin 3}
    (h : lv k = a ∧ lv (k + 1) = b) (h' : lv k' = a ∧ lv (k' + 1) = b) : k = k' := by
  rcases fin3_cases k' k with q|q|q
  · exact q.symm
  · exfalso; subst q; have := h'.1; rw [h.2] at this; exact hab this.symm
  · exfalso; subst q
    have e : k + 2 + 1 = k := by
      have : (2 : Fin 3) + 1 = 0 := rfl
      rw [add_assoc, this, add_zero]
    have := h'.2; rw [e, h.1] at this; exact hab this

theorem cyc_not_both (lv : Fin 3 → ℕ) (m : ℕ) (hr : ∀ k, lv k = m ∨ lv k = m + 1)
    (h1 : ∃ k, lv k = m ∧ lv (k + 1) = m) (h2 : ∃ k, lv k = m + 1 ∧ lv (k + 1) = m + 1) : False := by
  obtain ⟨k, a, b⟩ := h1
  obtain ⟨k', c, e⟩ := h2
  rcases fin3_cases k' k with q|q|q <;> subst q
  · omega
  · omega
  · have e2 : k + 2 + 1 = k := by
      have : (2 : Fin 3) + 1 = 0 := rfl
      rw [add_assoc, this, add_zero]
    rw [e2] at e; omega

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

theorem cyc_unique_flat (lv : Fin 3 → ℕ) (m : ℕ) (hi : ∃ k, lv k ≠ m) {k k' : Fin 3}
    (h : lv k = m ∧ lv (k + 1) = m) (h' : lv k' = m ∧ lv (k' + 1) = m) : k = k' := by
  obtain ⟨k₂, hk₂⟩ := hi
  have e2 : k + 2 + 1 = k := by
    have : (2 : Fin 3) + 1 = 0 := rfl
    rw [add_assoc, this, add_zero]
  have e1 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
  rcases fin3_cases k' k with q|q|q
  · exact q.symm
  · exfalso; subst q
    rw [e1] at h'
    rcases fin3_cases k₂ k with q'|q'|q' <;> subst q' <;> simp_all
  · exfalso; subst q
    rw [e2] at h'
    rcases fin3_cases k₂ k with q'|q'|q' <;> subst q' <;> simp_all

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

/-- A region all of whose boundary vertices lie on one level. -/
def RootT (L : V → ℕ) (N : DTree G) : Prop := ∀ x ∈ N.bdry.map (fun e => e.fst), L x = minLev L N

theorem rootT_of {L : V → ℕ} {N : DTree G} {m : ℕ} (hne : N.bdry ≠ [])
    (h : ∀ x ∈ N.bdry.map (fun e => e.fst), L x = m) : RootT L N := by
  have hm : minLev L N = m := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact minLev_eq (fun x hx => (h x hx).ge) ⟨e.fst, List.mem_map_of_mem he, h _ (List.mem_map_of_mem he)⟩
  intro x hx; rw [hm]; exact h x hx

include hdeg hG tri3 in
/-- **Every region is root-type or a slot.** -/
theorem classify {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) (hr : RootT (levV R hr0 hpar t₀) t₀) {N : DTree G}
    (h : t₀.Sub N) : RootT (levV R hr0 hpar t₀) N ∨
      ∃ c p eL eR iL iR, SlotRel R hr0 hpar (levV R hr0 hpar t₀) t₀ c N p eL eR iL iR := by
  set L := levV R hr0 hpar t₀
  induction h with
  | refl => exact .inl hr
  | @child s P d ch j h ih =>
    have gN := good_sub R hr0 hpar d_out g h
    obtain ⟨hrs, -⟩ := gN.2.2.1
    obtain ⟨s0, s1, s2, n0, n1⟩ := child_segs R hr0 hpar d_out tri3 gN hrs j
    have hne : (ch j).bdry ≠ [] := by
      unfold DTree.bdry; intro e; simp at e; exact n0 e.1
    set m := minLev L (.node s P d ch)
    have lev2 : ∀ x ∈ ((ch j).seg 2).map (fun e => e.fst), L x = m + 1 := by
      intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; obtain ⟨i, hi⟩ := s2 e he
      exact lev_tri R hr0 hpar d_out hdeg hG tri3 g h hrs hi
    rcases ih with hN|⟨c, p, eL, eR, iL, iR, hrel⟩
    · by_cases hs2 : (ch j).seg 2 ≠ []
      · exact .inr ⟨_, [j], .inr [], .inr [], 2, 2,
          .root j h hrs (fun x hx => hN x.fst (List.mem_map_of_mem hx)) hs2⟩
      · left
        push_neg at hs2
        apply rootT_of hne (m := m)
        intro x hx
        rcases bdry_cases hx with q|q|q <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp q
        · exact hN _ (s0 e he)
        · exact hN _ (s1 e he)
        · rw [hs2] at he; simp at he
    · have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 hrel
      obtain ⟨κ, lv, κs, sl0, sl1, lv0, lv1, lvr', lo', hi', -, -⟩ :=
        slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
      have lvr : ∀ k, lv k = m ∨ lv k = m + 1 := lvr'
      have lo : ∃ k, lv k = m := lo'
      have hi : ∃ k, lv k = m + 1 := hi'
      have κi : Function.Injective κ := Finite.injective_iff_surjective.mpr κs
      have hne' : ∃ k, lv k ≠ m := by obtain ⟨k, hk⟩ := hi; exact ⟨k, by omega⟩
      have ct : ∀ j', (ctype L m (ch j') = 0 ↔ lv (κ j') = m ∧ lv (κ j' + 1) = m + 1) ∧
          (ctype L m (ch j') = 1 ↔ lv (κ j') = m ∧ lv (κ j' + 1) = m) ∧
          (ctype L m (ch j') = 2 ↔ lv (κ j') = m + 1 ∧ lv (κ j' + 1) = m) ∧
          (ctype L m (ch j') = 3 ↔ lv (κ j') = m + 1 ∧ lv (κ j' + 1) = m + 1) := by
        intro j'
        have r0 := lvr (κ j'); have r1 := lvr (κ j' + 1)
        unfold ctype; rw [sl0, sl1]
        rcases r0 with q0|q0 <;> rcases r1 with q1|q1 <;> simp [q0, q1]
      obtain ⟨c0, c1, c2, c3⟩ := ct j
      -- the levels on the child's boundary
      have bv : ∀ x ∈ (ch j).bdry.map (fun e => e.fst), (L x = lv (κ j) ∧ x ∈ ((ch j).seg 0).map (fun e => e.fst)) ∨
          (L x = lv (κ j + 1) ∧ x ∈ ((ch j).seg 1).map (fun e => e.fst)) ∨
          (L x = m + 1 ∧ x ∈ ((ch j).seg 2).map (fun e => e.fst)) := by
        intro x hx
        rcases bdry_cases hx with q|q|q
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp q; exact .inl ⟨lv0 j e he, q⟩
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp q; exact .inr (.inl ⟨lv1 j e he, q⟩)
        · exact .inr (.inr ⟨lev2 x q, q⟩)
      have r0 := lvr (κ j); have r1 := lvr (κ j + 1)
      rcases r0 with q0|q0 <;> rcases r1 with q1|q1
      · -- top type
        by_cases X : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch j).seg 2 ≠ []
        · have hj1 : ctype L m (ch j) = 1 := c1.mpr ⟨q0, q1⟩
          have hp : ctype L m (ch (pick L m ch 1)) = 1 := pick_spec ⟨j, hj1⟩
          have ej : pick L m ch 1 = j := κi (cyc_unique_flat lv m hne' ((ct _).2.1.mp hp) ⟨q0, q1⟩)
          have hnf : ¬ ∃ j', ctype L m (ch j') = 3 := by
            rintro ⟨j', hj'⟩
            exact cyc_not_both lv m lvr ⟨κ j, q0, q1⟩ ⟨κ j', (ct j').2.2.2.mp hj'⟩
          have := SlotRel.top (R := R) (hr0 := hr0) (hpar := hpar) hrel rfl hrs X.1 hnf (by rw [ej]; exact X.2)
          rw [ej] at this
          exact .inr ⟨_, _, _, _, _, _, this⟩
        · left
          apply rootT_of hne (m := m)
          intro x hx
          rcases bv x hx with ⟨e, -⟩|⟨e, -⟩|⟨-, q⟩
          · rw [e, q0]
          · rw [e, q1]
          · exfalso; obtain ⟨e, he, rfl⟩ := List.mem_map.mp q; obtain ⟨i, hi⟩ := s2 e he
            exact X ⟨⟨i, _, hi⟩, List.ne_nil_of_mem he⟩
      · -- left type
        have hj0 : ctype L m (ch j) = 0 := c0.mpr ⟨q0, q1⟩
        have hp : ctype L m (ch (pick L m ch 0)) = 0 := pick_spec ⟨j, hj0⟩
        have ej : pick L m ch 0 = j :=
          κi (cyc_unique lv (by omega) ((ct _).1.mp hp) ⟨q0, q1⟩)
        have := SlotRel.left (R := R) (hr0 := hr0) (hpar := hpar) hrel rfl hrs
        rw [ej] at this
        exact .inr ⟨_, _, _, _, _, _, this⟩
      · -- right type
        have hj2 : ctype L m (ch j) = 2 := c2.mpr ⟨q0, q1⟩
        have hp : ctype L m (ch (pick L m ch 2)) = 2 := pick_spec ⟨j, hj2⟩
        have ej : pick L m ch 2 = j :=
          κi (cyc_unique lv (by omega) ((ct _).2.2.1.mp hp) ⟨q0, q1⟩)
        have := SlotRel.right (R := R) (hr0 := hr0) (hpar := hpar) hrel rfl hrs
        rw [ej] at this
        exact .inr ⟨_, _, _, _, _, _, this⟩
      · -- face type
        left
        apply rootT_of hne (m := m + 1)
        intro x hx
        rcases bv x hx with ⟨e, -⟩|⟨e, -⟩|⟨e, -⟩
        · rw [e, q0]
        · rw [e, q1]
        · exact e

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

theorem toGT_real {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (hreal : ∃ i v, OnPath hr0 hpar hrs (corner R d i) v) :
    ((.inr [], .inl false) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).edges ∧
    ((.inr [], .inl true) : E3 × E3) ∈ (toGT R hr0 hpar L (.node s P d ch)).edges := by
  rw [toGT, dif_pos hrs, if_pos hreal]
  simp [GT.edges]

include hdeg hG tri3 in
/-- An edge from the tripod of a node to an upper label of its region is an edge
of the component. -/
theorem up_edge {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) (hr : RootT (levV R hr0 hpar t₀) t₀)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s r) {i : Fin 3} {x y : V}
    (hx : OnPath hr0 hpar hrs (corner R d i) x) (hy : y ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst))
    (hl : levV R hr0 hpar t₀ x = levV R hr0 hpar t₀ y) :
    ∃ c ex ey, AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c x ex ∧
      AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c y ey ∧
      (ex, ey) ∈ (toGC R hr0 hpar (levV R hr0 hpar t₀) c).edges := by
  have lx := lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hx
  rcases classify R hr0 hpar d_out hdeg hG tri3 g h0 hr hsub with hN|⟨c, p, eL, eR, iL, iR, hrel⟩
  · exfalso; have := hN y hy; omega
  · obtain ⟨-, -, -, -, -, hS1, hS2, hS3, -, -⟩ := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 hrel
    have atx : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c x (.inr p) :=
      .inr ⟨_, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, rfl, hx⟩, rfl⟩
    obtain ⟨m1, m2⟩ := toGT_real R hr0 hpar (L := levV R hr0 hpar t₀) (P := P) (ch := ch) hrs ⟨i, x, hx⟩
    have ly : levV R hr0 hpar t₀ y = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1 := by omega
    rcases hS1 y hy ly with q|q
    · refine ⟨c, .inr p, eL, atx, (hS2 y q).2, ?_⟩
      have := slot_edges R hr0 hpar hrel _ m1
      simpa [mP, frame] using this
    · refine ⟨c, .inr p, eR, atx, (hS3 y q).2, ?_⟩
      have := slot_edges R hr0 hpar hrel _ m2
      simpa [mP, frame] using this

include hdeg hG tri3 in
/-- **Level edges are component edges.** An edge between distinct labels on one
level, with an interior end, joins two tripods of one level component, and
their addresses span an edge of the component's slot layout. -/
theorem level_edge {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) (hr : RootT (levV R hr0 hpar t₀) t₀) {a b : V}
    (ha : Interior t₀.reg a) (hab : G.Adj a b) (hne : own R hr0 hpar t₀ a ≠ own R hr0 hpar t₀ b)
    (hl : levV R hr0 hpar t₀ a = levV R hr0 hpar t₀ b) :
    ∃ c ea eb, AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c a ea ∧
      AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c b eb ∧
      ((ea, eb) ∈ (toGC R hr0 hpar (levV R hr0 hpar t₀) c).edges ∨
        (eb, ea) ∈ (toGC R hr0 hpar (levV R hr0 hpar t₀) c).edges) := by
  obtain ⟨s, P, d, ch, hsub, H⟩ := edge_label R hr0 hpar d_out hdeg hG tri3 g ha hab hne
  rcases H with ⟨-, ⟨hrs, i, hx⟩, hy⟩|⟨-, ⟨hrs, i, hx⟩, hy⟩
  · obtain ⟨c, ex, ey, h1, h2, h3⟩ := up_edge R hr0 hpar d_out hdeg hG tri3 g h0 hr hsub hrs hx hy hl
    exact ⟨c, ex, ey, h1, h2, .inl h3⟩
  · obtain ⟨c, ex, ey, h1, h2, h3⟩ := up_edge R hr0 hpar d_out hdeg hG tri3 g h0 hr hsub hrs hx hy hl.symm
    exact ⟨c, ey, ex, h2, h1, .inr h3⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- The contexts of the children of a node, given its own context. -/
noncomputable def cctx (L : V → ℕ) (s : G.Dart → F2) (P : Fin 3 → List G.Dart) (d : G.Dart)
    (ch : Fin 3 → DTree G) (h : ¬ Interior s r) (ctx : Option (DTree G × List (Fin 3))) (j : Fin 3) :
    Option (DTree G × List (Fin 3)) :=
  if ∀ x ∈ (DTree.node s P d ch).bdry, L x.fst = minLev L (.node s P d ch) then
    (if (ch j).seg 2 ≠ [] then some (.node s P d ch, [j]) else none)
  else match ctx with
    | none => none
    | some (c, p) =>
      if j = pick L (minLev L (.node s P d ch)) ch 0 then some (c, p ++
        (if (∃ i v, OnPath hr0 hpar h (corner R d i) v) ∧ (ch j).seg 2 = [] then [0, 0] else [0]))
      else if j = pick L (minLev L (.node s P d ch)) ch 2 then some (c, p ++
        (if (∃ i v, OnPath hr0 hpar h (corner R d i) v) ∧ (ch j).seg 2 = [] then [2, 2] else [2]))
      else if (∃ i v, OnPath hr0 hpar h (corner R d i) v) ∧
          (¬ ∃ j', ctype L (minLev L (.node s P d ch)) (ch j') = 3) ∧
          j = pick L (minLev L (.node s P d ch)) ch 1 ∧ (ch j).seg 2 ≠ [] then some (c, p ++ [1])
      else none

/-- The place of a vertex: the root node of its level component and its address. -/
noncomputable def place (L : V → ℕ) : DTree G → Option (DTree G × List (Fin 3)) → V →
    Option (DTree G × List (Fin 3))
  | .leaf _ _, _, _ => none
  | .node s P d ch, ctx, v =>
    if h : ¬ Interior s r then
      if ∃ i, OnPath hr0 hpar h (corner R d i) v then
        (if ∀ x ∈ (DTree.node s P d ch).bdry, L x.fst = minLev L (.node s P d ch)
          then some (.node s P d ch, []) else ctx)
      else if Interior (ch 0).reg v then place L (ch 0) (cctx R hr0 hpar L s P d ch h ctx 0) v
      else if Interior (ch 1).reg v then place L (ch 1) (cctx R hr0 hpar L s P d ch h ctx 1) v
      else if Interior (ch 2).reg v then place L (ch 2) (cctx R hr0 hpar L s P d ch h ctx 2) v
      else none
    else none

variable (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG in
theorem place_child {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r)
    (ctx : Option (DTree G × List (Fin 3))) (j : Fin 3) {v : V} (hv : Interior (ch j).reg v) :
    place R hr0 hpar L (.node s P d ch) ctx v = place R hr0 hpar L (ch j) (cctx R hr0 hpar L s P d ch hrs ctx j) v := by
  have hpn : ¬ ∃ i, OnPath hr0 hpar hrs (corner R d i) v := fun h =>
    path_not_child R hr0 hpar d_out hdeg hG g hrs j v h hv
  obtain ⟨d01, d02, d12⟩ := child_disj R hr0 hpar d_out hdeg g v
  fin_cases j
  · have h0 : Interior (ch 0).reg v := hv
    simp only [place, dif_pos hrs, if_neg hpn, if_pos h0]; rfl
  · have h1 : Interior (ch 1).reg v := hv
    have h0 : ¬ Interior (ch 0).reg v := fun h0 => d01 ⟨h0, h1⟩
    simp only [place, dif_pos hrs, if_neg hpn, if_neg h0, if_pos h1]; rfl
  · have h2 : Interior (ch 2).reg v := hv
    have h0 : ¬ Interior (ch 0).reg v := fun h0 => d02 ⟨h0, h2⟩
    have h1 : ¬ Interior (ch 1).reg v := fun h1 => d12 ⟨h1, h2⟩
    simp only [place, dif_pos hrs, if_neg hpn, if_neg h0, if_neg h1, if_pos h2]; rfl

include hdeg hG in
/-- Places are computed in any subtree, for some context. -/
theorem place_sub {L : V → ℕ} {t₀ N : DTree G} (g : Good R hr0 hpar d_out t₀) (h : t₀.Sub N) :
    ∃ ctx, ∀ v, Interior N.reg v → place R hr0 hpar L t₀ none v = place R hr0 hpar L N ctx v := by
  induction h with
  | refl => exact ⟨none, fun _ _ => rfl⟩
  | @child s P d ch j h ih =>
    obtain ⟨ctx, hc⟩ := ih
    have gn := good_sub R hr0 hpar d_out g h
    obtain ⟨hrs, -⟩ := gn.2.2.1
    refine ⟨cctx R hr0 hpar L s P d ch hrs ctx j, fun v hv => ?_⟩
    have hv' : Interior (DTree.node s P d ch).reg v :=
      fun e he => child_reg_sub R hr0 hpar d_out gn j e (hv e he)
    rw [hc v hv']
    exact place_child R hr0 hpar d_out hdeg hG gn hrs ctx j hv

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
/-- In a slot, `pick` finds a left and a right child, and slots are not root-type. -/
theorem slot_types {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c : DTree G} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G}
    (I : SInv R hr0 hpar (levV R hr0 hpar t₀) t₀ c (.node s P d ch) eL eR iL iR) (hrs : ¬ Interior s r) :
    ctype (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch))
        (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 0)) = 0 ∧
    ctype (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch))
        (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 2)) = 2 ∧
    ¬ ∀ x ∈ (DTree.node s P d ch).bdry, levV R hr0 hpar t₀ x.fst =
      minLev (levV R hr0 hpar t₀) (.node s P d ch) := by
  obtain ⟨κ, lv, κs, sl0, sl1, -, -, lvr', lo', hi', -, -⟩ :=
    slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
  obtain ⟨-, -, -, hnL, -, -, hS2, -, -, -⟩ := I
  set L := levV R hr0 hpar t₀
  set m := minLev L (.node s P d ch)
  have lvr : ∀ k, lv k = m ∨ lv k = m + 1 := lvr'
  have lo : ∃ k, lv k = m := lo'
  have hi : ∃ k, lv k = m + 1 := hi'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k₀, a₀, b₀⟩ := cyc_up lv m lvr lo hi
    obtain ⟨j₀, hj₀⟩ := κs k₀
    exact pick_spec ⟨j₀, by unfold ctype; rw [sl0, sl1, hj₀, a₀, b₀]; simp⟩
  · obtain ⟨k₀, a₀, b₀⟩ := cyc_down lv m lvr lo hi
    obtain ⟨j₀, hj₀⟩ := κs k₀
    exact pick_spec ⟨j₀, by unfold ctype; rw [sl0, sl1, hj₀, a₀, b₀]; simp⟩
  · intro hroot
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnL
    have h1 := (hS2 e.fst (List.mem_map_of_mem he)).1
    have h2 := hroot e (by
      unfold DTree.bdry DTree.seg; simp only [List.mem_append]
      fin_cases iL
      · exact .inl (.inl he)
      · exact .inl (.inr he)
      · exact .inr he)
    omega

include hdeg hG tri3 in
/-- **Places of slots.** Inside a slot at address `p` of the component rooted
at `c`, places are computed with the context `(c, p)`. -/
theorem place_slot {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar (levV R hr0 hpar t₀) t₀ c N p eL eR iL iR) :
    ∀ v, Interior N.reg v → place R hr0 hpar (levV R hr0 hpar t₀) t₀ none v =
      place R hr0 hpar (levV R hr0 hpar t₀) N (some (c, p)) v := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    intro v hv
    have gc := good_sub R hr0 hpar d_out g hsub
    obtain ⟨ctx, hc⟩ := place_sub R hr0 hpar d_out hdeg hG (L := levV R hr0 hpar t₀) g hsub
    have hv' : Interior (DTree.node s P d ch).reg v :=
      fun e he => child_reg_sub R hr0 hpar d_out gc j e (hv e he)
    rw [hc v hv', place_child R hr0 hpar d_out hdeg hG gc hrs ctx j hv]
    congr 1
    unfold cctx; rw [if_pos hroot, if_pos hj]
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    intro v hv
    have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 h
    have gN := good_sub R hr0 hpar d_out g I.1
    obtain ⟨-, -, nr⟩ := slot_types R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
    have hv' : Interior (DTree.node s P d ch).reg v :=
      fun e he => child_reg_sub R hr0 hpar d_out gN _ e (hv e he)
    rw [ih v hv', place_child R hr0 hpar d_out hdeg hG gN hrs _ _ hv]
    congr 1
    unfold cctx; rw [if_neg nr]; simp
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    intro v hv
    have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 h
    have gN := good_sub R hr0 hpar d_out g I.1
    obtain ⟨t0, t2, nr⟩ := slot_types R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
    have hv' : Interior (DTree.node s P d ch).reg v :=
      fun e he => child_reg_sub R hr0 hpar d_out gN _ e (hv e he)
    rw [ih v hv', place_child R hr0 hpar d_out hdeg hG gN hrs _ _ hv]
    congr 1
    have ne : pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 2 ≠
        pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 0 := by
      intro e; rw [e] at t2; rw [t2] at t0; exact absurd t0 (by decide)
    unfold cctx; rw [if_neg nr]; simp [ne]
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    subst hN
    intro v hv
    have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 h
    have gN := good_sub R hr0 hpar d_out g I.1
    obtain ⟨t0, t2, nr⟩ := slot_types R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
    have hv' : Interior (DTree.node s P d ch).reg v :=
      fun e he => child_reg_sub R hr0 hpar d_out gN _ e (hv e he)
    rw [ih v hv', place_child R hr0 hpar d_out hdeg hG gN hrs _ _ hv]
    congr 1
    -- the top child is neither the left nor the right child
    have hnf' := hnf
    have t1 : ctype (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch))
        (ch (pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 1)) = 1 := by
      obtain ⟨κ, lv, κs, sl0, sl1, -, -, lvr', lo', hi', -, -⟩ :=
        slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
      have nf : ¬ ∃ k, lv k = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1 ∧
          lv (k + 1) = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1 := by
        rintro ⟨k, a, b⟩
        obtain ⟨j, hj⟩ := κs k
        exact hnf ⟨j, by unfold ctype; rw [sl0, sl1, hj, a, b]; simp⟩
      obtain ⟨k₀, a₀, b₀⟩ := cyc_flat lv _ lvr' lo' hi' nf
      obtain ⟨j₀, hj₀⟩ := κs k₀
      exact pick_spec ⟨j₀, by unfold ctype; rw [sl0, sl1, hj₀, a₀, b₀]; simp⟩
    have ne0 : pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 1 ≠
        pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 0 := by
      intro e; rw [e] at t1; rw [t1] at t0; exact absurd t0 (by decide)
    have ne2 : pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 1 ≠
        pick (levV R hr0 hpar t₀) (minLev (levV R hr0 hpar t₀) (.node s P d ch)) ch 2 := by
      intro e; rw [e] at t1; rw [t1] at t2; exact absurd t2 (by decide)
    unfold cctx; rw [if_neg nr]; simp [ne0, ne2, hreal, hnf', hc]

include hdeg hG tri3 in
/-- **Places are addresses.** -/
theorem atE_place {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) {c : DTree G} {x : V} {e : E3}
    (h : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c x e) :
    ∃ q, e = .inr q ∧ place R hr0 hpar (levV R hr0 hpar t₀) t₀ none x = some (c, q) := by
  rcases h with ⟨⟨s, P, d, ch, hrs, i, rfl, hx⟩, rfl, hsub, hroot⟩|⟨N, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, rfl, hx⟩, rfl⟩
  · refine ⟨[], rfl, ?_⟩
    obtain ⟨ctx, hc⟩ := place_sub R hr0 hpar d_out hdeg hG (L := levV R hr0 hpar t₀) g hsub
    rw [hc x (onPath_interior hr0 hpar hrs hx)]
    simp only [place, dif_pos hrs, if_pos (⟨i, hx⟩ : ∃ i, OnPath hr0 hpar hrs (corner R d i) x), if_pos hroot]
  · refine ⟨p, rfl, ?_⟩
    have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 hrel
    obtain ⟨-, -, nr⟩ := slot_types R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
    rw [place_slot R hr0 hpar d_out hdeg hG tri3 g h0 hrel x (onPath_interior hr0 hpar hrs hx)]
    simp only [place, dif_pos hrs, if_pos (⟨i, hx⟩ : ∃ i, OnPath hr0 hpar hrs (corner R d i) x), if_neg nr]

include hdeg hG tri3 in
/-- Addresses are functional. -/
theorem atE_unique {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) {c c' : DTree G} {x : V} {e e' : E3}
    (h : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c x e) (h' : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c' x e') :
    c = c' ∧ e = e' := by
  obtain ⟨q, rfl, hq⟩ := atE_place R hr0 hpar d_out hdeg hG tri3 g h0 h
  obtain ⟨q', rfl, hq'⟩ := atE_place R hr0 hpar d_out hdeg hG tri3 g h0 h'
  rw [hq] at hq'
  cases hq'
  exact ⟨rfl, rfl⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- Heights and owner faces of a node's slot tree in terms of its children. -/
theorem toGT_aug {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (a b : ℕ) :
    (toGT R hr0 hpar L (.node s P d ch)).aug.hgt a b [] = apex a b := by
  by_cases hreal : ∃ i v, OnPath hr0 hpar hrs (corner R d i) v
  · rw [toGT, dif_pos hrs, if_pos hreal]; rfl
  · rw [toGT, dif_pos hrs, if_neg hreal]; rfl

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

theorem frame_left (p : List (Fin 3)) (eL eR : E3) (X : Prop) [Decidable X] :
    ∀ x, frame (p ++ [0]) eL (if X then .inr p else eL) x =
      frame p eL eR (mE 0 (.inl false) (if X then .inr [] else .inl false) x) := by
  intro x
  rw [frame_mE]
  have hB : frame p eL eR (if X then .inr [] else .inl false) = (if X then .inr p else eL) := by
    split_ifs <;> simp [frame]
  rw [hB]; rfl

theorem frame_right (p : List (Fin 3)) (eL eR : E3) (X : Prop) [Decidable X] :
    ∀ x, frame (p ++ [2]) (if X then .inr p else eR) eR x =
      frame p eL eR (mE 2 (if X then .inr [] else .inl true) (.inl true) x) := by
  intro x
  rw [frame_mE]
  have hB : frame p eL eR (if X then .inr [] else .inl true) = (if X then .inr p else eR) := by
    split_ifs <;> simp [frame]
  rw [hB]; rfl

theorem frame_top (p : List (Fin 3)) (eL eR : E3) :
    ∀ x, frame (p ++ [1]) (.inr p) (.inr p) x = frame p eL eR (mE 1 (.inr []) (.inr []) x) := by
  intro x; rw [frame_mE]; simp [frame]

/-- **Heights of slots** in the augmented component. -/
theorem slot_hgt {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    ∀ q, (toGC R hr0 hpar L c).aug.H (.inr (p ++ q)) =
      (toGT R hr0 hpar L N).aug.hgt ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) q := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    intro q
    have hc : (toGC R hr0 hpar L (.node s P d ch)).c j = toGT R hr0 hpar L (ch j) := by
      simp only [toGC, ne_eq, hj, not_false_eq_true, if_true]
    show ((toGC R hr0 hpar L (.node s P d ch)).c j).aug.hgt 0 0 q = _
    rw [hc]; rfl
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    obtain ⟨-, a1, -⟩ := toGT_left R hr0 hpar (L := L) (P := P) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) = apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := ih []; rw [List.append_nil] at this; rw [this, a0]
    intro q
    rw [List.append_assoc, ih _, a1 q]
    congr 1
    split_ifs <;> simp [hp]
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    obtain ⟨-, a2, -⟩ := toGT_right R hr0 hpar (L := L) (P := P) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) = apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := ih []; rw [List.append_nil] at this; rw [this, a0]
    intro q
    rw [List.append_assoc, ih _, a2 q]
    congr 1
    split_ifs <;> simp [hp]
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    obtain ⟨-, a3, -⟩ := toGT_top R hr0 hpar (L := L) (P := P) (ch := ch) hrs hreal hnf hc ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) = apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := ih []; rw [List.append_nil] at this; rw [this, a0]
    intro q
    rw [List.append_assoc, List.singleton_append, ih (1 :: q), a3 q, hp]

/-- **Owner faces of slots** are owner faces of the component. -/
theorem slot_faces {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    ∀ f ∈ (toGT R hr0 hpar L N).ofaces ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR),
      (mF (frame p eL eR) f.1, f.2) ∈ (toGC R hr0 hpar L c).ofaces := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    intro f hf
    have hc : (toGC R hr0 hpar L (.node s P d ch)).c j = toGT R hr0 hpar L (ch j) := by
      simp only [toGC, ne_eq, hj, not_false_eq_true, if_true]
    have fr : frame [j] (.inr []) (.inr []) = mE j (.inr []) (.inr []) := by
      funext x; rcases x with (_|_)|q <;> rfl
    rw [fr]
    change f ∈ (toGT R hr0 hpar L (ch j)).ofaces 0 0 at hf
    rw [← hc] at hf
    simp only [GC.ofaces, List.mem_append, List.mem_map]
    fin_cases j
    · exact .inl (.inl ⟨f, hf, rfl⟩)
    · exact .inl (.inr ⟨f, hf, rfl⟩)
    · exact .inr ⟨f, hf, rfl⟩
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) = apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := slot_hgt R hr0 hpar h []; rw [List.append_nil] at this; rw [this, a0]
    obtain ⟨-, -, o0⟩ := toGT_left R hr0 hpar (L := L) (P := P) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    intro f hf
    have hf' := o0 f (by convert hf using 2; split_ifs <;> simp [hp])
    have := ih _ hf'
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr [] else .inl false) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr p else eL) := by
      split_ifs <;> simp [frame]
    convert this using 2
    simp only [mF]
    rw [frame_frame, frame_frame, frame_frame, hB]; rfl
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) = apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := slot_hgt R hr0 hpar h []; rw [List.append_nil] at this; rw [this, a0]
    obtain ⟨-, -, o2⟩ := toGT_right R hr0 hpar (L := L) (P := P) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    intro f hf
    have hf' := o2 f (by convert hf using 2; split_ifs <;> simp [hp])
    have := ih _ hf'
    have hB : frame p eL eR (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr [] else .inl true) =
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr p else eR) := by
      split_ifs <;> simp [frame]
    convert this using 2
    simp only [mF]
    rw [frame_frame, frame_frame, frame_frame, hB]; rfl
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    subst hN
    have a0 := toGT_aug R hr0 hpar (L := L) (P := P) (d := d) (ch := ch) hrs ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    have hp : (toGC R hr0 hpar L c).aug.H (.inr p) = apex ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR) := by
      have := slot_hgt R hr0 hpar h []; rw [List.append_nil] at this; rw [this, a0]
    obtain ⟨-, -, o1⟩ := toGT_top R hr0 hpar (L := L) (P := P) (ch := ch) hrs hreal hnf hc ((toGC R hr0 hpar L c).aug.H eL) ((toGC R hr0 hpar L c).aug.H eR)
    intro f hf
    have hf' := o1 f (by rw [← hp]; exact hf)
    have := ih _ hf'
    convert this using 2
    simp only [mF]
    rw [frame_top p eL eR, frame_top p eL eR, frame_top p eL eR]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- `FaceRel L t₀ D N p eL eR F`: the region `F` lies in the middle face of the
slot node `N` (at address `p` of the component rooted at `D`, outer ends at
`eL`, `eR`): it is the face child of `N`, or a child with empty chord of such a
region. -/
inductive FaceRel (L : V → ℕ) (t₀ : DTree G) :
    DTree G → DTree G → List (Fin 3) → E3 → E3 → DTree G → Prop
  | mid {D N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
      {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
      (h : SlotRel R hr0 hpar L t₀ D N p eL eR iL iR) (hN : N = .node s P d ch) (hrs : ¬ Interior s r)
      (j : Fin 3) (hj : ctype L (minLev L N) (ch j) = 3) :
      FaceRel L t₀ D N p eL eR (ch j)
  | sub {D N F : DTree G} {p : List (Fin 3)} {eL eR : E3} {s : G.Dart → F2}
      {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
      (h : FaceRel L t₀ D N p eL eR F) (hF : F = .node s P d ch) (j : Fin 3) (hj : (ch j).seg 2 = []) :
      FaceRel L t₀ D N p eL eR (ch j)

variable (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
/-- **Labels of face regions** are corners of the owner: tripods at `eL`, `eR`
or the slot node's address, all on the component's level. -/
theorem face_inv {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) {D N F : DTree G} {p : List (Fin 3)} {eL eR : E3}
    (h : FaceRel R hr0 hpar (levV R hr0 hpar t₀) t₀ D N p eL eR F) :
    t₀.Sub F ∧ F.bdry ≠ [] ∧ ∀ x ∈ F.bdry.map (fun e => e.fst),
      levV R hr0 hpar t₀ x = minLev (levV R hr0 hpar t₀) N + 1 ∧
      (AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x eL ∨ AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x eR ∨
        AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x (.inr p)) := by
  induction h with
  | @mid p eL eR iL iR s P d ch hrel hN hrs j hj =>
    subst hN
    have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 hrel
    obtain ⟨κ, lv, κs, sl0, sl1, lv0, lv1, lvr', -, -, -, -⟩ :=
      slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
    obtain ⟨hsub, -, -, -, -, hS1, hS2, hS3, -, -⟩ := I
    have gN := good_sub R hr0 hpar d_out g hsub
    obtain ⟨s0, s1, s2, n0, n1⟩ := child_segs R hr0 hpar d_out tri3 gN hrs j
    have hk : lv (κ j) = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1 ∧
        lv (κ j + 1) = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1 := by
      unfold ctype at hj; rw [sl0, sl1] at hj
      have r0 := lvr' (κ j); have r1 := lvr' (κ j + 1)
      by_cases q1 : lv (κ j) = minLev (levV R hr0 hpar t₀) (.node s P d ch) <;>
        by_cases q2 : lv (κ j + 1) = minLev (levV R hr0 hpar t₀) (.node s P d ch) <;> simp [q1, q2] at hj
      omega
    have upper : ∀ x ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst),
        levV R hr0 hpar t₀ x = minLev (levV R hr0 hpar t₀) (.node s P d ch) + 1 →
        AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x eL ∨ AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x eR := by
      intro x hx hl
      rcases hS1 x hx hl with q|q
      · exact .inl (hS2 x q).2
      · exact .inr (hS3 x q).2
    refine ⟨hsub.trans (.child j .refl), ?_, ?_⟩
    · unfold DTree.bdry; intro e; simp at e; exact n0 e.1
    · intro x hx
      rcases bdry_cases hx with q|q|q <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp q
      · have l := (lv0 j e he).trans hk.1
        exact ⟨l, (upper _ (s0 e he) l).elim .inl (fun h => .inr (.inl h))⟩
      · have l := (lv1 j e he).trans hk.2
        exact ⟨l, (upper _ (s1 e he) l).elim .inl (fun h => .inr (.inl h))⟩
      · obtain ⟨i, hi⟩ := s2 e he
        exact ⟨lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi,
          .inr (.inr (.inr ⟨_, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, rfl, hi⟩, rfl⟩))⟩
  | @sub p eL eR F s P d ch h hF j hj ih =>
    subst hF
    obtain ⟨hsub, -, hb⟩ := ih
    have gF := good_sub R hr0 hpar d_out g hsub
    obtain ⟨hrs, -⟩ := gF.2.2.1
    obtain ⟨s0, s1, -, n0, -⟩ := child_segs R hr0 hpar d_out tri3 gF hrs j
    refine ⟨hsub.trans (.child j .refl), ?_, ?_⟩
    · unfold DTree.bdry; intro e; simp at e; exact n0 e.1
    · intro x hx
      rcases bdry_cases hx with q|q|q <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp q
      · exact hb _ (s0 e he)
      · exact hb _ (s1 e he)
      · rw [hj] at he; simp at he

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

theorem slot_sub {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) : c.Sub N := by
  induction h with
  | root j => exact .child j .refl
  | left h hN hrs ih => subst hN; exact .child _ ih
  | right h hN hrs ih => subst hN; exact .child _ ih
  | top h hN hrs _ _ _ ih => subst hN; exact .child _ ih

include hdeg hG tri3 in
/-- **Low labels.** In a subtree of a region whose boundary lies at levels at
least `ℓ`, boundary vertices on level `ℓ` are boundary vertices of the region. -/
theorem low_labels {t₀ F F' : DTree G} (g : Good R hr0 hpar d_out t₀) (hF : t₀.Sub F) {ℓ : ℕ}
    (hge : ∀ x ∈ F.bdry.map (fun e => e.fst), ℓ ≤ levV R hr0 hpar t₀ x) (h : F.Sub F') :
    (∀ x ∈ F'.bdry.map (fun e => e.fst), ℓ ≤ levV R hr0 hpar t₀ x) ∧
    ∀ x ∈ F'.bdry.map (fun e => e.fst), levV R hr0 hpar t₀ x = ℓ → x ∈ F.bdry.map (fun e => e.fst) := by
  induction h with
  | refl => exact ⟨hge, fun x hx _ => hx⟩
  | @child s P d ch j h ih =>
    obtain ⟨ge, low⟩ := ih
    have hsub := hF.trans h
    have gN := good_sub R hr0 hpar d_out g hsub
    obtain ⟨hrs, -⟩ := gN.2.2.1
    have mge : ℓ ≤ minLev (levV R hr0 hpar t₀) (.node s P d ch) := by
      obtain ⟨⟨hne, -⟩, -⟩ := node_closed R hr0 hpar d_out hdeg hG gN
      have hne' : (DTree.node s P d ch).bdry.map (fun e => levV R hr0 hpar t₀ e.fst) ≠ [] := by
        intro e; apply hne; exact List.map_eq_nil_iff.mp e
      obtain ⟨e, he, ee⟩ := List.mem_map.mp (lmin_mem hne')
      unfold minLev; rw [← ee]; exact ge _ (List.mem_map_of_mem he)
    have cases := fun x (hx : x ∈ (ch j).bdry.map (fun e => e.fst)) =>
      child_bdry_cases R hr0 hpar d_out hG tri3 gN hrs j hx
    refine ⟨fun x hx => ?_, fun x hx hl => ?_⟩
    · rcases cases x hx with ⟨hb, -⟩|⟨i, hi⟩
      · exact ge x hb
      · rw [lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi]; omega
    · rcases cases x hx with ⟨hb, -⟩|⟨i, hi⟩
      · exact low x hb hl
      · exfalso; rw [lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hi] at hl; omega

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

/-- Children are smaller than their parent. -/
theorem child_size {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (j : Fin 3) : size (ch j).reg < size s := by
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, sp₃, sp₂, sp₁, tf, -⟩ := step
  have t : T₀ d = 1 := by rw [tf]; simp [ind, mem_orbit, sameFace_refl]
  obtain ⟨z₃, z₂, z₁⟩ := split_sizes hd sp₃ sp₂ sp₁ t
  fin_cases j
  · exact z₃
  · exact z₁
  · exact z₂

theorem size_sub {t N : DTree G} (g : Good R hr0 hpar d_out t) (h : t.Sub N) :
    size N.reg ≤ size t.reg := by
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact reg_sub R hr0 hpar d_out g h e he

theorem sub_inv {t N : DTree G} (h : t.Sub N) : N = t ∨ ∃ s P d ch j, t.Sub (.node s P d ch) ∧ N = ch j := by
  cases h with
  | refl => exact .inl rfl
  | @child s P d ch j h => exact .inr ⟨s, P, d, ch, j, h, rfl⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
/-- The least level of a slot is the level of its component root. -/
theorem slot_min {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀)
    {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar (levV R hr0 hpar t₀) t₀ c N p eL eR iL iR) :
    minLev (levV R hr0 hpar t₀) N = minLev (levV R hr0 hpar t₀) c :=
  (slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 h).2.2.2.2.2.2.2.2.2

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

/-- A region on the level of the component rooted at `D`, below a face region
of the slot node `N`. -/
def InFace (L : V → ℕ) (t₀ D N : DTree G) (p : List (Fin 3)) (eL eR : E3) (F' : DTree G) : Prop :=
  ∃ F, FaceRel R hr0 hpar L t₀ D N p eL eR F ∧ F.Sub F' ∧ minLev L F' = minLev L N + 1

theorem slot_root {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    t₀.Sub c ∧ (∀ x ∈ c.bdry, L x.fst = minLev L c) ∧
      ∃ s P d ch, c = .node s P d ch ∧ ¬ Interior s r := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj => exact ⟨hsub, hroot, s, P, d, ch, rfl, hrs⟩
  | left _ _ _ ih => exact ih
  | right _ _ _ ih => exact ih
  | top _ _ _ _ _ _ ih => exact ih

include hdeg hG tri3 in
theorem inface_labels {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) {D N F' : DTree G} {p : List (Fin 3)} {eL eR : E3}
    (h : InFace R hr0 hpar (levV R hr0 hpar t₀) t₀ D N p eL eR F') (hr : RootT (levV R hr0 hpar t₀) F') :
    ∀ x ∈ F'.bdry.map (fun e => e.fst), levV R hr0 hpar t₀ x = minLev (levV R hr0 hpar t₀) N + 1 ∧
      (AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x eL ∨ AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x eR ∨
        AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ D x (.inr p)) := by
  obtain ⟨F, hF, hsub, hlev⟩ := h
  obtain ⟨ht, -, hb⟩ := face_inv R hr0 hpar d_out hdeg hG tri3 g h0 hF
  obtain ⟨-, low⟩ := low_labels R hr0 hpar d_out hdeg hG tri3 g ht
    (ℓ := minLev (levV R hr0 hpar t₀) N + 1) (fun x hx => (hb x hx).1.ge) hsub
  intro x hx
  have lx : levV R hr0 hpar t₀ x = minLev (levV R hr0 hpar t₀) N + 1 := by rw [hr x hx, hlev]
  exact hb x (low x hx lx)

include hdeg hG tri3 in
/-- **Faces of root-type regions.** Every root-type region lies on level `0`, or
below a face region of the component one level down. -/
theorem root_face {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) (hr : RootT (levV R hr0 hpar t₀) t₀)
    (hm0 : minLev (levV R hr0 hpar t₀) t₀ = 0) {F' : DTree G} (hF' : t₀.Sub F')
    (hrF : RootT (levV R hr0 hpar t₀) F') :
    minLev (levV R hr0 hpar t₀) F' = 0 ∨
      ∃ D N p eL eR, InFace R hr0 hpar (levV R hr0 hpar t₀) t₀ D N p eL eR F' := by
  set L := levV R hr0 hpar t₀
  suffices key : ∀ n, ∀ F', t₀.Sub F' → size t₀.reg - size F'.reg ≤ n → RootT L F' →
      minLev L F' = 0 ∨ ∃ D N p eL eR, InFace R hr0 hpar L t₀ D N p eL eR F' from
    key _ F' hF' le_rfl hrF
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F' hF' hn hrF
  rcases sub_inv hF' with rfl|⟨s, P, d, ch, j, hN, rfl⟩
  · exact .inl hm0
  · have gN := good_sub R hr0 hpar d_out g hN
    obtain ⟨hrs, -⟩ := gN.2.2.1
    have szj : size (ch j).reg < size s := child_size R hr0 hpar d_out gN j
    have szN : size s ≤ size t₀.reg := size_sub R hr0 hpar d_out g hN
    obtain ⟨s0, s1, s2, n0, n1⟩ := child_segs R hr0 hpar d_out tri3 gN hrs j
    have hne : (ch j).bdry ≠ [] := by unfold DTree.bdry; intro e; simp at e; exact n0 e.1
    -- a vertex of each nonempty segment and its level
    obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ n0
    have b0 : e0.fst ∈ (ch j).bdry.map (fun e => e.fst) := by
      unfold DTree.bdry; simp only [List.map_append, List.mem_append]
      exact .inl (.inl (List.mem_map_of_mem he0))
    obtain ⟨e1, he1⟩ := List.exists_mem_of_ne_nil _ n1
    have b1 : e1.fst ∈ (ch j).bdry.map (fun e => e.fst) := by
      unfold DTree.bdry; simp only [List.map_append, List.mem_append]
      exact .inl (.inr (List.mem_map_of_mem he1))
    have no2 : ∀ (m : ℕ), L e0.fst = m → (∀ e ∈ (ch j).seg 2, L e.fst = m + 1) → (ch j).seg 2 = [] := by
      intro m hm h2
      by_contra hc
      obtain ⟨e2, he2⟩ := List.exists_mem_of_ne_nil _ hc
      have b2 : e2.fst ∈ (ch j).bdry.map (fun e => e.fst) := by
        unfold DTree.bdry; simp only [List.map_append, List.mem_append]
        exact .inr (List.mem_map_of_mem he2)
      have := hrF _ b2; have := hrF _ b0; have := h2 e2 he2; omega
    have lev2 : ∀ e ∈ (ch j).seg 2, L e.fst = minLev L (.node s P d ch) + 1 := by
      intro e he; obtain ⟨i, hi⟩ := s2 e he; exact lev_tri R hr0 hpar d_out hdeg hG tri3 g hN hrs hi
    rcases classify R hr0 hpar d_out hdeg hG tri3 g h0 hr hN with hNr|⟨c, p, eL, eR, iL, iR, hrel⟩
    · -- the parent is root-type
      have l0 : L e0.fst = minLev L (.node s P d ch) := hNr _ (s0 e0 he0)
      have e2 := no2 _ l0 lev2
      have hmF : minLev L (ch j) = minLev L (.node s P d ch) := (hrF _ b0).symm.trans l0
      rcases ih (size t₀.reg - size (DTree.node s P d ch).reg) (by show size t₀.reg - size s < n; omega)
        _ hN le_rfl hNr with q|⟨D, N, p, eL, eR, F, hF, hsub, hlev⟩
      · exact .inl (hmF.trans q)
      · exact .inr ⟨D, N, p, eL, eR, F, hF, hsub.trans (.child j .refl), hmF.trans hlev⟩
    · -- the parent is a slot
      have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 hrel
      obtain ⟨κ, lv, κs, sl0, sl1, lv0, lv1, lvr, -, -, -, -⟩ :=
        slot_runs R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
      have l0 := lv0 j e0 he0
      have l1 := lv1 j e1 he1
      have eq01 : lv (κ j) = lv (κ j + 1) := l0.symm.trans ((hrF _ b0).trans ((hrF _ b1).symm.trans l1))
      rcases lvr (κ j) with q|q
      · -- the top child: on the level of the component's labels
        have e2 := no2 _ (l0.trans q) lev2
        have hmF : minLev L (ch j) = minLev L c :=
          (hrF _ b0).symm.trans (l0.trans (q.trans (slot_min R hr0 hpar d_out hdeg hG tri3 g h0 hrel)))
        obtain ⟨hc, hcr, s', P', d', ch', ec, hrs'⟩ := slot_root R hr0 hpar hrel
        have csub := slot_sub R hr0 hpar hrel
        have szc : size (DTree.node s P d ch).reg ≤ size c.reg :=
          size_sub R hr0 hpar d_out (good_sub R hr0 hpar d_out g hc) csub
        have szc' : size c.reg ≤ size t₀.reg := size_sub R hr0 hpar d_out g hc
        have hcr' : RootT L c := fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hcr e he
        rcases ih (size t₀.reg - size c.reg) (by
            change size s ≤ size c.reg at szc; omega) c hc le_rfl hcr' with q'|⟨D, N, p', eL', eR', F, hF, hsub, hlev⟩
        · exact .inl (hmF.trans q')
        · exact .inr ⟨D, N, p', eL', eR', F, hF, hsub.trans (csub.trans (.child j .refl)), hmF.trans hlev⟩
      · -- the face child
        have hj : ctype L (minLev L (.node s P d ch)) (ch j) = 3 := by
          have hq : ¬ (minLev L (.node s P d ch) + 1 = minLev L (.node s P d ch)) := by omega
          unfold ctype; rw [sl0, sl1, ← eq01, q, if_neg hq, if_neg hq]
        exact .inr ⟨c, .node s P d ch, p, eL, eR, ch j, .mid hrel rfl hrs j hj, .refl,
          (hrF _ b0).symm.trans (l0.trans q)⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

theorem slot_len {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) : p ≠ [] := by
  cases h <;> (try split_ifs) <;> simp

/-- Inversion of slots by address. -/
theorem slot_cases {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    (∃ s P d ch j, c = .node s P d ch ∧ N = ch j ∧ p = [j] ∧ eL = .inr [] ∧ eR = .inr [] ∧
      iL = 2 ∧ iR = 2) ∨
    ∃ q eL₀ eR₀ iL₀ iR₀ s P d ch, ∃ hrs : ¬ Interior s r,
      SlotRel R hr0 hpar L t₀ c (.node s P d ch) q eL₀ eR₀ iL₀ iR₀ ∧
      ((N = ch (pick L (minLev L (.node s P d ch)) ch 0) ∧ p = q ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] then [0, 0] else [0]) ∧ eL = eL₀ ∧
        eR = (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then .inr q else eL₀) ∧ iL = 1 ∧
        iR = (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 ≠ [] then 2 else 1)) ∨
       (N = ch (pick L (minLev L (.node s P d ch)) ch 2) ∧ p = q ++ (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] then [2, 2] else [2]) ∧
        eL = (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then .inr q else eR₀) ∧ eR = eR₀ ∧
        iL = (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
          (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 ≠ [] then 2 else 0) ∧ iR = 0) ∨
       (N = ch (pick L (minLev L (.node s P d ch)) ch 1) ∧ p = q ++ [1] ∧ eL = .inr q ∧ eR = .inr q ∧
        iL = 2 ∧ iR = 2)) := by
  cases h with
  | @root s P d ch j hsub hrs hroot hj => exact .inl ⟨s, P, d, ch, j, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @left c N p eL eR iL iR s P d ch h hN hrs =>
    subst hN
    exact .inr ⟨p, eL, eR, iL, iR, s, P, d, ch, hrs, h, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | @right c N p eL eR iL iR s P d ch h hN hrs =>
    subst hN
    exact .inr ⟨p, eL, eR, iL, iR, s, P, d, ch, hrs, h, .inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc =>
    subst hN
    exact .inr ⟨p, eL, eR, iL, iR, s, P, d, ch, hrs, h, .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩

theorem app_single {q : List (Fin 3)} {k j : Fin 3} (h : q ++ [k] = [j]) : q = [] := by
  cases q with
  | nil => rfl
  | cons a q => simp at h

theorem app1_inj {q q' : List (Fin 3)} {a b : Fin 3} (h : q ++ [a] = q' ++ [b]) : q = q' ∧ a = b := by
  have := List.append_inj' h rfl; simpa using this

theorem app2_inj {q q' : List (Fin 3)} {a a' b b' : Fin 3} (h : q ++ [a, a'] = q' ++ [b, b']) :
    q = q' ∧ a = b ∧ a' = b' := by
  have := List.append_inj' h rfl; simp at this; exact ⟨this.1, this.2.1, this.2.2⟩

theorem app21 {q q' : List (Fin 3)} {a a' b : Fin 3} (h : q ++ [a, a'] = q' ++ [b]) :
    q' = q ++ [a] ∧ a' = b := by
  have h' : (q ++ [a]) ++ [a'] = q' ++ [b] := by simpa using h
  obtain ⟨e1, e2⟩ := app1_inj h'; exact ⟨e1.symm, e2⟩

/-- Wrapped children of slot nodes leave no slot at the wrapper. -/
theorem slot_det_aux {L : V → ℕ} {t₀ c : DTree G} : ∀ n : ℕ,
    (∀ (p : List (Fin 3)), p.length = n → ∀ {N N' : DTree G} {eL eR eL' eR' : E3} {iL iR iL' iR' : Fin 3},
      SlotRel R hr0 hpar L t₀ c N p eL eR iL iR → SlotRel R hr0 hpar L t₀ c N' p eL' eR' iL' iR' →
      N = N' ∧ eL = eL' ∧ eR = eR' ∧ iL = iL' ∧ iR = iR') ∧
    (∀ (q : List (Fin 3)), q.length = n → ∀ {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
      {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r),
      SlotRel R hr0 hpar L t₀ c (.node s P d ch) q eL eR iL iR →
      ∀ k : Fin 3, (k = 0 ∨ k = 2) → (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) →
      (ch (pick L (minLev L (.node s P d ch)) ch k)).seg 2 = [] →
      ∀ {X : DTree G} {eL' eR' : E3} {iL' iR' : Fin 3}, ¬ SlotRel R hr0 hpar L t₀ c X (q ++ [k]) eL' eR' iL' iR') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have det : ∀ (p : List (Fin 3)), p.length = n → ∀ {N N' : DTree G} {eL eR eL' eR' : E3}
      {iL iR iL' iR' : Fin 3},
      SlotRel R hr0 hpar L t₀ c N p eL eR iL iR → SlotRel R hr0 hpar L t₀ c N' p eL' eR' iL' iR' →
      N = N' ∧ eL = eL' ∧ eR = eR' ∧ iL = iL' ∧ iR = iR' := by
    intro p hp N N' eL eR eL' eR' iL iR iL' iR' h h'
    rcases slot_cases R hr0 hpar h with ⟨s, P, d, ch, j, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩|
      ⟨q, eL₀, eR₀, iL₀, iR₀, s, P, d, ch, hrs, hq, rest⟩ <;>
    rcases slot_cases R hr0 hpar h' with ⟨s', P', d', ch', j', ec, rfl, ep', rfl, rfl, rfl, rfl⟩|
      ⟨q', eL₀', eR₀', iL₀', iR₀', s', P', d', ch', hrs', hq', rest'⟩
    · cases ec; simp only [List.cons.injEq, and_true] at ep'; subst ep'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have h0 := List.length_pos_iff.mpr (slot_len R hr0 hpar hq')
      rcases rest' with ⟨-, ep, -⟩|⟨-, ep, -⟩|⟨-, ep, -⟩ <;> have hl := congrArg List.length ep <;>
        (try split_ifs at hl) <;> simp only [List.length_append, List.length_cons, List.length_nil] at hl <;> omega
    · exfalso
      have h0 := List.length_pos_iff.mpr (slot_len R hr0 hpar hq)
      have hl1 := congrArg List.length ep'
      simp only [List.length_cons, List.length_nil] at hl1
      rcases rest with ⟨-, ep, -⟩|⟨-, ep, -⟩|⟨-, ep, -⟩ <;> have hl := congrArg List.length ep <;>
        (try split_ifs at hl) <;> simp only [List.length_append, List.length_cons, List.length_nil] at hl <;> omega
    · have qn : ∀ {A : List (Fin 3)}, A ≠ [] → p = q ++ A → q.length < n := by
        intro A hA e; rw [← hp, e, List.length_append]; have := List.length_pos_iff.mpr hA; omega
      have qn' : ∀ {A : List (Fin 3)}, A ≠ [] → p = q' ++ A → q'.length < n := by
        intro A hA e; rw [← hp, e, List.length_append]; have := List.length_pos_iff.mpr hA; omega
      have same : q = q' → q.length < n →
          DTree.node s P d ch = .node s' P' d' ch' ∧ eL₀ = eL₀' ∧ eR₀ = eR₀' ∧ iL₀ = iL₀' ∧ iR₀ = iR₀' := by
        intro e hl; subst e; exact (ih _ hl).1 q rfl hq hq'
      have nos : ∀ k : Fin 3, (k = 0 ∨ k = 2) → q.length < n → (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) →
          (ch (pick L (minLev L (.node s P d ch)) ch k)).seg 2 = [] → q' = q ++ [k] → False := by
        intro k hk hl hr hs e; subst e; exact (ih _ hl).2 q rfl hrs hq k hk hr hs hq'
      have nos' : ∀ k : Fin 3, (k = 0 ∨ k = 2) → q'.length < n →
          (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) →
          (ch' (pick L (minLev L (.node s' P' d' ch')) ch' k)).seg 2 = [] → q = q' ++ [k] → False := by
        intro k hk hl hr hs e; subst e; exact (ih _ hl).2 q' rfl hrs' hq' k hk hr hs hq
      rcases rest with ⟨rfl, ep, rfl, rfl, rfl, rfl⟩|⟨rfl, ep, rfl, rfl, rfl, rfl⟩|⟨rfl, ep, rfl, rfl, rfl, rfl⟩ <;>
      rcases rest' with ⟨rfl, ep', rfl, rfl, rfl, rfl⟩|⟨rfl, ep', rfl, rfl, rfl, rfl⟩|⟨rfl, ep', rfl, rfl, rfl, rfl⟩ <;>
      have e2 := ep.symm.trans ep' <;> (try split_ifs at ep ep' e2) <;>
      first
        | (have hl := congrArg List.getLast? e2; simp at hl; done)
        | (obtain ⟨hqq, -⟩ := app1_inj e2; subst hqq
           obtain ⟨e, rfl, rfl, rfl, rfl⟩ := same rfl (qn (by simp) ep)
           cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
        | (obtain ⟨hqq, -, -⟩ := app2_inj e2; subst hqq
           obtain ⟨e, rfl, rfl, rfl, rfl⟩ := same rfl (qn (by simp) ep)
           cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
        | (exfalso; obtain ⟨hqq, -⟩ := app21 e2
           first
             | exact nos 0 (.inl rfl) (qn (by simp) ep) (show (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] from by assumption).1 (show (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = [] from by assumption).2 hqq
             | exact nos 2 (.inr rfl) (qn (by simp) ep) (show (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] from by assumption).1 (show (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = [] from by assumption).2 hqq)
        | (exfalso; obtain ⟨hqq, -⟩ := app21 e2.symm
           first
             | exact nos' 0 (.inl rfl) (qn' (by simp) ep') (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧ (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 0)).seg 2 = [] from by assumption).1 (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧ (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 0)).seg 2 = [] from by assumption).2 hqq
             | exact nos' 2 (.inr rfl) (qn' (by simp) ep') (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧ (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 2)).seg 2 = [] from by assumption).1 (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧ (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 2)).seg 2 = [] from by assumption).2 hqq)
  refine ⟨det, ?_⟩
  intro q hqn eL eR iL iR s P d ch hrs hM k hk hreal hseg X eL' eR' iL' iR' hX
  rcases slot_cases R hr0 hpar hX with ⟨s', P', d', ch', j', -, -, ep', -⟩|
    ⟨q'', eL₀, eR₀, iL₀, iR₀, s', P', d', ch', hrs', hY, rest⟩
  · exact slot_len R hr0 hpar hM (app_single ep')
  · rcases rest with ⟨-, ep, -⟩|⟨-, ep, -⟩|⟨-, ep, -⟩ <;> (try split_ifs at ep) <;>
    first
      | (obtain ⟨-, hk1⟩ := app1_inj ep; rcases hk with rfl|rfl <;> simp at hk1; done)
      | (obtain ⟨hqq, hkk⟩ := app1_inj ep; subst hqq; subst hkk
         obtain ⟨e, -⟩ := det q hqn hM hY
         cases e
         first
           | exact absurd ⟨hreal, hseg⟩ (show ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
               (ch (pick L (minLev L (.node s P d ch)) ch 0)).seg 2 = []) from by assumption)
           | exact absurd ⟨hreal, hseg⟩ (show ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧
               (ch (pick L (minLev L (.node s P d ch)) ch 2)).seg 2 = []) from by assumption))
      | (obtain ⟨hqq, hkk⟩ := app21 ep.symm
         subst hqq
         have hl : q''.length < n := by rw [← hqn]; simp
         first
           | exact (ih _ hl).2 q'' rfl hrs' hY 0 (.inl rfl)
               (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧
                 (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 0)).seg 2 = [] from by assumption).1
               (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧
                 (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 0)).seg 2 = [] from by assumption).2 hM
           | exact (ih _ hl).2 q'' rfl hrs' hY 2 (.inr rfl)
               (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧
                 (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 2)).seg 2 = [] from by assumption).1
               (show (∃ i v, OnPath hr0 hpar hrs' (corner R d' i) v) ∧
                 (ch' (pick L (minLev L (.node s' P' d' ch')) ch' 2)).seg 2 = [] from by assumption).2 hM)

/-- **Slots are determined by their address.** -/
theorem slot_det {L : V → ℕ} {t₀ c N N' : DTree G} {p : List (Fin 3)} {eL eR eL' eR' : E3}
    {iL iR iL' iR' : Fin 3} (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR)
    (h' : SlotRel R hr0 hpar L t₀ c N' p eL' eR' iL' iR') :
    N = N' ∧ eL = eL' ∧ eR = eR' ∧ iL = iL' ∧ iR = iR' :=
  (slot_det_aux R hr0 hpar p.length).1 p rfl h h'

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG in
theorem onTri_own {t₀ N : DTree G} (g : Good R hr0 hpar d_out t₀) (h : t₀.Sub N) {x : V}
    (hx : OnTri R hr0 hpar N x) : ∃ d, own R hr0 hpar t₀ x = .inl (some d) ∧
      ∀ y, OnTri R hr0 hpar N y → own R hr0 hpar t₀ y = .inl (some d) := by
  obtain ⟨s, P, d, ch, hrs, i, rfl, hi⟩ := hx
  have key : ∀ y, OnTri R hr0 hpar (.node s P d ch) y → own R hr0 hpar t₀ y = .inl (some d) := by
    rintro y ⟨s', P', d', ch', hrs', i', e, hy⟩
    cases e
    have hin : Interior s y := onPath_interior hr0 hpar hrs' hy
    have hin0 : Interior t₀.reg y := fun e he => reg_sub R hr0 hpar d_out g h e (hin e he)
    unfold own; rw [if_pos hin0, (tid_sub R hr0 hpar d_out hdeg hG g h hin).1]
    exact congrArg _ (node_tid R hr0 hpar hrs' hy)
  exact ⟨d, key x ⟨s, P, d, ch, hrs, i, rfl, hi⟩, key⟩

include hdeg hG in
/-- Vertices at the same address of a component belong to the same tripod. -/
theorem atE_same {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    {c : DTree G} {x y : V} {e : E3}
    (hx : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c x e) (hy : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c y e) :
    own R hr0 hpar t₀ x = own R hr0 hpar t₀ y := by
  rcases hx with ⟨tx, rfl, hc, -⟩|⟨N, p, eL, eR, iL, iR, hN, tx, rfl⟩ <;>
    rcases hy with ⟨ty, ey, -, -⟩|⟨N', p', eL', eR', iL', iR', hN', ty, ey⟩
  · obtain ⟨dd, h1, h2⟩ := onTri_own R hr0 hpar d_out hdeg hG g hc tx
    rw [h1, h2 y ty]
  · cases ey; exact absurd rfl (slot_len R hr0 hpar hN')
  · cases ey; exact absurd rfl (slot_len R hr0 hpar hN)
  · cases ey
    obtain ⟨rfl, -⟩ := slot_det R hr0 hpar hN hN'
    have hs := (slot_root R hr0 hpar hN).1.trans (slot_sub R hr0 hpar hN)
    obtain ⟨dd, h1, h2⟩ := onTri_own R hr0 hpar d_out hdeg hG g hs tx
    rw [h1, h2 y ty]

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hdeg hG tri3 in
theorem bdry_range {t₀ N : DTree G} (g : Good R hr0 hpar d_out t₀) (h : t₀.Sub N) :
    ∀ x ∈ N.bdry.map (fun e => e.fst), minLev (levV R hr0 hpar t₀) N ≤ levV R hr0 hpar t₀ x ∧
      levV R hr0 hpar t₀ x ≤ minLev (levV R hr0 hpar t₀) N + 1 := by
  intro x hx
  have hw := lev_within R hr0 hpar d_out hdeg hG tri3 g h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have hne : N.bdry.map (fun e => levV R hr0 hpar t₀ e.fst) ≠ [] := by
    intro h'; simp at h'; rw [h'] at he; simp at he
  obtain ⟨e', he', ee⟩ := List.mem_map.mp (lmin_mem hne)
  have h1 := lmin_le (List.mem_map_of_mem (f := fun e : G.Dart => levV R hr0 hpar t₀ e.fst) he)
  have h2 := hw e.fst hx e'.fst (List.mem_map_of_mem he')
  unfold minLev; simp only at ee h1; omega

include hdeg hG tri3 in
/-- **Binding edges.** For an edge from a vertex to a neighbour one level up,
the lower end lies on the boundary of the component root of the upper end, on
that root's level. -/
theorem bind_edge {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) (hr : RootT (levV R hr0 hpar t₀) t₀) {a b : V}
    (hb : Interior t₀.reg b) (hab : G.Adj a b) (hne : own R hr0 hpar t₀ a ≠ own R hr0 hpar t₀ b)
    (hl : levV R hr0 hpar t₀ b = levV R hr0 hpar t₀ a + 1) :
    ∃ c q, t₀.Sub c ∧ RootT (levV R hr0 hpar t₀) c ∧
      place R hr0 hpar (levV R hr0 hpar t₀) t₀ none b = some (c, q) ∧
      a ∈ c.bdry.map (fun e => e.fst) ∧ levV R hr0 hpar t₀ a = minLev (levV R hr0 hpar t₀) c := by
  obtain ⟨s, P, d, ch, hsub, H⟩ := edge_label R hr0 hpar d_out hdeg hG tri3 g hb hab.symm (Ne.symm hne)
  rcases H with ⟨-, ⟨hrs, i, hx⟩, hy⟩|⟨-, ⟨hrs, i, hx⟩, hy⟩
  · have lb := lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hx
    have la : levV R hr0 hpar t₀ a = minLev (levV R hr0 hpar t₀) (.node s P d ch) := by omega
    rcases classify R hr0 hpar d_out hdeg hG tri3 g h0 hr hsub with hN|⟨c, p, eL, eR, iL, iR, hrel⟩
    · refine ⟨_, [], hsub, hN, ?_, hy, la⟩
      obtain ⟨ctx, hc⟩ := place_sub R hr0 hpar d_out hdeg hG (L := levV R hr0 hpar t₀) g hsub
      rw [hc b (onPath_interior hr0 hpar hrs hx)]
      have hN' : ∀ x ∈ (DTree.node s P d ch).bdry, levV R hr0 hpar t₀ x.fst = minLev (levV R hr0 hpar t₀) (.node s P d ch) :=
        fun x hx => hN x.fst (List.mem_map_of_mem hx)
      simp only [place, dif_pos hrs, if_pos (⟨i, hx⟩ : ∃ i, OnPath hr0 hpar hrs (corner R d i) b), if_pos hN']
    · obtain ⟨hc, hcr, -⟩ := slot_root R hr0 hpar hrel
      have hcr' : RootT (levV R hr0 hpar t₀) c := fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hcr e he
      have csub := slot_sub R hr0 hpar hrel
      have hmin := slot_min R hr0 hpar d_out hdeg hG tri3 g h0 hrel
      have I := slot_inv R hr0 hpar d_out hdeg hG tri3 g h0 hrel
      obtain ⟨-, -, nr⟩ := slot_types R hr0 hpar d_out hdeg hG tri3 g h0 I hrs
      obtain ⟨-, low⟩ := low_labels R hr0 hpar d_out hdeg hG tri3 g hc (ℓ := minLev (levV R hr0 hpar t₀) c)
        (fun x hx => (hcr' x hx).ge) csub
      refine ⟨c, p, hc, hcr', ?_, low a hy (la.trans hmin), la.trans hmin⟩
      rw [place_slot R hr0 hpar d_out hdeg hG tri3 g h0 hrel b (onPath_interior hr0 hpar hrs hx)]
      simp only [place, dif_pos hrs, if_pos (⟨i, hx⟩ : ∃ i, OnPath hr0 hpar hrs (corner R d i) b), if_neg nr]
  · exfalso
    have la := lev_tri R hr0 hpar d_out hdeg hG tri3 g hsub hrs hx
    have := (bdry_range R hr0 hpar d_out hdeg hG tri3 g hsub b hy).2
    omega

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

/-- Roots of level components: root-type nodes with a nonempty tripod. -/
def CompRoot (L : V → ℕ) (t₀ c : DTree G) : Prop :=
  t₀.Sub c ∧ RootT L c ∧ ∃ (s : G.Dart → F2) (P : Fin 3 → List G.Dart) (d : G.Dart)
    (ch : Fin 3 → DTree G) (hrs : ¬ Interior s r), c = .node s P d ch ∧
      ∃ i v, OnPath hr0 hpar hrs (corner R d i) v

include tri3 in
/-- The root of a slot's component has a nonempty tripod. -/
theorem slot_root_real {L : V → ℕ} {t₀ c N : DTree G} (g : Good R hr0 hpar d_out t₀)
    {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    ∃ (s : G.Dart → F2) (P : Fin 3 → List G.Dart) (d : G.Dart) (ch : Fin 3 → DTree G)
      (hrs : ¬ Interior s r), c = .node s P d ch ∧ ∃ i w, OnPath hr0 hpar hrs (corner R d i) w := by
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    have gc := good_sub R hr0 hpar d_out g hsub
    obtain ⟨-, -, s2, -, -⟩ := child_segs R hr0 hpar d_out tri3 gc hrs j
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hj
    obtain ⟨i, hi⟩ := s2 e he
    exact ⟨s, P, d, ch, hrs, rfl, i, e.fst, hi⟩
  | left _ _ _ ih => exact ih
  | right _ _ _ ih => exact ih
  | top _ _ _ _ _ _ ih => exact ih

include hdeg hG tri3 in
/-- **Every interior vertex has a place**: the root of its component, which is a
component root, and an address. Vertices of one tripod have the same place. -/
theorem place_some {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    (h0 : SegOwned (levV R hr0 hpar t₀) t₀) (hr : RootT (levV R hr0 hpar t₀) t₀) {v : V}
    (hv : Interior t₀.reg v) :
    ∃ c q, CompRoot R hr0 hpar (levV R hr0 hpar t₀) t₀ c ∧
      AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c v (.inr q) ∧
      place R hr0 hpar (levV R hr0 hpar t₀) t₀ none v = some (c, q) := by
  obtain ⟨s, P, d, ch, hsub, hrs, hp, -⟩ := node_of_interior R hr0 hpar d_out hdeg hG tri3 g hv
  have hx : OnTri R hr0 hpar (.node s P d ch) v := ⟨s, P, d, ch, hrs, _, rfl, hp⟩
  rcases classify R hr0 hpar d_out hdeg hG tri3 g h0 hr hsub with hN|⟨c, p, eL, eR, iL, iR, hrel⟩
  · have hN' : ∀ x ∈ (DTree.node s P d ch).bdry, levV R hr0 hpar t₀ x.fst =
        minLev (levV R hr0 hpar t₀) (.node s P d ch) := fun x hx => hN x.fst (List.mem_map_of_mem hx)
    have at' : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ (.node s P d ch) v (.inr []) :=
      .inl ⟨hx, rfl, hsub, hN'⟩
    refine ⟨_, [], ⟨hsub, hN, s, P, d, ch, hrs, rfl, _, v, hp⟩, at', ?_⟩
    obtain ⟨q, eq, hq⟩ := atE_place R hr0 hpar d_out hdeg hG tri3 g h0 at'
    cases eq; exact hq
  · have at' : AtE R hr0 hpar (levV R hr0 hpar t₀) t₀ c v (.inr p) := .inr ⟨_, p, eL, eR, iL, iR, hrel, hx, rfl⟩
    obtain ⟨hc, hcr, s', P', d', ch', ec, hrs'⟩ := slot_root R hr0 hpar hrel
    obtain ⟨s'', P'', d'', ch'', hrs'', ec', real⟩ := slot_root_real R hr0 hpar d_out tri3 g hrel
    rw [ec] at ec'; cases ec'
    refine ⟨c, p, ⟨hc, fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hcr e he,
      s', P', d', ch', hrs', ec, real⟩, at', ?_⟩
    obtain ⟨q, eq, hq⟩ := atE_place R hr0 hpar d_out hdeg hG tri3 g h0 at'
    cases eq; exact hq

end Q33.PhaseC
