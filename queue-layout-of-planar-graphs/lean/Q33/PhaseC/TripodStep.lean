import Q33.PhaseC.TripodCut

/-!
# The first cut of the tripod step

The tricoloured face `t₀` of `tripod_step_arcs` has a dart `d` from `v₁` to `v₂`
(`v₃` is the third vertex). The chord through `d` joins the distinct boundary
vertices `w₁ = hit v₁` and `w₂ = hit v₂`; cutting along it separates the region
into two parts (`first_cut`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG euler in
theorem first_cut (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (arc : V → Fin 3) {d : G.Dart} (hd : s d = 1)
    (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (disj : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) :
    ∃ L₁ L₂ : List G.Dart, ∃ x₁ ∈ Inv R, ∃ x₂ ∈ Inv R, D2 x₁ = listChain L₁ ∧
      D2 x₂ = listChain L₂ ∧ x₁ + x₂ = s ∧
      (∀ e, ¬ (x₁ e = 1 ∧ x₂ e = 1)) ∧ (∀ e, x₁ e = 1 → s e = 1) ∧ (∀ e, x₂ e = 1 → s e = 1) ∧
      Closed L₁ ∧ Closed L₂ ∧
      (∀ e ∈ chordOf hr0 hpar hrs d, (e ∈ L₁ ∧ e.symm ∈ L₂) ∨ (e.symm ∈ L₁ ∧ e ∈ L₂)) ∧
      (∀ x ∈ L₁.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
      (∀ x ∈ L₂.map (fun d => d.fst), x ∈ B.verts ∨
        x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
      (∀ c ∈ L₁, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) ∧
      (∀ c ∈ L₂, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) := by
  have h1 : hit hr0 hpar hrs d.fst ∈ B.verts := hit_mem R hr0 hpar hrs hs B hsB rfl hd
  have h2 : hit hr0 hpar hrs d.snd ∈ B.verts := by
    have e : (R.face d).fst = d.snd := by rw [R.face_apply, R.fst_next]; rfl
    exact hit_mem R hr0 hpar hrs hs B hsB e (by rw [hs d]; exact hd)
  have ne : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs d.snd := fun e => tri.1 (by
    simp only [Function.comp]; rw [e])
  exact chord_cut R hG euler hs B hsB hout (chordOf_ok hr0 hpar hrs hd disj) h1 h2 ne

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- The second chord: from `hit e.fst` down the tree path to `e.fst`, then
along `e`. -/
noncomputable def chord2 (e : G.Dart) : List G.Dart := revWalk (pathTo hr0 hpar hrs e.fst) ++ [e]

theorem chord2_ok {X : G.Dart → F2} (hX : X ∈ Inv R) {e : G.Dart} (hXe : X e = 1)
    (pin : ∀ u, OnPath hr0 hpar hrs e.fst u → Interior X u) :
    ChordOK X (chord2 hr0 hpar hrs e) (hit hr0 hpar hrs e.fst) e.snd where
  ne := by simp [chord2]
  chain := by
    unfold chord2
    refine List.chain'_append.mpr ⟨revWalk_chain (upDarts_chain _ _ _ _), List.chain'_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hy
    by_cases h : pathTo hr0 hpar hrs e.fst = []
    · simp [h, revWalk] at hx
    · rw [List.getLast?_eq_getLast (revWalk_ne h), Option.mem_some_iff, revWalk_getLast h] at hx
      subst hx
      simp only [Dart.symm_toProd, Prod.snd_swap]
      exact pathTo_head hr0 hpar hrs h
  head := by
    unfold chord2
    by_cases h : pathTo hr0 hpar hrs e.fst = []
    · simp only [h, revWalk, List.reverse_nil, List.map_nil, List.nil_append, List.head_cons]
      exact (pathTo_nil_hit hr0 hpar hrs h).symm
    · rw [List.head_append_of_ne_nil (revWalk_ne h), revWalk_head h]
      simp only [Dart.symm_toProd, Prod.fst_swap]
      exact pathTo_last hr0 hpar hrs h
  last := by simp [chord2]
  nd := by
    unfold chord2
    rw [List.map_append, revWalk_fsts]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (upDarts_snd_nodup _ _ _ _),
      List.nodup_singleton _, ?_⟩
    intro x hx hy
    rw [List.mem_reverse] at hx
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    have := (snd_mem hr0 hpar hrs hx).2
    rw [hy] at this
    omega
  inner := by
    intro x hx
    unfold chord2 at hx
    rw [List.map_append, revWalk_fsts] at hx
    by_cases h : pathTo hr0 hpar hrs e.fst = []
    · simp [h] at hx
    · have hne : ((pathTo hr0 hpar hrs e.fst).map fun e => e.snd).reverse ≠ [] := by simp [h]
      rw [List.tail_append_of_ne_nil hne] at hx
      rcases List.mem_append.mp hx with hx|hx
      · rw [List.tail_reverse, List.mem_reverse, ← List.map_dropLast] at hx
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he'
        have hl := pathTo_length hr0 hpar hrs e.fst
        have hi' : i < hitN hr0 hpar hrs e.fst - 1 := by simp at hi; omega
        rw [List.getElem_dropLast] at hie
        have := (upDarts_get hpar e.fst (hitN hr0 hpar hrs e.fst) (iter_ne_root hr0 hpar hrs e.fst) i
          (by rw [upDarts_length]; omega)).2
        rw [← hie]
        unfold pathTo
        rw [this]
        exact pin _ ⟨i + 1, by omega, rfl⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
        subst hx
        rcases self_onPath_or hr0 hpar hrs (v := e.fst) with o|⟨z, _⟩
        · exact pin _ o
        · exfalso; apply h
          have := pathTo_length hr0 hpar hrs e.fst
          rw [z] at this
          exact List.length_eq_zero_iff.mp this
  touch := by
    intro e' he'
    unfold chord2 at he'
    rcases List.mem_append.mp he' with h|h
    · rw [mem_revWalk] at h
      right
      exact pin _ (pathTo_mem hr0 hpar hrs h).1 _ rfl
    · rw [List.mem_singleton] at h; subst h; exact .inl hXe

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- Vertices of the chord through `d` are on the two tree paths or are their
ends. -/
theorem chordOf_vert {d : G.Dart} {x : V} (hx : x ∈ (chordOf hr0 hpar hrs d).map fun e => e.fst) :
    OnPath hr0 hpar hrs d.fst x ∨ x = hit hr0 hpar hrs d.fst ∨ x = d.fst ∨
      OnPath hr0 hpar hrs d.snd x := by
  rw [chordOf_fsts] at hx
  rcases List.mem_append.mp hx with h|h
  · rw [List.mem_reverse] at h
    rcases (snd_mem hr0 hpar hrs h).1 with o|o
    · exact .inl o
    · exact .inr (.inl o)
  · rcases List.mem_cons.mp h with h|h
    · exact .inr (.inr (.inl h))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact .inr (.inr (.inr (pathTo_mem hr0 hpar hrs he).1))

/-- A vertex interior to the region on a third tree path, disjoint from the
other two, is not a vertex of the chord. -/
theorem not_chord_vert {d : G.Dart} {v₃ u : V} (hu : OnPath hr0 hpar hrs v₃ u)
    (d1 : ∀ w, ¬ (OnPath hr0 hpar hrs d.fst w ∧ OnPath hr0 hpar hrs v₃ w))
    (d2 : ∀ w, ¬ (OnPath hr0 hpar hrs d.snd w ∧ OnPath hr0 hpar hrs v₃ w)) :
    u ∉ (chordOf hr0 hpar hrs d).map fun e => e.fst := by
  intro hx
  have iu := onPath_interior hr0 hpar hrs hu
  rcases chordOf_vert hr0 hpar hrs hx with o|o|o|o
  · exact d1 u ⟨o, hu⟩
  · subst o; exact hit_not_interior hr0 hpar hrs d.fst iu
  · subst o
    rcases self_onPath_or hr0 hpar hrs (v := d.fst) with o'|⟨_, ni⟩
    · exact d1 _ ⟨o', hu⟩
    · exact ni iu
  · exact d2 u ⟨o, hu⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG euler in
/-- **Second cut.** The side `X` of the first cut containing the face `t₀`
is cut along `w₃ … v₃ v₁`. -/
theorem second_cut (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (arc : V → Fin 3) {d : G.Dart} (hd : s d = 1)
    (tri3 : ∀ e, (R.face ^ 3) e = e)
    (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {Lx : List G.Dart} {X : G.Dart → F2} (hX : X ∈ Inv R) (hXL : D2 X = listChain Lx)
    (cX : Closed Lx) (sX : ∀ e, X e = 1 → s e = 1) (hXd : X d = 1)
    (vX : ∀ x ∈ Lx.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst)
    (dX : d ∈ Lx ∨ d.symm ∈ Lx) :
    ∃ L₁ L₂ : List G.Dart, ∃ y₁ ∈ Inv R, ∃ y₂ ∈ Inv R, D2 y₁ = listChain L₁ ∧
      D2 y₂ = listChain L₂ ∧ y₁ + y₂ = X ∧
      (∀ e, ¬ (y₁ e = 1 ∧ y₂ e = 1)) ∧ (∀ e, y₁ e = 1 → X e = 1) ∧ (∀ e, y₂ e = 1 → X e = 1) ∧
      Closed L₁ ∧ Closed L₂ ∧
      (∀ e ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d),
        (e ∈ L₁ ∧ e.symm ∈ L₂) ∨ (e.symm ∈ L₁ ∧ e ∈ L₂)) ∧
      (∀ x ∈ L₁.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
        x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
      (∀ x ∈ L₂.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
        x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
      (∀ c ∈ L₁, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨
        c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧
      (∀ c ∈ L₂, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨
        c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) := by
  set e := (R.face ^ 2) d with he
  have fst1 : ∀ x : G.Dart, (R.face x).fst = x.snd := fun x => by rw [R.face_apply, R.fst_next]; rfl
  have efst : e.fst = (R.face d).snd := by rw [he, pow_two, Equiv.Perm.mul_apply, fst1]
  have esnd : e.snd = d.fst := by
    have := fst1 ((R.face ^ 2) d)
    rw [← Equiv.Perm.mul_apply, ← pow_succ', tri3] at this
    rw [he]; exact this.symm
  have hXe : X e = 1 := by
    rw [he, pow_two, Equiv.Perm.mul_apply, hX, hX]; exact hXd
  -- the boundary of `X` as a `Bdry`
  have h3 := closed_length R hG cX hX hXL (d₀ := d_out)
    (by rcases F2_cases (X d_out) with z|z; exact z; exact absurd (sX _ z) (by rw [hout]; decide))
    hXd
  let BX := Bdry.ofClosed cX h3
  have hXB : D2 X = listChain BX.L := hXL
  -- the third tree path is interior to `X`
  have off : ∀ u, OnPath hr0 hpar hrs e.fst u → OffBoundary X u := by
    intro u hu
    by_cases h : OffBoundary X u
    · exact h
    exfalso
    rw [efst] at hu
    have hm := BX.mem_of_onBoundary R hX hXB h
    rcases vX u hm with h1|h1
    · exact B.not_interior R hs hsB h1 (onPath_interior hr0 hpar hrs hu)
    · exact not_chord_vert hr0 hpar hrs hu (fun w h => d13 w ⟨h.1, h.2⟩)
        (fun w h => d23 w ⟨h.1, h.2⟩) h1
  have pin := path_interior_side R hr0 hpar hrs hX off rfl hXe
  have niX : ∀ v, ¬ Interior s v → ¬ Interior X v := fun v h hi => h fun e' he' =>
    sX e' (hi e' he')
  -- the two ends of the chord lie on the boundary of `X`
  have hw : hit hr0 hpar hrs e.fst ∈ BX.verts := by
    apply BX.mem_of_onBoundary R hX hXB
    rcases Nat.eq_zero_or_pos (hitN hr0 hpar hrs e.fst) with z|z
    · have hv : hit hr0 hpar hrs e.fst = e.fst := by unfold hit; rw [z]; rfl
      rw [hv]
      have ni := hit_not_interior hr0 hpar hrs e.fst
      rw [hv] at ni
      have : ∃ d' : G.Dart, d'.fst = e.fst ∧ X d' = 0 := by
        by_cases hex : ∃ d' : G.Dart, d'.fst = e.fst ∧ X d' = 0
        · exact hex
        exfalso
        push_neg at hex
        apply niX _ ni
        intro d' hd'
        rcases F2_cases (X d') with x|x
        · exact absurd x (hex d' hd')
        · exact x
      obtain ⟨d₀, h₀, e₀⟩ := this
      exact mixed_on_boundary R hX rfl hXe h₀ e₀
    · obtain ⟨k, hk⟩ : ∃ k, hitN hr0 hpar hrs e.fst = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos z).symm⟩
      have hu := pin _ ⟨k, by omega, rfl⟩
      have ne : par^[k] e.fst ≠ r := fun e' => hrs (e' ▸ interior_before hr0 hpar hrs _ (by omega))
      have eq : hit hr0 hpar hrs e.fst = par (par^[k] e.fst) := by
        unfold hit; rw [hk, Function.iterate_succ_apply']
      rw [eq]
      exact hit_on_boundary R hX hu (hpar _ ne).1.symm
        (eq ▸ niX _ (hit_not_interior hr0 hpar hrs e.fst))
  have hv1 : e.snd ∈ BX.verts := by
    rw [esnd]
    rcases dX with h|h
    · exact BX.fst_mem h
    · have := BX.snd_mem h; simpa using this
  have ne : hit hr0 hpar hrs e.fst ≠ e.snd := by
    rw [esnd, efst]
    intro heq
    rcases self_onPath_or hr0 hpar hrs (v := d.fst) with o|⟨z, _⟩
    · exact hit_not_interior hr0 hpar hrs _ (heq ▸ onPath_interior hr0 hpar hrs o)
    · have hv : hit hr0 hpar hrs d.fst = d.fst := by unfold hit; rw [z]; rfl
      apply tri.2.2
      simp only [Function.comp]
      rw [hv, ← heq]
  obtain ⟨L₁, L₂, y₁, hy₁, y₂, hy₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂, m, v₁, v₂, k₁, k₂⟩ :=
    chord_cut R hG euler hX BX hXB (d_out := d_out)
      (by rcases F2_cases (X d_out) with z|z; exact z; exact absurd (sX _ z) (by rw [hout]; decide))
      (chord2_ok R hr0 hpar hrs hX hXe pin) hw hv1 ne
  exact ⟨L₁, L₂, y₁, hy₁, y₂, hy₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂, m, v₁, v₂, k₁, k₂⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A dart lying (up to reversal) on a closed list has its ends among the
start vertices of the list. -/
theorem ends_mem_closed {L : List G.Dart} (hL : Closed L) {c : G.Dart} (h : c ∈ L ∨ c.symm ∈ L) :
    c.fst ∈ L.map (fun d => d.fst) ∧ c.snd ∈ L.map (fun d => d.fst) := by
  obtain ⟨hne, ch, wr, nd⟩ := hL
  have snd_in : ∀ b ∈ L, b.snd ∈ L.map (fun d => d.fst) := by
    intro b hb
    have hb' : b.snd ∈ L.map fun d => d.snd := List.mem_map_of_mem hb
    rw [chain_snds_eq ch hne, wr, List.mem_append, List.mem_singleton] at hb'
    rcases hb' with h|h
    · exact List.mem_of_mem_tail h
    · rw [h, fsts_cons' L hne]; exact List.mem_cons_self
  rcases h with h|h
  · exact ⟨List.mem_map_of_mem h, snd_in c h⟩
  · have := snd_in _ h
    simp only [Dart.symm_toProd, Prod.snd_swap] at this
    exact ⟨this, by simpa using (List.mem_map_of_mem h : c.symm.fst ∈ L.map fun d => d.fst)⟩

/-- The single-edge chord. -/
theorem edge_chord_ok {Y : G.Dart → F2} {c : G.Dart} (hc : Y c = 1) :
    ChordOK Y [c] c.fst c.snd where
  ne := by simp
  chain := List.chain'_singleton _
  head := rfl
  last := rfl
  nd := List.nodup_singleton _
  inner := by simp
  touch := by intro e he; rw [List.mem_singleton] at he; subst he; exact .inl hc

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)

include hG euler in
/-- **Third cut.** The part `Y` containing the face `t₀ = (d, φd, φ²d)` is cut
along the edge `φd` from `v₂` to `v₃`. -/
theorem third_cut (tri3 : ∀ e, (R.face ^ 3) e = e) {d d_out : G.Dart}
    {Ly : List G.Dart} {Y : G.Dart → F2} (hY : Y ∈ Inv R) (hYL : D2 Y = listChain Ly)
    (cY : Closed Ly) (hout : Y d_out = 0) (hYd : Y d = 1) (hYds : Y d.symm = 0)
    (h2 : (R.face ^ 2) d ∈ Ly ∨ ((R.face ^ 2) d).symm ∈ Ly) :
    ∃ L₁ L₂ : List G.Dart, ∃ z₁ ∈ Inv R, ∃ z₂ ∈ Inv R, D2 z₁ = listChain L₁ ∧
      D2 z₂ = listChain L₂ ∧ z₁ + z₂ = Y ∧
      (∀ e, ¬ (z₁ e = 1 ∧ z₂ e = 1)) ∧ (∀ e, z₁ e = 1 → Y e = 1) ∧ (∀ e, z₂ e = 1 → Y e = 1) ∧
      Closed L₁ ∧ Closed L₂ ∧
      ((R.face d ∈ L₁ ∧ (R.face d).symm ∈ L₂) ∨ ((R.face d).symm ∈ L₁ ∧ R.face d ∈ L₂)) ∧
      (∀ x ∈ L₁.map (fun d => d.fst), x ∈ Ly.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
      (∀ x ∈ L₂.map (fun d => d.fst), x ∈ Ly.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
      (∀ c ∈ L₁, c ∈ Ly ∨ c = R.face d ∨ c = (R.face d).symm) ∧
      (∀ c ∈ L₂, c ∈ Ly ∨ c = R.face d ∨ c = (R.face d).symm) := by
  have fst1 : ∀ x : G.Dart, (R.face x).fst = x.snd := fun x => by rw [R.face_apply, R.fst_next]; rfl
  have h3 := closed_length R hG cY hY hYL hout hYd
  let BY := Bdry.ofClosed cY h3
  have hYB : D2 Y = listChain BY.L := hYL
  have hφ : Y (R.face d) = 1 := by rw [hY]; exact hYd
  -- `v₂ = (φ d).fst` is a boundary vertex: it has darts in and out of `Y`
  have hv2 : (R.face d).fst ∈ BY.verts := by
    apply BY.mem_of_onBoundary R hY hYB
    apply mixed_on_boundary R hY rfl hφ (d₀ := d.symm) (by rw [fst1]; rfl) hYds
  -- `v₃ = (φ d).snd = (φ² d).fst` is a boundary vertex
  have hv3 : (R.face d).snd ∈ BY.verts := by
    have := (ends_mem_closed cY h2).1
    rw [pow_two, Equiv.Perm.mul_apply, fst1] at this
    exact this
  have ne : (R.face d).fst ≠ (R.face d).snd := (R.face d).adj.ne
  obtain ⟨L₁, L₂, z₁, hz₁, z₂, hz₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂, m, v₁, v₂, k₁, k₂⟩ :=
    chord_cut R hG euler hY BY hYB hout (edge_chord_ok hφ) hv2 hv3 ne
  have convd : ∀ {L : List G.Dart}, (∀ c ∈ L, c ∈ BY.L ∨ c ∈ [R.face d] ∨ c ∈ revWalk [R.face d]) →
      ∀ c ∈ L, c ∈ Ly ∨ c = R.face d ∨ c = (R.face d).symm := by
    intro L h c hc
    rcases h c hc with h'|h'|h'
    · exact .inl h'
    · exact .inr (.inl (List.mem_singleton.mp h'))
    · simp [revWalk] at h'; exact .inr (.inr h')
  have conv : ∀ {L : List G.Dart}, (∀ x ∈ L.map (fun d => d.fst), x ∈ BY.verts ∨
      x ∈ [R.face d].map fun d => d.fst) →
      ∀ x ∈ L.map (fun d => d.fst), x ∈ Ly.map (fun d => d.fst) ∨ x = (R.face d).fst := by
    intro L h x hx
    rcases h x hx with h'|h'
    · exact .inl h'
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h'; exact .inr h'
  exact ⟨L₁, L₂, z₁, hz₁, z₂, hz₂, d₁, d₂, sum, dis, s₁, s₂, c₁, c₂,
    m _ (List.mem_singleton_self _), conv v₁, conv v₂, convd k₁, convd k₂⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A dart of `s = x₁ + x₂` lies in exactly one part. -/
theorem part_of {s x₁ x₂ : G.Dart → F2} (sum : x₁ + x₂ = s) {d : G.Dart} (hd : s d = 1) :
    (x₁ d = 1 ∧ x₂ d = 0) ∨ (x₂ d = 1 ∧ x₁ d = 0) := by
  have := congrFun sum d
  simp only [Pi.add_apply, hd] at this
  rcases F2_cases (x₁ d) with a|a <;> rcases F2_cases (x₂ d) with b|b <;> rw [a, b] at this
  · exact absurd this (by decide)
  · exact .inr ⟨b, a⟩
  · exact .inl ⟨a, b⟩
  · exact absurd this (by decide)

/-- On the boundary of a part containing `d`, the reverse of `d` is outside. -/
theorem symm_out {x : G.Dart → F2} {L : List G.Dart} (hxL : D2 x = listChain L) (B : Bdry G)
    (hB : B.L = L) {d : G.Dart} (hd : d ∈ L ∨ d.symm ∈ L) (hx : x d = 1) : x d.symm = 0 := by
  have h1 : listChain L d = 1 := by
    rcases hd with h|h
    · rw [← hB]; exact B.chain_one (hB ▸ h)
    · have := B.chain_one_symm (b := d.symm) (hB ▸ h); rw [Dart.symm_symm, hB] at this; exact this
  have := congrFun hxL d
  change x d + x d.symm = listChain L d at this
  rw [h1, hx] at this
  exact (by decide : ∀ t : F2, 1 + t = 1 → t = 0) _ this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)

include hG in
/-- **The face part is the face.** A region bounded by a closed list, containing
the face of `d` and having the three edges of that triangle on its boundary,
is exactly that face. -/
theorem part_eq_face (tri3 : ∀ e, (R.face ^ 3) e = e) {T₀ : G.Dart → F2} {L₀ : List G.Dart}
    (hT : T₀ ∈ Inv R) (hTL : D2 T₀ = listChain L₀) (cT : Closed L₀) {d d_out : G.Dart}
    (hTd : T₀ d = 1) (hout : T₀ d_out = 0)
    (bnd : ∀ n : ℕ, D2 T₀ ((R.face ^ n) d) = 1) (hsymm : ¬ R.SameFace d d.symm) :
    T₀ = ind (orbit R d) := by
  have h3 := closed_length R hG cT hT hTL hout hTd
  let B₀ := Bdry.ofClosed cT h3
  have hB : D2 T₀ = listChain B₀.L := hTL
  set f₀ := ind (orbit R d) with hf
  have fmem : f₀ ∈ Inv R := ind_mem R (Finset.mem_image_of_mem _ (Finset.mem_univ d))
  have f_one : ∀ x, f₀ x = 1 ↔ R.SameFace d x := by
    intro x; simp only [hf, ind, mem_orbit]; split_ifs with h <;> simp [h]
  have onface : ∀ x, R.SameFace d x → D2 T₀ x = 1 := by
    rintro x ⟨n, rfl⟩; exact bnd n
  -- the boundary of the face lives on the boundary cycle of `T₀`
  have supp : ∀ x, D2 f₀ x ≠ 0 → ∃ i, x = B₀.cyc.c i ∨ x = (B₀.cyc.c i).symm := by
    intro x hx
    have : D2 T₀ x = 1 := by
      change f₀ x + f₀ x.symm ≠ 0 at hx
      rcases F2_cases (f₀ x) with a|a
      · rw [a, zero_add] at hx
        have hs : R.SameFace d x.symm := (f_one _).mp (by
          rcases F2_cases (f₀ x.symm) with b|b; exact absurd b hx; exact b)
        have := onface _ hs
        rw [D2_mem_sym T₀ x] at this; exact this
      · exact onface x ((f_one x).mp a)
    rw [hB, ← B₀.cyc_chain] at this
    exact B₀.cyc.chain_supp (by rw [this]; exact one_ne_zero)
  have const := B₀.cyc.even_constant (D2_mem_sym f₀) (D1_D2 R fmem) supp
  have gd : D2 f₀ d = 1 := by
    change f₀ d + f₀ d.symm = 1
    have a : f₀ d = 1 := (f_one d).mpr (sameFace_refl R d)
    have b : f₀ d.symm = 0 := by
      rcases F2_cases (f₀ d.symm) with z|z; exact z; exact absurd ((f_one _).mp z) hsymm
    rw [a, b]; rfl
  -- hence the boundaries agree
  have eqb : D2 f₀ = D2 T₀ := by
    have c0 : D2 f₀ (B₀.cyc.c 0) = 1 := by
      obtain ⟨i, hi|hi⟩ := supp d (by rw [gd]; exact one_ne_zero)
      · rw [← const i, ← hi, gd]
      · rw [← const i, ← D2_mem_sym f₀, ← hi, gd]
    funext x
    rw [hB, ← B₀.cyc_chain]
    by_cases hx : B₀.cyc.chain x = 0
    · rw [hx]
      rcases F2_cases (D2 f₀ x) with z|z
      · exact z
      · exfalso
        obtain ⟨i, hi|hi⟩ := supp x (by rw [z]; exact one_ne_zero)
        · rw [hi, B₀.cyc.chain_c] at hx; exact absurd hx (by decide)
        · rw [hi, B₀.cyc.chain_mem, B₀.cyc.chain_c] at hx; exact absurd hx (by decide)
    · obtain ⟨i, hi|hi⟩ := B₀.cyc.chain_supp hx
      · rw [hi, const i, c0, B₀.cyc.chain_c]
      · rw [hi, D2_mem_sym f₀, const i, c0, B₀.cyc.chain_mem, B₀.cyc.chain_c]
  have z : D2 (T₀ + f₀) = 0 := by
    rw [map_add, eqb]; funext x
    simp only [Pi.add_apply, Pi.zero_apply]
    exact (by decide : ∀ t : F2, t + t = 0) _
  have kc := inv_ker_const R hG ((Inv R).add_mem hT fmem) (LinearMap.mem_ker.mpr z)
  funext x
  have := kc x d
  simp only [Pi.add_apply, hTd, (f_one d).mpr (sameFace_refl R d)] at this
  exact (by decide : ∀ a b : F2, a + b = 1 + 1 → a = b) _ _ this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- A region split into two disjoint parts, each a region inside the whole,
the second bounded by a closed list. -/
def Splits (R : Rotation G) (s x y : G.Dart → F2) (Lx Ly : List G.Dart) : Prop :=
  x ∈ Inv R ∧ y ∈ Inv R ∧ x + y = s ∧ (∀ e, ¬ (x e = 1 ∧ y e = 1)) ∧
    (∀ e, x e = 1 → s e = 1) ∧ (∀ e, y e = 1 → s e = 1) ∧ D2 y = listChain Ly ∧ Closed Ly ∧
    D2 x = listChain Lx ∧ Closed Lx

include hG euler in
/-- The second and third cuts inside the part `X` containing `t₀`. -/
theorem after_first (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (arc : V → Fin 3) {d : G.Dart} (hd : s d = 1)
    (tri3 : ∀ e, (R.face ^ 3) e = e)
    (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {Lx : List G.Dart} {X : G.Dart → F2} (hX : X ∈ Inv R) (hXL : D2 X = listChain Lx)
    (cX : Closed Lx) (sX : ∀ e, X e = 1 → s e = 1) (hXd : X d = 1)
    (vX : ∀ x ∈ Lx.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst)
    (dX : d ∈ Lx ∨ d.symm ∈ Lx) :
    ∃ (Y R₂ T₀ R₁ : G.Dart → F2) (LY L₂ L₀ L₁ : List G.Dart),
      Splits R X Y R₂ LY L₂ ∧ Splits R Y T₀ R₁ L₀ L₁ ∧ T₀ d = 1 ∧ T₀ = ind (orbit R d) ∧
      (∀ x ∈ LY.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
        x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
      (∀ x ∈ L₂.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
        x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
      (∀ x ∈ L₀.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
      (∀ x ∈ L₁.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
      (∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ L₂) ∨ (c.symm ∈ LY ∧ c ∈ L₂)) ∧
      (∀ c ∈ LY, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₂, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₀, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) ∧ (∀ c ∈ L₁, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) := by
  have Xout : X d_out = 0 := by
    rcases F2_cases (X d_out) with z|z; exact z; exact absurd (sX _ z) (by rw [hout]; decide)
  obtain ⟨L₁, L₂, y₁, hy₁, y₂, hy₂, e₁, e₂, sum, dis, s₁, s₂, c₁, c₂, m, w₁, w₂, g₁, g₂⟩ :=
    second_cut R hG euler hr0 hpar hrs hs B hsB hout arc hd tri3 tri d13 d23 hX hXL cX sX hXd vX dX
  have h3 := closed_length R hG cX hX hXL Xout hXd
  have Xds : X d.symm = 0 := symm_out hXL (Bdry.ofClosed cX h3) rfl dX hXd
  have last2 : (R.face ^ 2) d ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) := by simp [chord2]
  -- third cut in the part `Y` containing `t₀`
  have finish : ∀ (Y Y' : G.Dart → F2) (LY LY' : List G.Dart), Y ∈ Inv R → Y' ∈ Inv R →
      D2 Y = listChain LY → D2 Y' = listChain LY' → Closed LY → Closed LY' →
      Y' + Y = X → (∀ e, ¬ (Y' e = 1 ∧ Y e = 1)) → (∀ e, Y e = 1 → X e = 1) →
      (∀ e, Y' e = 1 → X e = 1) → Y d = 1 →
      ((R.face ^ 2) d ∈ LY ∨ ((R.face ^ 2) d).symm ∈ LY) →
      (∀ x ∈ LY.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
        x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) →
      (∀ x ∈ LY'.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
        x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) →
      (∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ LY') ∨ (c.symm ∈ LY ∧ c ∈ LY')) →
      (∀ c ∈ LY, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) → (∀ c ∈ LY', c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) →
      ∃ (Y R₂ T₀ R₁ : G.Dart → F2) (LY L₂ L₀ L₁ : List G.Dart),
        Splits R X Y R₂ LY L₂ ∧ Splits R Y T₀ R₁ L₀ L₁ ∧ T₀ d = 1 ∧ T₀ = ind (orbit R d) ∧
        (∀ x ∈ LY.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₂.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₀.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ x ∈ L₁.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ L₂) ∨ (c.symm ∈ LY ∧ c ∈ L₂)) ∧
        (∀ c ∈ LY, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₂, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₀, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) ∧ (∀ c ∈ L₁, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) := by
    intro Y Y' LY LY' hY hY' dY dY' cY cY' sm ds sY sY' hYd h2 vY vY' mY gY gY'
    have Yout : Y d_out = 0 := by
      rcases F2_cases (Y d_out) with z|z; exact z; exact absurd (sY _ z) (by rw [Xout]; decide)
    have Yds : Y d.symm = 0 := by
      rcases F2_cases (Y d.symm) with z|z; exact z; exact absurd (sY _ z) (by rw [Xds]; decide)
    obtain ⟨M₁, M₂, z₁, hz₁, z₂, hz₂, f₁, f₂, sum', dis', t₁, t₂, k₁, k₂, mφ, u₁, u₂, j₁, j₂⟩ :=
      third_cut R hG euler tri3 hY dY cY Yout hYd Yds h2
    have spl : Splits R X Y Y' LY LY' := ⟨hY, hY', by rw [add_comm]; exact sm,
      fun e h => ds e ⟨h.2, h.1⟩, sY, sY', dY', cY', dY, cY⟩
    have fst1 : ∀ x : G.Dart, (R.face x).fst = x.snd := fun x => by
      rw [R.face_apply, R.fst_next]; rfl
    have hY3 := closed_length R hG cY hY dY Yout hYd
    have Y2 : Y ((R.face ^ 2) d) = 1 := by
      rw [pow_two, Equiv.Perm.mul_apply, hY, hY]; exact hYd
    have Y2s : Y ((R.face ^ 2) d).symm = 0 := symm_out dY (Bdry.ofClosed cY hY3) rfl h2 Y2
    have hsymm : ¬ R.SameFace d d.symm := by
      rintro ⟨n, hn⟩
      have per : ∀ k, (R.face ^ (3 * k)) d = d := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [show 3 * (k + 1) = 3 + 3 * k by ring, pow_add, Equiv.Perm.mul_apply, ih, tri3]
      rw [← Nat.mod_add_div n 3, pow_add, Equiv.Perm.mul_apply, per] at hn
      have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases h : n % 3
      · exact d.symm_ne hn.symm
      · apply tri.2.2
        have := congrArg (fun x : G.Dart => x.snd) hn
        simp only [pow_one, Dart.symm_toProd, Prod.snd_swap] at this
        simp only [Function.comp]; rw [← this]
      · apply tri.2.1
        have := congrArg (fun x : G.Dart => x.fst) hn
        simp only [pow_two, Equiv.Perm.mul_apply, fst1, Dart.symm_toProd, Prod.fst_swap] at this
        simp only [Function.comp]; rw [this]
    have conclude : ∀ (T₀ R₁ : G.Dart → F2) (L₀ L₁ : List G.Dart), Splits R Y T₀ R₁ L₀ L₁ →
        T₀ d = 1 → (R.face d ∈ L₀ ∨ (R.face d).symm ∈ L₀) →
        (∀ x ∈ L₀.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) →
        (∀ x ∈ L₁.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) →
        (∀ c ∈ L₀, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) → (∀ c ∈ L₁, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) →
        ∃ (Y' R₂ T₀' R₁' : G.Dart → F2) (LY' L₂ L₀' L₁' : List G.Dart),
          Splits R X Y' R₂ LY' L₂ ∧ Splits R Y' T₀' R₁' L₀' L₁' ∧ T₀' d = 1 ∧
            T₀' = ind (orbit R d) ∧
          (∀ x ∈ LY'.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
            x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
          (∀ x ∈ L₂.map (fun d => d.fst), x ∈ Lx.map (fun d => d.fst) ∨
            x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
          (∀ x ∈ L₀'.map (fun d => d.fst), x ∈ LY'.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
          (∀ x ∈ L₁'.map (fun d => d.fst), x ∈ LY'.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
          (∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY' ∧ c.symm ∈ L₂) ∨
            (c.symm ∈ LY' ∧ c ∈ L₂)) ∧
          (∀ c ∈ LY', c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₂, c ∈ Lx ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₀', c ∈ LY' ∨ c = R.face d ∨ c = (R.face d).symm) ∧ (∀ c ∈ L₁', c ∈ LY' ∨ c = R.face d ∨ c = (R.face d).symm) := by
      intro T₀ R₁ L₀ L₁ sp t mem vv₀ vv₁ jj₀ jj₁
      refine ⟨Y, Y', T₀, R₁, LY, LY', L₀, L₁, spl, sp, t, ?_, vY, vY', vv₀, vv₁, mY, gY, gY', jj₀, jj₁⟩
      obtain ⟨hT, -, -, -, sT, -, -, -, dT, cT⟩ := sp
      have Tout : T₀ d_out = 0 := by
        rcases F2_cases (T₀ d_out) with z|z; exact z; exact absurd (sT _ z) (by rw [Yout]; decide)
      have hT3 := closed_length R hG cT hT dT Tout t
      have sub0 : ∀ x, Y x = 0 → T₀ x = 0 := fun x hx => by
        rcases F2_cases (T₀ x) with z|z; exact z; exact absurd (sT _ z) (by rw [hx]; decide)
      have b0 : D2 T₀ d = 1 := by
        change T₀ d + T₀ d.symm = 1; rw [t, sub0 _ Yds]; rfl
      have b1 : D2 T₀ (R.face d) = 1 := by
        rw [dT]
        rcases mem with h|h
        · exact (Bdry.ofClosed cT hT3).chain_one h
        · have := (Bdry.ofClosed cT hT3).chain_one_symm (b := (R.face d).symm) h
          rw [Dart.symm_symm] at this; exact this
      have b2 : D2 T₀ ((R.face ^ 2) d) = 1 := by
        change T₀ _ + T₀ _ = 1
        rw [sub0 _ Y2s, pow_two, Equiv.Perm.mul_apply, hT, hT, t]; rfl
      apply part_eq_face R hG tri3 hT dT cT t Tout _ hsymm
      intro n
      rw [← Nat.mod_add_div n 3]
      have per : ∀ k x, (R.face ^ (3 * k)) x = x := by
        intro k x; induction k with
        | zero => rfl
        | succ k ih => rw [show 3 * (k + 1) = 3 + 3 * k by ring, pow_add, Equiv.Perm.mul_apply, ih, tri3]
      rw [pow_add, Equiv.Perm.mul_apply, per]
      have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases n % 3
      · exact b0
      · rw [pow_one]; exact b1
      · exact b2
    rcases part_of sum' hYd with ⟨a, _⟩|⟨a, _⟩
    · exact conclude z₁ z₂ M₁ M₂ ⟨hz₁, hz₂, sum', dis', t₁, t₂, f₂, k₂, f₁, k₁⟩ a
        (mφ.elim (fun h => .inl h.1) (fun h => .inr h.1)) u₁ u₂ j₁ j₂
    · exact conclude z₂ z₁ M₂ M₁ ⟨hz₂, hz₁, by rw [add_comm]; exact sum',
        fun e h => dis' e ⟨h.2, h.1⟩, t₂, t₁, f₁, k₁, f₂, k₂⟩ a
        (mφ.elim (fun h => .inr h.2) (fun h => .inl h.2)) u₂ u₁ j₂ j₁
  rcases part_of sum hXd with ⟨a, _⟩|⟨a, _⟩
  · exact finish y₁ y₂ L₁ L₂ hy₁ hy₂ e₁ e₂ c₁ c₂ (by rw [add_comm]; exact sum)
      (fun e h => dis e ⟨h.2, h.1⟩) s₁ s₂ a
      ((m _ last2).elim (fun h => .inl h.1) (fun h => .inr h.1)) w₁ w₂ m g₁ g₂
  · exact finish y₂ y₁ L₂ L₁ hy₂ hy₁ e₂ e₁ c₂ c₁ sum dis s₂ s₁ a
      ((m _ last2).elim (fun h => .inr h.2) (fun h => .inl h.2)) w₂ w₁
      (fun c hc => (m c hc).elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩)) g₂ g₁

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG euler in
/-- The tripod step for a given tricoloured face dart `d`. -/
theorem tripod_split_at (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e) (arc : V → Fin 3)
    {d : G.Dart} (hd : s d = 1) (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) :
    ∃ (X R₃ Y R₂ T₀ R₁ : G.Dart → F2) (LX L₃ LY L₂ L₀ L₁ : List G.Dart),
        Splits R s X R₃ LX L₃ ∧ Splits R X Y R₂ LY L₂ ∧ Splits R Y T₀ R₁ L₀ L₁ ∧ T₀ d = 1 ∧
          T₀ = ind (orbit R d) ∧
        (∀ x ∈ LX.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
        (∀ x ∈ L₃.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
        (∀ x ∈ LY.map (fun d => d.fst), x ∈ LX.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₂.map (fun d => d.fst), x ∈ LX.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₀.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ x ∈ L₁.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ L₂) ∨ (c.symm ∈ LY ∧ c ∈ L₂)) ∧
        (∀ c ∈ chordOf hr0 hpar hrs d, (c ∈ LX ∧ c.symm ∈ L₃) ∨ (c.symm ∈ LX ∧ c ∈ L₃)) ∧
        (∀ c ∈ LX, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) ∧ (∀ c ∈ L₃, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) ∧ (∀ c ∈ LY, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₂, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₀, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) ∧ (∀ c ∈ L₁, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) := by
  obtain ⟨L₁, L₂, x₁, hx₁, x₂, hx₂, e₁, e₂, sum, dis, s₁, s₂, c₁, c₂, m, v₁, v₂, k₁, k₂⟩ :=
    first_cut R hG euler hr0 hpar hrs hs B hsB hout arc hd tri d12
  have dmem : d ∈ chordOf hr0 hpar hrs d := by simp [chordOf]
  rcases part_of sum hd with ⟨a, _⟩|⟨a, _⟩
  · obtain ⟨Y, R₂, T₀, R₁, MY, M₂, M₀, M₁, sp₂, sp₁, t, tf, q₁, q₂, q₃, q₄, q₅, r₁, r₂, r₃, r₄⟩ :=
      after_first R hG euler hr0 hpar hrs hs
      B hsB hout arc hd tri3 tri d13 d23 hx₁ e₁ c₁ s₁ a v₁ (by
        rcases m d dmem with h|h
        · exact .inl h.1
        · exact .inr h.1)
    exact ⟨x₁, x₂, Y, R₂, T₀, R₁, L₁, L₂, MY, M₂, M₀, M₁,
      ⟨hx₁, hx₂, sum, dis, s₁, s₂, e₂, c₂, e₁, c₁⟩, sp₂, sp₁, t, tf, v₁, v₂, q₁, q₂, q₃, q₄, q₅, m, k₁, k₂, r₁, r₂, r₃, r₄⟩
  · obtain ⟨Y, R₂, T₀, R₁, MY, M₂, M₀, M₁, sp₂, sp₁, t, tf, q₁, q₂, q₃, q₄, q₅, r₁, r₂, r₃, r₄⟩ :=
      after_first R hG euler hr0 hpar hrs hs
      B hsB hout arc hd tri3 tri d13 d23 hx₂ e₂ c₂ s₂ a v₂ (by
        rcases m d dmem with h|h
        · exact .inr h.2
        · exact .inl h.2)
    exact ⟨x₂, x₁, Y, R₂, T₀, R₁, L₂, L₁, MY, M₂, M₀, M₁, ⟨hx₂, hx₁, by rw [add_comm]; exact sum,
      fun e h => dis e ⟨h.2, h.1⟩, s₂, s₁, e₁, c₁, e₂, c₂⟩, sp₂, sp₁, t, tf, v₂, v₁, q₁, q₂, q₃, q₄, q₅,
      fun c hc => (m c hc).elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩),
      k₂, k₁, r₁, r₂, r₃, r₄⟩



/-- The facts of one tripod step (the conclusion of `tripod_split_at`). -/
def SplitFacts (s : G.Dart → F2) (hrs : ¬ Interior s r) (B : Bdry G) (d : G.Dart)
    (X R₃ Y R₂ T₀ R₁ : G.Dart → F2) (LX L₃ LY L₂ L₀ L₁ : List G.Dart) : Prop :=
        Splits R s X R₃ LX L₃ ∧ Splits R X Y R₂ LY L₂ ∧ Splits R Y T₀ R₁ L₀ L₁ ∧ T₀ d = 1 ∧
          T₀ = ind (orbit R d) ∧
        (∀ x ∈ LX.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
        (∀ x ∈ L₃.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
        (∀ x ∈ LY.map (fun d => d.fst), x ∈ LX.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₂.map (fun d => d.fst), x ∈ LX.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₀.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ x ∈ L₁.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ L₂) ∨ (c.symm ∈ LY ∧ c ∈ L₂)) ∧
        (∀ c ∈ chordOf hr0 hpar hrs d, (c ∈ LX ∧ c.symm ∈ L₃) ∨ (c.symm ∈ LX ∧ c ∈ L₃)) ∧
        (∀ c ∈ LX, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) ∧ (∀ c ∈ L₃, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) ∧ (∀ c ∈ LY, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₂, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₀, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) ∧ (∀ c ∈ L₁, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm)

include hG euler in
theorem tripod_split_facts (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e) (arc : V → Fin 3)
    {d : G.Dart} (hd : s d = 1) (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) :
    ∃ (X R₃ Y R₂ T₀ R₁ : G.Dart → F2) (LX L₃ LY L₂ L₀ L₁ : List G.Dart),
      SplitFacts R hr0 hpar s hrs B d X R₃ Y R₂ T₀ R₁ LX L₃ LY L₂ L₀ L₁ :=
  tripod_split_at R hG euler hr0 hpar hrs hs B hsB hout tri3 arc hd tri d12 d23 d13

include hG euler in
/-- **The tripod step** (`sec:tripod-decomposition`). In a region bounded by a
closed list whose boundary has an odd number of bichromatic darts, there is a
tricoloured face `t₀ ∋ d` whose three tree paths to the boundary are
pairwise disjoint, and three successive chord cuts split the region into
`R₃, R₂, R₁` and the part `T₀` containing `t₀`, each bounded by a closed
list. -/
theorem tripod_split (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e) (arc : V → Fin 3)
    (hb : (∑ d : G.Dart, if s d = 1 ∧ s d.symm = 0 ∧ arc d.fst ≠ arc d.snd
      then (1 : F2) else 0) = 1) :
    ∃ d, s d = 1 ∧ Trichromatic R (arc ∘ hit hr0 hpar hrs) d ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
      ∃ (X R₃ Y R₂ T₀ R₁ : G.Dart → F2) (LX L₃ LY L₂ L₀ L₁ : List G.Dart),
        Splits R s X R₃ LX L₃ ∧ Splits R X Y R₂ LY L₂ ∧ Splits R Y T₀ R₁ L₀ L₁ ∧ T₀ d = 1 ∧
          T₀ = ind (orbit R d) ∧
        (∀ x ∈ LX.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
        (∀ x ∈ L₃.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) ∧
        (∀ x ∈ LY.map (fun d => d.fst), x ∈ LX.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₂.map (fun d => d.fst), x ∈ LX.map (fun d => d.fst) ∨
          x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst) ∧
        (∀ x ∈ L₀.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ x ∈ L₁.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst) ∧
        (∀ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d), (c ∈ LY ∧ c.symm ∈ L₂) ∨ (c.symm ∈ LY ∧ c ∈ L₂)) ∧
        (∀ c ∈ chordOf hr0 hpar hrs d, (c ∈ LX ∧ c.symm ∈ L₃) ∨ (c.symm ∈ LX ∧ c ∈ L₃)) ∧
        (∀ c ∈ LX, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) ∧ (∀ c ∈ L₃, c ∈ B.L ∨ c ∈ chordOf hr0 hpar hrs d ∨ c ∈ revWalk (chordOf hr0 hpar hrs d)) ∧ (∀ c ∈ LY, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₂, c ∈ LX ∨ c ∈ chord2 hr0 hpar hrs ((R.face ^ 2) d) ∨ c ∈ revWalk (chord2 hr0 hpar hrs ((R.face ^ 2) d))) ∧ (∀ c ∈ L₀, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) ∧ (∀ c ∈ L₁, c ∈ LY ∨ c = R.face d ∨ c = (R.face d).symm) := by
  obtain ⟨d, hd, tri, d12, d23, d13⟩ := tripod_step_arcs R hr0 hpar hrs tri3 hs arc hb
  exact ⟨d, hd, tri, d12, d23, d13, tripod_split_at R hG euler hr0 hpar hrs hs B hsB hout tri3 arc hd tri d12 d23 d13⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Number of darts of a region. -/
noncomputable def size (x : G.Dart → F2) : ℕ := (Finset.univ.filter fun e => x e = 1).card

theorem size_lt {x s : G.Dart → F2} (sub : ∀ e, x e = 1 → s e = 1) {d : G.Dart} (hd : s d = 1)
    (hx : x d ≠ 1) : size x < size s := by
  apply Finset.card_lt_card
  refine ⟨fun e he => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact sub e he, ?_⟩
  intro h
  have := h (by simp [hd] : d ∈ Finset.univ.filter fun e => s e = 1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact hx this

variable {R : Rotation G}

/-- The three regions of a tripod step are smaller than the region. -/
theorem split_sizes {s X R₃ Y R₂ T₀ R₁ : G.Dart → F2} {LX L₃ LY L₂ L₀ L₁ : List G.Dart}
    {d : G.Dart} (hd : s d = 1) (sp₃ : Splits R s X R₃ LX L₃) (sp₂ : Splits R X Y R₂ LY L₂)
    (sp₁ : Splits R Y T₀ R₁ L₀ L₁) (t : T₀ d = 1) :
    size R₃ < size s ∧ size R₂ < size s ∧ size R₁ < size s := by
  have hY : Y d = 1 := sp₁.2.2.2.2.1 d t
  have hX : X d = 1 := sp₂.2.2.2.2.1 d hY
  have sub₂ : ∀ e, R₂ e = 1 → s e = 1 := fun e h => sp₃.2.2.2.2.1 e (sp₂.2.2.2.2.2.1 e h)
  have sub₁ : ∀ e, R₁ e = 1 → s e = 1 := fun e h =>
    sp₃.2.2.2.2.1 e (sp₂.2.2.2.2.1 e (sp₁.2.2.2.2.2.1 e h))
  refine ⟨size_lt sp₃.2.2.2.2.2.1 hd (fun h => sp₃.2.2.2.1 d ⟨hX, h⟩),
    size_lt sub₂ hd (fun h => sp₂.2.2.2.1 d ⟨hY, h⟩),
    size_lt sub₁ hd (fun h => sp₁.2.2.2.1 d ⟨t, h⟩)⟩

end Q33.PhaseC


namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

theorem chord2_vert {e : G.Dart} {x : V} (hx : x ∈ (chord2 hr0 hpar hrs e).map fun e => e.fst) :
    OnPath hr0 hpar hrs e.fst x ∨ x = hit hr0 hpar hrs e.fst ∨ x = e.fst := by
  unfold chord2 at hx
  rw [List.map_append, revWalk_fsts] at hx
  rcases List.mem_append.mp hx with h|h
  · rw [List.mem_reverse] at h
    rcases (snd_mem hr0 hpar hrs h).1 with o|o
    · exact .inl o
    · exact .inr (.inl o)
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h; exact .inr (.inr h)

/-- An interior vertex of the region not on a tree path is none of the special
vertices of that path. -/
theorem off_path {v w : V} (hv : Interior s v) (hw : ¬ OnPath hr0 hpar hrs w v) :
    v ≠ hit hr0 hpar hrs w ∧ v ≠ w := by
  refine ⟨fun e => hit_not_interior hr0 hpar hrs w (e ▸ hv), fun e => ?_⟩
  subst e
  rcases self_onPath_or hr0 hpar hrs (v := v) with o|⟨_, ni⟩
  · exact hw o
  · exact ni hv

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

omit [Fintype V] in
theorem face_fst_cases (tri3 : ∀ e, (R.face ^ 3) e = e) {d e : G.Dart} (h : R.SameFace d e) :
    e.fst = d.fst ∨ e.fst = d.snd ∨ e.fst = (R.face d).snd := by
  obtain ⟨n, rfl⟩ := h
  have fst1 : ∀ x : G.Dart, (R.face x).fst = x.snd := fun x => by rw [R.face_apply, R.fst_next]; rfl
  have per : ∀ k, (R.face ^ (3 * k)) d = d := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [show 3 * (k + 1) = 3 + 3 * k by ring, pow_add, Equiv.Perm.mul_apply, ih, tri3]
  rw [← Nat.mod_add_div n 3, pow_add, Equiv.Perm.mul_apply, per]
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 3
  · exact .inl rfl
  · rw [pow_one, fst1]; exact .inr (.inl rfl)
  · rw [pow_two, Equiv.Perm.mul_apply, fst1]; exact .inr (.inr rfl)

/-- The side of `x = y + z` determined by a vertex off the boundary of `y`. -/
theorem side_of_split {x y z : G.Dart → F2} (hy : y ∈ Inv R) (sum : y + z = x) {v : V}
    (hx : Interior x v) (off : OffBoundary y v) : Interior y v ∨ Interior z v := by
  rcases interior_or_exterior R hy off with h|h
  · exact .inl h
  · right; intro e he
    have := congrFun sum e
    simp only [Pi.add_apply, h e he, zero_add] at this
    rw [this]; exact hx e he

include hG in
/-- **Partition.** An interior vertex of the region off the three tree paths is
interior to one of the regions `R₃, R₂, R₁`. -/
theorem step_partition (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e) {d : G.Dart}
    {X R₃ Y R₂ T₀ R₁ : G.Dart → F2} {LX L₃ LY L₂ L₀ L₁ : List G.Dart}
    (sp₃ : Splits R s X R₃ LX L₃) (sp₂ : Splits R X Y R₂ LY L₂) (sp₁ : Splits R Y T₀ R₁ L₀ L₁)
    (t : T₀ d = 1) (tf : T₀ = ind (orbit R d))
    (VX : ∀ x ∈ LX.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst)
    (VY : ∀ x ∈ LY.map (fun d => d.fst), x ∈ LX.map (fun d => d.fst) ∨
      x ∈ (chord2 hr0 hpar hrs ((R.face ^ 2) d)).map fun d => d.fst)
    (V0 : ∀ x ∈ L₀.map (fun d => d.fst), x ∈ LY.map (fun d => d.fst) ∨ x = (R.face d).fst)
    {v : V} (hv : Interior s v) (hdart : ∃ e : G.Dart, e.fst = v)
    (n1 : ¬ OnPath hr0 hpar hrs d.fst v) (n2 : ¬ OnPath hr0 hpar hrs d.snd v)
    (n3 : ¬ OnPath hr0 hpar hrs (R.face d).snd v) :
    Interior R₃ v ∨ Interior R₂ v ∨ Interior R₁ v := by
  have fst1 : ∀ x : G.Dart, (R.face x).fst = x.snd := fun x => by rw [R.face_apply, R.fst_next]; rfl
  obtain ⟨hX, -, sum₃, -, sX, -, -, -, dX, cX⟩ := sp₃
  obtain ⟨hY, -, sum₂, -, sY, -, -, -, dY, cY⟩ := sp₂
  obtain ⟨hT, -, sum₁, -, sT, -, -, -, dT, cT⟩ := sp₁
  have hYd : Y d = 1 := sT d t
  have hXd : X d = 1 := sY d hYd
  have z : ∀ {a b : G.Dart → F2}, (∀ e, a e = 1 → b e = 1) → b d_out = 0 → a d_out = 0 := by
    intro a b sub hb
    rcases F2_cases (a d_out) with q|q; exact q; exact absurd (sub _ q) (by rw [hb]; decide)
  have Xo := z sX hout
  have Yo := z sY Xo
  have To := z sT Yo
  let BX := Bdry.ofClosed cX (closed_length R hG cX hX dX Xo hXd)
  let BY := Bdry.ofClosed cY (closed_length R hG cY hY dY Yo hYd)
  let B0 := Bdry.ofClosed cT (closed_length R hG cT hT dT To t)
  have p1 := off_path hr0 hpar hrs hv n1
  have p2 := off_path hr0 hpar hrs hv n2
  have p3 := off_path hr0 hpar hrs hv n3
  have notLX : v ∉ LX.map fun d => d.fst := by
    intro hm
    rcases VX v hm with h|h
    · exact B.not_interior R hs hsB h hv
    · rcases chordOf_vert hr0 hpar hrs h with o|o|o|o
      · exact n1 o
      · exact p1.1 o
      · exact p1.2 o
      · exact n2 o
  have notLY : v ∉ LY.map fun d => d.fst := by
    intro hm
    rcases VY v hm with h|h
    · exact notLX h
    · have e3 : ((R.face ^ 2) d).fst = (R.face d).snd := by
        rw [pow_two, Equiv.Perm.mul_apply, fst1]
      rcases chord2_vert hr0 hpar hrs h with o|o|o <;> rw [e3] at o
      · exact n3 o
      · exact p3.1 o
      · exact p3.2 o
  have offX : OffBoundary X v := by
    by_cases h : OffBoundary X v
    · exact h
    · exact absurd (BX.mem_of_onBoundary R hX dX h) notLX
  rcases side_of_split R hX sum₃ hv offX with iX|i3
  · have offY : OffBoundary Y v := by
      by_cases h : OffBoundary Y v
      · exact h
      · exact absurd (BY.mem_of_onBoundary R hY dY h) notLY
    rcases side_of_split R hY sum₂ iX offY with iY|i2
    · have off0 : OffBoundary T₀ v := by
        by_cases h : OffBoundary T₀ v
        · exact h
        · exfalso
          rcases V0 v (B0.mem_of_onBoundary R hT dT h) with h'|h'
          · exact notLY h'
          · rw [fst1] at h'; exact p2.2 h'
      rcases side_of_split R hT sum₁ iY off0 with i0|i1
      · exfalso
        obtain ⟨e, he⟩ := hdart
        have h1 := i0 e he
        rw [tf] at h1
        simp only [ind, mem_orbit] at h1
        have sf : R.SameFace d e := by by_contra hn; rw [if_neg hn] at h1; exact absurd h1 (by decide)
        rcases face_fst_cases R tri3 sf with q|q|q <;> rw [he] at q
        · exact p1.2 q
        · exact p2.2 q
        · exact p3.2 q
      · exact .inr (.inr i1)
    · exact .inr (.inl i2)
  · exact .inl i3

end Q33.PhaseC
