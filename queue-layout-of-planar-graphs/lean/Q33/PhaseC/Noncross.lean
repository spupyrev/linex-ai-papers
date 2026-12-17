import Q33.PhaseC.Separation

/-!
# Intra-tripod noncrossing (proof of `thm:main`, intra-bag edges)

Two chords of a disk whose ends interleave on its boundary cycle cross. In
the form used here (`crossing`): a region `W` bounded by a simple cycle, a
second simple cycle `C₁` made of boundary edges of `W` and one chord `e₀` of
`W`, and an edge `xy` with `x` on `∂W` off `C₁` and `y` on `C₁` away from
`e₀`, whose dart at `y` lies in `W`, cannot coexist. The side of `C₁`
inside `W` contains every dart of `W` at `y` (`wedge`), but not the dart
`yx`, since `x` is outside it.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

theorem F2_self : ∀ t : F2, t + t = 0 := by decide

omit [Fintype V] in
/-- A vertex on the boundary of a region has a dart outside it. -/
theorem out_dart {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {u : V} (hu : ¬ OffBoundary Z u) :
    ∃ c : G.Dart, c.fst = u ∧ Z c = 0 := by
  unfold OffBoundary at hu; push_neg at hu
  obtain ⟨c, hc, h⟩ := hu
  change Z c + Z c.symm ≠ 0 at h
  rcases F2_cases (Z c) with q|q
  · exact ⟨c, hc, q⟩
  · refine ⟨R.next c, by rw [R.fst_next]; exact hc, ?_⟩
    have e : Z (R.face c.symm) = Z c.symm := hZ c.symm
    rw [R.face_apply, Dart.symm_symm] at e
    rw [e]
    rcases F2_cases (Z c.symm) with q'|q'
    · exact q'
    · rw [q, q'] at h; exact absurd rfl h

omit [Fintype V] in
/-- A vertex on the boundary of a region has a dart inside it. -/
theorem in_dart {Z : G.Dart → F2} (hZ : Z ∈ Inv R) {u : V} (hu : ¬ OffBoundary Z u) :
    ∃ c : G.Dart, c.fst = u ∧ Z c = 1 := by
  unfold OffBoundary at hu; push_neg at hu
  obtain ⟨c, hc, h⟩ := hu
  change Z c + Z c.symm ≠ 0 at h
  rcases F2_cases (Z c) with q|q
  · refine ⟨R.next c, by rw [R.fst_next]; exact hc, ?_⟩
    have e : Z (R.face c.symm) = Z c.symm := hZ c.symm
    rw [R.face_apply, Dart.symm_symm] at e
    rw [e]
    rcases F2_cases (Z c.symm) with q'|q'
    · rw [q, q'] at h; exact absurd rfl h
    · exact q'
  · exact ⟨c, hc, q⟩

/-- **Wedges.** If `Z ⊆ W` have the same boundary darts at `u` and `Z` has a
dart at `u`, then `Z` contains every dart of `W` at `u`. -/
theorem wedge {Z W : G.Dart → F2} (hZ : Z ∈ Inv R) (hW : W ∈ Inv R)
    (sub : ∀ e, Z e = 1 → W e = 1) {u : V} (agree : ∀ c : G.Dart, c.fst = u → D2 Z c = D2 W c)
    (hin : ∃ c : G.Dart, c.fst = u ∧ Z c = 1) {c : G.Dart} (hc : c.fst = u) (hWc : W c = 1) :
    Z c = 1 := by
  have hU : W + Z ∈ Inv R := (Inv R).add_mem hW hZ
  have off : OffBoundary (W + Z) u := by
    intro e he
    rw [map_add]
    change D2 W e + D2 Z e = 0
    rw [agree e he]; exact F2_self _
  rcases interior_or_exterior R hU off with hi|he
  · obtain ⟨c0, hc0, z1⟩ := hin
    have := hi c0 hc0
    simp only [Pi.add_apply, z1, sub c0 z1] at this
    exact absurd this (by decide)
  · have := he c hc
    simp only [Pi.add_apply, hWc] at this
    rcases F2_cases (Z c) with q|q
    · rw [q] at this; exact absurd this (by decide)
    · exact q

omit [Fintype V] in
/-- Every vertex of a boundary cycle is the end of one of its darts. -/
theorem Bdry.snd_of_vert (B : Bdry G) {v : V} (hv : v ∈ B.verts) : ∃ b ∈ B.L, b.snd = v := by
  have hne : B.L ≠ [] := by intro h; have := B.hm; simp [h] at this
  have hs := chain_snds_eq B.chain hne
  rw [B.wrap] at hs
  have hv' : v ∈ B.L.map fun d => d.snd := by
    rw [hs]
    unfold Bdry.verts at hv
    rw [fsts_cons' B.L hne] at hv
    rcases List.mem_cons.mp hv with h|h
    · exact List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _)
    · exact List.mem_append_left _ h
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hv'
  exact ⟨b, hb, e⟩

/-- No dart of a boundary cycle is the reverse of another. -/
theorem Bdry.ne_symm_of (B : Bdry G) {a b : G.Dart} (ha : a ∈ B.L) (hb : b ∈ B.L) :
    a ≠ b.symm := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hm := B.hm
  exact B.cyc.c_ne_symm ⟨i, by omega⟩ ⟨j, by omega⟩

/-- The darts of a boundary cycle at one of its vertices: the outgoing dart
and the reverse of the incoming one. -/
theorem Bdry.at_vert (B : Bdry G) {v : V} (hv : v ∈ B.verts) :
    ∃ a ∈ B.L, ∃ b ∈ B.L, a.fst = v ∧ b.snd = v ∧ a ≠ b.symm := by
  obtain ⟨a, ha, fa⟩ := List.mem_map.mp hv
  obtain ⟨b, hb, sb⟩ := B.snd_of_vert hv
  exact ⟨a, ha, b, hb, fa, sb, B.ne_symm_of ha hb⟩

variable (hG : G.Connected) (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
include hG euler

/-- **Crossing chords.** See the module docstring. -/
theorem crossing {W : G.Dart → F2} (hW : W ∈ Inv R) (BW : Bdry G) (hWB : D2 W = listChain BW.L)
    {d_out : G.Dart} (hout : W d_out = 0) (B1 : Bdry G) {e₀ : G.Dart}
    (We₀ : W e₀ = 1 ∨ W e₀.symm = 1)
    (on : ∀ e ∈ B1.L, e ≠ e₀ → e ∈ BW.L ∨ e.symm ∈ BW.L)
    {x y : V} (hxy : G.Adj x y) (hx : x ∉ B1.verts) (hxW : x ∈ BW.verts) (hy : y ∈ B1.verts)
    (hy0 : y ≠ e₀.fst ∧ y ≠ e₀.snd) (Wyx : W ⟨(y, x), hxy.symm⟩ = 1) : False := by
  have memBW : ∀ {b : G.Dart}, (b ∈ BW.L ∨ b.symm ∈ BW.L) → listChain BW.L b = 1 := by
    intro b hb
    rcases hb with h|h
    · exact BW.chain_one h
    · have := BW.chain_one_symm h; rwa [Dart.symm_symm] at this
  have inside : ∀ d, (B1.cyc.chain d = 1 ∨ (BW.cyc.chain + B1.cyc.chain) d = 1) →
      BW.cyc.chain d = 1 ∨ W d = 1 ∨ W d.symm = 1 := by
    have one : ∀ d, listChain B1.L d = 1 → BW.cyc.chain d = 1 ∨ W d = 1 ∨ W d.symm = 1 := by
      intro d hd
      obtain ⟨b, hb, e|e⟩ := listChain_supp (by rw [hd]; decide : listChain B1.L d ≠ 0)
      · subst e
        by_cases h0 : d = e₀
        · subst h0; exact .inr We₀
        · exact .inl (by rw [BW.cyc_chain]; exact memBW (on d hb h0))
      · subst e
        by_cases h0 : b = e₀
        · subst h0; rw [Dart.symm_symm]; exact .inr We₀.symm
        · left; rw [BW.cyc_chain]; apply memBW
          rw [Dart.symm_symm]; exact (on b hb h0).symm
    intro d hd
    rw [B1.cyc_chain] at hd
    rcases hd with h|h
    · exact one d h
    · change BW.cyc.chain d + listChain B1.L d = 1 at h
      rcases F2_cases (listChain B1.L d) with q|q
      · rw [q, add_zero] at h; exact .inl h
      · exact one d q
  obtain ⟨x₁, hx₁, x₂, -, d₁, -, -, -, s₁, -⟩ := chord_split R hG euler BW.cyc hW
    (by rw [BW.cyc_chain]; exact hWB) hout (B1.cyc.chain_mem)
    ((Sym G).add_mem BW.cyc.chain_mem B1.cyc.chain_mem) B1.cyc.D1_chain
    (by rw [map_add, BW.cyc.D1_chain, B1.cyc.D1_chain, add_zero])
    (by funext e; simp only [Pi.add_apply]; rw [add_comm (BW.cyc.chain e), ← add_assoc, F2_self, zero_add])
    inside
  rw [B1.cyc_chain] at d₁
  -- `x` is outside the part `x₁`
  have offx : OffBoundary x₁ x := by
    intro c hc
    rw [d₁]
    by_cases h : listChain B1.L c = 0
    · exact h
    · exact absurd (hc ▸ (B1.ends_of_chain h).1) hx
  have extx : ∀ c : G.Dart, c.fst = x → x₁ c = 0 := by
    rcases interior_or_exterior R hx₁ offx with hi|he
    · exfalso
      obtain ⟨c, hc, w0⟩ := out_dart R hW (onBoundary_of_mem BW hWB hxW)
      have := s₁ c (hi c hc)
      rw [w0] at this; exact absurd this (by decide)
    · exact he
  have e0 : x₁ ⟨(y, x), hxy.symm⟩ = 0 := by
    have h1 := offx (⟨(x, y), hxy⟩ : G.Dart) rfl
    change x₁ (⟨(x, y), hxy⟩ : G.Dart) + x₁ (⟨(x, y), hxy⟩ : G.Dart).symm = 0 at h1
    rw [extx _ rfl, zero_add] at h1
    exact h1
  -- at `y`, the part `x₁` and `W` have the same boundary darts
  obtain ⟨a, ha, b, hb, fa, sb, hab⟩ := B1.at_vert hy
  have a0 : a ≠ e₀ := fun h => hy0.1 (by rw [← fa, h])
  have b0 : b ≠ e₀ := fun h => hy0.2 (by rw [← sb, h])
  have bs : b.symm.fst = y := sb
  have aW := on a ha a0
  have bW : b.symm ∈ BW.L ∨ b.symm.symm ∈ BW.L := by rw [Dart.symm_symm]; exact (on b hb b0).symm
  have a1 : listChain B1.L a = 1 := B1.chain_one ha
  have b1 : listChain B1.L b.symm = 1 := B1.chain_one_symm hb
  have agree : ∀ c : G.Dart, c.fst = y → D2 x₁ c = D2 W c := by
    intro c hc
    rw [d₁, hWB]
    have two1 : listChain B1.L c ≠ 0 → c = a ∨ c = b.symm := by
      intro h
      obtain ⟨b', hb', e|e⟩ := listChain_supp h
      · subst e
        exact B1.cycle_two fa bs hc (.inl ha) (.inr (by rw [Dart.symm_symm]; exact hb)) (.inl hb') hab
      · subst e
        exact B1.cycle_two fa bs hc (.inl ha) (.inr (by rw [Dart.symm_symm]; exact hb))
          (.inr (by rw [Dart.symm_symm]; exact hb')) hab
    have two2 : listChain BW.L c ≠ 0 → c = a ∨ c = b.symm := by
      intro h
      obtain ⟨b', hb', e|e⟩ := listChain_supp h
      · subst e; exact BW.cycle_two fa bs hc aW bW (.inl hb') hab
      · subst e
        exact BW.cycle_two fa bs hc aW bW (.inr (by rw [Dart.symm_symm]; exact hb')) hab
    by_cases h1 : listChain B1.L c = 0
    · by_cases h2 : listChain BW.L c = 0
      · rw [h1, h2]
      · rcases two2 h2 with rfl|rfl
        · exact absurd a1 (by rw [h1]; decide)
        · exact absurd b1 (by rw [h1]; decide)
    · rcases two1 h1 with rfl|rfl
      · rw [a1, memBW aW]
      · rw [b1, memBW bW]
  have hin : ∃ c : G.Dart, c.fst = y ∧ x₁ c = 1 := by
    apply in_dart R hx₁
    intro off
    have := off a fa
    rw [d₁, a1] at this
    exact absurd this (by decide)
  have := wedge R hx₁ hW s₁ agree hin (c := ⟨(y, x), hxy.symm⟩) rfl Wyx
  rw [e0] at this
  exact absurd this (by decide)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {lay : V → ℕ}
  (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- The cycle through a rung `a b` between two tree paths joined at the bottom
by the dart `f` from `v₂` to `v₁`: `a b`, down to `v₂`, `f`, up to `a`. -/
def ladder (v₁ v₂ : V) (i j : ℕ) (h₁ : ∀ k < i + 1, par^[k] v₁ ≠ r)
    (h₂ : ∀ k < j, par^[k] v₂ ≠ r) (f : G.Dart) (g : G.Adj (par^[i + 1] v₁) (par^[j] v₂)) :
    List G.Dart :=
  ⟨(_, _), g⟩ :: (revWalk (upDarts hpar v₂ j h₂) ++ f :: upDarts hpar v₁ (i + 1) h₁)

theorem ladder_fst_iff {v₁ v₂ : V} {i j : ℕ} {h₁ h₂} {f : G.Dart} (hf : f.fst = v₂)
    {g : G.Adj (par^[i + 1] v₁) (par^[j] v₂)} {x : V} :
    x ∈ (ladder hpar v₁ v₂ i j h₁ h₂ f g).map (fun d => d.fst) ↔
      x = par^[i + 1] v₁ ∨ (∃ k ≤ j, x = par^[k] v₂) ∨ (∃ k ≤ i, x = par^[k] v₁) := by
  simp only [ladder, List.map_cons, List.map_append, List.mem_cons, List.mem_append, revWalk_fsts,
    List.mem_reverse]
  constructor
  · rintro (h|h|h|h)
    · exact .inl h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk, -, h2⟩ := upDarts_mem hpar he
      exact .inr (.inl ⟨k + 1, by omega, h2⟩)
    · exact .inr (.inl ⟨0, Nat.zero_le _, by rw [h, hf]; rfl⟩)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk, h1, -⟩ := upDarts_mem hpar he
      exact .inr (.inr ⟨k, by omega, h1⟩)
  · rintro (h|⟨k, hk, rfl⟩|⟨k, hk, rfl⟩)
    · exact .inl h
    · rcases Nat.eq_zero_or_pos k with rfl|hk0
      · exact .inr (.inr (.inl (by rw [hf]; rfl)))
      · refine .inr (.inl (List.mem_map.mpr ⟨(upDarts hpar v₂ j h₂)[k - 1]'(by
          rw [upDarts_length]; omega), List.getElem_mem _, ?_⟩))
        rw [(upDarts_get hpar v₂ j h₂ (k - 1) _).2]; congr 1; omega
    · refine .inr (.inr (.inr (List.mem_map.mpr ⟨(upDarts hpar v₁ (i + 1) h₁)[k]'(by
        rw [upDarts_length]; omega), List.getElem_mem _, ?_⟩)))
      exact (upDarts_get hpar v₁ (i + 1) h₁ k _).1

include hpar in
/-- Iterates of the parent map along a path are distinct. -/
theorem iter_inj {v : V} {k k' n : ℕ} (h : ∀ m < n, par^[m] v ≠ r) (hk : k ≤ n) (hk' : k' ≤ n)
    (e : par^[k] v = par^[k'] v) : k = k' := by
  have a := lay_iter hpar v k (fun m hm => h m (by omega))
  have b := lay_iter hpar v k' (fun m hm => h m (by omega))
  rw [e] at a
  omega

theorem ladder_closed {v₁ v₂ : V} {i j : ℕ} {h₁ h₂} {f : G.Dart} (hf : f.fst = v₂)
    (hf' : f.snd = v₁) {g : G.Adj (par^[i + 1] v₁) (par^[j] v₂)}
    (disj : ∀ k ≤ i + 1, ∀ k' ≤ j, par^[k] v₁ ≠ par^[k'] v₂) :
    Closed (ladder hpar v₁ v₂ i j h₁ h₂ f g) := by
  have U1ne : upDarts hpar v₁ (i + 1) h₁ ≠ [] := by
    intro h; have := upDarts_length hpar v₁ (i + 1) h₁; rw [h] at this; simp at this
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · -- chain
    unfold ladder
    rw [List.chain'_cons']
    refine ⟨?_, ?_⟩
    · intro y hy
      by_cases hj : j = 0
      · subst hj
        simp only [upDarts, List.ofFn_zero, revWalk, List.reverse_nil, List.map_nil,
          List.nil_append, List.head?_cons, Option.mem_some_iff] at hy
        subst hy; rw [hf]; rfl
      · have hne : upDarts hpar v₂ j h₂ ≠ [] := by
          intro h; have := upDarts_length hpar v₂ j h₂; rw [h] at this; simp at this; omega
        rw [List.head?_append_of_ne_nil _ (revWalk_ne hne), List.head?_eq_head (revWalk_ne hne),
          Option.mem_some_iff] at hy
        subst hy
        rw [revWalk_head hne]
        simp only [Dart.symm_toProd, Prod.fst_swap]
        rw [List.getLast_eq_getElem, (upDarts_get hpar v₂ j h₂ _ _).2]
        congr 1; rw [upDarts_length]; omega
    · refine List.chain'_append.mpr ⟨revWalk_chain (upDarts_chain hpar _ _ _), ?_, ?_⟩
      · rw [List.chain'_cons']
        refine ⟨?_, upDarts_chain hpar _ _ _⟩
        intro y hy
        rw [List.head?_eq_head U1ne, Option.mem_some_iff] at hy
        subst hy
        rw [hf', List.head_eq_getElem, (upDarts_get hpar v₁ (i + 1) h₁ 0 _).1]; rfl
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hy
        by_cases hj : j = 0
        · subst hj; simp [upDarts, revWalk] at hx
        · have hne : upDarts hpar v₂ j h₂ ≠ [] := by
            intro h; have := upDarts_length hpar v₂ j h₂; rw [h] at this; simp at this; omega
          rw [List.getLast?_eq_getLast (revWalk_ne hne), Option.mem_some_iff] at hx
          subst hx
          rw [revWalk_getLast hne]
          simp only [Dart.symm_toProd, Prod.snd_swap]
          rw [hf, List.head_eq_getElem, (upDarts_get hpar v₂ j h₂ 0 _).1]; rfl
  · -- wrap
    unfold ladder
    rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons U1ne, List.getLast_eq_getElem, (upDarts_get hpar v₁ (i + 1) h₁ _ _).2]
    simp only [List.head_cons]
    rw [upDarts_length, show i + 1 - 1 + 1 = i + 1 by omega]; rfl
  · -- nodup
    have nd2 := upDarts_snd_nodup hpar v₂ j h₂
    have nd1 := upDarts_nodup hpar v₁ (i + 1) h₁
    unfold ladder
    simp only [List.map_cons, List.map_append, revWalk_fsts]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, List.nodup_reverse.mpr nd2, List.nodup_cons.mpr ⟨?_, nd1⟩, ?_⟩
    · intro hm
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hm
      rcases hm with h|h|h
      · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
        obtain ⟨k, hk, -, h2⟩ := upDarts_mem hpar he
        exact disj (i + 1) le_rfl (k + 1) (by omega) (h'.symm.trans h2)
      · exact disj (i + 1) le_rfl 0 (Nat.zero_le _) (h.trans (by rw [hf]; rfl))
      · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
        obtain ⟨k, hk, h1, -⟩ := upDarts_mem hpar he
        have := iter_inj hpar h₁ (le_refl (i + 1)) (by omega : k ≤ i + 1) (h'.symm.trans h1)
        omega
    · intro hm
      obtain ⟨e, he, h'⟩ := List.mem_map.mp hm
      obtain ⟨k, hk, h1, -⟩ := upDarts_mem hpar he
      exact disj k (by omega) 0 (Nat.zero_le _) (h1.symm.trans (h'.trans (by rw [hf]; rfl)))
    · intro x hx hy
      rw [List.mem_reverse] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, -, h2⟩ := upDarts_mem hpar he
      rcases List.mem_cons.mp hy with h|h
      · rw [h2, hf] at h
        have := iter_inj hpar (fun m hm => h₂ m (by omega)) (by omega : k + 1 ≤ k + 1)
          (Nat.zero_le _) h
        omega
      · obtain ⟨e', he', h'⟩ := List.mem_map.mp h
        obtain ⟨k', hk', h1', -⟩ := upDarts_mem hpar he'
        exact disj k' (by omega) (k + 1) (by omega) (h1'.symm.trans (h'.trans h2))

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- A dart of a prefix of a tree path is a dart of the tree path. -/
theorem upDarts_sub {v : V} {n : ℕ} {h} (hn : n ≤ hitN hr0 hpar hrs v) {e : G.Dart}
    (he : e ∈ upDarts hpar v n h) : e ∈ pathTo hr0 hpar hrs v := by
  obtain ⟨k, hk, h1, h2⟩ := upDarts_mem hpar he
  have hl : k < (pathTo hr0 hpar hrs v).length := by rw [pathTo_length]; omega
  have g := upDarts_get hpar v _ (iter_ne_root hr0 hpar hrs v) k hl
  have : e = (pathTo hr0 hpar hrs v)[k] := by
    apply (Dart.ext_iff _ _).mpr
    apply Prod.ext
    · rw [h1]; exact g.1.symm
    · rw [h2]; exact g.2.symm
  rw [this]; exact List.getElem_mem _

/-- Vertices of a tree path, by layer. -/
theorem onPath_layer {v a e : V} (ha : OnPath hr0 hpar hrs v a) (he : OnPath hr0 hpar hrs v e)
    (hl : lay a + 1 = lay e) :
    ∃ i, i + 1 < hitN hr0 hpar hrs v ∧ e = par^[i] v ∧ a = par^[i + 1] v := by
  obtain ⟨ka, hka, rfl⟩ := ha
  obtain ⟨ke, hke, rfl⟩ := he
  have la := lay_iter hpar v ka (fun m hm => iter_ne_root hr0 hpar hrs v m (by omega))
  have le := lay_iter hpar v ke (fun m hm => iter_ne_root hr0 hpar hrs v m (by omega))
  refine ⟨ke, by omega, rfl, by congr 1; omega⟩

include hG euler in
/-- **Noncrossing** for the first two tree paths of a tripod: no two edges
join them across two consecutive layers in opposite directions. -/
theorem noncross12 (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e) (arc : V → Fin 3)
    {d : G.Dart} (hd : s d = 1) (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {a b c e : V} (hab : G.Adj a b) (hce : G.Adj c e)
    (ha : OnPath hr0 hpar hrs d.fst a) (he : OnPath hr0 hpar hrs d.fst e)
    (hb : OnPath hr0 hpar hrs d.snd b) (hc : OnPath hr0 hpar hrs d.snd c)
    (lae : lay a + 1 = lay e) (lcb : lay c + 1 = lay b) : False := by
  obtain ⟨X, R₃, Y, R₂, T₀, R₁, LX, L₃, LY, L₂, L₀, L₁, sp₃, sp₂, sp₁, t, tf, VX, V3, VY, V2, V0, V1,
    mc2, mc1, -, -, DY, -, -, -⟩ :=
    tripod_split_at R hG euler hr0 hpar hrs hs B hsB hout tri3 arc hd tri d12 d23 d13
  have hw : ∀ {x y : V}, arc (hit hr0 hpar hrs x) ≠ arc (hit hr0 hpar hrs y) →
      hit hr0 hpar hrs x ≠ hit hr0 hpar hrs y := fun h e => h (by rw [e])
  have ext1 := ext_R1 R hG hr0 hpar hrs tri3 hs B hsB hout (hw tri.1) (hw tri.2.2) d12 d13
    sp₃ sp₂ sp₁ t tf mc1 mc2 DY
  have ext2 := ext_R2 R hG hr0 hpar hrs tri3 hs B hsB hout hd (hw tri.1) d12 d23 sp₃ sp₂ sp₁ t
    mc1 DY
  obtain ⟨hX, h₃, sum₃, dis₃, sX, s₃, dL₃, cL₃, dLX, cLX⟩ := sp₃
  obtain ⟨hY, h₂, sum₂, dis₂, sY, s₂, dL₂, cL₂, dLY, cLY⟩ := sp₂
  obtain ⟨hT, h₁, sum₁, dis₁, sT, s₁, dL₁, cL₁, dL₀, cL₀⟩ := sp₁
  obtain ⟨i, hi, rfl, rfl⟩ := onPath_layer hr0 hpar hrs ha he lae
  obtain ⟨j, hj, rfl, rfl⟩ := onPath_layer hr0 hpar hrs hc hb lcb
  set v₁ := d.fst
  set v₂ := d.snd
  have p1 : ∀ k < hitN hr0 hpar hrs v₁, OnPath hr0 hpar hrs v₁ (par^[k] v₁) := fun k hk => ⟨k, hk, rfl⟩
  have p2 : ∀ k < hitN hr0 hpar hrs v₂, OnPath hr0 hpar hrs v₂ (par^[k] v₂) := fun k hk => ⟨k, hk, rfl⟩
  have disj : ∀ k ≤ i + 1, ∀ k' ≤ j, par^[k] v₁ ≠ par^[k'] v₂ := fun k hk k' hk' h =>
    d12 _ ⟨p1 k (by omega), h ▸ p2 k' (by omega)⟩
  -- the location of the rungs
  have tri0 : ∀ g : G.Dart, T₀ g = 1 → g = d ∨ g = R.face d ∨ g = R.face (R.face d) := by
    intro g hg
    rw [tf] at hg
    simp only [ind] at hg
    split_ifs at hg with hm
    · rw [mem_orbit, sameFace_tri R tri3] at hm
      simpa using hm
    · exact absurd hg (by decide)
  have f1 : (R.face d).fst = v₂ := face_fst' R d
  have f2 : (R.face (R.face d)).snd = v₁ := by
    have := face_fst' R (R.face (R.face d))
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
    exact this.symm
  have on1 : ∀ {x}, OnPath hr0 hpar hrs v₁ x → ∀ c : G.Dart, c.fst = x → R₁ c = 0 := fun {x} h => ext1 x h
  have on2 : ∀ {x}, OnPath hr0 hpar hrs v₂ x → ∀ c : G.Dart, c.fst = x → R₂ c = 0 := fun {x} h => ext2 x h
  have loc : ∀ g : G.Dart, ((OnPath hr0 hpar hrs v₁ g.fst ∧ OnPath hr0 hpar hrs v₂ g.snd) ∨
      (OnPath hr0 hpar hrs v₂ g.fst ∧ OnPath hr0 hpar hrs v₁ g.snd)) → T₀ g ≠ 1 → R₃ g = 1 := by
    intro g hg hT0
    have sg : s g = 1 := by
      rcases hg with h|h
      · exact onPath_interior hr0 hpar hrs h.1 g rfl
      · exact onPath_interior hr0 hpar hrs h.1 g rfl
    have r2 : R₂ g = 0 := by
      rcases hg with h|h
      · rw [← h₂ g]; exact on2 h.2 _ (face_fst' R g)
      · exact on2 h.1 g rfl
    have r1 : R₁ g = 0 := by
      rcases hg with h|h
      · exact on1 h.1 g rfl
      · rw [← h₁ g]; exact on1 h.2 _ (face_fst' R g)
    have t0 : T₀ g = 0 := by rcases F2_cases (T₀ g) with q|q; exact q; exact absurd q hT0
    have y0 : Y g = 0 := by rw [← sum₁]; simp only [Pi.add_apply, t0, r1]; rfl
    have x0 : X g = 0 := by rw [← sum₂]; simp only [Pi.add_apply, y0, r2]; rfl
    have := congrFun sum₃ g
    simp only [Pi.add_apply, x0, zero_add] at this
    rw [this]; exact sg
  have pv1 : OnPath hr0 hpar hrs v₁ v₁ := p1 0 (by omega)
  have pv2 : OnPath hr0 hpar hrs v₂ v₂ := p2 0 (by omega)
  have Rab : R₃ ⟨(_, _), hab⟩ = 1 := by
    refine loc _ (.inl ⟨p1 _ hi, p2 _ (by omega)⟩) (fun h => ?_)
    rcases tri0 _ h with h'|h'|h'
    · have : par^[i + 1] v₁ = par^[0] v₁ := congrArg (·.fst) h'
      exact absurd (iter_inj hpar (iter_ne_root hr0 hpar hrs v₁) (by omega : i + 1 ≤ _)
        (Nat.zero_le _) this) (by omega)
    · have : par^[i + 1] v₁ = v₂ := (congrArg (·.fst) h').trans f1
      exact d12 v₂ ⟨this ▸ p1 (i + 1) hi, pv2⟩
    · have : par^[j] v₂ = v₁ := (congrArg (·.snd) h').trans f2
      exact d12 v₁ ⟨pv1, this ▸ p2 j (by omega)⟩
  have Rec : R₃ ⟨(_, _), hce.symm⟩ = 1 := by
    refine loc _ (.inl ⟨p1 _ (by omega), p2 _ hj⟩) (fun h => ?_)
    rcases tri0 _ h with h'|h'|h'
    · have : par^[j + 1] v₂ = par^[0] v₂ := congrArg (·.snd) h'
      exact absurd (iter_inj hpar (iter_ne_root hr0 hpar hrs v₂) (by omega : j + 1 ≤ _)
        (Nat.zero_le _) this) (by omega)
    · have : par^[i] v₁ = v₂ := (congrArg (·.fst) h').trans f1
      exact d12 v₂ ⟨this ▸ p1 i (by omega), pv2⟩
    · have : par^[j + 1] v₂ = v₁ := (congrArg (·.snd) h').trans f2
      exact d12 v₁ ⟨pv1, this ▸ p2 (j + 1) hj⟩
  -- the two cycles
  have R3o : R₃ d_out = 0 := by
    rcases F2_cases (R₃ d_out) with q|q; exact q; exact absurd (s₃ _ q) (by rw [hout]; decide)
  let BW := Bdry.ofClosed cL₃ (closed_length R hG cL₃ h₃ dL₃ R3o Rab)
  have h1 : ∀ k < i + 1, par^[k] v₁ ≠ r := fun k hk => iter_ne_root hr0 hpar hrs v₁ k (by omega)
  have h2 : ∀ k < j, par^[k] v₂ ≠ r := fun k hk => iter_ne_root hr0 hpar hrs v₂ k (by omega)
  have cl := ladder_closed hpar (h₁ := h1) (h₂ := h2) (f := d.symm) rfl rfl (g := hab) disj
  have len : 3 ≤ (ladder hpar v₁ v₂ i j h1 h2 d.symm hab).length := by
    simp [ladder, revWalk, upDarts_length]; omega
  let B1 := Bdry.ofClosed cl len
  have hCW : chordOf hr0 hpar hrs d = revWalk (pathTo hr0 hpar hrs d.fst) ++
      (d :: pathTo hr0 hpar hrs d.snd) := rfl
  have onL3 : ∀ g ∈ chordOf hr0 hpar hrs d, g ∈ BW.L ∨ g.symm ∈ BW.L := fun g hg =>
    (mc1 g hg).elim (fun h => .inr h.2) (fun h => .inl h.2)
  have on : ∀ g ∈ B1.L, g ≠ ⟨(_, _), hab⟩ → g ∈ BW.L ∨ g.symm ∈ BW.L := by
    intro g hg hne
    change g ∈ ladder hpar v₁ v₂ i j h1 h2 d.symm hab at hg
    simp only [ladder, List.mem_cons, List.mem_append] at hg
    rcases hg with h|h|h|h
    · exact absurd h hne
    · rw [mem_revWalk] at h
      have := onL3 _ (by rw [hCW]; exact List.mem_append_right _ (List.mem_cons_of_mem _
        (upDarts_sub hr0 hpar hrs (v := v₂) (n := j) (by omega) h)))
      rw [Dart.symm_symm] at this; exact this.symm
    · subst h
      have := onL3 d (by rw [hCW]; exact List.mem_append_right _ List.mem_cons_self)
      rw [Dart.symm_symm]; exact this.symm
    · have := onL3 g.symm (by
        rw [hCW]; apply List.mem_append_left
        rw [mem_revWalk, Dart.symm_symm]
        exact upDarts_sub hr0 hpar hrs (v := v₁) (n := i + 1) (by omega) h)
      rw [Dart.symm_symm] at this; exact this.symm
  -- the crossing
  have vB1 : ∀ x, x ∈ B1.verts ↔ x = par^[i + 1] v₁ ∨ (∃ k ≤ j, x = par^[k] v₂) ∨
      (∃ k ≤ i, x = par^[k] v₁) := fun x =>
    ladder_fst_iff hpar (v₁ := v₁) (v₂ := v₂) (i := i) (j := j) (h₁ := h1) (h₂ := h2) (f := d.symm)
      (g := hab) rfl
  apply crossing R hG euler h₃ BW dL₃ R3o B1 (e₀ := ⟨(_, _), hab⟩) (.inl Rab) on hce
    (x := par^[j + 1] v₂) (y := par^[i] v₁)
  · rw [vB1]
    rintro (h|⟨k, hk, h⟩|⟨k, hk, h⟩)
    · exact d12 (par^[j + 1] v₂) ⟨by rw [h]; exact p1 _ hi, p2 _ hj⟩
    · exact absurd (iter_inj hpar (iter_ne_root hr0 hpar hrs v₂) (by omega : j + 1 ≤ _)
        (by omega : k ≤ _) h) (by omega)
    · exact d12 (par^[j + 1] v₂) ⟨by rw [h]; exact p1 k (by omega), p2 _ hj⟩
  · have hm : par^[j + 1] v₂ ∈ (chordOf hr0 hpar hrs d).map fun g => g.fst := by
      rw [chordOf_fsts]
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(pathTo hr0 hpar hrs v₂)[j + 1]'(by rw [pathTo_length]; exact hj),
        List.getElem_mem _, (upDarts_get hpar v₂ _ _ (j + 1) _).1⟩
    obtain ⟨g, hg, hgf⟩ := List.mem_map.mp hm
    rcases onL3 g hg with h|h
    · exact hgf ▸ BW.fst_mem h
    · have := BW.snd_mem h
      simp only [Dart.symm_toProd, Prod.snd_swap] at this
      exact hgf ▸ this
  · rw [vB1]; exact .inr (.inr ⟨i, le_rfl, rfl⟩)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : par^[i] v₁ = par^[i + 1] v₁ := h
      exact absurd (iter_inj hpar (iter_ne_root hr0 hpar hrs v₁) (by omega : i ≤ _)
        (by omega : i + 1 ≤ _) h') (by omega)
    · have h' : par^[i] v₁ = par^[j] v₂ := h
      exact d12 (par^[j] v₂) ⟨by rw [← h']; exact p1 i (by omega), p2 j (by omega)⟩
  · exact Rec

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG euler in
/-- **Noncrossing** for any two tree paths of a tripod. The corners
`![d.fst, d.snd, (φ d).snd]` name the paths. -/
theorem noncross_tripod (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e) (arc : V → Fin 3)
    {d : G.Dart} (hd : s d = 1) (tri : Trichromatic R (arc ∘ hit hr0 hpar hrs) d)
    (d12 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {p q : Fin 3} (hpq : p ≠ q) {a b c e : V} (hab : G.Adj a b) (hce : G.Adj c e)
    (ha : OnPath hr0 hpar hrs (![d.fst, d.snd, (R.face d).snd] p) a)
    (he : OnPath hr0 hpar hrs (![d.fst, d.snd, (R.face d).snd] p) e)
    (hb : OnPath hr0 hpar hrs (![d.fst, d.snd, (R.face d).snd] q) b)
    (hc : OnPath hr0 hpar hrs (![d.fst, d.snd, (R.face d).snd] q) c)
    (lae : lay a + 1 = lay e) (lcb : lay c + 1 = lay b) : False := by
  have f1 : (R.face d).fst = d.snd := face_fst' R d
  have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
  have s3 : (R.face (R.face d)).snd = d.fst := by
    have := face_fst' R (R.face (R.face d))
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
    exact this.symm
  -- the rotated faces
  have nc : ∀ {x : G.Dart}, s x = 1 → Trichromatic R (arc ∘ hit hr0 hpar hrs) x →
      (∀ u, ¬ (OnPath hr0 hpar hrs x.fst u ∧ OnPath hr0 hpar hrs x.snd u)) →
      (∀ u, ¬ (OnPath hr0 hpar hrs x.snd u ∧ OnPath hr0 hpar hrs (R.face x).snd u)) →
      (∀ u, ¬ (OnPath hr0 hpar hrs x.fst u ∧ OnPath hr0 hpar hrs (R.face x).snd u)) →
      ∀ {a b c e : V}, G.Adj a b → G.Adj c e → OnPath hr0 hpar hrs x.fst a →
        OnPath hr0 hpar hrs x.fst e → OnPath hr0 hpar hrs x.snd b → OnPath hr0 hpar hrs x.snd c →
        lay a + 1 = lay e → lay c + 1 = lay b → False :=
    by
      intro x hx tx x12 x23 x13 a b c e hab hce ha he hb hc lae lcb
      exact noncross12 R hG euler hr0 hpar hrs hs B hsB hout tri3 arc hx tx x12 x23 x13 hab hce ha he
        hb hc lae lcb
  -- both orientations of a pair
  have both : ∀ {x : G.Dart}, s x = 1 → Trichromatic R (arc ∘ hit hr0 hpar hrs) x →
      (∀ u, ¬ (OnPath hr0 hpar hrs x.fst u ∧ OnPath hr0 hpar hrs x.snd u)) →
      (∀ u, ¬ (OnPath hr0 hpar hrs x.snd u ∧ OnPath hr0 hpar hrs (R.face x).snd u)) →
      (∀ u, ¬ (OnPath hr0 hpar hrs x.fst u ∧ OnPath hr0 hpar hrs (R.face x).snd u)) →
      ∀ {y z : V}, ((y = x.fst ∧ z = x.snd) ∨ (y = x.snd ∧ z = x.fst)) →
      ∀ {a b c e : V}, G.Adj a b → G.Adj c e → OnPath hr0 hpar hrs y a →
        OnPath hr0 hpar hrs y e → OnPath hr0 hpar hrs z b → OnPath hr0 hpar hrs z c →
        lay a + 1 = lay e → lay c + 1 = lay b → False := by
    intro x hx tx x12 x23 x13 y z hyz a b c e hab hce ha he hb hc lae lcb
    rcases hyz with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact nc hx tx x12 x23 x13 hab hce ha he hb hc lae lcb
    · exact nc hx tx x12 x23 x13 hce hab hc hb he ha lcb lae
  have t1 : Trichromatic R (arc ∘ hit hr0 hpar hrs) (R.face d) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Function.comp, f1, f2, s3, show R.face (R.face d) =
      R.face (R.face d) from rfl] at tri ⊢
    · exact tri.2.1
    · exact fun h => tri.2.2 h.symm
    · exact fun h => tri.1 h.symm
  have t2 : Trichromatic R (arc ∘ hit hr0 hpar hrs) (R.face (R.face d)) := by
    have s4 : (R.face (R.face (R.face d))).snd = d.snd := by
      rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Function.comp, f2, s3, s4] at tri ⊢
    · exact fun h => tri.2.2 h.symm
    · exact tri.1
    · exact fun h => tri.2.1 h.symm
  have s4 : (R.face (R.face (R.face d))).snd = d.snd := by
    rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3]
  have P1 := @both (R.face d) (by rw [hs]; exact hd) t1
    (fun u h => d23 u ⟨f1 ▸ h.1, h.2⟩)
    (fun u h => d13 u ⟨by rw [← s3]; exact h.2, h.1⟩)
    (fun u h => d12 u ⟨by rw [← s3]; exact h.2, by rw [← f1]; exact h.1⟩)
  have P2 := @both (R.face (R.face d)) (by rw [hs, hs]; exact hd) t2
    (fun u h => d13 u ⟨by rw [← s3]; exact h.2, by rw [← f2]; exact h.1⟩)
    (fun u h => d12 u ⟨by rw [← s3]; exact h.1, by rw [← s4]; exact h.2⟩)
    (fun u h => d23 u ⟨by rw [← s4]; exact h.2, by rw [← f2]; exact h.1⟩)
  fin_cases p <;> fin_cases q <;> simp at hpq ha he hb hc
  · exact both hd tri d12 d23 d13 (.inl ⟨rfl, rfl⟩) hab hce ha he hb hc lae lcb
  · exact P2 (.inr ⟨by rw [s3], by rw [f2]⟩) hab hce ha he hb hc lae lcb
  · exact both hd tri d12 d23 d13 (.inr ⟨rfl, rfl⟩) hab hce ha he hb hc lae lcb
  · exact P1 (.inl ⟨by rw [f1], rfl⟩) hab hce ha he hb hc lae lcb
  · exact P2 (.inl ⟨by rw [f2], by rw [s3]⟩) hab hce ha he hb hc lae lcb
  · exact P1 (.inr ⟨rfl, by rw [f1]⟩) hab hce ha he hb hc lae lcb

end Q33.PhaseC
