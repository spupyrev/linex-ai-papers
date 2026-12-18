import Q33.PhaseC.BlockWalk
import Q33.PhaseB.ArcRep

/-!
# The walk at a tripod: paths along the blocks

Block `j` of the walk reads the chord of child `j`: first the vertices of
path `j` (from the hit up to corner `j`), then those of path `j+1`.
-/

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e)

include tri3 in
/-- **Paths along a block.** The `i`-th tripod vertex of the chord of block `j`
lies on path `j` exactly when `i` is below the length of that path. -/
theorem bxs_path {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r) (j : Fin 3) (i : ℕ)
    (hi : i + 1 < (bch R hr0 hpar hrs d j).length)
    (htv : TV R hr0 hpar hrs d (bch R hr0 hpar hrs d j)[i].snd) :
    (i < (pathTo hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst).length →
      OnPath hr0 hpar hrs (corner R d j) (bch R hr0 hpar hrs d j)[i].snd) ∧
    ((pathTo hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst).length ≤ i →
      OnPath hr0 hpar hrs (corner R d (j + 1)) (bch R hr0 hpar hrs d j)[i].snd ∧
      ¬ OnPath hr0 hpar hrs (corner R d j) (bch R hr0 hpar hrs d j)[i].snd) := by
  set δ := (R.face ^ (j : ℕ)) d
  have cf := corner_face R tri3 (d := d) j
  have hint : Interior s (bch R hr0 hpar hrs d j)[i].snd := by
    obtain ⟨i', h'⟩ := htv; exact onPath_interior hr0 hpar hrs h'
  set A := pathTo hr0 hpar hrs δ.fst with hA
  set B := pathTo hr0 hpar hrs δ.snd with hB
  have hc : bch R hr0 hpar hrs d j = revWalk A ++ δ :: B := rfl
  have lenR : (revWalk A).length = A.length := by simp [revWalk]
  have nj1 : j ≠ j + 1 := by fin_cases j <;> decide
  constructor
  · intro hlt
    have e1 : (bch R hr0 hpar hrs d j)[i] = (revWalk A)[i]'(by omega) := by
      simp only [hc]; rw [List.getElem_append_left (by omega)]
    rw [e1]
    have e2 : (revWalk A)[i]'(by omega) = (A[A.length - 1 - i]'(by omega)).symm := by
      simp [revWalk, List.getElem_reverse]
    rw [e2]
    have := (pathTo_mem hr0 hpar hrs (List.getElem_mem (l := A) (n := A.length - 1 - i) (by omega))).1
    rw [← cf.1]; simpa using this
  · intro hge
    have e1 : (bch R hr0 hpar hrs d j)[i] = (δ :: B)[i - A.length]'(by
        have : (bch R hr0 hpar hrs d j).length = A.length + (B.length + 1) := by
          rw [hc]; simp [lenR]
        simp only [List.length_cons]; omega) := by
      simp only [hc]; rw [List.getElem_append_right (by omega)]; simp [lenR]
    have onj1 : OnPath hr0 hpar hrs (corner R d (j + 1)) (bch R hr0 hpar hrs d j)[i].snd := by
      rw [e1]
      rcases Nat.eq_zero_or_pos (i - A.length) with h0|h0
      · simp only [h0, List.getElem_cons_zero]
        rw [← cf.2]
        rcases self_onPath_or hr0 hpar hrs (v := δ.snd) with h|⟨-, ni⟩
        · exact h
        · exfalso; apply ni
          have : (bch R hr0 hpar hrs d j)[i].snd = δ.snd := by rw [e1]; simp [h0]
          rw [← this]; exact hint
      · have e3 : (δ :: B)[i - A.length]'(by
            have : (bch R hr0 hpar hrs d j).length = A.length + (B.length + 1) := by
              rw [hc]; simp [lenR]
            simp only [List.length_cons]; omega) = B[i - A.length - 1]'(by
            have : (bch R hr0 hpar hrs d j).length = A.length + (B.length + 1) := by
              rw [hc]; simp [lenR]
            omega) := by
          rw [List.getElem_cons]; split_ifs with hz
          · omega
          · rfl
        rw [e3]
        rcases (pathTo_mem hr0 hpar hrs (List.getElem_mem (l := B) (n := i - A.length - 1) (by
            have : (bch R hr0 hpar hrs d j).length = A.length + (B.length + 1) := by
              rw [hc]; simp [lenR]
            omega))).2 with h|h
        · rw [← cf.2]; exact h
        · exfalso
          have : (bch R hr0 hpar hrs d j)[i].snd = hit hr0 hpar hrs δ.snd := by rw [e1, e3, h]
          exact hit_not_interior hr0 hpar hrs δ.snd (this ▸ hint)
    exact ⟨onj1, fun h => corner_disj R hr0 hpar d_out g hrs nj1 h onj1⟩

omit [Fintype V] in
/-- The tripod vertices of a block are the ends of the chord darts. -/
theorem bxs_get {s : G.Dart → F2} (hrs : ¬ Interior s r) (d : G.Dart) (j : Fin 3) (i : ℕ)
    (hi : i < (bxs R hr0 hpar hrs d j).length) :
    (bxs R hr0 hpar hrs d j)[i] = ((bch R hr0 hpar hrs d j)[i]'(by
      unfold bxs at hi; simp at hi; omega)).snd := by
  have c := List.chain'_iff_get.mp (bch_chain R hr0 hpar (d := d) hrs j) i (by unfold bxs at hi; simp at hi; omega)
  simp only [List.get_eq_getElem] at c
  rw [c]
  unfold bxs
  simp only [List.getElem_tail, List.getElem_map]

omit [Fintype V] in
theorem bxs_len {s : G.Dart → F2} (hrs : ¬ Interior s r) (d : G.Dart) (j : Fin 3) :
    (bxs R hr0 hpar hrs d j).length + 1 = (bch R hr0 hpar hrs d j).length := by
  unfold bxs
  have := chordOf_ne hr0 hpar hrs ((R.face ^ (j : ℕ)) d)
  simp only [List.length_tail, List.length_map]
  unfold bch
  have : 0 < (chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d)).length := List.length_pos_iff.mpr this
  omega

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v)
  (hG : G.Connected)

include tri3 in
omit [Fintype V] in
/-- The darts of a triangular face are distinct. -/
theorem face_pow_inj (d : G.Dart) {i i' : Fin 3} (h : (R.face ^ (i : ℕ)) d = (R.face ^ (i' : ℕ)) d) :
    i = i' := by
  by_contra hne
  have e := congrArg (fun e : G.Dart => e.fst) h
  simp only at e
  rw [(corner_face R tri3 (d := d) i).1, (corner_face R tri3 (d := d) i').1] at e
  exact (corner_adj R tri3 d hne).ne e

include tri3 in
/-- The block of a face dart of the node is its index. -/
theorem t0_blk {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (i : Fin 3) :
    blk R d ch ((R.face ^ (i : ℕ)) d) = i := by
  have parts := node_parts R hr0 hpar d_out g
  have ho : ind (orbit R d) ((R.face ^ (i : ℕ)) d) = 1 := by
    simp only [ind, mem_orbit]; rw [if_pos ⟨_, rfl⟩]
  have nc : ¬ ∃ j, (ch j).reg ((R.face ^ (i : ℕ)) d) = 1 := by
    rintro ⟨j, hj⟩; have := parts.2.1 j _ hj; rw [ho] at this; exact absurd this (by decide)
  unfold blk; rw [dif_neg nc]
  have f0 : (R.face ^ ((0 : Fin 3) : ℕ)) d = d := rfl
  have f1 : (R.face ^ ((1 : Fin 3) : ℕ)) d = R.face d := rfl
  split_ifs with h0 h1
  · exact (face_pow_inj R tri3 d (h0.trans f0.symm)).symm
  · exact (face_pow_inj R tri3 d (h1.trans f1.symm)).symm
  · fin_cases i
    · exact absurd f0 h0
    · exact absurd f1 h1
    · rfl

include tri3 hdeg hG in
/-- **Darts at tripod vertices start on the chord of their block.** -/
theorem xdart_mem {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch)) (hrs : ¬ Interior s r)
    {e : G.Dart} (he : TV R hr0 hpar hrs d e.fst) :
    e.fst ∈ bxs R hr0 hpar hrs d (blk R d ch e) := by
  have parts := node_parts R hr0 hpar d_out g
  have hint : Interior s e.fst := by obtain ⟨i, hi⟩ := he; exact onPath_interior hr0 hpar hrs hi
  rcases parts.1 e (hint e rfl) with ⟨j, hj⟩|ho
  · rw [blk_eq R hr0 hpar d_out g hj]
    exact mem_bxs R hr0 hpar d_out tri3 hdeg hG g hx hrs hj he
  · have hm : e ∈ [d, R.face d, R.face (R.face d)] := by
      simp only [ind, mem_orbit] at ho; split_ifs at ho with h1
      · exact (sameFace_tri R tri3).mp h1
      · exact absurd ho (by decide)
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, e = (R.face ^ (i : ℕ)) d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, by simp [pow_two]⟩
    rw [t0_blk R hr0 hpar d_out tri3 g i]
    -- the corner is the start of the face dart, inside the chord
    set δ := (R.face ^ (i : ℕ)) d
    have hne : pathTo hr0 hpar hrs δ.fst ≠ [] := by
      intro h0
      have := pathTo_nil_hit hr0 hpar hrs h0
      apply hit_not_interior hr0 hpar hrs δ.fst
      rw [this]; exact hint
    unfold bxs bch chordOf
    have hne' : (revWalk (pathTo hr0 hpar hrs δ.fst)).map (fun e => e.fst) ≠ [] := by
      simp [revWalk, hne]
    rw [List.map_append, List.tail_append_of_ne_nil hne']
    simp only [List.map_cons, List.mem_append, List.mem_cons]
    exact .inr (.inl rfl)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- The path of a tripod vertex is the corner it hangs from. -/
theorem path_onPath {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {i : Fin 3} {v : V}
    (hv : OnPath S.hr0 S.hpar hrs (corner S.R d i) v) : S.path v = i := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  obtain ⟨dd, h1, -⟩ := onTri_own S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g hsub
    (x := v) ⟨s, P, d, ch, hrs, i, rfl, hv⟩
  have hi : Interior S.t₀.reg v := fun e he =>
    reg_sub S.R S.hr0 S.hpar S.o S.g hsub e (onPath_interior S.hr0 S.hpar hrs hv e he)
  have hdd : dd = d := by
    have := node_tid S.R S.hr0 S.hpar (s := s) (P := P) (ch := ch) hrs hv
    have h1' := h1
    unfold Q33.PhaseC.own at h1'
    rw [if_pos hi, (tid_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g hsub
      (onPath_interior S.hr0 S.hpar hrs hv)).1, this] at h1'
    simp at h1'; exact h1'.symm
  subst hdd
  have := same_node S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hsub hrs h1
  by_contra hne
  exact corner_disj S.R S.hr0 S.hpar S.o gN hrs hne this hv

/-- **Paths along a block, by position.** -/
theorem path_vix {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) (j : Fin 3) {v : V}
    (hv : v ∈ bxs S.R S.hr0 S.hpar hrs d j) (htv : TV S.R S.hr0 S.hpar hrs d v) :
    S.path v = if (bxs S.R S.hr0 S.hpar hrs d j).idxOf v <
      (pathTo S.hr0 S.hpar hrs ((S.R.face ^ (j : ℕ)) d).fst).length then j else j + 1 := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  set i := (bxs S.R S.hr0 S.hpar hrs d j).idxOf v
  have hi : i < (bxs S.R S.hr0 S.hpar hrs d j).length := List.idxOf_lt_length_iff.mpr hv
  have ev : (bxs S.R S.hr0 S.hpar hrs d j)[i] = v := List.getElem_idxOf hi
  have e2 := bxs_get S.R S.hr0 S.hpar hrs d j i hi
  have hl := bxs_len S.R S.hr0 S.hpar hrs d j
  rw [ev] at e2
  have tv' : TV S.R S.hr0 S.hpar hrs d ((bch S.R S.hr0 S.hpar hrs d j)[i]'(by omega)).snd := by
    rw [← e2]; exact htv
  have bp := bxs_path S.R S.hr0 S.hpar S.o S.tri3 gN hrs j i (by omega) tv'
  rw [← e2] at bp
  split_ifs with h
  · exact S.path_onPath hsub hrs (bp.1 h)
  · exact S.path_onPath hsub hrs (bp.2 (by omega)).1

/-- The walk key of a dart at the tripod of a node: block, chord position,
rotation steps. -/
noncomputable def wkey {s : G.Dart → F2} (hrs : ¬ Interior s S.o.fst) (d : G.Dart) (ch : Fin 3 → DTree G)
    (e : G.Dart) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (((blk S.R d ch e : Fin 3) : ℕ), toLex (vix S.R S.hr0 S.hpar hrs d ch e, dst S.R S.hr0 S.hpar hrs d ch e))

theorem vix_dst {s : G.Dart → F2} {d : G.Dart} {ch : Fin 3 → DTree G} (hrs : ¬ Interior s S.o.fst)
    {e : G.Dart} {j : Fin 3} (hj : blk S.R d ch e = j) (m : e.fst ∈ bxs S.R S.hr0 S.hpar hrs d j) :
    ∃ i, ∃ h : i + 1 < (bch S.R S.hr0 S.hpar hrs d j).length,
      vix S.R S.hr0 S.hpar hrs d ch e = i ∧ ((bch S.R S.hr0 S.hpar hrs d j)[i]).snd = e.fst ∧
      dst S.R S.hr0 S.hpar hrs d ch e = rd S.R e ((bch S.R S.hr0 S.hpar hrs d j)[i]).symm := by
  have i1 := List.idxOf_lt_length_iff.mpr m
  have hl := bxs_len S.R S.hr0 S.hpar hrs d j
  have g1 := bxs_get S.R S.hr0 S.hpar hrs d j _ i1
  rw [List.getElem_idxOf i1] at g1
  refine ⟨(bxs S.R S.hr0 S.hpar hrs d j).idxOf e.fst, by omega, by unfold vix; rw [hj], g1.symm, ?_⟩
  unfold dst vix; rw [hj, List.getD_eq_getElem _ _ (by omega)]

/-- **Walk keys are injective** on darts at tripod vertices. -/
theorem wkey_inj {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {e e' : G.Dart}
    (he : TV S.R S.hr0 S.hpar hrs d e.fst) (he' : TV S.R S.hr0 S.hpar hrs d e'.fst)
    (h : S.wkey hrs d ch e = S.wkey hrs d ch e') : e = e' := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have xN := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hsub
  simp only [wkey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨hb, hv, hd⟩ := h
  have hb' : blk S.R d ch e' = blk S.R d ch e := (Fin.ext hb).symm
  have m := xdart_mem S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG gN xN hrs he
  have m' := xdart_mem S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG gN xN hrs he'
  rw [hb'] at m'
  obtain ⟨i, hi, v1, s1, d1⟩ := S.vix_dst hrs rfl m
  obtain ⟨i', hi', v2, s2, d2⟩ := S.vix_dst hrs hb' m'
  have ii : i = i' := by rw [← v1, ← v2]; exact hv
  subst ii
  rw [d1, d2] at hd
  exact rd_inj S.R (by rw [← s1]; rfl) (by rw [← s2]; rfl) hd

/-- The path of a dart at a tripod vertex, from its walk key. -/
theorem path_key {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {e : G.Dart}
    (he : TV S.R S.hr0 S.hpar hrs d e.fst) :
    S.path e.fst = if vix S.R S.hr0 S.hpar hrs d ch e <
      (pathTo S.hr0 S.hpar hrs ((S.R.face ^ ((blk S.R d ch e : Fin 3) : ℕ)) d).fst).length
      then blk S.R d ch e else blk S.R d ch e + 1 := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have xN := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hsub
  have m := xdart_mem S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG gN xN hrs he
  rw [S.path_vix hsub hrs _ m he]
  rfl

end Setup
end Q33.PhaseC

namespace Q33.PhaseC

theorem lex3_lt {x y : ℕ ×ₗ (ℕ ×ₗ ℕ)} (h : x < y) :
    (ofLex x).1 < (ofLex y).1 ∨ ((ofLex x).1 = (ofLex y).1 ∧ (ofLex (ofLex x).2).1 ≤ (ofLex (ofLex y).2).1) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  rw [Prod.Lex.lt_iff] at h
  rcases h with h|⟨rfl, h⟩
  · exact .inl h
  · right; refine ⟨rfl, ?_⟩
    rcases b with ⟨c, e⟩
    rcases b' with ⟨c', e'⟩
    rw [Prod.Lex.lt_iff] at h
    rcases h with h|⟨rfl, -⟩
    · exact le_of_lt h
    · exact le_rfl

/-- The path predicate along the walk: blocks `p-1` then `p`. -/
def pathAtKey (n : ℕ → ℕ) (k : ℕ ×ₗ (ℕ ×ₗ ℕ)) : ℕ :=
  if (ofLex (ofLex k).2).1 < n (ofLex k).1 then (ofLex k).1 else ((ofLex k).1 + 1) % 3

theorem pathAtKey_convex (n : ℕ → ℕ) (p : ℕ) (hp : p = 1 ∨ p = 2) (x y z : ℕ ×ₗ (ℕ ×ₗ ℕ))
    (hx3 : (ofLex x).1 < 3) (hy3 : (ofLex y).1 < 3) (hz3 : (ofLex z).1 < 3)
    (hx : pathAtKey n x = p) (hz : pathAtKey n z = p) (xy : x < y) (yz : y < z) : pathAtKey n y = p := by
  have a := lex3_lt xy
  have b := lex3_lt yz
  unfold pathAtKey at *
  generalize (ofLex x).1 = bx at *
  generalize (ofLex y).1 = byy at *
  generalize (ofLex z).1 = bz at *
  generalize (ofLex (ofLex x).2).1 = vx at *
  generalize (ofLex (ofLex y).2).1 = vy at *
  generalize (ofLex (ofLex z).2).1 = vz at *
  interval_cases bx <;> interval_cases byy <;> interval_cases bz <;> (try simp at a b) <;>
    split_ifs at hx hz ⊢ <;> (try simp at hx hz ⊢) <;> omega

theorem pathAtKey_coconvex (n : ℕ → ℕ) (x y z : ℕ ×ₗ (ℕ ×ₗ ℕ))
    (hx3 : (ofLex x).1 < 3) (hy3 : (ofLex y).1 < 3) (hz3 : (ofLex z).1 < 3)
    (hx : pathAtKey n x ≠ 0) (hz : pathAtKey n z ≠ 0) (xy : x < y) (yz : y < z) : pathAtKey n y ≠ 0 := by
  have a := lex3_lt xy
  have b := lex3_lt yz
  unfold pathAtKey at *
  generalize (ofLex x).1 = bx at *
  generalize (ofLex y).1 = byy at *
  generalize (ofLex z).1 = bz at *
  generalize (ofLex (ofLex x).2).1 = vx at *
  generalize (ofLex (ofLex y).2).1 = vy at *
  generalize (ofLex (ofLex z).2).1 = vz at *
  interval_cases bx <;> interval_cases byy <;> interval_cases bz <;> (try simp at a b) <;>
    split_ifs at hx hz ⊢ <;> (try simp at hx hz ⊢) <;> omega

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical Q33.PhaseB

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- **Ports are arcs of the walk**, for any shift of the rank numbering. -/
theorem arc_walk {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) (D : G.Dart → Prop)
    (hD : ∀ e, D e → TV S.R S.hr0 S.hpar hrs d e.fst) (p : Fin 3) {st : ℕ}
    (hs : st < ((Finset.univ.filter D).image (S.wkey hrs d ch)).card) :
    CycArc (fun k => ∃ e, D e ∧ S.path e.fst = p ∧
      (rk ((Finset.univ.filter D).image (S.wkey hrs d ch)) (S.wkey hrs d ch e) +
        ((Finset.univ.filter D).image (S.wkey hrs d ch)).card - st) %
        ((Finset.univ.filter D).image (S.wkey hrs d ch)).card = k)
      ((Finset.univ.filter D).image (S.wkey hrs d ch)).card := by
  set ks := (Finset.univ.filter D).image (S.wkey hrs d ch)
  set nn : ℕ → ℕ := fun j => if h : j < 3 then
    (pathTo S.hr0 S.hpar hrs ((S.R.face ^ ((⟨j, h⟩ : Fin 3) : ℕ)) d).fst).length else 0
  have keyP : ∀ e, D e → pathAtKey nn (S.wkey hrs d ch e) = (S.path e.fst : ℕ) := by
    intro e he
    rw [S.path_key hsub hrs (hD e he)]
    unfold pathAtKey wkey
    simp only [ofLex_toLex]
    have hb := (blk S.R d ch e).isLt
    have hnn : nn ((blk S.R d ch e : Fin 3) : ℕ) =
        (pathTo S.hr0 S.hpar hrs ((S.R.face ^ ((blk S.R d ch e : Fin 3) : ℕ)) d).fst).length := by
      simp only [nn, dif_pos hb]
    rw [hnn]
    split_ifs
    · rfl
    · rw [Fin.val_add]; simp
  have k3 : ∀ x ∈ ks, (ofLex x).1 < 3 := by
    intro x hx
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx
    simp [wkey]
  have keyP' : ∀ x ∈ ks, ∃ e, D e ∧ S.wkey hrs d ch e = x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨e, (Finset.mem_filter.mp he).2, rfl⟩
  have conv := arc_of_conv ks (fun x => pathAtKey nn x = (p : ℕ)) (by
    have p3 := p.isLt
    rcases (by omega : (p : ℕ) = 0 ∨ (p : ℕ) = 1 ∨ (p : ℕ) = 2) with h|h|h
    · right
      intro x hx y hy z hz qx qz xy yz
      rw [h] at qx qz ⊢
      exact pathAtKey_coconvex nn x y z (k3 x hx) (k3 y hy) (k3 z hz) qx qz xy yz
    · left
      intro x hx y hy z hz qx qz xy yz
      exact pathAtKey_convex nn _ (.inl h) x y z (k3 x hx) (k3 y hy) (k3 z hz) qx qz xy yz
    · left
      intro x hx y hy z hz qx qz xy yz
      exact pathAtKey_convex nn _ (.inr h) x y z (k3 x hx) (k3 y hy) (k3 z hz) qx qz xy yz) hs
  convert conv using 2 with k
  constructor
  · rintro ⟨e, he, hp, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩), ?_, rfl⟩
    show pathAtKey nn (S.wkey hrs d ch e) = (p : ℕ)
    rw [keyP e he, hp]
  · rintro ⟨x, hx, qx, rfl⟩
    obtain ⟨e, he, rfl⟩ := keyP' x hx
    refine ⟨e, he, ?_, rfl⟩
    have qx' : pathAtKey nn (S.wkey hrs d ch e) = (p : ℕ) := qx
    rw [keyP e he] at qx'
    exact Fin.ext qx'

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical Q33.PhaseB

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- Inside a block, the walk key is the chord key. -/
theorem wkey_keyC {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {e : G.Dart} {j : Fin 3}
    (he : TV S.R S.hr0 S.hpar hrs d e.fst) (hj : blk S.R d ch e = j) :
    S.wkey hrs d ch e = toLex ((j : ℕ), toLex (keyC S.R (bch S.R S.hr0 S.hpar hrs d j) e)) := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have xN := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hsub
  have m := xdart_mem S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG gN xN hrs he
  rw [hj] at m
  obtain ⟨i, hi, v1, s1, d1⟩ := S.vix_dst hrs hj m
  rw [keyC_eq S.R (bch_inj S.R S.hr0 S.hpar S.o S.tri3 gN hrs j) (by omega) s1.symm]
  unfold wkey
  rw [hj, v1, d1]

theorem wkey_lt_iff {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {e e' : G.Dart} {j : Fin 3}
    (he : TV S.R S.hr0 S.hpar hrs d e.fst) (he' : TV S.R S.hr0 S.hpar hrs d e'.fst)
    (hj : blk S.R d ch e = j) (hj' : blk S.R d ch e' = j) :
    S.wkey hrs d ch e < S.wkey hrs d ch e' ↔
      klex (keyC S.R (bch S.R S.hr0 S.hpar hrs d j) e) (keyC S.R (bch S.R S.hr0 S.hpar hrs d j) e') := by
  rw [S.wkey_keyC hsub hrs he hj, S.wkey_keyC hsub hrs he' hj']
  generalize keyC S.R (bch S.R S.hr0 S.hpar hrs d j) e = a
  generalize keyC S.R (bch S.R S.hr0 S.hpar hrs d j) e' = b
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [Prod.Lex.lt_iff, ofLex_toLex, lt_irrefl, false_or, true_and, klex]

end Setup
end Q33.PhaseC
