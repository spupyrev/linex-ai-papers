import Q33.PhaseC.Links

/-!
# The cyclic walk of an internal tripod (`lem:new-structure`)

The position of each dart is the rank of its block, path index and rotation
distance, shifted by the chosen start. The construction numbers all darts
at the tripod, so it restricts to the required incidences including loops.
-/

namespace Q33.PhaseC.Setup
open SimpleGraph Classical PhaseB

variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

/-- A witness for the node which created this tripod. -/
structure Creator (u : S.T) where
  s : G.Dart → F2
  P : Fin 3 → List G.Dart
  d : G.Dart
  ch : Fin 3 → DTree G
  sub : S.t₀.Sub (.node s P d ch)
  hrs : ¬ Interior s S.o.fst
  vertices : ∀ v, TV S.R S.hr0 S.hpar hrs d v ↔ S.tri v = u

theorem creator_exists (u : S.T) (pos : 0 < S.tlev u) : Nonempty (S.Creator u) := by
  have hv : Interior S.t₀.reg (S.rep u) := by
    by_contra no
    exact (Nat.ne_of_gt pos) (S.out_lev no)
  obtain ⟨s, P, d, ch, hs, hrs, hp, -⟩ :=
    node_of S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hv
  refine ⟨⟨s, P, d, ch, hs, hrs, fun v => ?_⟩⟩
  rw [S.tv_own hs hrs hp]
  exact ⟨fun h => (show S.tri v = S.tri (S.rep u) from Subtype.ext h).trans (S.tri_rep u),
    fun h => S.tri_eq (h.trans (S.tri_rep u).symm)⟩

namespace Creator
variable {S} {u : S.T} (N : S.Creator u)

noncomputable def raw (e : G.Dart) := S.wkey N.hrs N.d N.ch e

noncomputable def images (D : G.Dart → Prop) := (Finset.univ.filter D).image N.raw

noncomputable def keys := N.images (fun e => S.tri e.fst = u)

noncomputable def index (e : G.Dart) : ℕ := rk N.keys (N.raw e)

noncomputable def shifted (st : ℕ) (e : G.Dart) : ℕ :=
  (N.index e + N.keys.card - st) % N.keys.card

noncomputable def key (st : ℕ) (a b : V) : ℕ :=
  if h : G.Adj a b then N.shifted st ⟨(a,b), h⟩ else 0

theorem mem_images {D : G.Dart → Prop} {e : G.Dart} (h : D e) : N.raw e ∈ N.images D :=
  Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem mem_keys {e : G.Dart} (he : S.tri e.fst = u) : N.raw e ∈ N.keys :=
  N.mem_images (D := fun e => S.tri e.fst = u) he

theorem index_lt {e : G.Dart} (he : S.tri e.fst = u) : N.index e < N.keys.card :=
  rk_lt (N.mem_keys he)

theorem index_lt_iff {e f : G.Dart} (he : S.tri e.fst = u) (hf : S.tri f.fst = u) :
    N.index e < N.index f ↔ N.raw e < N.raw f :=
  rk_lt_iff (N.mem_keys he) (N.mem_keys hf)

variable {st : ℕ}

theorem shift_lt (hs : st < N.keys.card) (e : G.Dart) :
    N.shifted st e < N.keys.card := Nat.mod_lt _ (by omega)

theorem shifted_inj (hs : st < N.keys.card) {e f : G.Dart}
    (he : S.tri e.fst = u) (hf : S.tri f.fst = u) (eq : N.shifted st e = N.shifted st f) :
    e = f := by
  have l := N.shift_lt hs f
  have i := (shift_iff (N.index_lt he) l hs).mp eq
  have j := (shift_iff (N.index_lt hf) l hs).mp rfl
  exact S.wkey_inj N.sub N.hrs ((N.vertices _).mpr he) ((N.vertices _).mpr hf)
    (rk_inj (N.mem_keys he) (N.mem_keys hf) (i.trans j.symm))

theorem key_eq (st : ℕ) {a b : V} (e : G.Adj a b) :
    N.key st a b = N.shifted st ⟨(a,b),e⟩ := by rw [key, dif_pos e]

theorem key_inj (hs : st < N.keys.card) (a b c d : V) (ab : S.base.InR a b)
    (cd : S.base.InR c d) (ta : S.tri a = u) (tc : S.tri c = u)
    (eq : N.key st a b = N.key st c d) : a = c ∧ b = d := by
  rw [N.key_eq st ab.1, N.key_eq st cd.1] at eq
  exact Prod.mk.inj (congrArg SimpleGraph.Dart.toProd (N.shifted_inj hs ta tc eq))

theorem shift_order (hs : st < N.keys.card) {e f : G.Dart}
    (he : S.tri e.fst = u) (hf : S.tri f.fst = u) :
    N.shifted st e < N.shifted st f ↔
      (st ≤ N.index e ∧ N.index f < st) ∨
      ((N.index e < st ↔ N.index f < st) ∧ N.raw e < N.raw f) := by
  rw [← N.index_lt_iff he hf]
  unfold shifted
  have := N.index_lt he
  have := N.index_lt hf
  rcases mod_sub_cases (N.index_lt he) hs with h|h <;>
    rcases mod_sub_cases (N.index_lt hf) hs with g|g <;> omega

/-- **Each port is an arc** after any choice of starting dart. -/
theorem key_arc (hs : st < N.keys.card) (p : Fin 3) :
    S.ConvexPort u (N.key st) (· = p) ∨ S.ConvexPort u (N.key st) (· ≠ p) := by
  let A (i : ℕ) := ∃ e : G.Dart, S.tri e.fst = u ∧ S.path e.fst = p ∧ N.shifted st e = i
  have arc : CycArc A N.keys.card :=
    S.arc_walk (st := st) N.sub N.hrs (fun e => S.tri e.fst = u)
      (fun e h => (N.vertices _).mpr h) p hs
  have atKey {a b : V} (e : S.base.InR a b) (ta : S.tri a = u) :
      A (N.key st a b) ↔ S.path a = p := by
    rw [N.key_eq st e.1]
    constructor
    · rintro ⟨f, tf, hf, eq⟩
      rw [N.shifted_inj hs tf ta eq] at hf
      exact hf
    · exact fun hp => ⟨_, ta, hp, rfl⟩
  have bound {a b : V} (e : S.base.InR a b) : N.key st a b < N.keys.card := by
    rw [N.key_eq st e.1]; exact N.shift_lt hs _
  obtain ⟨l, r, h|h⟩ := arc
  · left
    intro a b c d e f ab cd ef ta tc te lt lt' ha he
    rw [← atKey ab ta, h _ (bound ab)] at ha
    rw [← atKey ef te, h _ (bound ef)] at he
    rw [← atKey cd tc, h _ (bound cd)]
    omega
  · right
    intro a b c d e f ab cd ef ta tc te lt lt' ha he
    change S.path a ≠ p at ha
    change S.path e ≠ p at he
    simp only [ne_eq, ← atKey ab ta, ← atKey ef te, ← atKey cd tc, h _ (bound ab),
      h _ (bound ef), h _ (bound cd)] at ha he ⊢
    omega

end Creator
end Q33.PhaseC.Setup
