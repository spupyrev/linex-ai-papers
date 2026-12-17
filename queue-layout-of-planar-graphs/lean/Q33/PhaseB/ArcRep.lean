import Q33.PhaseB.Arcs
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Defs

/-!
# Cyclic intervals of positions

`SRep S n c len`: the positions `k < n` with `S k` are the `len` positions
starting at `c` and going around. Such sets are cyclic arcs, and the
representation survives rotation and reflection of the numbering.
-/
namespace Q33.PhaseB

theorem mod_sub_cases {k c n : ℕ} (hk : k < n) (hc : c < n) :
    ((k + n - c) % n = k - c ∧ c ≤ k) ∨ ((k + n - c) % n = k + n - c ∧ k < c) := by
  rcases Nat.lt_or_ge k c with h|h
  · right; exact ⟨Nat.mod_eq_of_lt (by omega), h⟩
  · left
    refine ⟨?_, h⟩
    rw [show k + n - c = (k - c) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mod_add_cases {k st n : ℕ} (hk : k < n) (hs : st < n) :
    ((k + st) % n = k + st ∧ k + st < n) ∨ ((k + st) % n = k + st - n ∧ n ≤ k + st) := by
  rcases Nat.lt_or_ge (k + st) n with h|h
  · left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    refine ⟨?_, h⟩
    rw [show k + st = (k + st - n) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Cyclic interval of positions. -/
def SRep (S : ℕ → Prop) (n c len : ℕ) : Prop :=
  c < n ∧ len ≤ n ∧ ∀ k < n, (S k ↔ (k + n - c) % n < len)

theorem srep_cyc {S : ℕ → Prop} {n c len : ℕ} (h : SRep S n c len) : CycArc S n := by
  obtain ⟨hc, hl, H⟩ := h
  by_cases h0 : len = 0
  · refine ⟨n, 0, .inl fun k hk => ?_⟩
    rw [H k hk]; constructor <;> intro h <;> omega
  by_cases hw : c + len ≤ n
  · refine ⟨c, c + len - 1, .inl fun k hk => ?_⟩
    rw [H k hk]
    rcases mod_sub_cases hk hc with ⟨e, h⟩|⟨e, h⟩ <;> rw [e] <;> constructor <;> intro h' <;> omega
  · refine ⟨c + len - n - 1, c, .inr fun k hk => ?_⟩
    rw [H k hk]
    rcases mod_sub_cases hk hc with ⟨e, h⟩|⟨e, h⟩ <;> rw [e] <;> constructor <;> intro h' <;> omega

/-- Rotation of the numbering. -/
theorem srep_shift {S : ℕ → Prop} {n c len st : ℕ} (h : SRep S n c len) (hs : st < n) :
    SRep (fun k => S ((k + st) % n)) n ((c + n - st) % n) len := by
  obtain ⟨hc, hl, H⟩ := h
  have hc' : (c + n - st) % n < n := Nat.mod_lt _ (by omega)
  refine ⟨hc', hl, fun k hk => ?_⟩
  simp only
  rw [H _ (Nat.mod_lt _ (by omega))]
  have e1 := mod_sub_cases (k := c) (c := st) hc hs
  rcases mod_add_cases hk hs with ⟨a1, b1⟩|⟨a1, b1⟩ <;> rw [a1] <;>
  rcases e1 with ⟨a2, b2⟩|⟨a2, b2⟩ <;> rw [a2]
  all_goals
    first
    | (rcases mod_sub_cases (k := k + st) (c := c) (by omega) hc with ⟨a3, b3⟩|⟨a3, b3⟩ <;>
        rw [a3] <;>
        rcases mod_sub_cases (k := k) (c := c - st) hk (by omega) with ⟨a4, b4⟩|⟨a4, b4⟩ <;> rw [a4] <;> omega)
    | (rcases mod_sub_cases (k := k + st) (c := c) (by omega) hc with ⟨a3, b3⟩|⟨a3, b3⟩ <;>
        rw [a3] <;>
        rcases mod_sub_cases (k := k) (c := c + n - st) hk (by omega) with ⟨a4, b4⟩|⟨a4, b4⟩ <;> rw [a4] <;> omega)
    | (rcases mod_sub_cases (k := k + st - n) (c := c) (by omega) hc with ⟨a3, b3⟩|⟨a3, b3⟩ <;>
        rw [a3] <;>
        rcases mod_sub_cases (k := k) (c := c - st) hk (by omega) with ⟨a4, b4⟩|⟨a4, b4⟩ <;> rw [a4] <;> omega)
    | (rcases mod_sub_cases (k := k + st - n) (c := c) (by omega) hc with ⟨a3, b3⟩|⟨a3, b3⟩ <;>
        rw [a3] <;>
        rcases mod_sub_cases (k := k) (c := c + n - st) hk (by omega) with ⟨a4, b4⟩|⟨a4, b4⟩ <;> rw [a4] <;> omega)

/-- An interval of positions. -/
theorem srep_ival {S : ℕ → Prop} {n a b : ℕ} (hn : 0 < n) (hab : a ≤ b) (hb : b ≤ n)
    (H : ∀ k < n, (S k ↔ a ≤ k ∧ k < b)) : ∃ c len, SRep S n c len := by
  by_cases ha : a < n
  · refine ⟨a, b - a, ha, by omega, fun k hk => ?_⟩
    rw [H k hk]
    rcases mod_sub_cases hk ha with ⟨e, h⟩|⟨e, h⟩ <;> rw [e] <;> constructor <;> intro h' <;> omega
  · refine ⟨0, 0, hn, by omega, fun k hk => ?_⟩
    rw [H k hk]; constructor <;> intro h' <;> omega

/-- The complement of an interval of positions. -/
theorem srep_coival {S : ℕ → Prop} {n a b : ℕ} (hn : 0 < n) (hab : a ≤ b) (hb : b ≤ n)
    (H : ∀ k < n, (S k ↔ k < a ∨ b ≤ k)) : ∃ c len, SRep S n c len := by
  by_cases hbn : b < n
  · refine ⟨b, n - b + a, hbn, by omega, fun k hk => ?_⟩
    rw [H k hk]
    rcases mod_sub_cases hk hbn with ⟨e, h⟩|⟨e, h⟩ <;> rw [e] <;> constructor <;> intro h' <;> omega
  · apply srep_ival hn (Nat.zero_le a) (by omega)
    intro k hk; rw [H k hk]; constructor <;> intro h' <;> omega

section Rank
variable {β : Type} [LinearOrder β]

/-- Rank of an element in a finite set. -/
def rk (s : Finset β) (x : β) : ℕ := (s.filter (· < x)).card

theorem rk_lt {s : Finset β} {x : β} (hx : x ∈ s) : rk s x < s.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hx
  simp at this

theorem rk_strict {s : Finset β} {x y : β} (hx : x ∈ s) (h : x < y) : rk s x < rk s y := by
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun h' => ?_⟩
  · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 h⟩
  · have := h' (show x ∈ s.filter (· < y) by simp [hx, h])
    simp at this

theorem rk_inj {s : Finset β} {x y : β} (hx : x ∈ s) (hy : y ∈ s) (h : rk s x = rk s y) : x = y := by
  rcases lt_trichotomy x y with l|l|l
  · exact absurd h (ne_of_lt (rk_strict hx l))
  · exact l
  · exact absurd h.symm (ne_of_lt (rk_strict hy l))

theorem rk_surj : ∀ (s : Finset β), ∀ k < s.card, ∃ x ∈ s, rk s x = k := by
  intro s
  induction s using Finset.induction_on_max with
  | h0 => intro k hk; simp at hk
  | step m s hm ih =>
    intro k hk
    have hns : m ∉ s := fun h => lt_irrefl _ (hm m h)
    rw [Finset.card_insert_of_not_mem hns] at hk
    rcases Nat.lt_or_ge k s.card with h|h
    · obtain ⟨x, hx, e⟩ := ih k h
      refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
      unfold rk at e ⊢
      rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt (hm x hx)))]
      exact e
    · refine ⟨m, Finset.mem_insert_self _ _, ?_⟩
      unfold rk
      rw [Finset.filter_insert, if_neg (lt_irrefl m), Finset.filter_true_of_mem (fun y hy => hm y hy)]
      omega

/-- A convex subset of a finite set has an interval of ranks. -/
theorem rk_convex (s : Finset β) (P : β → Prop) [DecidablePred P]
    (hP : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, P x → P z → x < y → y < z → P y) :
    ∃ a b, a ≤ b ∧ b ≤ s.card ∧ ∀ k < s.card, ((∃ x ∈ s, P x ∧ rk s x = k) ↔ a ≤ k ∧ k < b) := by
  by_cases hne : ∃ x ∈ s, P x
  swap
  · push_neg at hne
    exact ⟨0, 0, le_rfl, Nat.zero_le _, fun k _ => ⟨fun ⟨x, hx, px, _⟩ => absurd px (hne x hx), fun h => by omega⟩⟩
  set t := s.filter P with ht
  have tne : t.Nonempty := by obtain ⟨x, hx, px⟩ := hne; exact ⟨x, by simp [ht, hx, px]⟩
  set lo := t.min' tne
  set hi := t.max' tne
  have lo_t : lo ∈ t := t.min'_mem tne
  have hi_t : hi ∈ t := t.max'_mem tne
  simp only [ht, Finset.mem_filter] at lo_t hi_t
  have lohi : lo ≤ hi := t.min'_le _ (by simp [ht, hi_t.1, hi_t.2])
  refine ⟨rk s lo, rk s hi + 1, ?_, ?_, fun k hk => ?_⟩
  · rcases lohi.lt_or_eq with l|l
    · have := rk_strict lo_t.1 l; omega
    · rw [l]; omega
  · have := rk_lt hi_t.1; omega
  · obtain ⟨y, hy, ey⟩ := rk_surj s k hk
    constructor
    · rintro ⟨x, hx, px, rfl⟩
      have l1 : lo ≤ x := t.min'_le _ (by simp [ht, hx, px])
      have l2 : x ≤ hi := t.le_max' _ (by simp [ht, hx, px])
      constructor
      · rcases l1.lt_or_eq with l|l
        · exact le_of_lt (rk_strict lo_t.1 l)
        · rw [l]
      · rcases l2.lt_or_eq with l|l
        · have := rk_strict hx l; omega
        · rw [l]; omega
    · rintro ⟨h1, h2⟩
      refine ⟨y, hy, ?_, ey⟩
      have l1 : lo ≤ y := by
        by_contra hc; push_neg at hc
        have := rk_strict hy hc; omega
      have l2 : y ≤ hi := by
        by_contra hc; push_neg at hc
        have := rk_strict hi_t.1 hc; omega
      rcases l1.lt_or_eq with l1|l1
      · rcases l2.lt_or_eq with l2|l2
        · exact hP lo lo_t.1 y hy hi hi_t.1 lo_t.2 hi_t.2 l1 l2
        · rw [l2]; exact hi_t.2
      · rw [← l1]; exact lo_t.2

theorem shift_iff {r k n st : ℕ} (hr : r < n) (hk : k < n) (hs : st < n) :
    (r + n - st) % n = k ↔ r = (k + st) % n := by
  rcases mod_sub_cases hr hs with ⟨e, h⟩|⟨e, h⟩ <;> rw [e] <;>
    rcases mod_add_cases hk hs with ⟨e', h'⟩|⟨e', h'⟩ <;> rw [e'] <;> omega

/-- **Arcs of convex sets** in a shifted rank numbering. -/
theorem arc_of_conv (ks : Finset β) (Q : β → Prop) [DecidablePred Q]
    (hQ : (∀ x ∈ ks, ∀ y ∈ ks, ∀ z ∈ ks, Q x → Q z → x < y → y < z → Q y) ∨
      (∀ x ∈ ks, ∀ y ∈ ks, ∀ z ∈ ks, ¬ Q x → ¬ Q z → x < y → y < z → ¬ Q y))
    {st : ℕ} (hs : st < ks.card) :
    CycArc (fun k => ∃ x ∈ ks, Q x ∧ (rk ks x + ks.card - st) % ks.card = k) ks.card := by
  have hn : 0 < ks.card := by omega
  have base : ∃ c len, SRep (fun k => ∃ x ∈ ks, Q x ∧ rk ks x = k) ks.card c len := by
    rcases hQ with hQ|hQ
    · obtain ⟨a, b, hab, hb, H⟩ := rk_convex ks Q hQ
      exact srep_ival hn hab hb H
    · obtain ⟨a, b, hab, hb, H⟩ := rk_convex ks (fun x => ¬ Q x) hQ
      apply srep_coival hn hab hb
      intro k hk
      obtain ⟨y, hy, ey⟩ := rk_surj ks k hk
      constructor
      · rintro ⟨x, hx, qx, rfl⟩
        by_contra hc; push_neg at hc
        obtain ⟨x', hx', nq, ex'⟩ := (H _ hk).mpr hc
        exact nq (rk_inj hx hx' ex'.symm ▸ qx)
      · intro h
        refine ⟨y, hy, ?_, ey⟩
        by_contra nq
        have := (H k hk).mp ⟨y, hy, nq, ey⟩
        omega
  obtain ⟨c, len, hS⟩ := base
  have hS' := srep_shift hS hs
  apply srep_cyc (c := (c + ks.card - st) % ks.card) (len := len)
  refine ⟨hS'.1, hS'.2.1, fun k hk => ?_⟩
  rw [← hS'.2.2 k hk]
  constructor
  · rintro ⟨x, hx, qx, e⟩
    exact ⟨x, hx, qx, (shift_iff (rk_lt hx) hk hs).mp e⟩
  · rintro ⟨x, hx, qx, e⟩
    exact ⟨x, hx, qx, (shift_iff (rk_lt hx) hk hs).mpr e⟩

end Rank

end Q33.PhaseB
