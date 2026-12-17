import Q33.PhaseC.BaseWalk

/-!
# Connectivity on the two sides of a quotient level (`lem:new-structure`)

Below a tripod, vertices on its level other than the tripod itself can go
down to the outer triangle without using that tripod. Above it, contacts
of a fixed child component can be joined on the child's level.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T
variable {V : Type} {G : SimpleGraph V}

/-- A walk whose entire support satisfies a vertex predicate. -/
def Via (G : SimpleGraph V) (P : V → Prop) (a b : V) : Prop :=
  ∃ w : G.Walk a b, ∀ v ∈ w.support, P v

namespace Via
variable {P Q : V → Prop} {a b c : V}

theorem refl (h : P a) : Via G P a a := ⟨.nil, by simpa⟩

theorem edge (e : G.Adj a b) (ha : P a) (hb : P b) : Via G P a b :=
  ⟨.cons e .nil, by simpa using And.intro ha hb⟩

theorem symm (h : Via G P a b) : Via G P b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa using hw⟩

theorem trans (h : Via G P a b) (g : Via G P b c) : Via G P a c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨z, hz⟩ := g
  refine ⟨w.append z, fun v hv => ?_⟩
  exact ((Walk.mem_support_append_iff w z).mp hv).elim (hw v) (hz v)

theorem mono (h : Via G P a b) (imp : ∀ v, P v → Q v) : Via G Q a b := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun v hv => imp v (hw v hv)⟩

end Via

namespace Setup
variable [Fintype V] (S : Setup V G)

theorem onPath_via {s : G.Dart → F2} (hrs : ¬ Interior s S.o.fst) {v a : V}
    (h : OnPath S.hr0 S.hpar hrs v a) : Via G (OnPath S.hr0 S.hpar hrs v) a v := by
  obtain ⟨k, hk, rfl⟩ := h
  induction k with
  | zero => exact .refl ⟨0, hk, rfl⟩
  | succ k ih =>
    have ne := iter_ne_root S.hr0 S.hpar hrs v k (by omega)
    have e := (S.hpar _ ne).1
    rw [Function.iterate_succ_apply']
    exact (Via.edge e.symm ⟨k+1, hk, Function.iterate_succ_apply' _ _ _⟩
      ⟨k, by omega, rfl⟩).trans (ih (by omega))

theorem tripod_via {s : G.Dart → F2} (hrs : ¬ Interior s S.o.fst)
    {d : G.Dart} {a b : V} (ha : TV S.R S.hr0 S.hpar hrs d a)
    (hb : TV S.R S.hr0 S.hpar hrs d b) : Via G (TV S.R S.hr0 S.hpar hrs d) a b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have wi := (S.onPath_via hrs hi).mono (Q := TV S.R S.hr0 S.hpar hrs d) (fun _ h => ⟨i,h⟩)
  have wj := (S.onPath_via hrs hj).mono (Q := TV S.R S.hr0 S.hpar hrs d) (fun _ h => ⟨j,h⟩)
  by_cases e : i = j
  · subst j; exact wi.trans wj.symm
  obtain ⟨_, ki, -⟩ := hi
  obtain ⟨_, kj, -⟩ := hj
  exact wi.trans ((Via.edge (corner_adj S.R S.tri3 d e)
    ⟨i, 0, by omega, rfl⟩ ⟨j, 0, by omega, rfl⟩).trans wj.symm)

theorem positive_int {a : V} (h : 0 < S.L a) : Interior S.t₀.reg a := by
  by_contra n
  exact h.ne' (S.out_lev n)

theorem via_tri {a b : V} (pos : 0 < S.L a) (h : S.tri b = S.tri a) :
    Via G (fun x => S.tri x = S.tri a) a b := by
  obtain ⟨N⟩ := S.creator_exists (S.tri a) (by rwa [S.tlev_tri])
  exact (S.tripod_via N.hrs ((N.vertices a).mpr rfl) ((N.vertices b).mpr h)).mono
    (fun v hv => (N.vertices v).mp hv)

/-- Contact with any of the node's boundary labels. -/
theorem touch_node {t : DTree G} (hs : S.t₀.Sub t) {a x : V}
    (ha : OnTri S.R S.hr0 S.hpar t a) (hx : x ∈ t.bdry.map (fun e => e.fst)) :
    ∃ b y, G.Adj b y ∧ S.tri b = S.tri a ∧ S.tri y = S.tri x := by
  obtain ⟨s, P, d, ch, hrs, i, rfl, hi⟩ := ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj⟩ : ∃ j, e ∈ P j := by
    simp only [DTree.bdry, DTree.seg, List.mem_append] at he
    rcases he with (he|he)|he
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩
    · exact ⟨2, he⟩
  have ho := owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g (segOwned_root S.R S.o _ S.hseg) hs
  obtain ⟨b, y, hb, by', ey⟩ := touch_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3
    (good_sub S.R S.hr0 S.hpar S.o S.g hs) ho hrs ⟨i,a,hi⟩ j hj
  exact ⟨b, y, by', Subtype.ext ((S.tv_own hs hrs hi b).mp hb), Subtype.ext ey⟩

theorem down_edge {a : V} (pos : 0 < S.L a) :
    ∃ b y, G.Adj b y ∧ S.tri b = S.tri a ∧ S.L y + 1 = S.L a := by
  obtain ⟨N⟩ := S.creator_exists (S.tri a) (by rwa [S.tlev_tri])
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have nn : N.node.bdry ≠ [] := by
    intro h
    have z := (node_closed S.R S.hr0 S.hpar S.o S.hdeg S.hG g).2
    apply z
    change listChain N.node.bdry = 0
    rw [h]; rfl
  have m := lmin_mem (l := N.node.bdry.map (fun e => S.L e.fst)) (by simpa using nn)
  obtain ⟨e, he, eq⟩ := List.mem_map.mp m
  obtain ⟨i, hi⟩ := (N.vertices a).mpr rfl
  obtain ⟨b, y, by', tb, ty⟩ := S.touch_node N.sub ⟨_, _, _, _, N.hrs, i, rfl, hi⟩
    (List.mem_map_of_mem he)
  refine ⟨b, y, by', tb, ?_⟩
  rw [S.same_level ty, N.level (a := a) rfl]
  exact congrArg (· + 1) eq

def Low (u : S.T) (v : V) : Prop := S.tri v ≠ u ∧ S.L v ≤ S.tlev u

theorem below {u : S.T} {v : V} (h : S.L v < S.tlev u) : S.Low u v :=
  ⟨fun e => h.ne (by rw [← S.tlev_tri, e]), h.le⟩

theorem low_to_outer {u : S.T} (hu : 0 < S.tlev u) (v : V) (hv : S.Low u v) :
    Via G (S.Low u) v S.o.fst := by
  suffices ∀ n, ∀ a, S.Low u a → S.L a = n → Via G (S.Low u) a S.o.fst from this _ v hv rfl
  intro n
  induction n with
  | zero =>
    intro a ha l
    have no : ¬ Interior S.t₀.reg a := fun h => by have := S.int_lev h; omega
    have noRoot : ¬ Interior S.t₀.reg S.o.fst := by
      rw [S.reg_eq, interior_inner S.R S.tri3]
      exact fun h => h (.inl rfl)
    have low : S.Low u S.o.fst := S.below (by rw [S.out_lev noRoot]; exact hu)
    rcases S.outer_of no with rfl|rfl|rfl
    · exact .refl ha
    · exact .edge S.o.adj.symm ha low
    · have adj := (S.R.face (S.R.face S.o)).adj
      rw [face_fst' S.R, show (S.R.face (S.R.face S.o)).snd = S.o.fst from
        face2_snd S.R S.tri3 S.o] at adj
      exact .edge adj ha low
  | succ n ih =>
    intro a ha l
    obtain ⟨b, y, e, tb, ly⟩ := S.down_edge (a := a) (by omega)
    have low : ∀ w, S.tri w = S.tri a → S.Low u w := fun w t =>
      ⟨t.trans_ne ha.1, (S.same_level t).trans_le ha.2⟩
    have hy : S.Low u y := S.below (by have := ha.2; omega)
    exact ((S.via_tri (by omega) tb).mono low).trans
      ((Via.edge e (low _ tb) hy).trans (ih y hy (by omega)))

theorem low_connected {u : S.T} (hu : 0 < S.tlev u) {a b : V} (ha : S.Low u a) (hb : S.Low u b) :
    Via G (S.Low u) a b :=
  (S.low_to_outer hu a ha).trans (S.low_to_outer hu b hb).symm

theorem ends_shorter {c t : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c t p eL eR iL iR) :
    (∃ q, eL = .inr q ∧ q.length < p.length) ∧
    (∃ q, eR = .inr q ∧ q.length < p.length) := by
  induction h with
  | root => exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩⟩
  | left _ _ _ ih =>
    obtain ⟨q, eq, lt⟩ := ih.1
    rw [eq]
    split_ifs <;> simp [List.length_append] <;> omega
  | right _ _ _ ih =>
    obtain ⟨q, eq, lt⟩ := ih.2
    rw [eq]
    split_ifs <;> simp [List.length_append] <;> omega
  | top => simp

theorem to_component_root {c : DTree G} {v : V}
    (hv : AtE S.R S.hr0 S.hpar S.L S.t₀ c v (.inr [])) {a : V} {p : List (Fin 3)}
    (h : AtE S.R S.hr0 S.hpar S.L S.t₀ c a (.inr p)) :
    Via G (fun x => S.L x = minLev S.L c + 1) a v := by
  suffices aux : ∀ n, ∀ a p, List.length p ≤ n →
      AtE S.R S.hr0 S.hpar S.L S.t₀ c a (.inr p) →
      Via G (fun x => S.L x = minLev S.L c + 1) a v from aux _ a p le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a p hn ha
    have la := S.X_lev ha rfl
    have same := fun b (t : S.tri b = S.tri a) => (S.same_level t).trans la
    rcases ha with ⟨onA, eq, hs, root⟩|⟨t, q, eL, eR, iL, iR, rel, onA, eq⟩
    · have ht : S.tri v = S.tri a := Subtype.ext ((S.atE_X
        (.inl ⟨onA, eq, hs, root⟩) hv).mp eq.symm)
      exact (S.via_tri (by omega) ht).mono same
    cases eq
    obtain ⟨hs, -, -, ne, -, -, al, -⟩ :=
      slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 rel
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ne
    have he' : e ∈ t.bdry := by
      unfold DTree.bdry
      simp only [List.mem_append]
      fin_cases iL
      · exact .inl (.inl he)
      · exact .inl (.inr he)
      · exact .inr he
    obtain ⟨q, rfl, lq⟩ := (S.ends_shorter rel).1
    have hx := (al e.fst (List.mem_map_of_mem he)).2
    have lx := S.X_lev hx rfl
    obtain ⟨b, y, by', tb, ty⟩ := S.touch_node hs onA (List.mem_map_of_mem he')
    have ly := (S.same_level ty).trans lx
    have ay := ((S.via_tri (by omega) tb).mono same).trans (Via.edge by' (same _ tb) ly)
    have xy := (S.via_tri (by omega) ty).mono
      (Q := fun x => S.L x = minLev S.L c + 1) (fun _ t => (S.same_level t).trans lx)
    exact (ay.trans xy.symm).trans (ih q.length (by omega) _ _ le_rfl hx)

theorem component_connected {a b : V} (pos : 0 < S.L a) (eq : (S.vtx a).1 = (S.vtx b).1) :
    Via G (fun x => S.L x = S.L a) a b := by
  have l : S.L b = S.L a := by rw [S.vtx_lev, S.vtx_lev, eq]
  obtain ⟨c, _, hc, ea, ha, -⟩ := S.vtx_int (S.positive_int pos)
  obtain ⟨c', _, _, eb, hb, -⟩ := S.vtx_int (S.positive_int (pos.trans_eq l.symm))
  rw [ea, eb] at eq
  simp only [Option.some.injEq, Subtype.mk.injEq] at eq
  subst c'
  obtain ⟨hs, hr, s, P, d, ch, hrs, ec, i, v, hi⟩ := hc
  have hv : AtE S.R S.hr0 S.hpar S.L S.t₀ c v (.inr []) :=
    .inl ⟨⟨_, _, _, _, hrs, i, ec, hi⟩, rfl, hs, fun _ he => hr _ (List.mem_map_of_mem he)⟩
  rw [S.X_lev ha rfl]
  exact (S.to_component_root hv ha).trans (S.to_component_root hv hb).symm

end Setup
end Q33.PhaseC
