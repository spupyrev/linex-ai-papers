import Q33.PhaseC.Across

/-!
# The tower of level components of a triangulated map

`Setup` bundles a connected triangulated map, an outer dart and the root tree.
Components are the outer triangle (`none`) and the component roots of the
tree. Each component carries its general layout (`compGC`), its level, and its
parent: the component one level down with the owner face of the slot node in
whose middle face it lies.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The data of the decomposition of a triangulated map. -/
structure Setup (V : Type) [Fintype V] (G : SimpleGraph V) where
  R : Rotation G
  hG : G.Connected
  euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R
  tri3 : ∀ e, (R.face ^ 3) e = e
  hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v
  o : G.Dart
  t₀ : DTree G
  g : Good R (SimpleGraph.dist_self : G.dist o.fst o.fst = 0) (fun v h => bfsPar_spec hG o.fst v h) o t₀
  hreg : t₀.reg = inner R o
  hseg : t₀.seg = rootSeg R o
  /-- Priority among children with the same owner (`sec:new-assignment`).
  The decomposition, labels and component addresses are independent of it. -/
  priority : DTree G → ℕ := fun _ => 0

namespace Setup
variable (S : Setup V G)

theorem hr0 : G.dist S.o.fst S.o.fst = 0 := SimpleGraph.dist_self
theorem hpar : ∀ v, v ≠ S.o.fst → G.Adj v (bfsPar S.hG S.o.fst v) ∧
    G.dist S.o.fst (bfsPar S.hG S.o.fst v) + 1 = G.dist S.o.fst v := fun v h => bfsPar_spec S.hG S.o.fst v h

/-- Levels. -/
noncomputable def L : V → ℕ := levV S.R S.hr0 S.hpar S.t₀

/-- Labels (tripods). -/
noncomputable def own : V → Option G.Dart ⊕ V := Q33.PhaseC.own S.R S.hr0 S.hpar S.t₀

theorem h0 : SegOwned S.L S.t₀ := segOwned_root S.R S.o _ S.hseg
theorem rootT : RootT S.L S.t₀ := (root_rootT S.R S.hG S.o S.hr0 S.hpar S.g S.hseg).1
theorem min0 : minLev S.L S.t₀ = 0 := (root_rootT S.R S.hG S.o S.hr0 S.hpar S.g S.hseg).2

/-- Component roots. -/
def IsRoot (c : DTree G) : Prop := CompRoot S.R S.hr0 S.hpar S.L S.t₀ c

/-- Components: the outer triangle, or a component root. -/
abbrev K := Option {c : DTree G // S.IsRoot c}

/-- The layout of the outer triangle: the root, its pendant apex, and the apex
of the edge between them. -/
def outerGC : GC := ⟨![.node false true false (.node true false false .leaf .leaf .leaf) .leaf .leaf, .leaf, .leaf]⟩

/-- The layout of a component. -/
noncomputable def compGC : S.K → GC
  | none => outerGC
  | some c => toGC S.R S.hr0 S.hpar S.L c.1

/-- Levels of components: the level of the tripods. -/
noncomputable def clev : S.K → ℕ
  | none => 0
  | some c => minLev S.L c.1 + 1

/-- The owner face of the slot node at address `p` with ends `eL`, `eR`. -/
noncomputable def ownerAt (D N : DTree G) (p : List (Fin 3)) (eL eR : E3) : (E3 × E3 × E3) × Bool :=
  match (toGT S.R S.hr0 S.hpar S.L N).ofaces ((toGC S.R S.hr0 S.hpar S.L D).aug.H eL)
      ((toGC S.R S.hr0 S.hpar S.L D).aug.H eR) with
  | f :: _ => (mF (frame p eL eR) f.1, f.2)
  | [] => (((.inr []), (.inr []), (.inr [])), false)

/-- The face of the outer triangle. -/
def outerFace : (E3 × E3 × E3) × Bool := ((.inr [], .inr [0], .inr [0, 0]), true)

/-- **The zone of the upper side** `(m, τ)` of a slot node: regions below a
root-type region inside the face whose labels are exactly the end `m` and the apex
(the digons on the edge `(m,t)` of the stack face and what they contain). -/
def Zone (D N : DTree G) (p : List (Fin 3)) (eL eR m : E3) (c : DTree G) : Prop :=
  ∃ F, InFace S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR F ∧ RootT S.L F ∧ F.Sub c ∧
    (∀ x ∈ F.bdry.map (fun e => e.fst), AtE S.R S.hr0 S.hpar S.L S.t₀ D x m ∨
      AtE S.R S.hr0 S.hpar S.L S.t₀ D x (.inr p)) ∧
    (∃ x ∈ F.bdry.map (fun e => e.fst), AtE S.R S.hr0 S.hpar S.L S.t₀ D x m) ∧
    (∃ x ∈ F.bdry.map (fun e => e.fst), AtE S.R S.hr0 S.hpar S.L S.t₀ D x (.inr p))

/-- **Owners** (`Face assignment`): components in the zone of the upper side
of a stack face belong to the triangle across that side; all others to the
owner face of the slot node. -/
noncomputable def ownerOf (c D N : DTree G) (p : List (Fin 3)) (eL eR : E3) : (E3 × E3 × E3) × Bool :=
  if (toGC S.R S.hr0 S.hpar S.L D).aug.H eL < (toGC S.R S.hr0 S.hpar S.L D).aug.H eR ∧
      S.Zone D N p eL eR eR c then
    acrossR ((toGC S.R S.hr0 S.hpar S.L D).aug.H eL) ((toGC S.R S.hr0 S.hpar S.L D).aug.H eR) p eL eR
  else if (toGC S.R S.hr0 S.hpar S.L D).aug.H eR < (toGC S.R S.hr0 S.hpar S.L D).aug.H eL ∧
      S.Zone D N p eL eR eL c then
    acrossL ((toGC S.R S.hr0 S.hpar S.L D).aug.H eL) ((toGC S.R S.hr0 S.hpar S.L D).aug.H eR) p eL eR
  else S.ownerAt D N p eL eR

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem faceRel_slot {R : Rotation G} {r : V} {par : V → V} {lay : V → ℕ} {hr0 : lay r = 0}
    {hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v} {L : V → ℕ} {t₀ D N F : DTree G}
    {p : List (Fin 3)} {eL eR : E3} (h : FaceRel R hr0 hpar L t₀ D N p eL eR F) :
    ∃ iL iR, SlotRel R hr0 hpar L t₀ D N p eL eR iL iR ∧ ∃ (s : G.Dart → F2) (P : Fin 3 → List G.Dart)
      (d : G.Dart) (ch : Fin 3 → DTree G), N = .node s P d ch ∧ ¬ Interior s r ∧
        ∃ j, ctype L (minLev L N) (ch j) = 3 := by
  induction h with
  | @mid p eL eR iL iR s P d ch hrel hN hrs j hj => exact ⟨iL, iR, hrel, s, P, d, ch, hN, hrs, j, hj⟩
  | sub _ _ _ _ ih => exact ih

namespace Setup
variable (S : Setup V G)

/-- The face data of a component root. -/
def PF (c : DTree G) (x : DTree G × DTree G × List (Fin 3) × E3 × E3) : Prop :=
  InFace S.R S.hr0 S.hpar S.L S.t₀ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 c

theorem pf_root {c : DTree G} {x : DTree G × DTree G × List (Fin 3) × E3 × E3} (h : S.PF c x) :
    S.IsRoot x.1 := by
  obtain ⟨F, hF, -, -⟩ := h
  obtain ⟨iL, iR, hrel, -⟩ := faceRel_slot hF
  obtain ⟨hc, hcr, -⟩ := slot_root S.R S.hr0 S.hpar hrel
  obtain ⟨s, P, d, ch, hrs, ec, real⟩ := slot_root_real S.R S.hr0 S.hpar S.o S.tri3 S.g hrel
  exact ⟨hc, fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact hcr e he, s, P, d, ch, hrs, ec, real⟩

/-- Parents of components. -/
noncomputable def cpar : S.K → Option (S.K × ((E3 × E3 × E3) × Bool))
  | none => none
  | some c =>
    if h : ∃ x, S.PF c.1 x then
      some (some ⟨(Classical.choose h).1, S.pf_root (Classical.choose_spec h)⟩,
        S.ownerOf c.1 (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2.1
          (Classical.choose h).2.2.2.1 (Classical.choose h).2.2.2.2)
    else some (none, outerFace)

theorem cpar_none (k : S.K) : S.cpar k = none ↔ S.clev k = 0 := by
  cases k with
  | none => simp [cpar, clev]
  | some c =>
    simp only [cpar, clev]
    constructor
    · intro h; split_ifs at h
    · intro h; omega

theorem cpar_lev (k k' : S.K) (f : (E3 × E3 × E3) × Bool) (h : S.cpar k = some (k', f)) :
    S.clev k = S.clev k' + 1 := by
  cases k with
  | none => simp [cpar] at h
  | some c =>
    simp only [cpar] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨F, hF, -, hlev⟩ := Classical.choose_spec hx
      obtain ⟨iL, iR, hrel, -⟩ := faceRel_slot hF
      have := slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
      simp only [clev]
      rw [hlev]; exact congrArg (· + 1 + 1) this
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [clev]
      have hr := c.2.2.1
      rcases root_face S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT S.min0 c.2.1 hr with q|q
      · have q' : minLev S.L c.1 = 0 := q
        omega
      · obtain ⟨D, N, p, eL, eR, hq⟩ := q
        exact absurd ⟨(D, N, p, eL, eR), hq⟩ hx

theorem outerFace_mem : outerFace ∈ outerGC.ofaces := by
  simp [outerGC, outerFace, GC.ofaces, GT.ofaces, sortFace, mF, mE, apex]

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace DTree

/-- All subtrees of a tree. -/
def subs : DTree G → List (DTree G)
  | .leaf s P => [.leaf s P]
  | .node s P d ch => .node s P d ch :: ((ch 0).subs ++ (ch 1).subs ++ (ch 2).subs)

theorem self_mem_subs : ∀ t : DTree G, t ∈ t.subs
  | .leaf _ _ => by simp [subs]
  | .node _ _ _ _ => by simp [subs]

theorem subs_trans : ∀ (t : DTree G) {N : DTree G}, N ∈ t.subs → ∀ M ∈ N.subs, M ∈ t.subs
  | .leaf s P, N, h, M, hM => by simp [subs] at h; subst h; exact hM
  | .node s P d ch, N, h, M, hM => by
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl|(h|h)|h
    · exact hM
    · simp only [subs, List.mem_cons, List.mem_append]; exact .inr (.inl (.inl (subs_trans (ch 0) h M hM)))
    · simp only [subs, List.mem_cons, List.mem_append]; exact .inr (.inl (.inr (subs_trans (ch 1) h M hM)))
    · simp only [subs, List.mem_cons, List.mem_append]; exact .inr (.inr (subs_trans (ch 2) h M hM))

theorem sub_mem_subs {t N : DTree G} (h : t.Sub N) : N ∈ t.subs := by
  induction h with
  | refl => exact self_mem_subs _
  | @child s P d ch j h ih =>
    apply subs_trans _ ih
    simp only [subs, List.mem_cons, List.mem_append]
    fin_cases j
    · exact .inr (.inl (.inl (self_mem_subs _)))
    · exact .inr (.inl (.inr (self_mem_subs _)))
    · exact .inr (.inr (self_mem_subs _))

end DTree

theorem faceLt'_trans {H : E3 → ℕ} {f g h : E3 × E3 × E3} (h1 : faceLt' (tlt H) f g)
    (h2 : faceLt' (tlt H) g h) : faceLt' (tlt H) f h := by
  rcases h1 with a|⟨a1, a⟩|⟨a1, a2, a⟩ <;> rcases h2 with b|⟨b1, b⟩|⟨b1, b2, b⟩
  · exact .inl (tlt_trans H a b)
  · rw [b1] at a; exact .inl a
  · rw [b1] at a; exact .inl a
  · rw [← a1] at b; exact .inl b
  · exact .inr (.inl ⟨a1.trans b1, tlt_trans H a b⟩)
  · rw [b2] at a; exact .inr (.inl ⟨a1.trans b1, a⟩)
  · rw [← a1] at b; exact .inl b
  · rw [← a2] at b; exact .inr (.inl ⟨a1.trans b1, b⟩)
  · exact .inr (.inr ⟨a1.trans b1, a2.trans b2, tlt_trans H a b⟩)

theorem faceLt'_irrefl {H : E3 → ℕ} (f : E3 × E3 × E3) : ¬ faceLt' (tlt H) f f := by
  rintro (a|⟨-, a⟩|⟨-, -, a⟩) <;> exact tlt_irrefl H _ a

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem toGT_ofaces_cons {R : Rotation G} {r : V} {par : V → V} {lay : V → ℕ} {hr0 : lay r = 0}
    {hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v} {L : V → ℕ} {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r)
    (hj : ∃ j, ctype L (minLev L (.node s P d ch)) (ch j) = 3) (a b : ℕ) :
    ∃ f rest, (toGT R hr0 hpar L (.node s P d ch)).ofaces a b = f :: rest := by
  rw [toGT, dif_pos hrs]
  by_cases hreal : ∃ i v, OnPath hr0 hpar hrs (corner R d i) v
  · rw [if_pos hreal]
    simp only [GT.ofaces, decide_eq_true hj, if_true, List.singleton_append, List.cons_append]
    exact ⟨_, _, rfl⟩
  · rw [if_neg hreal]
    simp only [GT.ofaces, decide_eq_true hj, if_true, List.singleton_append, List.cons_append]
    exact ⟨_, _, rfl⟩

namespace Setup
variable (S : Setup V G)

noncomputable instance instFinRoot : Fintype {c : DTree G // S.IsRoot c} := by
  haveI : Finite {c : DTree G // S.IsRoot c} := by
    have : Finite {c : DTree G // c ∈ S.t₀.subs} := (List.finite_toSet S.t₀.subs).to_subtype
    exact Finite.of_injective (fun c : {c // S.IsRoot c} => (⟨c.1, DTree.sub_mem_subs c.2.1⟩ :
      {c : DTree G // c ∈ S.t₀.subs})) (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  exact Fintype.ofFinite _

/-- A label at the address of a slot node makes the node real. -/
theorem atE_real {D N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR iL iR) {s : G.Dart → F2}
    {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} (hN : N = .node s P d ch)
    (hrs : ¬ Interior s S.o.fst) {x : V} (hx : AtE S.R S.hr0 S.hpar S.L S.t₀ D x (.inr p)) :
    ∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v := by
  subst hN
  rcases hx with ⟨-, ep, -⟩|⟨N', p', eL', eR', iL', iR', hrel', ⟨s', P', d', ch', hrs', i, hN', hi⟩, ep⟩
  · cases ep; exact (slot_len S.R S.hr0 S.hpar hrel rfl).elim
  · cases ep
    obtain ⟨hNN, -⟩ := slot_det S.R S.hr0 S.hpar hrel hrel'
    rw [hN'] at hNN
    cases hNN
    exact ⟨i, x, hi⟩

theorem cpar_face (k k' : S.K) (f : (E3 × E3 × E3) × Bool) (h : S.cpar k = some (k', f)) :
    f ∈ (S.compGC k').ofaces ∨
      (f.2 = true ∧ Tri3 (S.compGC k').aug.H f.1 ∧ Sides (S.compGC k').aug.edges f.1) := by
  cases k with
  | none => simp [cpar] at h
  | some c =>
    simp only [cpar] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨F, hF, -, -⟩ := Classical.choose_spec hx
      obtain ⟨iL, iR, hrel, s, P, d, ch, hN, hrs, hj⟩ := faceRel_slot hF
      unfold ownerOf
      split_ifs with z1 z2
      · right
        obtain ⟨-, -, -, -, -, -, y, -, hy⟩ := z1.2
        have hreal := S.atE_real hrel hN hrs hy
        rw [hN] at hrel
        exact ⟨rfl, (across_ok S.R S.hr0 S.hpar hrel hrs hreal).1⟩
      · right
        obtain ⟨-, -, -, -, -, -, y, -, hy⟩ := z2.2
        have hreal := S.atE_real hrel hN hrs hy
        rw [hN] at hrel
        exact ⟨rfl, (across_ok S.R S.hr0 S.hpar hrel hrs hreal).2⟩
      · left
        show S.ownerAt _ _ _ _ _ ∈ (toGC S.R S.hr0 S.hpar S.L _).ofaces
        have hrel' := hrel
        rw [hN] at hrel' hj
        obtain ⟨f₀, rest, e⟩ := toGT_ofaces_cons (R := S.R) (hr0 := S.hr0) (hpar := S.hpar) (L := S.L)
          (P := P) (ch := ch) hrs hj ((toGC S.R S.hr0 S.hpar S.L (Classical.choose hx).1).aug.H
            (Classical.choose hx).2.2.2.1) ((toGC S.R S.hr0 S.hpar S.L (Classical.choose hx).1).aug.H
            (Classical.choose hx).2.2.2.2)
        unfold ownerAt
        rw [hN, e]
        exact slot_faces S.R S.hr0 S.hpar hrel' f₀ (by rw [e]; exact List.mem_cons_self)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl outerFace_mem

/-- Vertices of the augmented layout of a component. -/
def verts (C : GC) : List E3 := C.aug.edges.map Prod.fst ++ C.aug.edges.map Prod.snd

theorem mem_verts {C : GC} {x y : E3} (h : (x, y) ∈ C.aug.edges ∨ (y, x) ∈ C.aug.edges) :
    x ∈ verts C ∧ y ∈ verts C := by
  unfold verts
  rcases h with h|h
  · exact ⟨List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h),
      List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)⟩
  · exact ⟨List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h),
      List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)⟩

/-- Candidate owner faces of a component: its owner faces and all triangles
on the vertices of its augmented layout. -/
noncomputable def cand (k : S.K) : List ((E3 × E3 × E3) × Bool) :=
  (S.compGC k).ofaces ++ ((verts (S.compGC k)).product ((verts (S.compGC k)).product
    (verts (S.compGC k)))).map (fun f => (f, true))

theorem cand_mem (k k' : S.K) (f : (E3 × E3 × E3) × Bool) (h : S.cpar k = some (k', f)) :
    f ∈ S.cand k' := by
  rcases S.cpar_face k k' f h with m|⟨g, -, s1, s2, -⟩
  · exact List.mem_append_left _ m
  · apply List.mem_append_right
    obtain ⟨v1, v2⟩ := mem_verts s1
    obtain ⟨-, v3⟩ := mem_verts s2
    refine List.mem_map.mpr ⟨f.1, List.mem_product.mpr ⟨v1, List.mem_product.mpr ⟨v2, v3⟩⟩, ?_⟩
    rw [← g]

/-- Positions of faces in the face order of a component. -/
noncomputable def fpos (k : S.K) (f : (E3 × E3 × E3) × Bool) : ℕ :=
  ((S.cand k).toFinset.filter fun g => faceLt' (tlt (S.compGC k).aug.H) g.1 f.1).card

/-- Component priority with a final injective fallback for unresolved ties. -/
noncomputable def tieKey (k : S.K) : ℕ :=
  (k.elim 0 fun c => S.priority c.1) * Fintype.card S.K + (Fintype.equivFin S.K k).val

theorem tieKey_inj (x y : S.K) (h : S.tieKey x = S.tieKey y) : x = y := by
  unfold tieKey at h
  exact (Fintype.equivFin S.K).injective (Fin.ext (mul_add_inj
    (Fintype.equivFin S.K x).isLt (Fintype.equivFin S.K y).isLt h).2)

theorem tieKey_lt {x y : {c : DTree G // S.IsRoot c}} (h : S.priority x.val < S.priority y.val) :
    S.tieKey (some x) < S.tieKey (some y) := by
  have h₁ := (Fintype.equivFin S.K (some x)).isLt
  have h₂ := Nat.mul_le_mul_right (Fintype.card S.K) h
  rw [Nat.succ_mul] at h₂
  simp only [tieKey, Option.elim]
  omega

theorem exists_crank : ∃ rank : S.K → ℕ, (∀ k k', rank k = rank k' → k = k') ∧
    (∀ k k', S.clev k < S.clev k' → rank k < rank k') ∧
    (∀ k₁ k₂ k₁' k₂' f₁ f₂, S.cpar k₁ = some (k₁', f₁) → S.cpar k₂ = some (k₂', f₂) →
      (rank k₁' < rank k₂' ∨ (k₁' = k₂' ∧ faceLt' (tlt (S.compGC k₁').aug.H) f₁.1 f₂.1)) →
        rank k₁ < rank k₂) ∧
    ∀ k₁ k₂ p f₁ f₂, S.cpar k₁ = some (p, f₁) → S.cpar k₂ = some (p, f₂) →
      f₁.1 = f₂.1 → S.tieKey k₁ < S.tieKey k₂ → rank k₁ < rank k₂ := by
  obtain ⟨rank, h1, h2, h3, h4⟩ := exists_rank S.clev S.cpar S.cpar_lev S.cpar_none
    (fun k f₁ f₂ => f₁ ∈ S.cand k ∧ faceLt' (tlt (S.compGC k).aug.H) f₁.1 f₂.1) S.fpos
    (Finset.univ.sup (fun k => (S.cand k).toFinset.card) + 1)
    (fun k f => by
      have : S.fpos k f ≤ (S.cand k).toFinset.card := Finset.card_filter_le _ _
      have := Finset.le_sup (f := fun k => (S.cand k).toFinset.card) (Finset.mem_univ k)
      simp only at this; omega)
    S.tieKey S.tieKey_inj
    (fun k f₁ f₂ ⟨hm, hl⟩ => by
      apply Finset.card_lt_card
      refine ⟨fun g hg => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, faceLt'_trans hg.2 hl⟩
      · have : f₁ ∈ ((S.cand k).toFinset.filter fun g =>
            faceLt' (tlt (S.compGC k).aug.H) g.1 f₂.1) := by
          simp only [Finset.mem_filter, List.mem_toFinset]; exact ⟨hm, hl⟩
        have := hs this
        simp only [Finset.mem_filter] at this
        exact faceLt'_irrefl _ this.2)
  refine ⟨rank, h1, h2, fun k₁ k₂ k₁' k₂' f₁ f₂ p₁ p₂ h => h3 k₁ k₂ k₁' k₂' f₁ f₂ p₁ p₂ ?_,
    fun k₁ k₂ p f₁ f₂ h₁ h₂ he => h4 k₁ k₂ p f₁ f₂ h₁ h₂ (by unfold fpos; rw [he])⟩
  rcases h with h|⟨e, l⟩
  · exact .inl h
  · exact .inr ⟨e, S.cand_mem _ _ _ p₁, l⟩

/-- **The tower of components.** -/
noncomputable def tower : GTower where
  K := S.K
  C := S.compGC
  lev := S.clev
  par := S.cpar
  par_lev := S.cpar_lev
  par_face := fun k k' f h g => (S.cpar_face k k' f h).elim (fun m => (S.compGC k').ofaces_ok f m g)
    (fun q => q.2)
  rank := Classical.choose S.exists_crank
  rank_inj := (Classical.choose_spec S.exists_crank).1
  rank_lev := (Classical.choose_spec S.exists_crank).2.1
  rank_bfs := (Classical.choose_spec S.exists_crank).2.2.1

/-- Equal owners use the same priority order in all three binding queues. -/
theorem rank_priority {x y : {c : DTree G // S.IsRoot c}} {p : S.K}
    {f g : (E3 × E3 × E3) × Bool}
    (hx : S.cpar (some x) = some (p, f)) (hy : S.cpar (some y) = some (p, g))
    (he : f.1 = g.1) (lt : S.priority x.1 < S.priority y.1) :
    S.tower.rank (some x) < S.tower.rank (some y) :=
  (Classical.choose_spec S.exists_crank).2.2.2 _ _ _ _ _ hx hy he (S.tieKey_lt lt)

end Setup
end Q33.PhaseC
