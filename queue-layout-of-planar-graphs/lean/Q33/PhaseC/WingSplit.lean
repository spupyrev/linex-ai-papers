import Q33.PhaseC.WingOrder

/-!
# The bottom order through one node of a slot
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T

def Along (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 2)

theorem along_cycle {t : Fin 3 → Fin 4} {b c : Fin 3} (hb : t b = 0)
    (cy : (t (b+1) = 2 ∧ t (b+2) = 3) ∨ (t (b+1) = 1 ∧ t (b+2) = 2))
    (h : t c = 2 ∨ t c = 3) :
    (t (c+1) ≠ 1 → Along (t (c+1)) (t c)) ∧
    ((t (c-1) = 2 ∨ t (c-1) = 3) → t (c+1) = 0 ∧ t c = 3 ∧ t (c-1) = 2) := by
  have eq : b+2+1 = b ∧ b+1-1 = b ∧ b+2-1 = b+1 := by
    fin_cases b <;> decide
  rcases fin3_cases c b with rfl|rfl|rfl
  · omega
  all_goals rcases cy with ⟨a,d⟩|⟨a,d⟩ <;>
    simp only [Along,show b+1+1 = b+2 by ring,eq.1,eq.2.1,eq.2.2,hb,a,d] at * <;> first | decide | omega

variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D : DTree G} {x l r : E3} {p : Address} {i k j z : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst)
    (out : ∀ v, S.AtAddr D x v → ¬ Interior s v)

def Bottom (D : DTree G) (x : E3) (e : G.Dart) : Prop := ∃ f, S.OwnedAt D x 0 e f

def Compare (D : DTree G) (x : E3) (e d : G.Dart) : Prop :=
  ∀ f g, S.OwnedAt D x 0 e f → S.OwnedAt D x 0 d g → BottomLE (S.tracks D) f g

include h hrs
theorem center_not_bottom (q : Fin 3) : ¬ S.Bottom D x ((S.R.face ^ (q : ℕ)) d) := by
  rintro ⟨f,a⟩
  have g := good_sub S.R S.hr0 S.hpar S.o S.g (S.slot_node h)
  have on : ind (orbit S.R d) ((S.R.face ^ (q : ℕ)) d) = 1 := by
    unfold ind; rw [if_pos ((mem_orbit S.R).mpr ⟨_,rfl⟩)]
  have parts := node_parts S.R S.hr0 S.hpar S.o g
  obtain ⟨j,m⟩ := S.binding_child h hrs (by rw [a.up,a.level]; omega) (parts.2.2.2 _ on)
  exact zero_ne_one ((parts.2.1 _ _ m).symm.trans on)

theorem wing_run {A B C : List G.Dart} {κ : Fin 3 → Fin 3}
    {Y : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (nd : NodeData S.R S.hr0 S.hpar s P d ch hrs A B C κ Y k₀)
    (own : ∀ e ∈ ![A,B,C] (κ j), S.AtAddr D x e.fst) :
    ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 2 ∨
      ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3 := by
  obtain ⟨⟨e,he,eq⟩,_⟩ := seg_heads S.R S.hr0 S.hpar S.tri3 nd S.L j
  have mn : minLev S.L (.node s P d ch) = minLev S.L D :=
    slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  unfold ctype
  rw [eq,S.X_lev (own e he) rfl,mn,if_neg (Nat.succ_ne_self _)]
  split <;> simp

include out
theorem wing_child {e : G.Dart} {f : Triangle}
    (m : (ch j).reg e = 1) (a : S.OwnedAt D x 0 e f) :
    let t := ctype S.L (minLev S.L (.node s P d ch)) (ch j)
    let real := ∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v
    (t = 0 → x = l ∧ Wing (S.tracks D) p x real 0 f) ∧
    (t = 2 → x = r ∧ Wing (S.tracks D) p x real 2 f) := by
  have outside := out _ a.src
  have g := good_sub S.R S.hr0 S.hpar S.o S.g (S.slot_node h)
  have ext' : ¬ Interior (ch j).reg e.fst := fun inn =>
    outside (fun y hy => reg_sub S.R S.hr0 S.hpar S.o g (.child j .refl) y (inn _ hy))
  have ends := a.boundary h (reg_sub S.R S.hr0 S.hpar S.o g (.child j .refl) e m) outside
  have fr := S.frame_order h hrs
  have np : x ≠ point p := ends.elim (fun q => q.trans_ne fr.nl) (fun q => q.trans_ne fr.nr)
  constructor
  · intro t
    obtain ⟨q,b,w,rel,path,eb⟩ := S.left_child h hrs t
    have xl : x = l := (a.boundary rel m ext').elim id
      (fun eq => eq.trans (eb.resolve_right (fun z => np (eq.trans z.1))))
    subst x
    exact ⟨rfl,((S.slot_bounds rel a m ext').1 rfl).wing path eb⟩
  · intro t
    obtain ⟨q,b,w,rel,path,eb⟩ := S.right_child h hrs t
    have xr : x = r := (a.boundary rel m ext').elim
      (fun eq => eq.trans (eb.resolve_right (fun z => np (eq.trans z.1)))) id
    subst x
    exact ⟨rfl,((S.slot_bounds rel a m ext').2 rfl).wing path eb⟩

theorem wing_pair {e e' : G.Dart}
    (m : (ch j).reg e = 1) (m' : (ch z).reg e' = 1)
    (ord : Along (ctype S.L (minLev S.L (.node s P d ch)) (ch j))
      (ctype S.L (minLev S.L (.node s P d ch)) (ch z))) : S.Compare D x e e' := by
  intro f g a b
  have A := S.wing_child h hrs out m a
  have B := S.wing_child h hrs out m' b
  have fr := S.frame_order h hrs
  rcases ord with ⟨l0,f3⟩|⟨l0,r2⟩|⟨f3,r2⟩
  · obtain ⟨eq,wa⟩ := A.1 l0
    subst x
    exact fr.left_face wa (S.face_options h hrs f3 b m') b.role
  · obtain ⟨eq,wa⟩ := A.1 l0
    obtain ⟨eq',wb⟩ := B.2 r2
    exact wings wa wb (fun y _ => fr.tie (eq.symm.trans eq') y)
  · obtain ⟨eq,wb⟩ := B.2 r2
    subst x
    exact fr.face_right (S.face_options h hrs f3 a m) a.role wb

end Q33.PhaseC.Setup
