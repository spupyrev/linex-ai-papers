import Q33.PhaseC.BottomWalk

/-!
# Bottom contacts in a creator's block (`lem:multi-p3t`)
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)
    {D : DTree G} {p q : Address} {l r : E3} {i k j b : Fin 3}
    {e d : G.Dart} {f g : Triangle}

theorem bottom_block (addr : ∀ {v}, S.tri v = u → S.AtAddr D (point p) v)
    (slot : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (N.ch j) q l r i k)
    (te : S.tri e.fst = u) (td : S.tri d.fst = u) (be : N.block e = j) (bd : N.block d = j)
    (a : S.OwnedAt D (point p) 0 e f) (b : S.OwnedAt D (point p) 0 d g) (lt : N.raw e < N.raw d) :
    BottomLE (S.tracks D) f g := by
  have me := N.bind_mem te a.up
  have md := N.bind_mem td b.up
  rw [be] at me
  rw [bd] at md
  have outside : ∀ v, S.AtAddr D (point p) v → ¬ Interior (N.ch j).reg v := by
    intro v h
    exact N.outside_child ((show S.tri v = S.tri e.fst from
      Subtype.ext ((S.atE_X a.src h).mp rfl)).trans te) j
  have cmp := N.block_compare addr (sl := S.Bottom D (point p)) (ord := S.Compare D (point p))
    (fun B eq z mem xv => S.rs_bottom slot outside B eq z _
      (bch_chain S.R S.hr0 S.hpar N.hrs j) mem
      (bch_inj S.R S.hr0 S.hpar S.o S.tri3 (good_sub S.R S.hr0 S.hpar S.o S.g N.sub) N.hrs j) xv)
    te td me md ⟨_,a⟩ ⟨_,b⟩ lt
  exact cmp _ _ a b

theorem root_middle (hr : RootT S.L N.node) (te : S.tri e.fst = u)
    (a : S.OwnedAt N.node (point []) 0 e f) :
    S.tracks N.node (point []) + 1 = S.tracks N.node f.2.1 ∧ Under [N.block e] f.2.1 := by
  have bound := S.slot_bounds (N.root_slot hr te) a (N.bind_mem te a.up) (N.outside_child te _)
  obtain ⟨_,_,ht,w⟩ := (bound.1 rfl).resolve_right
    (by rintro (⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩) <;> exact absurd bad (by decide))
  exact ⟨ht,w.resolve_right (fun z => by rw [z.1] at ht; omega)⟩

theorem root_bottom (hr : RootT S.L N.node) (te : S.tri e.fst = u) (td : S.tri d.fst = u)
    (a : S.OwnedAt N.node (point []) 0 e f) (b : S.OwnedAt N.node (point []) 0 d g)
    (lt : N.raw e < N.raw d) : BottomLE (S.tracks N.node) f g := by
  rcases (N.block_mono lt).eq_or_lt with eq|diff
  · exact N.bottom_block (N.root_address hr) (N.root_slot hr te) te td rfl eq.symm a b lt
  obtain ⟨h1,q,eq⟩ := N.root_middle hr te a
  obtain ⟨h2,q',eq'⟩ := N.root_middle hr td b
  have base : f.1 = point [] := a.role
  apply middle_before (base.trans b.role.symm) (h1.symm.trans h2)
  rw [eq,eq']
  change in3 (N.block e :: q) (N.block d :: q')
  rw [in3,if_neg diff.ne]; exact diff

def BottomPos (H : E3 → ℕ) (p : Address) (l r : E3) (t : Fin 4) (f : Triangle) : Prop :=
  H (point p) + 1 = H f.2.1 ∧
  ((f.2.1 = l ∧ f.2.2 = branch p 0 ∧ H r + 2 = H l ∧ (t = 0 ∨ t = 3)) ∨
   (f.2.1 = r ∧ f.2.2 = branch p 2 ∧ H l + 2 = H r ∧ (t = 2 ∨ t = 3)) ∨
   ∃ z : Fin 3, t.val = z.val ∧ Under (p ++ [z]) f.2.1)

variable (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N.node p l r i k) (cy : N.Cycle b)
include h cy

theorem bottom_pos (te : S.tri e.fst = u) (a : S.OwnedAt D (point p) 0 e f) :
    BottomPos (S.tracks D) p l r (N.kind (N.block e)) f := by
  have me := N.bind_mem te a.up
  have out := N.outside_child te (N.block e)
  have fr := S.frame_order h N.hrs
  have ht := fr.ht
  generalize eq : N.kind (N.block e) = t
  fin_cases t
  · have bound := (S.slot_bounds (N.left_block h cy eq te rfl) a me out).2 rfl
    obtain ⟨_,_,lev,w⟩ := bound.resolve_right
      (by rintro (⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩) <;> exact absurd bad (by decide))
    refine ⟨lev,?_⟩
    rcases w with sub|⟨mid,top⟩
    · exact .inr (.inr ⟨0,rfl,sub⟩)
    · rw [mid] at lev
      exact .inl ⟨mid,top,by rw [ht] at lev; unfold apex at lev; split_ifs at lev <;> omega,.inl rfl⟩
  · have bound := (S.slot_bounds (N.top_block h cy eq te rfl) a me out).1 rfl
    obtain ⟨_,_,lev,w⟩ := bound.resolve_right
      (by rintro (⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩) <;> exact absurd bad (by decide))
    exact ⟨lev,.inr (.inr ⟨1,rfl,w.resolve_right (fun z => by rw [z.1] at lev; omega)⟩)⟩
  · have bound := (S.slot_bounds (N.right_block h cy eq te rfl) a me out).1 rfl
    obtain ⟨_,_,lev,w⟩ := bound.resolve_right
      (by rintro (⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩) <;> exact absurd bad (by decide))
    refine ⟨lev,?_⟩
    rcases w with sub|⟨mid,top⟩
    · exact .inr (.inr ⟨2,rfl,sub⟩)
    · rw [mid] at lev
      exact .inr (.inl ⟨mid,top,by rw [ht] at lev; unfold apex at lev; split_ifs at lev <;> omega,.inl rfl⟩)
  · have opt := S.face_options h N.hrs eq a me
    have base : f.1 = point p := a.role
    cases opt with
    | aboveL high =>
      exact ⟨by rw [ht]; dsimp; unfold apex; split_ifs <;> omega,.inl ⟨rfl,rfl,high,.inr rfl⟩⟩
    | aboveR high =>
      exact ⟨by rw [ht]; dsimp; unfold apex; split_ifs; omega,.inr (.inl ⟨rfl,rfl,high,.inr rfl⟩)⟩
    | _ => first | exact (fr.nl base).elim | exact (fr.nr base).elim

end Q33.PhaseC.Setup.Creator
