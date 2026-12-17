import Q33.PhaseC.Opposite

/-!
# Contacts in different blocks of the later tripod (`lem:multi-p3t`)

The order at the earlier corner forces a left-to-right split. At a
bottom apex the cut starts on the side of the higher end. At a middle
or top apex the walk reads the blocks backwards.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {u v : S.T} {F A B : DTree G} {e f : G.Dart}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}

theorem segment_level {i} (h : S.Segment u F i) (nz : F.seg i ≠ []) :
    segLev S.L (F.seg i) = S.tlev u := by
  cases eq : F.seg i with
  | nil => exact (nz eq).elim
  | cons z zs =>
    have t : S.tri z.fst = u := h z (by rw [eq]; simp)
    rw [segLev,← S.tlev_tri,t]

namespace Creator
open PhaseB
variable {S} (M : S.Creator v) {D : DTree G} {p : Address} {l r : E3}
    {i k b j : Fin 3}

theorem side_kind (lev : S.tlev u = S.tlev v) :
    (S.Segment u (M.ch j) 1 → M.kind j = 0 ∨ M.kind j = 3) ∧
    (S.Segment u (M.ch j) 0 → M.kind j = 2 ∨ M.kind j = 3) := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g M.sub
  obtain ⟨_,_,_,n0,n1⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3 g M.hrs j
  have lt := lev.trans M.tlev_eq
  unfold kind ctype
  constructor
  · intro a
    rw [S.segment_level a n1,lt]
    split_ifs <;> omega
  · intro a
    rw [S.segment_level a n0,lt]
    split_ifs <;> omega

theorem side_contact (eq : minLev S.L M.node = minLev S.L D) (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (M.ch j) p l r i k)
    (lev : S.tlev u = S.tlev v) (te : S.tri e.fst = u) (me : (M.ch j).reg e = 1)
    (out : S.Outside u M.node) :
    (k = 2 → S.AtAddr D l e.fst) ∧ (i = 2 → S.AtAddr D r e.fst) := by
  obtain ⟨sub,_,_,_,_,high,al,ar,_,mn⟩ :=
    slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have g := good_sub S.R S.hr0 S.hpar S.o S.g M.sub
  have gj := g.2.2.2 j
  have bd := on_bdry_of_dart S.R (good_inv S.R S.hr0 S.hpar S.o gj)
    (good_D2 S.R S.hr0 S.hpar S.o gj) (closed_of_good S.R S.hr0 S.hpar S.o gj ⟨_,me⟩)
    me (S.outside_sub M.sub out (.child j .refl) _ te)
  have no : e.fst ∉ ((M.ch j).seg 2).map (fun d => d.fst) := by
    intro m
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp m
    obtain ⟨_,a⟩ := (child_segs S.R S.hr0 S.hpar S.o S.tri3 g M.hrs j).2.2.1 z hz
    exact out _ (eq.symm ▸ te) (onPath_interior S.hr0 S.hpar M.hrs a)
  have hi : S.L e.fst = minLev S.L (M.ch j) + 1 := by
    change minLev S.L (M.ch j) = minLev S.L D at mn
    rw [← S.tlev_tri,te,lev,M.tlev_eq,mn,eq]
  exact ⟨fun t => (al _ ((high _ bd hi).resolve_right (by rw [t]; exact no))).2,
    fun t => (ar _ ((high _ bd hi).resolve_left (by rw [t]; exact no))).2⟩


variable (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D M.node p l r i k) (cy : M.Cycle b)
include h cy in
theorem high_side (x : S.Bridge u A e) (y : S.Bridge v A f) (out : S.Outside u M.node)
    (low : S.IsM e.fst e.snd) :
    (M.kind (M.block f) = 0 → S.tracks D r + 2 = S.tracks D l) ∧
    (M.kind (M.block f) = 2 → S.tracks D l + 2 = S.tracks D r) := by
  have eq := slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have ht : S.tracks D (.inr p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl M.hrs
  have me := x.mem (.child _ M.sub) (y.below M)
  have lev := x.level.symm.trans y.level
  constructor
  · intro kind
    by_contra no
    have hi : S.tracks D l < S.tracks D (.inr p) := by rw [ht]; unfold apex; split_ifs <;> omega
    have slot := M.left_block h cy kind y.src rfl
    have a := (M.side_contact eq slot lev x.src me out).1 rfl
    exact S.not_TM (S.up_all slot (.inr (.inl ⟨rfl,fun b => hi.ne (congrArg (S.tracks D) b),hi⟩))
      e me ⟨a,.inr low⟩) low
  · intro kind
    by_contra no
    have hi : S.tracks D r < S.tracks D (.inr p) := by rw [ht]; unfold apex; split_ifs <;> omega
    have slot := M.right_block h cy kind y.src rfl
    have a := (M.side_contact eq slot lev x.src me out).2 rfl
    exact S.not_TM (S.up_all slot (.inl ⟨rfl,fun b => hi.ne (congrArg (S.tracks D) b.symm),hi⟩)
      e me ⟨a,.inr low⟩) low

end Creator

def Mixed (e a f b : G.Dart) :=
  (S.IsM e.fst e.snd ∧ S.IsM a.fst a.snd ∧ S.IsT f.fst f.snd ∧ S.IsT b.fst b.snd) ∨
  (S.IsM f.fst f.snd ∧ S.IsM b.fst b.snd ∧ S.IsT e.fst e.snd ∧ S.IsT a.fst a.snd)

namespace Creator
open PhaseB
variable {S} (M : S.Creator v) {a b : G.Dart} {key : V → V → ℕ}

theorem num_inj (num : M.Numbering key) (te : S.tri e.fst = v) (tf : S.tri f.fst = v)
    (eq : key e.fst e.snd = key f.fst f.snd) : e = f := by
  obtain ⟨st,hs,rfl⟩ : ∃ st, st < M.keys.card ∧ key = M.key st := by
    rcases num with ⟨_,rfl⟩|⟨_,st,_,r,rfl⟩
    · exact ⟨_,M.card_pos,rfl⟩
    · exact ⟨_,r.1,rfl⟩
  rw [M.key_eq _ e.adj,M.key_eq _ f.adj] at eq
  exact M.shifted_inj hs te tf eq

theorem same_clock (num : M.Numbering key) (te : S.tri e.fst = v) (tf : S.tri f.fst = v)
    (same : M.block e = M.block f)
    (mark : S.IsT e.fst e.snd ∧ S.IsT f.fst f.snd ∨ S.IsM e.fst e.snd ∧ S.IsM f.fst f.snd)
    (lt : key e.fst e.snd < key f.fst f.snd) : M.raw e < M.raw f := by
  rcases num with ⟨_,rfl⟩|⟨j,st,_,r,rfl⟩
  · rw [M.key_eq _ e.adj,M.key_eq _ f.adj,M.shift_order M.card_pos te tf] at lt
    simpa using lt
  have act : Active S v e ∧ Active S v f := by
    rcases mark with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨⟨te,.inl x⟩,⟨tf,.inl y⟩⟩
    · exact ⟨⟨te,.inr x⟩,⟨tf,.inr y⟩⟩
  have same' : M.Front j e ↔ M.Front j f := by
    unfold Front; rw [same]
    rcases mark with ⟨x,y⟩|⟨x,y⟩
    · simp [show ¬ S.IsM e.fst e.snd from S.not_TM x,show ¬ S.IsM f.fst f.snd from S.not_TM y]
    · simp [x,y]
  rw [M.key_eq _ e.adj,M.key_eq _ f.adj,r.2 e f act.1 act.2] at lt
  exact (lt.resolve_left (fun h => h.1 (same'.mpr h.2))).2


theorem split_clock (num : M.Numbering key)
    (x : S.Bridge u A e) (y : S.Bridge v A f) (x' : S.Bridge u B a) (y' : S.Bridge v B b)
    (out : S.Outside u M.node) (touch : S.Touch u M.node)
    (mixed : S.Mixed e a f b)
    (diff : M.block f ≠ M.block b)
    (p : S.Segment u (M.ch (M.block f)) 1) (q : S.Segment u (M.ch (M.block b)) 0)
    (lt : key f.fst f.snd < key b.fst b.snd) : False := by
  have lev := x.level.symm.trans y.level
  rcases num with ⟨root,_⟩|⟨_,st,⟨D,w,l,r,i,k,h,rfl⟩,real,rfl⟩
  · obtain ⟨z,hz,t⟩ := touch
    have hi := root z hz
    rw [← S.tlev_tri,t,lev,M.tlev_eq] at hi
    omega
  have m := (M.side_kind lev).1 p
  have n := (M.side_kind lev).2 q
  obtain ⟨c,cy,sh⟩ := M.cycle_cases h
  have bad : M.kind (M.block f) ≠ M.kind (M.block b) := fun eq => diff (M.cycle_inj cy eq)
  rw [M.key_eq _ f.adj,M.key_eq _ b.adj] at lt
  rcases mixed with ⟨me,ma,tf,tb⟩|⟨mf,mb,_,_⟩
  · have read := (real.2 f b ⟨y.src,.inl tf⟩ ⟨y'.src,.inl tb⟩).mp lt
    have cut := (M.upper_read tf tb read).resolve_left (fun h => diff h.1)
    have L := (M.high_side h cy x y out me).1
    have R := (M.high_side h cy x' y' out ma).2
    have z := M.upper_blocks cy sh cut
    omega
  · have read := (real.2 f b ⟨y.src,.inr mf⟩ ⟨y'.src,.inr mb⟩).mp lt
    have cut := (M.lower_read mb mf read).resolve_left (fun h => diff h.1.symm)
    have z := M.lower_blocks h cy sh y'.src y.src mb mf cut
    omega

end Creator
end Q33.PhaseC.Setup
