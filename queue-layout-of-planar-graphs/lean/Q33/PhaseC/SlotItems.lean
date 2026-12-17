import Q33.PhaseC.SlotContact

/-!
# Level neighbours in a slot block (`lem:multi-p3t`)

Extend the relative address order to include the outgoing edge of the
central triangle. In a right block this edge can reach only the right
end. In a left or top block it goes to the preceding level.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

theorem lc_inj {p : List (Fin 3)} {l r a b : E3}
    (out : (∀ q, l ≠ .inr (p ++ q)) ∧ (∀ q, r ≠ .inr (p ++ q)))
    (ha : a = l ∨ a = r ∨ ∃ q, a = .inr (p ++ q))
    (hb : b = l ∨ b = r ∨ ∃ q, b = .inr (p ++ q))
    (eq : lc p l r a = lc p l r b) : a = b := by
  by_cases h : r = l
  · subst r
    rcases ha with rfl|rfl|⟨q,rfl⟩ <;> rcases hb with rfl|rfl|⟨q',rfl⟩ <;>
      simp only [lc_L, lc_sub out, Sum.inr.injEq, reduceCtorEq] at eq <;> simp_all
  · rcases ha with rfl|rfl|⟨q,rfl⟩ <;> rcases hb with rfl|rfl|⟨q',rfl⟩ <;>
      simp only [lc_L, lc_R h, lc_sub out, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at eq <;> simp_all

variable {c : DTree G} {p : List (Fin 3)} {l r ax : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c (N.ch j) p l r i k)
include h

theorem slot_exit {e : G.Dart} (a : Neighbor S u e) (be : N.block e = j)
    (cond : N.kind j = 0 ∨ N.kind j = 1 ∨ k = 0)
    (out : (N.ch j).reg e ≠ 1) : (S.vtx e.snd).2 = r ∧ k = 0 := by
  have z : k = 0 := by
    rcases cond with h'|h'|h'
    · exact (out (N.neighbor_in a be (.inl h'))).elim
    · exact (out (N.neighbor_in a be (.inr h'))).elim
    · exact h'
  subst k
  obtain ⟨d,hd,eq,-⟩ := N.central_end a.1 a.2.1 be out
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  obtain ⟨_, v⟩ := S.vtx_atE (I.2.2.2.2.2.2.2.1 d.fst (List.mem_map_of_mem hd)).2
  rw [eq, v]; exact ⟨rfl,rfl⟩

theorem slot_inorder (hend : ax = l ∨ ax = r) (cond : N.kind j = 0 ∨ N.kind j = 1 ∨ k = 0)
    {e f : G.Dart} (a : Neighbor S u e) (b : Neighbor S u f)
    (be : N.block e = j) (bf : N.block f = j)
    (atx : AtE S.R S.hr0 S.hpar S.L S.t₀ c e.fst ax)
    (ne : S.tri e.snd ≠ S.tri f.snd) (lt : N.raw e < N.raw f) :
    bef3 (lc p l r (S.vtx e.snd).2) (lc p l r (S.vtx f.snd).2) := by
  have atf := S.atE_tri atx (S.atE_int atx |> fun hi => by
    have hc := (slot_root S.R S.hr0 S.hpar h).1
    exact fun d hd => reg_sub S.R S.hr0 S.hpar S.o S.g hc d (hi d hd))
    (S.tri_eq (b.1.trans a.1.symm))
  obtain ⟨ae,ne₁⟩ := slot_neighbor a atx
  obtain ⟨af,ne₂⟩ := slot_neighbor b atf
  have re := N.slot_range h a be atx
  have rf := N.slot_range h b bf atf
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have diff : (S.vtx e.snd).2 ≠ (S.vtx f.snd).2 :=
    fun eq => S.tri_ne ne ((S.atE_X af ae).mp eq)
  by_cases mf : (N.ch j).reg f = 1
  · have fe := (N.vertices _).mpr a.1
    have ff := (N.vertices _).mpr b.1
    have of' := S.onC_block N.sub N.hrs j mf ff
    have ord := N.block_order a.1 b.1 be bf lt
    have oe := N.before_inside a.1 a.2.1 be of' ord
    obtain ⟨_, hv⟩ := fe
    have hc := S.atE_root atx
    have rel := S.rs_block N.sub N.hrs hv hc atx j h hend e f oe of' oe.2 mf ord
    beta_reduce at rel
    rw [S.oi_atE hc p l r ae, S.oi_atE hc p l r af] at rel
    have ra : ax = l ∨ ax = r ∨ ∃ q, ax = .inr (p ++ q) := hend.imp_right Or.inl
    obtain ⟨x,y,ex,ey,xy⟩ := rel ⟨_,rfl,fun z => ne₁ (lc_inj out re ra z)⟩
      ⟨_,rfl,fun z => ne₂ (lc_inj out rf ra z)⟩
      (fun z => diff (lc_inj out re rf (Option.some.inj z)))
    cases ex; cases ey; exact xy
  · have right := (N.slot_exit h b bf cond mf).1
    have left := hend.resolve_right (fun h' => ne₂ (right.trans h'.symm))
    have rl : r ≠ l := fun eq => ne₂ (right.trans (eq.trans left.symm))
    rw [right, lc_R rl]
    rcases re with eq|eq|⟨q,eq⟩
    · exact (ne₁ (eq.trans left.symm)).elim
    · exact (diff (eq.trans right.symm)).elim
    · rw [eq, lc_sub out]; trivial

theorem slot_up (cond : N.kind j = 0 ∨ N.kind j = 1 ∨ k = 0)
    (up : UpAt (toGC S.R S.hr0 S.hpar S.L c).aug.H ax l r)
    {e : G.Dart} (te : S.tri e.fst = u) (be : N.block e = j)
    (atx : AtE S.R S.hr0 S.hpar S.L S.t₀ c e.fst ax) : ¬ S.IsM e.fst e.snd := by
  intro m
  have hi : Interior S.t₀.reg e.fst :=
    fun d hd => reg_sub S.R S.hr0 S.hpar S.o S.g N.sub d (N.interior te d hd)
  by_cases me : (N.ch j).reg e = 1
  · have g := (good_sub S.R S.hr0 S.hpar S.o S.g N.sub).2.2.2 j
    cases eq : N.ch j with
    | leaf s P =>
      rw [eq] at g me
      exact g.2 ⟨_,me⟩
    | node s P d ch =>
      rw [eq] at g
      obtain ⟨hrs,-⟩ := g.2.2.1
      exact S.up_noM h eq hrs atx hi up e.adj rfl me m
  rcases m with ⟨n,l',lt⟩|⟨l',-⟩
  · have a : Neighbor S u e := ⟨te, n.symm.trans_eq te, by rw [l', ← te, S.tlev_tri]⟩
    have eq := (N.slot_exit h a be cond me).1
    have ne := (slot_neighbor a atx).2
    obtain ⟨_,va⟩ := S.vtx_atE atx
    obtain ⟨_,vb⟩ := S.vtx_atE (slot_neighbor a atx).1
    have low := (S.level_pos e.adj.symm n.symm l'.symm).mp lt
    rw [eq] at vb
    rw [va, vb] at low
    change (toGC S.R S.hr0 S.hpar S.L c).aug.H r < (toGC S.R S.hr0 S.hpar S.L c).aug.H ax at low
    rcases up with ⟨h',-⟩|⟨h',-,hh⟩|⟨h',hr⟩
    · exact ne (eq.trans h'.symm)
    · rw [h'] at low; exact (not_lt.mpr hh.le) low
    · exact ne (eq.trans (hr.trans h'.symm))
  · have := N.binding_mem (e := e) te (by rw [l', ← te, S.tlev_tri]; omega)
    rw [be] at this; exact me this

end Q33.PhaseC.Setup.Creator
