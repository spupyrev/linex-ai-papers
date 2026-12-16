import Five.InternalTwo
import Five.Sharp

/-! ## A shorter side in the local argument at lines 787–789 -/
namespace Five.Shortcuts
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {x : V}

/-- Lines 787–789. With no two-rainbow, an edge straddling x cannot
strictly contain another neighbour of x. -/
theorem crossingUnique (bad : ¬ Has G (· < ·) 2) {a b c d : V}
    (ab : G.Adj a b) (cd : G.Adj c d) (xa : G.Adj x a) (xb : G.Adj x b)
    (xc : G.Adj x c) (xd : G.Adj x d)
    (ax : a < x) (bx : x < b) (cx : c < x) (dx : x < d) : a = c ∧ b = d := by
  constructor
  · exact le_antisymm (le_of_not_gt fun h => bad (twoBow cd xa.symm h ax dx))
      (le_of_not_gt fun h => bad (twoBow ab xc.symm h cx bx))
  exact le_antisymm (le_of_not_gt fun h => bad (twoBow ab xd ax dx h))
    (le_of_not_gt fun h => bad (twoBow cd xb cx bx h))

/-- Lines 787–789. At most two path edges touch each extreme. At most
one other path edge can straddle the hub. Thus six path edges force two queues. -/
theorem pathSix (v : Fin 7 → V) (inj : Function.Injective v)
    (star : ∀ i, G.Adj x (v i)) (path : ∀ i : Fin 6, G.Adj (v i.castSucc) (v i.succ)) :
    Has G (· < ·) 2 := by
  by_contra bad
  obtain ⟨l,_,lo⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  obtain ⟨r,_,hi⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  let incident (k : Fin 7) := {i : Fin 6 | i.castSucc = k ∨ i.succ = k}
  have few (k) : AtMost (incident k) 2 := by
    apply AtMost.slots (fun i => k.val + 1 - i.val)
    · intro i h; simp only [incident,Set.mem_setOf_eq,Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ] at h; dsimp; omega
    intro i h j p e; simp only [incident,Set.mem_setOf_eq,Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ] at h p; dsimp at e; omega
  let other := (incident l ∪ incident r)ᶜ
  have both (i : Fin 6) (h : i ∈ other) : ∃ a b, G.Adj a b ∧ G.Adj x a ∧ G.Adj x b ∧
      a < x ∧ x < b ∧ ((a = v i.castSucc ∧ b = v i.succ) ∨
      (a = v i.succ ∧ b = v i.castSucc)) := by
    have orient (u w : Fin 7) (n : u ≠ l) (m : w ≠ r) (e : G.Adj (v u) (v w))
        (uw : v u < v w) : v u < x ∧ x < v w := by
      constructor
      · exact lt_of_not_ge fun p => bad (twoBow (star r) e
          (lt_of_le_of_ne p (star u).ne) uw (lt_of_le_of_ne (hi _ (Finset.mem_univ _)) (inj.ne m)))
      exact lt_of_not_ge fun p => bad (twoBow (star l).symm e
        (lt_of_le_of_ne (lo _ (Finset.mem_univ _)) (inj.ne n.symm)) uw
        (lt_of_le_of_ne p (star w).ne.symm))
    rcases lt_or_gt_of_ne (path i).ne with p|p
    · have c := orient _ _ (fun u => h (.inl (.inl u))) (fun w => h (.inr (.inr w))) (path i) p
      exact ⟨_,_,path i,star _,star _,c.1,c.2,.inl ⟨rfl,rfl⟩⟩
    have c := orient _ _ (fun u => h (.inl (.inr u))) (fun w => h (.inr (.inl w))) (path i).symm p
    exact ⟨_,_,(path i).symm,star _,star _,c.1,c.2,.inr ⟨rfl,rfl⟩⟩
  have one : AtMost other 1 := by
    apply Classical.byContradiction; intro big
    obtain ⟨f,m,h⟩ := sample big
    obtain ⟨a,b,e,u,w,p,q,h1⟩ := both _ (h 0)
    obtain ⟨c,d,g,y,z,s,t,h2⟩ := both _ (h 1)
    obtain ⟨rfl,rfl⟩ := crossingUnique bad e g u w y z p q s t
    have := m (show 0 < (1 : Fin 2) by decide)
    rcases h1 with ⟨i,j⟩|⟨i,j⟩ <;> rcases h2 with ⟨k,l⟩|⟨k,l⟩ <;>
      have := inj (i.symm.trans k) <;> have := inj (j.symm.trans l) <;> simp only [Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ] at * <;> omega
  apply (by decide : ¬ 6 ≤ 2+2+1)
  apply (((few l).union (few r)).union one).limit Function.injective_id
  exact fun i => Classical.em _

def shortOrder : Fin 6 → Fin 7 := ![1,0,2,4,6,5]
def shortList : Lists 7 1 := fun _ =>
  [(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6)]

/-- Lines 787–789. Five heads plus t can have height one. -/
theorem pathFive : ∃ (H : SimpleGraph (Fin 7)) (v : Fin 6 → Fin 7), Function.Injective v ∧
    (∀ i, H.Adj 3 (v i)) ∧ (∀ i : Fin 5, H.Adj (v i.castSucc) (v i.succ)) ∧
    Bounded H (· < ·) 1 := by
  refine ⟨graph shortList,shortOrder,?_,?_,?_,lists_bound (by unfold Good; decide)⟩
  · unfold Function.Injective; decide
  · change ∀ i, Present shortList 3 (shortOrder i)
    decide
  · change ∀ i : Fin 5, Present shortList (shortOrder i.castSucc) (shortOrder i.succ)
    decide


open Marked Marked.Vertex
/-- Lines 787–789. Only the first seven path vertices (including t)
need belong to the hub group. The original graph stays unchanged. -/
theorem sideBow [LinearOrder Vertex] {I : Type} (P : Groups Vertex I) (c : Bool)
    (all : ∀ i : Fin 7, P.group (w c i.castSucc) = P.group s) :
    Has (P.block H (P.group s) (P.group s)) (· < ·) 2 := by
  apply pathSix (x := s) (fun i => w c i.castSucc)
  · cases c <;> unfold Function.Injective <;> decide
  · exact fun i => ⟨wCenter _ _,.inl ⟨rfl,all i⟩⟩
  exact fun i => ⟨path c i.castSucc,.inl ⟨all i.castSucc,all i.succ⟩⟩

attribute [local instance] OrderedExpansion.order OrderedExpansion.groupOrder
variable (E : OrderedExpansion)

/-- lem:nine, lines 709–719. The internal class consumes h slots
on each side. With no internal edge the group itself is absent. -/
theorem ray (K : E.I) : AtMost {M | K < M ∧ E.pos K M} (4 - E.h K K) := by
  by_cases u : E.pos K K
  · apply AtMost.slots (fun i => E.w K i - E.h K K)
    · rintro i ⟨l,p⟩
      have := E.h_le_w u
      have := E.nestL p u le_rfl l
      have := E.pos_iff.mp p
      have := E.w_le p
      omega
    intro i hi j hj e
    apply E.right_weight (S := {M | K < M ∧ E.pos K M}) (fun _ x => x) hi hj
    have := E.nestL hi.2 u le_rfl hi.1
    have := E.nestL hj.2 u le_rfl hj.1
    have := E.h_le_w u
    dsimp at e
    omega
  rw [show E.h K K = 0 from Nat.eq_zero_of_not_pos (fun h => u (E.pos_iff.mpr h))]
  exact E.ray K

/-- lem:nine, lines 709–719. Count only the groups distinct from K. -/
theorem externalCount (K : E.I) :
    AtMost {M | M ≠ K ∧ E.pos K M} ((4 - E.h K K) + (4 - E.h K K)) := by
  have l : AtMost {M | M < K ∧ E.pos K M} (4 - E.h K K) := by
    rw [← E.h_reflect K K]
    exact ray E.reflect K
  apply (l.union (ray E K)).mono
  rintro M ⟨n,p⟩
  exact (lt_or_gt_of_ne n).imp (fun h => ⟨h,p⟩) (fun h => ⟨h,p⟩)

/-- lem:nine, lines 709–719. An internal edge leaves at most
three groups on each side, hence seven including K. -/
theorem lemSeven (K : E.I) (u : E.pos K K) : AtMost {M | E.pos K M} 7 := by
  have r := (externalCount E K).union (AtMost.one K)
  have b := E.pos_iff.mp u
  apply AtMost.mono (S := _) (show AtMost _ 7 from ⟨r.1,r.2.trans (by omega)⟩)
  intro M p
  exact (eq_or_ne M K).elim (fun e => .inr e) (fun n => .inl ⟨n,p⟩)

/-- lem:nine, lines 709–719. The inclusive bound falls from nine to eight. -/
theorem lemNine (K : E.I) : AtMost {M | E.pos K M} 8 := by
  by_cases u : E.pos K K
  · have r := lemSeven E K u
    exact ⟨r.1,r.2.trans (by decide)⟩
  have s := externalCount E K
  apply AtMost.mono (S := _) (show AtMost _ 8 from ⟨s.1,s.2.trans (by omega)⟩)
  exact fun M p => ⟨fun e => u (e ▸ p),p⟩
end Five.Shortcuts
