import Five.ChainBound
import Five.Common
import Five.Sharp

/-! ## Local refinements and sharp examples

These results are separate from the paper's main route. Small examples
use explicit lists of edges in each queue, checked by lists_bound.
-/
namespace Five.Shortcuts
variable {V I : Type} [LinearOrder V] [LinearOrder I] {G : SimpleGraph V} {r : ℕ}

/-- lem:nesting, lines 462–473. Once two cuts agree, the proof needs
two distinct right pivots, each adjacent to y. All other star edges
can be dropped. Reflection handles cuts on the other side. -/
theorem pivotPair (B C : Bow G (· < ·) r) {j : ℕ} {y}
    (cutB : B.Slot y j) (cutC : C.Slot y j) (k : Fin r) (pivot : k.val = j-1)
    (avoidB : ∀ i, y ≠ B.a i) (avoidC : ∀ i, y ≠ C.a i)
    (h : G.Adj y (B.b k)) (g : G.Adj y (C.b k)) (ne : B.b k ≠ C.b k) :
    B.Splice C y := by
  rcases lt_or_gt_of_ne ne with l|l
  · exact B.splice_lt C avoidB cutB cutC k pivot h g l
  · exact (C.splice_lt B avoidC cutC cutB k pivot g h l).symm

/-- lem:sandwich, lines 495–505. Even when x is not known to be adjacent
to c, its only possible neighbour in W is c. -/
theorem onlyPossible {P : Groups V I} {U W : I} {a x b c : V}
    (ord : P.Consecutive (· < ·) (· < ·)) (uw : U ≠ W)
    (bound : Bounded (P.block G U W) (· < ·) 1)
    (ha : P.group a = U) (hx : P.group x = U) (hb : P.group b = U) (hc : P.group c = W)
    (ac : G.Adj a c) (bc : G.Adj b c) (ax : a < x) (xb : x < b) :
    ∀ d, P.group d = W → G.Adj x d → d = c := by
  intro d hd xd
  by_contra ne
  apply (by decide : ¬ 2 ≤ 1)
  apply bound
  rcases lt_or_gt_of_ne ne with l|l
  · exact Groups.inversion₂ ord uw ha hc hx hd ac xd ax l
  · exact Groups.inversion₂ ord uw hx hd hb hc xd bc xb l

/-- lem:sandwich, lines 495–505. Recover the stated conclusion. -/
theorem medianRule {P : Groups V I} {U W : I} {a x b c : V}
    (ord : P.Consecutive (· < ·) (· < ·)) (uw : U ≠ W)
    (unit : P.UnitClass G (· < ·) U W)
    (ha : P.group a = U) (hx : P.group x = U) (hb : P.group b = U) (hc : P.group c = W)
    (ac : G.Adj a c) (xc : G.Adj x c) (bc : G.Adj b c) (ax : a < x) (xb : x < b) :
    P.Frozen G x c :=
  ⟨by rwa [hx,hc],xc,fun d hd => onlyPossible ord uw unit.2 ha hx hb hc ac bc ax xb d (hd.trans hc)⟩

/-- lem:two-spoke, lines 522–533. Groups 012 and 3456, with g=1, p=4, q=5. -/
def spokeGroups : Groups (Fin 7) (Fin 2) where
  group i := if i.val < 3 then 0 else 1
  onto := by intro i; fin_cases i; exact ⟨0,rfl⟩; exact ⟨3,rfl⟩
  priv _ := True
  singleton _ h := (h trivial).elim

def spokesQ : Lists 7 2 := fun i => if i.val = 0 then
  [(0,4),(0,5),(1,5),(1,6)] else [(1,3),(1,4),(2,4),(2,5)]

/-- lem:two-spoke, lines 522–533. Three common neighbours are possible.
The two queues bound the height even in the entire graph. -/
theorem twoSpokeSharp :
    spokeGroups.Consecutive (· < ·) (· < ·) ∧
    Bounded (spokeGroups.block (graph spokesQ) 0 1) (· < ·) 2 ∧
    (∀ i : Fin 7, spokeGroups.group i = 1 ↔ 3 ≤ i) ∧
    (graph spokesQ).Adj 1 3 ∧ (graph spokesQ).Adj 1 6 ∧
    ∀ i : Fin 7, i < 3 → spokeGroups.group i = 0 ∧
      (graph spokesQ).Adj i 4 ∧ (graph spokesQ).Adj i 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Groups.Consecutive; decide
  · rintro k ⟨a,b,h⟩
    exact lists_bound (Q := spokesQ) (by unfold Good; decide)
      ⟨a,b,fun i => ⟨(h.1 i).1.1,(h.1 i).2⟩,h.2⟩
  · decide
  · exact (by decide : Present spokesQ 1 3)
  · exact (by decide : Present spokesQ 1 6)
  · change ∀ i : Fin 7, i < 3 → spokeGroups.group i = 0 ∧
      Present spokesQ i 4 ∧ Present spokesQ i 5
    decide
end Five.Shortcuts

namespace Five.Shortcuts
variable {n k : ℕ}

/-- Lines 739–748 and 997–1011. Split at position three. Use different
edge lists for internal and cross classes so each bound is local. -/
def splitAtThree (h : 3 < n) : Groups (Fin n) (Fin 2) where
  group i := if i.val < 3 then 0 else 1
  onto := by
    intro i
    fin_cases i
    · exact ⟨⟨0,by omega⟩,rfl⟩
    exact ⟨⟨3,h⟩,rfl⟩
  priv _ := True
  singleton _ g := (g trivial).elim

theorem splitOrder (h : 3 < n) : (splitAtThree h).Consecutive (· < ·) (· < ·) := by
  intro x y l
  simp only [splitAtThree] at l
  split at l <;> split at l <;> omega

def splitGraph (h : 3 < n) (J : Lists n 1) (K : Lists n k) : SimpleGraph (Fin n) where
  Adj a b := if (splitAtThree h).group a = (splitAtThree h).group b
    then (graph J).Adj a b else (graph K).Adj a b
  symm := by
    intro a b t
    split at t
    · rename_i e; rw [if_pos e.symm]; exact t.symm
    rename_i e; rw [if_neg (Ne.symm e)]; exact t.symm
  loopless := by intro a t; rw [if_pos rfl] at t; exact t.ne rfl

theorem splitBounds (h : 3 < n) (J : Lists n 1) (K : Lists n k) (p : Good J) (q : Good K) :
    Bounded ((splitAtThree h).block (splitGraph h J K) 1 1) (· < ·) 1 ∧
    Bounded ((splitAtThree h).block (splitGraph h J K) 0 1) (· < ·) k := by
  constructor
  · rintro r ⟨a,b,e,m⟩
    apply lists_bound p
    refine ⟨a,b,fun i => ⟨?_,(e i).2⟩,m⟩
    have z := (e i).1.1
    have w := (e i).1.2.elim id id
    simp only [splitGraph,w.1,w.2,if_true] at z
    exact z
  rintro r ⟨a,b,e,m⟩
  apply lists_bound q
  refine ⟨a,b,fun i => ⟨?_,(e i).2⟩,m⟩
  have z := (e i).1.1
  rcases (e i).1.2 with w|w <;> simp [splitGraph,w.1,w.2] at z <;> exact z

local instance (h : 3 < n) (J : Lists n 1) (K : Lists n k) (a b : Fin n) :
    Decidable ((splitGraph h J K).Adj a b) := by
  change Decidable (if (splitAtThree h).group a = (splitAtThree h).group b then
    Present J a b else Present K a b)
  split <;> infer_instance

def fanInt : Lists 5 1 := fun _ => [(0,1),(1,2)]
def fanCross : Lists 5 1 := fun _ => [(0,3),(1,3),(1,4),(2,4)]

/-- lem:fanedges(b), lines 744–753. Two disjoint pairs 03 and 24,
both joined to vertex 1, are possible in a unit cross class. -/
theorem fanTwo :
    let P := splitAtThree (n := 5) (by decide)
    let H := splitGraph (by decide) fanInt fanCross
    P.Consecutive (· < ·) (· < ·) ∧ Bounded (P.block H 0 1) (· < ·) 1 ∧
    H.Adj 0 3 ∧ H.Adj 2 4 ∧ H.Adj 1 0 ∧ H.Adj 1 3 ∧ H.Adj 1 2 ∧ H.Adj 1 4 := by
  exact ⟨splitOrder _,(splitBounds _ _ _ (by unfold Good; decide) (by unfold Good; decide)).2,
    by decide,by decide,by decide,by decide,
    by decide,by decide⟩

def primeInt : Lists 10 1 := fun _ => [(3,5),(4,6),(5,8),(6,8),(7,8),(7,9)]
def primeCross : Lists 10 2 := fun i => if i = 0 then
  [(0,3),(1,4),(1,6),(2,7),(2,8),(2,9)] else [(0,5),(0,8),(1,8)]

/-- lem:Sprime, lines 997–1011. Three triples do not suffice. Take
p = 0,1,2 and t = 5,6,7 with c = 8 and w = 3,4,9. -/
theorem primeThree :
    let P := splitAtThree (n := 10) (by decide)
    let H := splitGraph (by decide) primeInt primeCross
    P.Consecutive (· < ·) (· < ·) ∧ Bounded (P.block H 1 1) (· < ·) 1 ∧
    Bounded (P.block H 0 1) (· < ·) 2 ∧
    ∀ i : Fin 3, let p : Fin 10 := ⟨i.val,by omega⟩
                 let t : Fin 10 := ⟨i.val+5,by omega⟩
                 let w : Fin 10 := if i = 2 then 9 else ⟨i.val+3,by omega⟩
                 H.Adj p 8 ∧ H.Adj t 8 ∧ H.Adj p t ∧ H.Adj p w ∧ H.Adj t w := by
  have h := splitBounds (by decide) primeInt primeCross
    (by unfold Good; decide) (by unfold Good; decide)
  exact ⟨splitOrder _,h.1,h.2,by decide⟩
end Five.Shortcuts

namespace Five.Shortcuts
variable {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V} {S : Set W} {k : ℕ}
    [LinearOrder V]

/-- lem:chain-bound, lines 556–614. Even isolated shared vertices
are allowed. One edge from the connected private part into S suffices
whenever that private part is nonempty. -/
theorem chainBound [Fintype W] [DecidableEq W] (hk : 2 ≤ k)
    (touch : ∀ x, x ∉ S → ∃ u ∉ S, ∃ v ∈ S, H.Adj u v)
    (del : ConnectedOn H Sᶜ)
    (F : Copies H G S (Copies.needed W k)) (b : Bounded G (· < ·) k) :
    ∃ (i : Fin (Copies.needed W k)) (D : Grouped H S k),
      ∀ x y, D.order.lt x y ↔ F.atC i x < F.atC i y := by
  obtain ⟨R,r⟩ := F.uniform hk
  obtain ⟨T,t,inc⟩ := R.normalize b del
  let A : Aligned H G S k := ⟨T,hk,inc⟩
  letI := A.vertexOrder
  letI := A.groupOrder
  have priv : ∀ x, A.groups.priv (A.groups.group x) ↔ x ∉ S := fun _ => A.private_iff
  have exit (U) (pr : A.groups.priv U) :
      ∃ x y, A.groups.group x = U ∧ A.groups.group y ≠ U ∧ H.Adj x y := by
    by_contra! no
    obtain ⟨x,hx⟩ := A.groups.onto U
    have nx := (priv x).mp (hx.symm ▸ pr)
    obtain ⟨u,nu,v,hv,e⟩ := touch x nx
    have hu := del (fun z => A.groups.group z = U)
      (fun a _ c _ edge ha => Classical.byContradiction (fun n => no a c ha n edge))
      x nx hx u nu
    exact no u v hu (fun eq => (priv v).mp (eq.symm ▸ pr) hv) e
  let D : Grouped H S k :=
    ⟨A.Index,A.vertexOrder,A.groupOrder,A.groups,A.consecutive,priv,A.chains b,
      fun U p => privateFromExit A.groups (A.chains b) U p (exit U p)⟩
  obtain ⟨j,p⟩ := t 0
  obtain ⟨i,q⟩ := r j
  refine ⟨i,D,?_⟩
  intro x y
  change T.atC 0 x < T.atC 0 y ↔ _
  rw [p,q]

end Five.Shortcuts

namespace Five.Shortcuts
variable {V I : Type} [LinearOrder V] [LinearOrder I]
    {G : SimpleGraph V} {P : Groups V I} {U W : I}

/-- lem:two-spoke, lines 522–533. In both group orders,
for x < y it suffices to see xq and yp.
The middle vertex g must lie in the closed interval [x,y]. -/
theorem twoSpoke (ord : P.Consecutive (· < ·) (· < ·)) (ne : U ≠ W)
    (bound : Bounded (P.block G U W) (· < ·) 2) {a p q b g x y : V}
    (ha : P.group a = W) (hp : P.group p = W) (hq : P.group q = W) (hb : P.group b = W)
    (hg : P.group g = U) (hx : P.group x = U) (hy : P.group y = U)
    (ga : G.Adj g a) (gb : G.Adj g b) (xq : G.Adj x q) (yp : G.Adj y p)
    (ap : a < p) (pq : p < q) (qb : q < b) (xy : x < y) : x ≤ g ∧ g ≤ y := by
  have no : ¬ Has (P.block G U W) (· < ·) 3 := fun h => (by decide : ¬ 3 ≤ 2) (bound h)
  exact ⟨le_of_not_gt fun l => no
    (Groups.inversion₃ ord ne hg hb hx hq hy hp gb xq yp l xy pq qb),
    le_of_not_gt fun l => no
    (Groups.inversion₃ ord ne hx hq hy hp hg ha xq yp ga xy l ap pq)⟩
end Five.Shortcuts
