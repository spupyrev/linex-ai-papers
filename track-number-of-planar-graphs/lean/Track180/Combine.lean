import Track180.Basic
import Q33.Restrict
import Mathlib.Data.Prod.Lex

/-!
# Concatenate the tracks of disjoint parts

Adapted from Q33.Combine. The parts occur in the same order on every
track. An inversion between edges would put their parts in opposite orders.
-/
namespace Track180.TrackLayout
open Q33

variable {V ι : Type} {G : SimpleGraph V} {k : ℕ} (f : V → ι)
  (r : ι → ℕ) (L : ∀ i, TrackLayout (part G f i) k)

private def colour (v : V) := (L (f v)).track ⟨v, rfl⟩

private theorem colour_eq (v : V) (i : ι) (h : f v = i) :
    colour f L v = (L i).track ⟨v, h⟩ := by subst h; rfl

variable [Fintype V]
open Classical in
private noncomputable def key (v : V) : ℕ ×ₗ ℕ :=
  toLex (r (f v), (L (f v)).pos ⟨v, rfl⟩)

open Classical in
private theorem key_eq (v : V) (i : ι) (h : f v = i) :
    key f r L v = toLex (r i, (L i).pos ⟨v, h⟩) := by subst h; rfl

private theorem key_inj (hr : Function.Injective r) : Function.Injective (key f r L) := by
  classical
  intro u v h
  have e : f v = f u := hr (congrArg (fun p => (ofLex p).1) h.symm)
  rw [key_eq f r L v (f u) e, key_eq f r L u (f u) rfl] at h
  exact congrArg Subtype.val ((L (f u)).pos_injective (congrArg (fun p => (ofLex p).2) h))

private theorem within {u v : V} (i : ι) (hu : f u = i) (hv : f v = i)
    (h : key f r L u < key f r L v) : (L i).ord.lt ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  rw [key_eq f r L u i hu, key_eq f r L v i hv] at h
  simpa only [Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, false_or,
    true_and, (L i).pos_lt] using h

/-- Use the same k tracks for all parts when edges stay inside their parts. -/
noncomputable def combine (hf : ∀ {u v}, G.Adj u v → f u = f v)
    (hr : Function.Injective r) : TrackLayout G k where
  track := colour f L
  ord := LinearOrder.lift' (key f r L) (key_inj f r L hr)
  proper := by
    intro u v e
    rw [colour_eq f L v (f u) (hf e).symm]
    exact (L (f u)).proper (u := ⟨u, rfl⟩) (v := ⟨v, (hf e).symm⟩) e
  no_cross := by
    intro a b c d ab cd ac bd hac hdb
    change key f r L a < key f r L c at hac
    change key f r L d < key f r L b at hdb
    have same : f c = f a := by
      apply hr
      have x := congrArg r (hf ab)
      have y := congrArg r (hf cd)
      simp only [key, Prod.Lex.lt_iff, ofLex_toLex] at hac hdb
      omega
    have hb := (hf ab).symm
    have hd := (hf cd).symm.trans same
    rw [colour_eq f L c (f a) same] at ac
    rw [colour_eq f L b (f a) hb, colour_eq f L d (f a) hd] at bd
    exact (L (f a)).no_cross (a := ⟨a, rfl⟩) (b := ⟨b, hb⟩)
      (c := ⟨c, same⟩) (d := ⟨d, hd⟩) ab cd ac bd
      (within f r L _ rfl same hac) (within f r L _ hd hb hdb)

end Track180.TrackLayout
