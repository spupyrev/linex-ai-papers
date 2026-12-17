import Q33.PhaseB.Admissible
import Q33.PhaseA.Lift

/-!
# Phase B.2 ⇒ Phase A

`Ports.toData` builds the Phase A data from the rotation data. The port
position of a vertex is the rank of its vertical path in the port order of
its tripod (`Ports.rank`). The Phase A fields `level_ports` and
`binding_ports` are now *theorems* (`Ports.levelPorts`, `Ports.bindingPorts`).
-/
namespace Q33.PhaseB.Ports
open Classical

variable {V : Type} {G : SimpleGraph V} (P : Ports G)

theorem inI_of {a b : V} (e : G.Adj a b) (n : P.tri b ≠ P.tri a) (lv : P.lev (P.tri a) ≤ P.lev (P.tri b))
    {X : Side} (lt : P.tpos (P.tri a) X a b < P.ilen (P.tri a) X) : P.InI (P.tri a) X a b :=
  ⟨P.inRot_of e n, rfl, lv, lt⟩

theorem inI_of' {u : P.T} {a b : V} (e : G.Adj a b) (tu : P.tri a = u) (n : P.tri b ≠ u)
    (lv : P.lev u ≤ P.lev (P.tri b)) {X : Side} (lt : P.tpos u X a b < P.ilen u X) :
    P.InI u X a b := by
  subst tu; exact P.inI_of e n lv lt

/-- **Phase B.2 ⇒ Phase A.** -/
noncomputable def toData : PhaseA.Data G where
  T := P.T
  tri := P.tri
  pos := P.pos
  pos_inj := P.pos_inj
  port v := P.rank (P.tri v) (P.path v)
  layer := P.layer
  sep u v t p l := by
    apply P.sep u v t _ l
    rw [t] at p
    exact P.rank_inj _ p
  layer_adj := P.layer_adj
  cls := P.cls
  cls_symm := P.cls_symm
  lev := P.lev
  lev_mono := P.lev_mono
  comp := P.comp
  comp_mono := P.comp_mono
  binding_lev := P.binding_lev
  queue := P.queue
  binding_parent := P.binding_parent
  level_ports xβ yβ xα yα xγ yγ eβ eα eγ cα cγ hQ tα tγ p0 p1 p2 nβ nα nγ side nβγ := by
    have lvβ := P.level_lev _ _ eβ (Ne.symm nβ) hQ
    have lvα := P.level_lev _ _ eα (by rw [tα]; exact Ne.symm nα) (cα ▸ hQ)
    have lvγ := P.level_lev _ _ eγ (by rw [tγ]; exact Ne.symm nγ) (cγ ▸ hQ)
    rw [tα] at lvα p1
    rw [tγ] at lvγ p2
    have sβ := P.level_side _ _ eβ (Ne.symm nβ) hQ
    have sα := P.level_side _ _ eα (by rw [tα]; exact Ne.symm nα) (cα ▸ hQ)
    have sγ := P.level_side _ _ eγ (by rw [tγ]; exact Ne.symm nγ) (cγ ▸ hQ)
    rw [tα] at sα
    rw [tγ] at sγ
    rcases side with ⟨hβ, hα, hγ⟩|⟨hβ, hα, hγ⟩
    · exact P.levelPorts (X := Side.t) eβ eγ
        (P.inI_of' eβ rfl nβ lvβ.le (sβ.1 hβ)) (P.inI_of' eα tα nα lvα.le (sα.1 hα))
        (P.inI_of' eγ tγ nγ lvγ.le (sγ.1 hγ)) cγ hQ p0 p1 p2 nβ nγ nβγ
    · exact P.levelPorts (X := Side.mb) eβ eγ
        (P.inI_of' eβ rfl nβ lvβ.le (sβ.2 hβ)) (P.inI_of' eα tα nα lvα.le (sα.2 hα))
        (P.inI_of' eγ tγ nγ lvγ.le (sγ.2 hγ)) cγ hQ p0 p1 p2 nβ nγ nβγ
  binding_ports xβ yβ xα yα xγ yγ eβ eα eγ cα cγ hQ tα tγ p0 p1 p2 lβ lα lγ := by
    rw [tα] at p1
    rw [tγ] at p2
    have nb : ∀ {y : V}, P.lev (P.tri y) = P.lev (P.tri xβ) + 1 → P.tri y ≠ P.tri xβ :=
      fun h e => by rw [e] at h; omega
    have bβ := P.binding_side _ _ eβ lβ
    have bα := P.binding_side _ _ eα (by rw [tα]; exact lα)
    have bγ := P.binding_side _ _ eγ (by rw [tγ]; exact lγ)
    rw [tα, cα] at bα
    rw [tγ, cγ] at bγ
    by_cases h2 : (P.cls xβ yβ eβ).val = 2
    · exact P.bindingPorts (X := Side.t) eβ eα eγ
        (P.inI_of' eβ rfl (nb lβ) (by omega) (bβ.1 h2))
        (P.inI_of' eα tα (nb lα) (by omega) (bα.1 h2))
        (P.inI_of' eγ tγ (nb lγ) (by omega) (bγ.1 h2)) cα cγ lβ lα lγ p0 p1 p2
    · have h3 : 3 ≤ (P.cls xβ yβ eβ).val := by omega
      exact P.bindingPorts (X := Side.mb) eβ eα eγ
        (P.inI_of' eβ rfl (nb lβ) (by omega) (bβ.2 h3))
        (P.inI_of' eα tα (nb lα) (by omega) (bα.2 h3))
        (P.inI_of' eγ tγ (nb lγ) (by omega) (bγ.2 h3)) cα cγ lβ lα lγ p0 p1 p2
  miss s t n := by
    obtain ⟨p, h|h⟩ := P.miss s t n
    · refine ⟨P.rank s p, .inl fun a b e ta tb eq => h a b e ta tb ?_⟩
      rw [ta] at eq
      exact P.rank_inj s eq
    · refine ⟨P.rank t p, .inr fun a b e ta tb eq => h a b e ta tb ?_⟩
      rw [ta] at eq
      exact P.rank_inj t eq
  noncross a b c d e f tb tc td lc lb ld pa pb pc pd := by
    change P.rank (P.tri a) (P.path a) = 0 at pa
    change P.rank (P.tri b) (P.path b) = 2 at pb
    change P.rank (P.tri c) (P.path c) = 2 at pc
    change P.rank (P.tri d) (P.path d) = 0 at pd
    rw [tb] at pb
    rw [tc] at pc
    rw [td] at pd
    exact P.noncross a b c d e f tb tc td lc lb ld (P.rank_inj _ (pd.trans pa.symm))
      (P.rank_inj _ (pc.trans pb.symm)) (fun h => by rw [h, pb] at pa; exact absurd pa (by decide))

/-- Phase B.2 and Phase A together: the rotation data gives 33 queues. -/
theorem layout_of_ports (P : Ports G) : Nonempty (QueueProof.QueueLayout G 33) := PhaseA.phaseA P.toData

end Q33.PhaseB.Ports
