import QueueProof.Defs

/-! # Rainbows in a queue layout and in the reversed order -/
namespace QueueProof
variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- The easy direction of Lemma 1 for any number of queues. -/
theorem QueueLayout.noRainbow (L : QueueLayout G k) {a b : Fin (k+1) → V}
    (h : Rainbow G L.ord.lt a b) : False := by
  have inj : Function.Injective (fun i => L.queue _ _ (h.1 i).1) := by
    intro i j eq
    by_contra ne
    rcases h.2 i j ne with nest|nest
    · exact L.no_nest _ _ _ _ (h.1 i).1 (h.1 j).1 nest eq
    · exact L.no_nest _ _ _ _ (h.1 j).1 (h.1 i).1 nest eq.symm
  have hcard := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at hcard
  omega

theorem Rainbow.reverse {lt : V → V → Prop} {a b : Fin k → V} (h : Rainbow G lt a b) :
    Rainbow G (fun u v => lt v u) b a := by
  refine ⟨fun i => ⟨(h.1 i).1.symm,(h.1 i).2⟩,?_⟩
  intro i j ne
  rcases h.2 i j ne with ⟨l,m,r⟩|⟨l,m,r⟩
  · exact .inl ⟨r,m,l⟩
  · exact .inr ⟨r,m,l⟩

end QueueProof
