import RandomThresholds.GlobalMergerAllocation
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RandomThresholds

theorem flag_internal_test_count {n : ℕ} (t : TestedCandidate (Fin n) (Sym2 (Fin n)))
    (h : t.Internal Sym2.toFinset) : t.tests.card ≤ t.labels.card^2 := by
  let f : (↑t.tests : Type) → (↑t.labels : Type) × (↑t.labels : Type) := fun e =>
    (⟨e.val.out.1,h e.val e.property (by
      exact Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e.val))⟩,⟨e.val.out.2,h e.val e.property (by
      exact Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e.val))⟩)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have he : a.val.out=b.val.out := Prod.ext
      (congrArg (fun z : (↑t.labels : Type) × (↑t.labels : Type) => z.1.val) hab)
      (congrArg (fun z : (↑t.labels : Type) × (↑t.labels : Type) => z.2.val) hab)
    exact a.val.out_eq.symm.trans ((congrArg (Quot.mk (Sym2.Rel (Fin n))) he).trans b.val.out_eq)
  simpa [Nat.card_eq_fintype_card,pow_two] using Nat.card_le_card_of_injective f hf

theorem lm_internal_test_count {n : ℕ} (t : TestedCandidate (Fin n) (LMTestCoord n))
    (h : t.Internal Subtype.val) : t.tests.card ≤ t.labels.card^3 := by
  have hi : (t.tests.image Subtype.val).card=t.tests.card :=
    card_image_of_injective _ Subtype.val_injective
  have hs : t.tests.image Subtype.val ⊆ t.labels.powersetCard 3 := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_powersetCard.mpr ⟨h x hx,x.property⟩
  rw [←hi]
  exact (card_le_card hs).trans (by rw [card_powersetCard]; exact Nat.choose_le_pow _ _)

end RandomThresholds
