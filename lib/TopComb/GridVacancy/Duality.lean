module

public import TopComb.GridVacancy.Complement

/-!
# Particle and vacancy numbers

Summing the masses gives the number of particles and exchanges
configurations of complementary cardinality.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

variable [Fintype V]

theorem count [Fintype α] (x : Layout K α) :
    ∑ v, (profile x).1 v = (Fintype.card α : ℝ) := by
  change (∑ v, ∑ i, (x.val i).val v) = _
  rw [sum_comm]
  simp [total]

theorem dual_count [Fintype α] (x : Layout K α) (h : Thin K) :
    Fintype.card α + Fintype.card (Labels x) = Fintype.card V := by
  have he : (Fintype.card α : ℝ) + Fintype.card (Labels x) = Fintype.card V := by
    rw [← count x,← count (dual x),flipped x h,← sum_add_distrib]
    simp [flip]
  exact_mod_cast he

omit [Fintype V] in
theorem permute {β : Type} [Fintype α] [Fintype β]
    (x : Layout K α) (y : Layout K β) (e : α ≃ β) (he : ∀ i, x.val i = y.val (e i)) :
    profile x = profile y := by
  apply Prod.ext
  · exact funext fun v => Fintype.sum_equiv e _ _ fun i => by rw [he i]
  exact funext fun v => funext fun w => Fintype.sum_equiv e _ _ fun i => by rw [he i]

/-- All profiles with n particles. -/
def Image (K : AbstractSimplicialComplex V) (n : ℕ) : Set (Data V) :=
  Set.range (profile (K:=K) (α:=Fin n))

theorem fill [Fintype α] (x : Layout K α) (h : Thin K)
    (hc : Fintype.card α + m = Fintype.card V) : flip (profile x) ∈ Image K m := by
  have hn := dual_count x h
  let e : Fin m ≃ Labels x := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  let y : Layout K (Fin m) := ⟨(dual x).val ∘ e,
    fun _ _ hij => (dual x).property _ _ (e.injective.ne hij)⟩
  exact ⟨y,(permute y (dual x) e (fun _ => rfl)).trans (flipped x h)⟩

theorem onto (h : Thin K) (hc : n+m = Fintype.card V) {z : Data V} (hz : z ∈ Image K n) :
    flip z ∈ Image K m := by
  obtain ⟨x,rfl⟩ := hz
  exact fill x h (by rw [Fintype.card_fin]; exact hc)

/-- Complementation in the profile coordinates. -/
def exchange (h : Thin K) (hc : n+m = Fintype.card V) : ↥(Image K n) ≃ₜ ↥(Image K m) where
  toFun z := ⟨flip z.val,onto h hc z.property⟩
  invFun z := ⟨flip z.val,onto h (by omega) z.property⟩
  left_inv _ := Subtype.ext (involution _)
  right_inv _ := Subtype.ext (involution _)
  continuous_toFun := (continuous_flip.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_flip.comp continuous_subtype_val).subtype_mk _

end TopComb.GridVacancy
