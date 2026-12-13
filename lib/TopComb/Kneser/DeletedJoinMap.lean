module

public import TopComb.Kneser.DeletedJoinConstraint
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.TietzeExtension

/-!
# Continuous equivariant maps on deleted joins

The vector-space construction in Theorem 5.4 of arXiv:1710.09434 is obtained by extending
the given map and averaging over the acting finite group. Pairing the extension with the
color constraint gives a nonzero map to the sum of the original representation and
`W_r^{⊕c}`. This construction applies directly to continuous maps.

`exists_deletedJoinMap_of_constraint` pairs the extension with any constraint whose zeros on the
larger deleted join lie in the smaller one, as in Lemma 4.1 of arXiv:2310.17065.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContinuousMap

namespace TopComb

variable {n r c : ℕ} {G E : Type} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Average a map over a finite group, with the inverse action on its values. -/
def finiteLinearAverage (α : G →* Equiv.Perm (Fin r)) (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (f : (Fin r → Fin (n + 1) → ℝ) → E) (z : Fin r → Fin (n + 1) → ℝ) : E :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g, ρ g⁻¹ (f (tupAct (α g) z))

theorem finiteLinearAverage_equivariant (α : G →* Equiv.Perm (Fin r))
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (f : (Fin r → Fin (n + 1) → ℝ) → E)
    (g : G) (z : Fin r → Fin (n + 1) → ℝ) :
    finiteLinearAverage α ρ f (tupAct (α g) z) = ρ g (finiteLinearAverage α ρ f z) := by
  unfold finiteLinearAverage
  have hsum : ∑ h, ρ h⁻¹ (f (tupAct (α h) (tupAct (α g) z))) =
      ∑ h, ρ g (ρ h⁻¹ (f (tupAct (α h) z))) := by
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul, tupAct_mul]
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have heq : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul]; simp
    change _ = (ρ g * ρ g⁻¹) (ρ h⁻¹ (f (tupAct (α h) (tupAct (α g) z))))
    rw [heq]
    rfl
  rw [hsum, map_smul, map_sum]

theorem finiteLinearAverage_eq (α : G →* Equiv.Perm (Fin r))
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) {f : (Fin r → Fin (n + 1) → ℝ) → E}
    {z : Fin r → Fin (n + 1) → ℝ}
    (hz : ∀ g, f (tupAct (α g) z) = ρ g (f z)) : finiteLinearAverage α ρ f z = f z := by
  have hterm : ∀ g, ρ g⁻¹ (f (tupAct (α g) z)) = f z := by
    intro g
    rw [hz]
    change (ρ g⁻¹ * ρ g) (f z) = f z
    rw [← map_mul]
    simp
  unfold finiteLinearAverage
  simp only [hterm, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem continuous_finiteLinearAverage (α : G →* Equiv.Perm (Fin r))
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) {f : (Fin r → Fin (n + 1) → ℝ) → E}
    (hf : Continuous f) : Continuous (finiteLinearAverage α ρ f) := by
  apply continuous_const.smul
  exact continuous_finsetSum _ fun g _ =>
    (ρ g⁻¹).continuous.comp (hf.comp (continuous_tupAct (α g)))

/-- A continuous equivariant map on a deleted join extends equivariantly to its ambient
vector space. This is the extension step in Theorem 5.4 of arXiv:1710.09434. -/
theorem exists_deletedJoin_equivariant_extension [TietzeExtension.{0} E]
    (α : G →* Equiv.Perm (Fin r)) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (K : Cx n)
    (f : (Fin r → Fin (n + 1) → ℝ) → E) (hf : ContinuousOn f (deletedJoin r K))
    (he : ∀ g z, z ∈ deletedJoin r K → f (tupAct (α g) z) = ρ g (f z)) :
    ∃ F : (Fin r → Fin (n + 1) → ℝ) → E, Continuous F ∧
      (∀ g z, F (tupAct (α g) z) = ρ g (F z)) ∧ Set.EqOn F f (deletedJoin r K) := by
  let fK : C(deletedJoin r K, E) := ⟨fun z => f z, hf.domRestrict⟩
  obtain ⟨h, hh⟩ := fK.exists_restrict_eq (isClosed_deletedJoin r K)
  have hK : ∀ z ∈ deletedJoin r K, h z = f z :=
    fun z hz => DFunLike.congr_fun hh ⟨z, hz⟩
  refine ⟨finiteLinearAverage α ρ h, continuous_finiteLinearAverage α ρ h.continuous,
    finiteLinearAverage_equivariant α ρ h, fun z hz => ?_⟩
  rw [finiteLinearAverage_eq α ρ, hK z hz]
  intro g
  rw [hK _ (tupAct_mem_deletedJoin (α g) hz), hK z hz, he g z hz]

/-- Pair an equivariant extension with an abstract constraint `φ` whose zeros on the larger
deleted join lie in the smaller one: the extension `F` of a nonvanishing equivariant map `f` on
`deletedJoin r K` satisfies `(F z, φ z) ≠ 0` on `deletedJoin r L`. This is the step of
Theorem 5.4 of arXiv:1710.09434 for any constraint; Lemma 4.1 of arXiv:2310.17065 uses it with
the constraint given by a box-complex map. -/
theorem exists_deletedJoinMap_of_constraint [TietzeExtension.{0} E]
    (α : G →* Equiv.Perm (Fin r)) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) {K L : Cx n} {E' : Type*} [Zero E']
    (φ : (Fin r → Fin (n + 1) → ℝ) → E')
    (hφ : ∀ z ∈ deletedJoin r L, φ z = 0 → z ∈ deletedJoin r K)
    (f : (Fin r → Fin (n + 1) → ℝ) → E) (hf : ContinuousOn f (deletedJoin r K))
    (he : ∀ g z, z ∈ deletedJoin r K → f (tupAct (α g) z) = ρ g (f z))
    (hne : ∀ z ∈ deletedJoin r K, f z ≠ 0) :
    ∃ F : (Fin r → Fin (n + 1) → ℝ) → E, Continuous F ∧
      (∀ g z, F (tupAct (α g) z) = ρ g (F z)) ∧ Set.EqOn F f (deletedJoin r K) ∧
      ∀ z ∈ deletedJoin r L, (F z, φ z) ≠ 0 := by
  obtain ⟨F, hFc, hFe, hFf⟩ := exists_deletedJoin_equivariant_extension α ρ K f hf he
  refine ⟨F, hFc, hFe, hFf, fun z hz hzero => ?_⟩
  have hzK := hφ z hz (congrArg Prod.snd hzero)
  exact hne z hzK ((hFf hzK).symm.trans (congrArg Prod.fst hzero))

/-- Pair an equivariant extension with a color constraint. The resulting continuous map
avoids zero in `E ⊕ W_r^{⊕c}`. This is the vector-space form of Theorem 5.4 of
arXiv:1710.09434, valid for any finite group acting on the join labels. -/
theorem exists_deletedJoinMap [TietzeExtension.{0} E]
    (α : G →* Equiv.Perm (Fin r)) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) {K L : Cx n}
    (hKL : K.faces ⊆ L.faces) (hc : KGColorable r c K L)
    (f : (Fin r → Fin (n + 1) → ℝ) → E) (hf : ContinuousOn f (deletedJoin r K))
    (he : ∀ g z, z ∈ deletedJoin r K → f (tupAct (α g) z) = ρ g (f z))
    (hne : ∀ z ∈ deletedJoin r K, f z ≠ 0) :
    ∃ F : (Fin r → Fin (n + 1) → ℝ) → E × Wsub r c,
      Continuous F ∧ (∀ z ∈ deletedJoin r L, F z ≠ 0) ∧
      (∀ g z, (F (tupAct (α g) z)).1 = ρ g (F z).1 ∧
        ((F (tupAct (α g) z)).2 : Fin r → Fin c → ℝ) = tupAct (α g) (F z).2) ∧
      ∀ z ∈ deletedJoin r K, F z = (f z, 0) := by
  obtain ⟨g, hgc, hgW, hge, hgzero⟩ := exists_deletedJoinConstraint hKL hc
  let φ : (Fin r → Fin (n + 1) → ℝ) → Wsub r c := fun z => ⟨g z, mem_Wsub.2 (hgW z)⟩
  obtain ⟨F, hFc, hFe, hFf, hne'⟩ := exists_deletedJoinMap_of_constraint α ρ φ
    (fun z hz h0 => (hgzero z hz).1 (congrArg Subtype.val h0)) f hf he hne
  refine ⟨fun z => (F z, φ z), hFc.prodMk (hgc.subtype_mk _), hne', ?_, ?_⟩
  · intro h z
    exact ⟨hFe h z, hge (α h) z⟩
  · intro z hz
    apply Prod.ext
    · exact hFf hz
    · apply Subtype.ext
      exact (hgzero z (deletedJoin_mono hKL hz)).2 hz

end TopComb
