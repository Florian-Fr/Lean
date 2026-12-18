module

public import MetricReconstruction.RotationQuotientMackeyCohomology
public import MetricReconstruction.RotationQuotientThreeSylowNormalizer
import all MetricReconstruction.RotationQuotientThreeSylowNormalizer

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import TopComb.GroupTheory.DeterminantCocycle
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic

public section

/-!
# Nonvanishing of the alternating-group class at three

For the alternating group on two three-letter blocks and at most one fixed letter, the
determinant cocycle on the translation subgroup survives corestriction.
-/

noncomputable section

open Equiv Equiv.Perm TauCeti TauCeti.ContCohomology TopComb

namespace MetricReconstruction

/-- The degree-two cohomology over the field of three elements is nonzero for the alternating
group on two three-letter blocks with at most one extra letter. -/
theorem nontrivial_groupCohomology_threeCycleAlternating {Ω : Type}
    [Fintype Ω] [DecidableEq Ω] [Subsingleton Ω]
    (hΩ : Nat.card Ω = 0 ∨ Nat.card Ω = 1) :
    Nontrivial (groupCohomology
      (Rep.trivial (ZMod 3) (alternatingGroup (ThreeCycleLetters ⊕ Ω)) (ZMod 3)) 2) := by
  let G := alternatingGroup (ThreeCycleLetters ⊕ Ω)
  let K := ZMod 3
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  let : DistribMulAction G K :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  let : ContinuousSMul G K := ⟨continuous_snd⟩
  let T := threeCycleTranslationWithFixedLetters Ω
  let i : ThreeCycleCoordinates →* G := T.codRestrict _ (fun x =>
    Equiv.Perm.mem_alternatingGroup.mpr (threeCycleTranslationWithFixedLetters_sign Ω x))
  let U := i.range
  let : ContinuousSMul U K := ⟨continuous_snd⟩
  have hinj : Function.Injective i := fun _ _ h =>
    threeCycleTranslationWithFixedLetters_injective Ω (congrArg Subtype.val h)
  let e₀ : ThreeCycleCoordinates ≃* U := MonoidHom.ofInjective hinj
  let e := e₀.symm.trans (MulEquiv.prodMultiplicative (ZMod 3) (ZMod 3)).symm
  have he (x : U) : T (e₀.symm x) = x.val.val := by
    exact congrArg (fun u : U => u.val.val) (e₀.apply_symm_apply x)
  have h9 : Nat.card U = 9 := by
    rw [Nat.card_congr e₀.symm.toEquiv, Nat.card_eq_fintype_card]
    decide
  have hG : 2 * Nat.card G =
      (6 + Nat.card Ω).factorial := by
    have hL : Nat.card ThreeCycleLetters = 6 := by rw [Nat.card_eq_fintype_card]; decide
    change 2 * Nat.card (alternatingGroup (ThreeCycleLetters ⊕ Ω)) = _
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_sum, hL]
  have hi : ¬ 3 ∣ U.index := by
    have h := U.index_mul_card
    rw [h9] at h
    change U.index * 9 = Nat.card G at h
    rcases hΩ with hΩ | hΩ
    · rw [hΩ] at hG
      change 2 * Nat.card G = 720 at hG
      have hI : U.index = 40 := by omega
      rw [hI]
      decide
    · rw [hΩ] at hG
      change 2 * Nat.card G = 5040 at hG
      have hI : U.index = 280 := by omega
      rw [hI]
      decide
  let a := AddEquiv.refl K
  have htrivG (g : G) (z : K) : g • z = z := rfl
  have htriv (g : U) (z : K) : g • z = z := rfl
  let f := determinantTwoCocycle e a htriv
  have hcoords (x y : U) : determinantOfGroupCoordinates e x y =
      threeCycleDet (e₀.symm x) (e₀.symm y) := by
    rw [determinantOfGroupCoordinates, threeCycleDet]
    rfl
  have hf : (f : H2 U K) ≠ 0 :=
    determinantTwoCocycle_class_ne_zero e a htriv (by decide)
  have hc {s : G} (hs : s ∈ Subgroup.normalizer (U : Set G)) (x : ThreeCycleCoordinates) :
      s.val * T x * s.val⁻¹ ∈ T.range := by
    obtain ⟨y, hy⟩ := (Subgroup.mem_normalizer_iff.mp hs (i x)).mp ⟨x, rfl⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have hN {s : G} (hs : s ∈ Subgroup.normalizer (U : Set G)) :
      s.val ∈ Subgroup.normalizer (T.range : Set _) := by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · rintro ⟨x, rfl⟩
      exact hc hs x
    · rintro ⟨x, hx⟩
      have ht := hc (Subgroup.inv_mem _ hs) x
      change s.val⁻¹ * T x * (s.val⁻¹)⁻¹ ∈ T.range at ht
      rw [hx, inv_inv] at ht
      have hg : s.val⁻¹ * (s.val * g * s.val⁻¹) * s.val = g := by group
      exact hg ▸ ht
  let hU : IsOpen (U : Set G) := isOpen_discrete _
  have hnonzero : explicitCor2 G K U hU (f : H2 U K) ≠ 0 := by
    apply explicitCor2_ne_zero_of_normalizer_cocycle U hU f
    · intro s hs y z
      rw [htrivG]
      simp only [f, determinantTwoCocycle_apply, hcoords, a, AddEquiv.refl_symm]
      change threeCycleDet (e₀.symm (mackeyToH s U U y))
          (e₀.symm (mackeyToH s U U z)) = threeCycleDet (e₀.symm y.val) (e₀.symm z.val)
      apply threeCycle_fixedLetters_normalizer_preserves_det (s.val⁻¹)
      · exact (s⁻¹).property
      · exact hN (Subgroup.inv_mem _ hs)
      · rw [he, he]
        exact (congrArg Subtype.val (coe_mackeyToH_apply s U U y)).symm
      · rw [he, he]
        exact (congrArg Subtype.val (coe_mackeyToH_apply s U U z)).symm
    · intro s hs y z
      change determinantOfGroupCoordinates e (mackeyToH s U U y) (mackeyToH s U U z) = 0
      apply determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup e
        (mackeyToH_range_ne_top_of_not_mem_normalizer U hs)
        ⟨y, rfl⟩ ⟨z, rfl⟩
    · exact normalizer_index_nsmul_ne_zero_of_prime_not_dvd U hi hf
  let j : H2 G K ≃+ groupCohomology (Rep.trivial K G K) 2 :=
    explicitH2AddEquivGroupCohomology (MulEquiv.refl G) (AddEquiv.refl K)
      (fun _ _ => rfl)
  exact ⟨⟨j (explicitCor2 G K U hU (f : H2 U K)), 0,
    fun h => hnonzero (j.injective (h.trans j.map_zero.symm))⟩⟩

/-- The alternating groups on six and seven letters have nonzero degree-two cohomology
with trivial coefficients in the field of three elements. -/
theorem nontrivial_groupCohomology_alternating_six_or_seven
    (α : Type) [Fintype α] [DecidableEq α] (hα : Fintype.card α = 6 ∨ Fintype.card α = 7) :
    Nontrivial (groupCohomology (Rep.trivial (ZMod 3) (alternatingGroup α) (ZMod 3)) 2) := by
  have htransport {k : ℕ} [Subsingleton (Fin k)]
      (h : Nat.card (Fin k) = 0 ∨ Nat.card (Fin k) = 1)
      (e : ThreeCycleLetters ⊕ Fin k ≃ α) : Nontrivial
        (groupCohomology (Rep.trivial (ZMod 3) (alternatingGroup α) (ZMod 3)) 2) := by
    let i := groupCohomology.mapIso
      (A := Rep.trivial (ZMod 3) (alternatingGroup α) (ZMod 3))
      (B := Rep.trivial (ZMod 3) (alternatingGroup (ThreeCycleLetters ⊕ Fin k)) (ZMod 3))
      e.altCongrHom (LinearEquiv.refl _ _) (fun _ => by ext; simp) 2
    exact i.toLinearEquiv.toEquiv.nontrivial_congr.mp (nontrivial_groupCohomology_threeCycleAlternating h)
  rcases hα with h | h
  · exact htransport (k := 0) (Or.inl (by simp)) (Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, h]
      decide))
  · exact htransport (k := 1) (Or.inr (by simp)) (Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, h]
      decide))

end MetricReconstruction
