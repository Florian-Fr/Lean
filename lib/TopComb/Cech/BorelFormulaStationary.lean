module

public import TopComb.Cech.BorelFormula
public import TopComb.Cech.CircleSphereStationary

/-!
# Borel's formula with stationary points

Bredon, *Introduction to Compact Transformation Groups*, the remark after Theorem III.10.12
(p. 165): Borel's formula extends to actions with stationary points. Let `Tᵏ` act on a
`Tᵏ`-finitistic rational Čech cohomology `n`-sphere `Z` with finitely many orbit types, let
`F = Z^{Tᵏ}` be a rational cohomology `r₀`-sphere (`r₀ = −1` for `F = ∅`), and for each subtorus `H`
of dimension `k − 1` let `Z^H` be a rational cohomology `r(H)`-sphere. Then
`n − r₀ = ∑_H (r(H) − r₀)`. For `F = ∅` this is Theorem III.10.12
(`TopComb.Cech.borel_formula`); this file has the case `F ≠ ∅`.

The proof is that of Theorem III.10.12 relative to `F`: some circle subgroup `S` has the fixed
set `Z^S = F` (`TopComb.Cech.exists_torusCircle_fixedPoints_eq`), the ranks of `Ȟ(Z/S, F; ℚ)` and
`Ȟ(Z^H/S, F; ℚ)` are those of `TopComb.Cech.rankENat_orbit_fixed_of_sphere_range`, the fixed set
`(Z/S)^{Tᵏ}` is the union of the closed sets `Z^H/S`, which meet pairwise in the image of `F`
(`TopComb.Cech.fixedPoints_torus_quotient_eq_union`,
`TopComb.Cech.image_fixedPoints_inter_subset`), and Corollary III.10.11 is applied to `Tᵏ` acting on
the pair `(Z/S, F)`.

* `TopComb.Cech.borel_formula_stationary`: the formula for `F ≠ ∅`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology CategoryTheory
open scoped Pointwise

universe u

namespace TopComb.Cech

open scoped QuotientAction

variable {k : ℕ}

/-- **A circle subgroup with the same fixed set as the torus** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem III.10.12, p. 165, for the remark after it): if `Tᵏ` acts
continuously on a `T₁` space `Z` with finitely many isotropy groups, then `Z^S = Z^{Tᵏ}` for some
circle subgroup `S = torusCircle c`. -/
theorem exists_torusCircle_fixedPoints_eq {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    [MulAction (Fin k → Circle) Z] [ContinuousSMul (Fin k → Circle) Z]
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite) :
    ∃ c : Fin k → ℤ, fixedPoints (torusCircle c).range Z = fixedPoints (Fin k → Circle) Z := by
  obtain ⟨g, ⟨m, hm⟩, hg⟩ :=
    exists_fixedPoints_eq_zpowers hfin (dense_torus_orderOf_eq_prime_pow k Nat.prime_two)
  have hpow : g ^ (2 ^ m) = 1 := by rw [← hm]; exact pow_orderOf_eq_one g
  obtain ⟨c, hc⟩ := exists_eq_torusCircle_of_pow_eq_one (pow_pos two_pos m) hpow
  refine ⟨c, Subset.antisymm (fun z hz => ?_) fun z hz s => hz s⟩
  rw [hg, mem_fixedPoints_zpowers_iff]
  exact hz ⟨g, hc ▸ MonoidHom.mem_range.2 ⟨_, rfl⟩⟩

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [MulAction (Fin k → Circle) Z]
  [ContinuousSMul (Fin k → Circle) Z] (c : Fin k → ℤ)

section Decomposition

omit [TopologicalSpace Z] [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
/-- `Z^{Tᵏ} ⊆ Z^H`. -/
theorem fixedPoints_torus_subset (H : Subgroup (Fin k → Circle)) :
    fixedPoints (Fin k → Circle) Z ⊆ fixedPoints H Z :=
  fun _ hz h => hz h

/-- **The fixed sets of two subtori of dimension `k − 1` meet in `Z^S`** (Bredon, p. 165, for
actions with stationary points): a point of `Z^H ∩ Z^{H'}` which is not fixed by the circle subgroup
`S = torusCircle c` determines `H = H'`. -/
theorem eq_of_mem_fixedPoints_codimOneSubtori_of_notMem {H H' : Subgroup (Fin k → Circle)}
    (hH : H ∈ codimOneSubtori k) (hH' : H' ∈ codimOneSubtori k) {z : Z}
    (hzS : z ∉ fixedPoints (torusCircle c).range Z) (hz : z ∈ fixedPoints H Z)
    (hz' : z ∈ fixedPoints H' Z) : H = H' := by
  obtain ⟨a, ha, rfl⟩ := hH
  obtain ⟨a', ha', rfl⟩ := hH'
  have hle := mem_fixedPoints_subgroup_iff.1 hz
  have hle' := mem_fixedPoints_subgroup_iff.1 hz'
  obtain ⟨b, hb, hGz⟩ := exists_stabilizer_eq_ker_torusChar c
    (orbitMk_mem_fixedPoints_of_ker_le c hle hzS) hzS
  obtain ⟨d, hd⟩ := exists_smul_eq_of_ker_le (ne_zero_of_gcd_eq_one ha) (hle.trans hGz.le)
  obtain ⟨d', hd'⟩ := exists_smul_eq_of_ker_le (ne_zero_of_gcd_eq_one ha') (hle'.trans hGz.le)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb (by rw [hd, zero_smul])
  rcases eq_or_eq_neg_of_smul_eq hd0 ha ha' (hd.symm.trans hd') with h | h
  · rw [h]
  · rw [h, ker_torusChar_neg]

omit [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
/-- The preimage in `Z` of the image of `Z^H` in `Z/S` is `Z^H`. -/
theorem mem_fixedPoints_of_orbitMk_mem_image {H : Subgroup (Fin k → Circle)} {z : Z}
    (h : orbitMk (torusCircle c).range Z z ∈
      orbitMk (torusCircle c).range Z '' fixedPoints H Z) : z ∈ fixedPoints H Z := by
  obtain ⟨z', hz', heq⟩ := h
  obtain ⟨s, hs⟩ := (orbitMk_eq_orbitMk_iff _).1 heq.symm
  rw [← hs]
  exact ((s : Fin k → Circle) • (⟨z', hz'⟩ : fixedPoints H Z)).2

variable (hc : fixedPoints (torusCircle c).range Z = fixedPoints (Fin k → Circle) Z)

include hc in
/-- **The images of the fixed sets `Z^H` in `Z/S` meet in the image of `Z^{Tᵏ}`**, for a circle
subgroup `S = torusCircle c` with `Z^S = Z^{Tᵏ}`. -/
theorem image_fixedPoints_inter_subset {H H' : Subgroup (Fin k → Circle)}
    (hH : H ∈ codimOneSubtori k) (hH' : H' ∈ codimOneSubtori k) (hne : H ≠ H') :
    orbitMk (torusCircle c).range Z '' fixedPoints H Z ∩
        orbitMk (torusCircle c).range Z '' fixedPoints H' Z ⊆
      orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z := by
  rintro _ ⟨⟨z, hz, rfl⟩, h'⟩
  refine ⟨z, ?_, rfl⟩
  by_contra hzF
  exact hne (eq_of_mem_fixedPoints_codimOneSubtori_of_notMem c hH hH' (hc ▸ hzF) hz
    (mem_fixedPoints_of_orbitMk_mem_image c h'))

include hc in
/-- **`(Z/S)^{Tᵏ}` is the union of the images of `Z^{Tᵏ}` and of the `Z^H`** (Bredon, p. 165, for
actions with stationary points), over the subtori `H` of dimension `k − 1`, for a circle subgroup
`S = torusCircle c` with `Z^S = Z^{Tᵏ}`. -/
theorem fixedPoints_torus_quotient_eq_union :
    fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) =
      orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z ∪
        ⋃ H ∈ codimOneSubtori k, orbitMk (torusCircle c).range Z '' fixedPoints H Z := by
  ext ξ
  obtain ⟨z, rfl⟩ : ∃ z, orbitMk (torusCircle c).range Z z = ξ := ⟨ξ.out, Quotient.out_eq ξ⟩
  constructor
  · intro hfix
    by_cases hzF : z ∈ fixedPoints (Fin k → Circle) Z
    · exact Or.inl ⟨z, hzF, rfl⟩
    · obtain ⟨b, hb, hGz⟩ := exists_stabilizer_eq_ker_torusChar c hfix (hc ▸ hzF)
      obtain ⟨d, a, -, ha, rfl⟩ := exists_primitive_smul hb
      refine Or.inr (mem_iUnion₂.2 ⟨(torusChar a).ker, ⟨a, ha, rfl⟩, z,
        mem_fixedPoints_subgroup_iff.2 ?_, rfl⟩)
      rw [hGz]
      intro t ht
      rw [MonoidHom.mem_ker] at ht ⊢
      rw [torusChar_smul, ht, one_zpow]
  · have hF : ∀ y ∈ fixedPoints (Fin k → Circle) Z, orbitMk (torusCircle c).range Z y ∈
        fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) :=
      fun y hy t => congrArg (orbitMk (torusCircle c).range Z) (hy t)
    rintro (⟨y, hy, hyz⟩ | h)
    · exact hyz ▸ hF y hy
    · obtain ⟨H, ⟨a, ha, rfl⟩, hzH⟩ := mem_iUnion₂.1 h
      by_cases hzF : z ∈ fixedPoints (Fin k → Circle) Z
      · exact hF z hzF
      · exact orbitMk_mem_fixedPoints_of_ker_le c (mem_fixedPoints_subgroup_iff.1
          (mem_fixedPoints_of_orbitMk_mem_image c hzH)) (hc ▸ hzF)

include hc in
/-- **Only finitely many subtori `H` of dimension `k − 1` have `Z^H ≠ Z^{Tᵏ}`** when there are
finitely many isotropy groups: `H ↦ G_z` for a point `z ∈ Z^H ∖ Z^{Tᵏ}` is injective. -/
theorem finite_codimOneSubtori_ne
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite) :
    {H | H ∈ codimOneSubtori k ∧ fixedPoints H Z ≠ fixedPoints (Fin k → Circle) Z}.Finite := by
  classical
  have hex : ∀ H : Subgroup (Fin k → Circle), fixedPoints H Z ≠ fixedPoints (Fin k → Circle) Z →
      ∃ z ∈ fixedPoints H Z, z ∉ fixedPoints (Fin k → Circle) Z := fun H hne => by
    by_contra! h
    exact hne (Subset.antisymm h (fixedPoints_torus_subset H))
  let f : Subgroup (Fin k → Circle) → Subgroup (Fin k → Circle) := fun H =>
    if h : fixedPoints H Z ≠ fixedPoints (Fin k → Circle) Z then
      stabilizer _ (hex H h).choose else ⊥
  refine Set.Finite.of_finite_image (f := f) (hfin.subset ?_) ?_
  · rintro _ ⟨H, ⟨-, hne⟩, rfl⟩
    exact ⟨(hex H hne).choose, by simp only [f, dite_eq_left hne]⟩
  · rintro H ⟨hH, hne⟩ H' ⟨hH', hne'⟩ heq
    simp only [f, dite_eq_left hne, dite_eq_left hne'] at heq
    have h1 : (hex H' hne').choose ∈ fixedPoints H Z := mem_fixedPoints_subgroup_iff.2
      ((mem_fixedPoints_subgroup_iff.1 (hex H hne).choose_spec.1).trans heq.le)
    exact eq_of_mem_fixedPoints_codimOneSubtori_of_notMem c hH hH'
      (by rw [hc]; exact (hex H' hne').choose_spec.2) h1 (hex H' hne').choose_spec.1

end Decomposition

section Formula

variable [ParacompactSpace Z]
  (hc : fixedPoints (torusCircle c).range Z = fixedPoints (Fin k → Circle) Z)

include hc in
/-- **The orbit space `Z^H/S` relative to `Z^{Tᵏ}`** (Bredon, *Introduction to Compact
Transformation Groups*, for the remark after Theorem III.10.12, p. 165): let `Tᵏ` act on `Z` with
finitely many isotropy groups, let the circle subgroup `S = torusCircle c` have the fixed set
`Z^S = Z^{Tᵏ}`, a rational Čech cohomology `r₀`-sphere, and finitistic orbit space `Z/S`, and let
`Z^H` be a rational Čech cohomology `r`-sphere. Then `r₀ ≤ r`, `r − r₀` is even, and
`rk Ȟⁱ(Z^H/S, Z^{Tᵏ}; ℚ)` is `1` for `i = r₀ + 1, r₀ + 3, …, r − 1` and `0` otherwise. -/
theorem rankENat_orbit_fixedPoints_stationary
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hB : Finitistic (orbitRel.Quotient (torusCircle c).range Z)) {r₀ : ℕ}
    (hF : IsRatCohomologySphere (fixedPoints (Fin k → Circle) Z) r₀)
    (H : Subgroup (Fin k → Circle)) {r : ℕ} (hS : IsRatCohomologySphere (fixedPoints H Z) r) :
    r₀ ≤ r ∧ Even (r - r₀) ∧ ∀ i, rankENat ℚ (cohomology PUnit.{1}
      ↥(orbitMk (torusCircle c).range Z '' fixedPoints H Z)
        (Subtype.val ⁻¹' (orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z))
        (Smith.fieldCoeff.{0, u} ℚ) i) = ((if Odd (i - r₀) ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  have : ParacompactSpace (fixedPoints H Z) :=
    (isClosed_fixedPoints_subgroup H).isClosedEmbedding_subtypeVal.paracompactSpace
  have hfin' : (range fun y : fixedPoints H Z => stabilizer (Fin k → Circle) y).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨y.1, Subgroup.ext fun t => ?_⟩
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  have hB' : Finitistic (orbitRel.Quotient (torusCircle c).range (fixedPoints H Z)) :=
    (hB.subtype_of_isClosed (isClosed_image_fixedPoints c H)).of_homeomorph
      (fixedPointsOrbitHomeomorph c H).symm
  -- the fixed set of `S` on `Z^H` is `Z^{Tᵏ}`
  have hfix : fixedPoints (torusCircle c).range (fixedPoints H Z) =
      Subtype.val ⁻¹' fixedPoints (Fin k → Circle) Z := by
    rw [← hc]
    ext y
    exact forall_congr' fun s => Subtype.ext_iff
  let e : ↥(fixedPoints (torusCircle c).range (fixedPoints H Z)) ≃ₜ
      ↥(fixedPoints (Fin k → Circle) Z) :=
    (Homeomorph.setCongr hfix).trans (preimageValHomeomorphOfSubset (fixedPoints_torus_subset H))
  obtain ⟨h₀, hev, hrk⟩ := rankENat_orbit_fixed_of_sphere_range (G := Fin k → Circle)
    (torusCircle c) (continuous_torusCircle c) hfin' hB' hS (hF.of_homeomorph e.symm)
  refine ⟨h₀, hev, fun i => ?_⟩
  rw [← hrk i]
  refine rankENat_congr (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, u} ℚ) i
    (fixedPointsOrbitHomeomorph c H) ?_).toLinearEquiv
  ext ξ
  obtain ⟨y, rfl⟩ : ∃ y, orbitMk (torusCircle c).range (fixedPoints H Z) y = ξ :=
    ⟨ξ.out, Quotient.out_eq ξ⟩
  change orbitMk (torusCircle c).range Z y.1 ∈
      orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z ↔
    orbitMk (torusCircle c).range (fixedPoints H Z) y ∈
      orbitMk (torusCircle c).range (fixedPoints H Z) ''
        fixedPoints (torusCircle c).range (fixedPoints H Z)
  constructor
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨s, hs⟩ := (orbitMk_eq_orbitMk_iff _).1 hzy.symm
    refine ⟨y, ?_, rfl⟩
    rw [hfix, mem_preimage, ← hs, show s • z = z from hz s]
    exact hz
  · rintro ⟨y', hy', hyy⟩
    rw [hfix] at hy'
    exact ⟨y'.1, hy', congrArg (fixedPointsOrbitMap (Z := Z) c H) hyy⟩

include hc in
/-- **The ranks of `(Z/S)^{Tᵏ}` relative to `Z^{Tᵏ}`** (Bredon, *Introduction to Compact
Transformation Groups*, for the remark after Theorem III.10.12, p. 165): if the circle subgroup
`S = torusCircle c` has the fixed set `Z^{Tᵏ}` and the finite set `𝓗` consists of the subtori `H` of
dimension `k − 1` with `Z^H ≠ Z^{Tᵏ}`, then
`rk Ȟʲ((Z/S)^{Tᵏ}, Z^{Tᵏ}; ℚ) = ∑_{H ∈ 𝓗} rk Ȟʲ(Z^H/S, Z^{Tᵏ}; ℚ)`. -/
theorem rankENat_fixedPoints_torus_quotient_stationary
    (𝓗 : Finset (Subgroup (Fin k → Circle)))
    (h𝓗 : ∀ H, H ∈ 𝓗 ↔ H ∈ codimOneSubtori k ∧
      fixedPoints H Z ≠ fixedPoints (Fin k → Circle) Z) (j : ℕ) :
    rankENat ℚ (cohomology PUnit.{1}
      (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z))
        (Subtype.val ⁻¹' (orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z))
        (Smith.fieldCoeff.{0, u} ℚ) j) =
      ∑ H ∈ 𝓗, rankENat ℚ (cohomology PUnit.{1}
        ↥(orbitMk (torusCircle c).range Z '' fixedPoints H Z)
          (Subtype.val ⁻¹' (orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z))
          (Smith.fieldCoeff.{0, u} ℚ) j) := by
  have hU : fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) =
      orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z ∪
        ⋃ H ∈ 𝓗, orbitMk (torusCircle c).range Z '' fixedPoints H Z := by
    rw [fixedPoints_torus_quotient_eq_union c hc]
    refine Subset.antisymm (union_subset subset_union_left (iUnion₂_subset fun H hH => ?_))
      (union_subset_union_right _ (iUnion₂_subset fun H hH =>
        subset_biUnion_of_mem (u := fun H : Subgroup (Fin k → Circle) =>
          orbitMk (torusCircle c).range Z '' fixedPoints H Z) ((h𝓗 H).1 hH).1))
    by_cases hne : fixedPoints H Z = fixedPoints (Fin k → Circle) Z
    · rw [hne]
      exact subset_union_left
    · exact (subset_biUnion_of_mem (u := fun H : Subgroup (Fin k → Circle) =>
        orbitMk (torusCircle c).range Z '' fixedPoints H Z)
          (show H ∈ (𝓗 : Set _) from (h𝓗 H).2 ⟨hH, hne⟩)).trans subset_union_right
  have : T2Space (orbitRel.Quotient (torusCircle c).range Z) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient (torusCircle c).range Z) :=
    paracompactSpace_orbitRel_quotient
  have hFc : IsClosed (orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z) := by
    rw [← hc]
    exact isClosed_image_fixedPoints c _
  have hYc : IsClosed (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z)) :=
    hU ▸ hFc.union (isClosed_biUnion_finset fun H _ => isClosed_image_fixedPoints c H)
  have : ParacompactSpace
      (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z)) :=
    hYc.isClosedEmbedding_subtypeVal.paracompactSpace
  rw [rankENat_cohomology_eq_sum_of_inter_subset 𝓗 (Smith.fieldCoeff.{0, u} ℚ)
    (fun H => Subtype.val ⁻¹' (orbitMk (torusCircle c).range Z '' fixedPoints H Z))
    (hFc.preimage continuous_subtype_val)
    (fun H _ => (isClosed_image_fixedPoints c H).preimage continuous_subtype_val) ?_ ?_ j]
  · refine Finset.sum_congr rfl fun H hH => ?_
    have hsub : orbitMk (torusCircle c).range Z '' fixedPoints H Z ⊆
        fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) := by
      rw [hU]
      exact fun ξ hξ => Or.inr (mem_iUnion₂.2 ⟨H, hH, hξ⟩)
    have hAB : (preimageValHomeomorphOfSubset hsub) ⁻¹' (Subtype.val ⁻¹'
        (orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z)) =
          Subtype.val ⁻¹' (Subtype.val ⁻¹'
            (orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z)) := rfl
    exact (rankENat_congr (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, u} ℚ) j
      (preimageValHomeomorphOfSubset hsub) hAB).toLinearEquiv).symm
  · exact fun H hH H' hH' hne ξ hξ =>
      image_fixedPoints_inter_subset c hc ((h𝓗 H).1 hH).1 ((h𝓗 H').1 hH').1 hne hξ
  · rw [← preimage_iUnion₂, ← preimage_union, ← hU, Subtype.coe_preimage_self]

/-- **Borel's formula with stationary points** (Bredon, *Introduction to Compact Transformation
Groups*, the remark after Theorem III.10.12, p. 165): let `Tᵏ` act on a paracompact Hausdorff
`Tᵏ`-finitistic space `Z` which is a rational Čech cohomology `n`-sphere, with only finitely many
orbit types, and let `Z^{Tᵏ}` be a rational Čech cohomology `r₀`-sphere. For a subtorus `H` of
dimension `k − 1` (`TopComb.Cech.codimOneSubtori`) let `r(H)` be the integer for which `Z^H` is a
rational Čech cohomology `r(H)`-sphere. Then `r₀ ≤ r(H) ≤ n` with `r(H) − r₀` even, and
`n − r₀ = ∑_H (r(H) − r₀)`. Only the finitely many `H` with `Z^H ≠ Z^{Tᵏ}` (those in `𝓗`)
contribute; `r(H) = r₀` for the others. -/
theorem borel_formula_stationary (hX : TorusFinitistic k Z)
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite) {n r₀ : ℕ}
    (hS : IsRatCohomologySphere Z n)
    (hF : IsRatCohomologySphere (fixedPoints (Fin k → Circle) Z) r₀) :
    ∃ (𝓗 : Finset (Subgroup (Fin k → Circle))) (r : Subgroup (Fin k → Circle) → ℕ),
      (∀ H, H ∈ 𝓗 ↔ H ∈ codimOneSubtori k ∧
        fixedPoints H Z ≠ fixedPoints (Fin k → Circle) Z) ∧
      (∀ H ∈ codimOneSubtori k, r₀ ≤ r H ∧ r H ≤ n ∧
        IsRatCohomologySphere (fixedPoints H Z) (r H) ∧ Even (r H - r₀)) ∧
      (∀ H ∈ codimOneSubtori k, H ∉ 𝓗 → r H = r₀) ∧
      r₀ ≤ n ∧ n - r₀ = ∑ H ∈ 𝓗, (r H - r₀) := by
  classical
  obtain ⟨c, hc⟩ := exists_torusCircle_fixedPoints_eq hfin
  have hf := finite_codimOneSubtori_ne c hc hfin
  have hsph : ∀ H, H ∈ codimOneSubtori k →
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints H Z) r := fun H hH => by
    rcases fixedPoints_codimOneSubtori_isRatCohomologySphere hX hfin hS hH with
      ⟨he, -⟩ | ⟨r, hr, hS', -⟩
    · obtain ⟨z⟩ := nonempty_of_isRatCohomologySphere hF
      exact (he.false ⟨z.1, fixedPoints_torus_subset H z.2⟩).elim
    · exact ⟨r, hr, hS'⟩
  choose! r hr hrS using hsph
  have h𝓗 : ∀ H, H ∈ hf.toFinset ↔ H ∈ codimOneSubtori k ∧
      fixedPoints H Z ≠ fixedPoints (Fin k → Circle) Z := fun H => hf.mem_toFinset
  have hB : Finitistic (orbitRel.Quotient (torusCircle c).range Z) :=
    hX _ (isCompact_range_torusCircle c).isClosed (isConnected_range_torusCircle c)
  obtain ⟨h₀, hev, hZS⟩ := rankENat_orbit_fixed_of_sphere_range (torusCircle c)
    (continuous_torusCircle c) hfin hB hS (hF.of_homeomorph (Homeomorph.setCongr hc.symm))
  rw [hc] at hZS
  have hHS := fun H (hH : H ∈ codimOneSubtori k) =>
    rankENat_orbit_fixedPoints_stationary c hc hfin hB hF H (hrS H hH)
  refine ⟨hf.toFinset, r, h𝓗, fun H hH => ⟨(hHS H hH).1, hr H hH, hrS H hH, (hHS H hH).2.1⟩,
    fun H hH hn => ?_, h₀, ?_⟩
  · have heq : fixedPoints H Z = fixedPoints (Fin k → Circle) Z := by
      by_contra hne
      exact hn ((h𝓗 H).2 ⟨hH, hne⟩)
    exact ((hrS H hH).of_homeomorph (Homeomorph.setCongr heq)).eq hF
  have : T2Space (orbitRel.Quotient (torusCircle c).range Z) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient (torusCircle c).range Z) :=
    paracompactSpace_orbitRel_quotient
  set F' := orbitMk (torusCircle c).range Z '' fixedPoints (Fin k → Circle) Z with hF'
  have hF'c : IsClosed F' := by
    rw [hF', ← hc]
    exact isClosed_image_fixedPoints c _
  have hF'i : ∀ g : Fin k → Circle, g • F' ⊆ F' := by
    rintro g _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, congrArg (orbitMk (torusCircle c).range Z) (hz g).symm⟩
  -- Corollary III.10.11 for `(Z/S, F)`: one parity vanishes
  have hvan : ∀ j, ¬Odd (j - r₀) → Subsingleton (cohomology PUnit.{1}
      (orbitRel.Quotient (torusCircle c).range Z) F' (Smith.fieldCoeff.{0, u} ℚ) j) :=
    fun j hj => Smith.subsingleton_of_rankENat_eq_zero (k := ℚ) (by
      rw [hZS j, ite_eq_right fun h => hj h.1, Nat.cast_zero])
  have htot : ∑' j, rankENat ℚ (cohomology PUnit.{1}
      (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z))
        (Subtype.val ⁻¹' F') (Smith.fieldCoeff.{0, u} ℚ) j) =
      ∑' j, rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient (torusCircle c).range Z) F'
        (Smith.fieldCoeff.{0, u} ℚ) j) := by
    rcases Nat.even_or_odd r₀ with he | ho
    · refine (torus_fixed_even (torusFinitistic_quotient c hX)
        (finite_range_stabilizer_quotient _ hfin) (Smith.fieldCoeff.{0, u} ℚ) hF'c hF'i
        fun j hj => hvan j ?_).2
      rw [Nat.even_iff] at he hj
      rw [Nat.odd_iff]
      omega
    · refine (torus_fixed_odd (torusFinitistic_quotient c hX)
        (finite_range_stabilizer_quotient _ hfin) (Smith.fieldCoeff.{0, u} ℚ) hF'c hF'i
        fun j hj => hvan j ?_).2
      rw [Nat.odd_iff] at ho hj ⊢
      omega
  have hdeg : ∀ j, rankENat ℚ (cohomology PUnit.{1}
      (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z))
        (Subtype.val ⁻¹' F') (Smith.fieldCoeff.{0, u} ℚ) j) =
      ((∑ H ∈ hf.toFinset, if Odd (j - r₀) ∧ j < r H then 1 else 0 : ℕ) : ℕ∞) := fun j => by
    rw [rankENat_fixedPoints_torus_quotient_stationary c hc _ h𝓗 j, Nat.cast_sum]
    exact Finset.sum_congr rfl fun H hH => (hHS H ((h𝓗 H).1 hH).1).2.2 j
  rw [tsum_congr hdeg, tsum_congr hZS, tsum_natCast_eq_sum_range (N := n),
    tsum_natCast_eq_sum_range (N := n)] at htot
  · have h := Nat.cast_injective htot
    rw [Finset.sum_comm] at h
    rw [← sum_range_ite_odd_sub_lt h₀ le_rfl hev, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hH' := ((h𝓗 H).1 hH).1
    exact sum_range_ite_odd_sub_lt (hHS H hH').1 (hr H hH') (hHS H hH').2.1
  · intro j hj
    exact ite_eq_right fun h => absurd h.2 (by omega)
  · intro j hj
    refine Finset.sum_eq_zero fun H hH => ?_
    have := hr H ((h𝓗 H).1 hH).1
    exact ite_eq_right fun h => absurd h.2 (by omega)

end Formula

end TopComb.Cech
