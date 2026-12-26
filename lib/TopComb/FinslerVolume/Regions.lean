module

public import TopComb.FinslerVolume.FinslerComparison
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Finsler volumes of regions in `ℝⁿ`

A Finsler structure on an open set `U ⊆ ℝⁿ` is a family of norms `G x` on `ℝⁿ`, for `x ∈ U`, such
that `G x v` is continuous in `(x, v)`. The corresponding Finsler manifold is
`FinslerSpace.region`.

## Main results

* `IsFinslerVolume.apply_region`: a local Finsler volume functional has on `U` the density `ν(G x)`
  with respect to Lebesgue measure, where `ν` is the volume of the unit cube in a normed space.
* `existsUnique_isFinslerVolume`: a volume of norms `ν` that is described by the volume of certain
  sets in every normed space defines exactly one local Finsler volume functional.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 5.5.11
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Filter Module TopologicalSpace
open scoped ENNReal NNReal Manifold Topology ContDiff

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

open FinslerSpace

variable {n : ℕ} {U : Opens (𝔼 n)} {G : 𝔼 n → Seminorm ℝ (𝔼 n)}

/-- The Finsler structure on an open subset `U` of `ℝⁿ` that is given by norms `G x` on `ℝⁿ`. The
tangent spaces of `U` are identified with `ℝⁿ` by the derivative of the inclusion. -/
noncomputable def regionStructure (hdef : ∀ x ∈ U, IsDefinite (G x))
    (hG : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ G z.1 z.2) (U ×ˢ univ)) :
    FinslerStructure (𝔼 n) U where
  norm x := Seminorm.comp (E := TangentSpace (𝓡 n) x) (G x)
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → 𝔼 n) x).toLinearMap
  definite x := (hdef x x.2).comp (TauCeti.Manifold.mfderiv_subtype_val_injective x)
  continuous := by
    have h1 : Continuous (tangentMap (𝓡 n) (𝓡 n) (Subtype.val : U → 𝔼 n)) :=
      (contMDiff_subtype_val (n := 1)).continuous_tangentMap le_rfl
    have h2 := (tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous.comp h1
    exact hG.comp_continuous h2 fun z ↦ ⟨z.proj.2, mem_univ _⟩

/-- The Finsler manifold of an open subset `U` of `ℝⁿ` with norms `G x` on `ℝⁿ`. -/
noncomputable def FinslerSpace.region (hdef : ∀ x ∈ U, IsDefinite (G x))
    (hG : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ G z.1 z.2) (U ×ˢ univ)) : FinslerSpace n where
  carrier := U
  finsler := regionStructure hdef hG

/-- **Finsler volume in a region of `ℝⁿ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 5.5.11): the volume of a measurable set `s ⊆ U` is `∫_s ν(G x) dx`,
where `ν(p)` is the volume of the unit cube in the normed space `(ℝⁿ, p)`. -/
theorem IsFinslerVolume.apply_region {V : ∀ M : FinslerSpace n, Measure M} (hV : IsFinslerVolume V)
    (hloc : IsLocalFinslerVolume V) (hdef : ∀ x ∈ U, IsDefinite (G x))
    (hG : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ G z.1 z.2) (U ×ˢ univ)) {s : Set (𝔼 n)}
    (hs : MeasurableSet s) (hsU : s ⊆ U) :
    V (.region hdef hG) (Subtype.val ⁻¹' s : Set U) =
      ∫⁻ x in s, ENNReal.ofReal (normVolumeOf V (G x)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [preimage_empty, setLIntegral_empty]
    exact measure_empty
  let p : U := ⟨a, hsU ha⟩
  have : IsManifold (𝓡 n) 1 U := .of_le (n := ∞) (by simp)
  set ψ := chartAt (𝔼 n) p
  have hψ (x : U) : ψ x = x := rfl
  have hsrc : ψ.source = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    simp [ψ, Opens.chartAt_eq]
  have himage : ψ '' (Subtype.val ⁻¹' s : Set U) = s := by
    refine subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx) fun x hx ↦ ?_
    exact ⟨⟨x, hsU hx⟩, hx, rfl⟩
  have hsymm : ψ.symm '' s = (Subtype.val ⁻¹' s : Set U) := by
    conv_lhs => rw [← himage]
    exact ψ.symm_image_image_of_subset_source (hsrc ▸ subset_univ _)
  have htarget : s ⊆ ψ.target := by
    rw [← himage]
    rintro _ ⟨x, -, rfl⟩
    exact ψ.map_source (hsrc ▸ mem_univ x)
  have hφ : ∀ z ∈ s, MDifferentiableAt (𝓡 n) (𝓡 n) ψ.symm z := fun z hz ↦
    mdifferentiableAt_atlas_symm (chart_mem_atlas (𝔼 n) p) (htarget hz)
  have hinj : ∀ z ∈ s, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ.symm z) := fun z hz ↦
    FinslerStructure.injective_mfderiv_chartAt_symm (M := U) p (htarget hz)
  have h := hV.apply_image hloc (.region hdef hG) hs (φ := ψ.symm) (ψ.symm.injOn.mono htarget) hφ
    hinj
  refine (congrArg _ hsymm.symm).trans (h.trans (setLIntegral_congr_fun hs fun z hz ↦ ?_))
  -- The composition of `ψ⁻¹` and the inclusion is the identity near `z`.
  have hval : ((ψ.symm z : U) : 𝔼 n) = z := (hψ _).symm.trans (ψ.right_inv (htarget hz))
  have hcomp : (Subtype.val ∘ ψ.symm : 𝔼 n → 𝔼 n) =ᶠ[𝓝 z] id := by
    filter_upwards [ψ.open_target.mem_nhds (htarget hz)] with y hy
    exact (hψ _).symm.trans (ψ.right_inv hy)
  have hd : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → 𝔼 n) (ψ.symm z)).comp
      (mfderiv (𝓡 n) (𝓡 n) ψ.symm z) = ContinuousLinearMap.id ℝ (𝔼 n) := by
    have h1 := mfderiv_comp z
      ((contMDiff_subtype_val (I := 𝓡 n) (n := 1) (U := U)).mdifferentiableAt one_ne_zero) (hφ z hz)
    rw [← h1]
    exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n) hcomp).trans mfderiv_id
  refine congrArg (fun q ↦ ENNReal.ofReal (normVolumeOf V q)) (Seminorm.ext fun v ↦ ?_)
  exact congrArg₂ (fun (x v : 𝔼 n) ↦ G x v) hval (DFunLike.congr_fun hd v)

/-- Local Finsler volume functionals with the same volumes of unit cubes in normed spaces are
equal. -/
theorem IsFinslerVolume.eq_of_normVolumeOf {V V' : ∀ M : FinslerSpace n, Measure M}
    (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V) (hV' : IsFinslerVolume V')
    (hloc' : IsLocalFinslerVolume V')
    (h : ∀ p : Seminorm ℝ (𝔼 n), IsDefinite p → normVolumeOf V p = normVolumeOf V' p) : V = V' := by
  have key (p : Seminorm ℝ (𝔼 n)) : normVolumeOf V p = normVolumeOf V' p := by
    by_cases hp : IsDefinite p
    · exact h p hp
    · rw [normVolumeOf, normVolumeOf, dite_eq_right hp, dite_eq_right hp]
  funext M
  rw [hV.eq_volume hloc M, hV'.eq_volume hloc' M, funext key]

/-- Suppose that for every norm `p` on `ℝⁿ` there are sets `Q` with `R p Q`, and that the volume of
norms `ν` satisfies `ν(p) vol(Q) = c` for these sets. Then there is exactly one local Finsler volume
functional that gives all these sets the volume `c` in the normed space `(ℝⁿ, p)`. -/
theorem existsUnique_isFinslerVolume {ν : Seminorm ℝ (𝔼 n) → ℝ} (hν : IsNormVolume ν) {c : ℝ}
    {R : Seminorm ℝ (𝔼 n) → Set (𝔼 n) → Prop} (hR : ∀ p, IsDefinite p → ∃ Q, R p Q)
    (hQ : ∀ p Q, IsDefinite p → R p Q → MeasurableSet Q ∧ MeasureTheory.volume Q ≠ 0 ∧
      MeasureTheory.volume Q ≠ ⊤ ∧ ν p * MeasureTheory.volume.real Q = c) :
    ∃! V : ∀ M : FinslerSpace n, Measure M, IsFinslerVolume V ∧ IsLocalFinslerVolume V ∧
      ∀ (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p) (Q : Set (𝔼 n)), R p Q →
        V (.normed p hp) Q = ENNReal.ofReal c := by
  have hV := isFinslerVolume_volume hν
  have hloc := isLocalFinslerVolume_volume hν
  have hval (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p) (Q : Set (𝔼 n)) (hpQ : R p Q) :
      (normed p hp).finsler.volume ν Q = ENNReal.ofReal c := by
    obtain ⟨h1, h2, h3, h4⟩ := hQ p Q hp hpQ
    refine (volume_normed hν hp h1).trans ?_
    rw [← h4, ENNReal.ofReal_mul (hν.pos hp).le, Measure.real, ENNReal.ofReal_toReal h3]
  refine ⟨fun M ↦ M.finsler.volume ν, ⟨hV, hloc, hval⟩, ?_⟩
  rintro V ⟨hV', hloc', hval'⟩
  refine hV'.eq_of_normVolumeOf hloc' hV hloc fun p hp ↦ ?_
  obtain ⟨Q, hpQ⟩ := hR p hp
  obtain ⟨h1, h2, h3, h4⟩ := hQ p Q hp hpQ
  rw [normVolumeOf_volume hν hp]
  have h5 := (hV'.apply_normedSpace hp h1).symm.trans ((hval' p hp Q hpQ).trans
    ((hval p hp Q hpQ).symm.trans (volume_normed hν hp h1)))
  have h6 := (ENNReal.mul_left_inj h2 h3).1 h5
  exact (ENNReal.ofReal_eq_ofReal_iff (hV'.isNormVolume_normVolumeOf.pos hp).le (hν.pos hp).le).1 h6

end TopComb.FinslerVolume
