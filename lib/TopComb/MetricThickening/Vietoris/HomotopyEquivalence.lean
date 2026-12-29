module

public import TopComb.MetricThickening.Vietoris.Approximation
public import TopComb.MetricThickening.Vietoris.Selection
public import TopComb.MetricThickening.RealizationComplex
public import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TopComb.Simplicial.StraightLine

@[expose] public section

/-!
# A Vietoris complex and its metric thickening are homotopy equivalent

Let `K` be a simplicial complex on a metric space `X` with open faces
(`TopComb.HasOpenFaces`), that is, the Vietoris complex of an open cover of `X`. The natural map
from the realization of `K`, with the weak topology, to the metric thickening of `K` is a homotopy
equivalence (`TopComb.HasOpenFaces.exists_homotopyEquiv`). There is no condition on `X` and no bound
on the diameters of the faces.

The homotopy inverse `G` comes with a map `R` from the thickening to the finitely supported
probability measures such that the support of `R(ν)` is contained in the support of `ν`, and the
supports of `R(ν)` and `G(ν)` lie in a common face (`exists_approximation_thickening`). The homotopy
from the identity to the image of `G` runs along the segment from `ν` to `R(ν)` and then along the
segment from `R(ν)` to `G(ν)` (`exists_homotopy_thickening`). In the realization of `K` the same
segments give a homotopy for the other composition.

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Set Filter Topology TauCeti.SetLike AbstractSimplicialComplex
open scoped unitInterval ContinuousMap

universe u

namespace TopComb

open FiniteProbability ComplexThickening

section Realization

variable {X : Type*}

private theorem mem_of_subset_face {K : AbstractSimplicialComplex X}
    {ρ τ : Finset X} (hρ : ρ ∈ K) (h : τ ⊆ ρ) (hτ : τ.Nonempty) : τ ∈ K :=
  (K.isRelLowerSet_faces hρ).2 h hτ

/-- Two maps of the realization of a simplicial complex to itself are homotopic if the two images of
every point lie in a common face. -/
theorem homotopic_of_common_faces {K : AbstractSimplicialComplex X}
    (f₀ f₁ : C(K.Realization, K.Realization))
    (h : ∀ p, ∃ s ∈ K, (f₀ p).1.support ⊆ s ∧ (f₁ p).1.support ⊆ s) : f₀.Homotopic f₁ := by
  refine ⟨{ toFun := fun p => Simplicial.realizationSegment p.1 (f₀ p.2) (f₁ p.2) (h p.2)
            continuous_toFun := ?_
            map_zero_left := fun p => Simplicial.realizationSegment_zero _ _ _
            map_one_left := fun p => Simplicial.realizationSegment_one _ _ _ }⟩
  refine continuous_prod_iff_faceInclusion.2 fun τ => ?_
  let j : C(StandardSimplex τ.1, K.Realization) := ⟨_, continuous_faceInclusion K τ⟩
  refine (Simplicial.straightLineHomotopy (f₀.comp j) (f₁.comp j) (fun z => h (j z)) (fun z => ?_) ∅
    (by simp)).continuous
  obtain ⟨τ₀, h₀⟩ := Simplicial.eventually_support_subset_of_continuous (f₀.comp j) z
  obtain ⟨τ₁, h₁⟩ := Simplicial.eventually_support_subset_of_continuous (f₁.comp j) z
  classical
  exact ⟨τ₀ ∪ τ₁, (h₀.and h₁).mono fun y hy =>
    ⟨hy.1.trans Finset.subset_union_left, hy.2.trans Finset.subset_union_right⟩⟩

end Realization

variable {X : Type u} [MetricSpace X]

/-- The maps `G` and `R` of a scale selection for the inclusion of the thickening of `K` in the
finitely supported probability measures. The distances are controlled by a positive function `θ`. -/
theorem exists_approximation_thickening {K : AbstractSimplicialComplex X} (hK : HasOpenFaces K)
    (x₀ : X) {θ : ComplexThickening K → ℝ} (hθ : Continuous θ) (hθ0 : ∀ μ, 0 < θ μ) :
    ∃ (G : C(ComplexThickening K, K.Realization)) (R : C(ComplexThickening K, FiniteProbability X)),
      (∀ μ, (R μ).weights.support ⊆ μ.1.weights.support) ∧
      (∀ μ, ∃ ρ ∈ K, (R μ).weights.support ⊆ ρ ∧ (G μ).1.support ⊆ ρ) ∧
      (∀ μ, dist (toThickening K (G μ)).1 μ.1 ≤ 13 * θ μ * linearExt (radialWeight x₀) μ.1) ∧
      ∀ μ, dist (R μ) μ.1 ≤ 3 * θ μ * linearExt (radialWeight x₀) μ.1 := by
  obtain ⟨P⟩ := ScalePartition.nonempty X
  obtain ⟨S⟩ := ScaleSelection.nonempty P K x₀ (F := Subtype.val) continuous_subtype_val hθ
    fun μ => by
      have h1 := P.eventually_exists_isGood hK x₀ μ.2
      have h2 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < θ μ :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const
          (hθ0 μ)
      obtain ⟨n, ⟨A, hA⟩, hn⟩ := (h1.and h2).exists
      exact ⟨n, A, hA, hn⟩
  exact S.exists_approximation continuous_subtype_val

/-- The homotopy from the identity of the thickening to the image of `G` that runs along the
segments from `ν` to `R(ν)` and from `R(ν)` to `G(ν)`. -/
theorem exists_homotopy_thickening {K : AbstractSimplicialComplex X}
    (G : C(ComplexThickening K, K.Realization)) (R : C(ComplexThickening K, FiniteProbability X))
    (hR : ∀ μ, (R μ).weights.support ⊆ μ.1.weights.support)
    (hG : ∀ μ, ∃ ρ ∈ K, (R μ).weights.support ⊆ ρ ∧ (G μ).1.support ⊆ ρ) :
    ∃ H : (ContinuousMap.id (ComplexThickening K)).Homotopy ((toThickening K).comp G),
      ∀ (t : I) μ, (∃ s : I, (H (t, μ)).1 = mix s μ.1 (R μ)) ∨
        ∃ s : I, (H (t, μ)).1 = mix s (R μ) (toThickening K (G μ)).1 := by
  let R' : C(ComplexThickening K, ComplexThickening K) :=
    ⟨fun μ => ⟨R μ, mem_of_subset_face μ.2 (hR μ) (R μ).support_nonempty⟩,
      R.continuous.subtype_mk _⟩
  have key {μ ν : FiniteProbability X} {ρ : Finset X} (hρ : ρ ∈ K) (h1 : μ.weights.support ⊆ ρ)
      (h2 : ν.weights.support ⊆ ρ) (s : I) : (mix s μ ν).weights.support ∈ K := by
    refine mem_of_subset_face hρ ?_ (mix s μ ν).support_nonempty
    rw [← Finset.coe_subset] at h1 h2 ⊢
    exact (support_mix_subset s μ ν).trans (union_subset h1 h2)
  let H₁ : (ContinuousMap.id (ComplexThickening K)).Homotopy R' :=
    { toFun := fun p => ⟨mix p.1 p.2.1 (R p.2), key p.2.2 subset_rfl (hR p.2) p.1⟩
      continuous_toFun := continuous_mix_of_continuous (g := fun p : I × ComplexThickening K => p.2)
        (h := fun p => R' p.2) continuous_fst continuous_snd (R'.continuous.comp continuous_snd) _
      map_zero_left := fun μ => Subtype.ext (mix_zero _ _)
      map_one_left := fun μ => Subtype.ext (mix_one _ _) }
  have h₂ (p : I × ComplexThickening K) :
      (mix p.1 (R p.2) (toThickening K (G p.2)).1).weights.support ∈ K := by
    obtain ⟨ρ, hρ, h1, h2⟩ := hG p.2
    exact key hρ h1 ((congrArg Finsupp.support (weights_ofRealization K (G p.2))).trans_subset h2) _
  let H₂ : R'.Homotopy ((toThickening K).comp G) :=
    { toFun := fun p => ⟨mix p.1 (R p.2) (toThickening K (G p.2)).1, h₂ p⟩
      continuous_toFun := continuous_mix_of_continuous
        (g := fun p : I × ComplexThickening K => R' p.2)
        (h := fun p => toThickening K (G p.2)) continuous_fst (R'.continuous.comp continuous_snd)
        (((toThickening K).continuous.comp G.continuous).comp continuous_snd) h₂
      map_zero_left := fun μ => Subtype.ext (mix_zero _ _)
      map_one_left := fun μ => Subtype.ext (mix_one _ _) }
  refine ⟨H₁.trans H₂, fun t μ => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with ht
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- The weights of a family of measures with supports in a fixed finite set depend continuously on
the measure. -/
theorem continuous_weights_of_support_subset {Z : Type*} [TopologicalSpace Z]
    {ν : Z → FiniteProbability X} (hν : Continuous ν) {s : Finset X}
    (hs : ∀ z, (ν z).weights.support ⊆ s) (x : X) : Continuous fun z => (ν z).weights x := by
  obtain ⟨r, hr, hsep⟩ := FiniteProbability.exists_pos_le_dist s x
  have h (z : Z) : (ν z).weights x = linearExt (fun y => max 0 (r - dist x y)) (ν z) / r := by
    rw [FiniteProbability.linearExt_bump (ν z) x hr.le fun y hy hyx => hsep y (hs z hy) hyx,
      mul_div_cancel_right₀ _ hr.ne']
  simp only [h]
  refine Continuous.div_const ?_ r
  have hlip := FiniteProbability.lipschitzWith_bump x r
  exact (((LipschitzWith.of_le_add fun μ ν => by
    linarith [linearExt_sub_le_dist hlip μ ν] : LipschitzWith 1
      (linearExt fun y => max 0 (r - dist x y)))).continuous).comp hν

/-- **A Vietoris complex and its metric thickening are homotopy equivalent.** For every metric space
and every simplicial complex `K` with open faces, the natural map from the realization of `K` to the
metric thickening of `K` is a homotopy equivalence. -/
theorem HasOpenFaces.exists_homotopyEquiv {K : AbstractSimplicialComplex X}
    (hK : HasOpenFaces K) :
    ∃ e : K.Realization ≃ₕ ComplexThickening K, e.toFun = toThickening K := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : IsEmpty (ComplexThickening K) := ⟨fun μ => hX.false μ.1.support_nonempty.choose⟩
    have : IsEmpty K.Realization := ⟨fun p => isEmptyElim (toThickening K p)⟩
    let g : C(ComplexThickening K, K.Realization) :=
      ⟨fun μ => isEmptyElim μ, continuous_of_const fun μ => isEmptyElim μ⟩
    have h1 : g.comp (toThickening K) = .id _ := by ext p; exact isEmptyElim p
    have h2 : (toThickening K).comp g = .id _ := by ext p; exact isEmptyElim p
    exact ⟨⟨toThickening K, g, h1 ▸ .refl _, h2 ▸ .refl _⟩, rfl⟩
  obtain ⟨G, R, hR, hG, -, -⟩ := exists_approximation_thickening hK x₀ (θ := fun _ => 1)
    continuous_const fun _ => one_pos
  obtain ⟨H, -⟩ := exists_homotopy_thickening G R hR hG
  -- the measure `R(ν)` as a point of the realization
  have hRK (p : K.Realization) : (R (toThickening K p)).weights ∈
      (standardGeometricComplex K).space := by
    obtain ⟨q, hq⟩ := (ofRealization_bijective K).2 ⟨R (toThickening K p),
      mem_of_subset_face (toThickening K p).2 (hR _)
        (R _).support_nonempty⟩
    rw [show (R (toThickening K p)).weights = q.1 from
      congrArg (fun μ : ComplexThickening K => μ.1.weights) hq.symm]
    exact q.2
  let r : C(K.Realization, K.Realization) := ⟨fun p => ⟨(R (toThickening K p)).weights, hRK p⟩, by
    refine continuous_iff_faceInclusion.2 fun ρ => ?_
    refine Simplicial.continuous_realization_of_eventually_support_subset (fun x => ?_)
      fun p => ⟨ρ.1, Eventually.of_forall fun q => ?_⟩
    · refine continuous_weights_of_support_subset (s := ρ.1)
        (ν := fun q => R (toThickening K (faceInclusion K ρ q)))
        (R.continuous.comp ((toThickening K).continuous.comp (continuous_faceInclusion K ρ)))
        (fun q => (hR _).trans ?_) x
      exact (Simplicial.mem_range_faceInclusion_iff ρ _).1 (mem_range_self q)
    · exact (hR _).trans ((Simplicial.mem_range_faceInclusion_iff ρ _).1 (mem_range_self q))⟩
  have h1 : (ContinuousMap.id K.Realization).Homotopic r := homotopic_of_common_faces _ _ fun p =>
    ⟨p.1.support, support_mem K p, subset_rfl, hR (toThickening K p)⟩
  have h2 : r.Homotopic (G.comp (toThickening K)) := homotopic_of_common_faces _ _ fun p =>
    hG (toThickening K p)
  exact ⟨⟨toThickening K, G, (h1.trans h2).symm, ⟨H.symm⟩⟩, rfl⟩

end TopComb
