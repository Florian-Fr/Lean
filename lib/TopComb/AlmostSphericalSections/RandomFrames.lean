module

public import TopComb.AlmostSphericalSections.RandomRotations
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Random orthonormal frames

An orthonormal basis `a₁, …, a_n` of `ℝⁿ` can be chosen at random step by step: `a₁` is uniformly
distributed on the unit sphere, and `a_{k+1}` is uniformly distributed on the unit sphere of the
orthogonal complement of `a₁, …, a_k`. The matrix with the columns `a₁, …, a_n` is then distributed
according to the Haar probability measure on `O(n)`, and this property characterizes the Haar
measure.

* `TopComb.IsStepwiseUniform`: a random orthogonal matrix whose columns are chosen in this way.
* `TopComb.isStepwiseUniform_iff`: the only law with this property is the Haar measure.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.3.
-/

@[expose] public section

open MeasureTheory Metric Module TauCeti TauCeti.Probability

open scoped ENNReal

namespace TopComb

variable {n : ℕ}

/-- The vector with the number `i` of the frame given by an orthogonal matrix `g`, the column `i` of
`g`. -/
noncomputable def frameVector (g : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single i 1)

/-- A probability measure on `O(n)` is **stepwise uniform** if for every `k < n` the column with the
number `k` is, given the columns `0, …, k - 1`, uniformly distributed on the unit sphere of the
orthogonal complement of these columns. -/
def IsStepwiseUniform (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) : Prop :=
  ∀ (k : ℕ) (hk : k < n)
    (F : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞), Measurable F →
    ∫⁻ g, F (fun i => frameVector g (i.castLE hk.le), frameVector g ⟨k, hk⟩) ∂μ =
      ∫⁻ g, ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range fun i : Fin k =>
          frameVector g (i.castLE hk.le)))ᗮ) 1,
        F (fun i => frameVector g (i.castLE hk.le), (v : EuclideanSpace ℝ (Fin n)))
          ∂uniformSphereMeasure _ ∂μ

/-- The Haar probability measure on `O(n)` is stepwise uniform. -/
theorem isStepwiseUniform_haarProb :
    IsStepwiseUniform (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) := fun k hk F hF =>
  lintegral_orthogonalGroup_step (a := fun i : Fin k => EuclideanSpace.single (i.castLE hk.le) 1)
    (u := EuclideanSpace.single ⟨k, hk⟩ 1) (by simp) (fun i => by
      have h : i.castLE hk.le ≠ ⟨k, hk⟩ := fun h => i.2.ne (congrArg Fin.val h)
      simp [EuclideanSpace.inner_single_left, h]) hF

private theorem continuous_frameVector (i : Fin n) :
    Continuous fun g : Matrix.orthogonalGroup (Fin n) ℝ => frameVector g i := by
  simp only [frameVector, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)

private instance : PolishSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  have h : IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    (isCompact_iff_compactSpace.2
      (inferInstanceAs (CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ)))).isClosed
  have : PolishSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (PolishSpace (Fin n → Fin n → ℝ))
  exact h.polishSpace

/-- A measurable function on `O(n)` that depends only on the image under a continuous map is a
measurable function of this image. -/
private theorem exists_measurable_factor {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]
    {q : Matrix.orthogonalGroup (Fin n) ℝ → Y} (hq : Continuous q)
    {G : Matrix.orthogonalGroup (Fin n) ℝ → ℝ≥0∞} (hG : Measurable G)
    (h : ∀ g g', q g = q g' → G g = G g') :
    ∃ H : Y → ℝ≥0∞, Measurable H ∧ ∀ g, H (q g) = G g := by
  have hR : MeasurableSet (Set.range q) := (isCompact_range hq).measurableSet
  choose r hr using fun y : Set.range q => y.2
  have h1 : ∀ g, G (r (Set.rangeFactorization q g)) = G g := fun g => h _ _ (hr _)
  have hm : Measurable (Set.rangeFactorization q) := hq.measurable.subtype_mk
  have h2 : Measurable fun y : Set.range q => G (r y) := by
    refine (hm.measurable_comp_iff_of_surjective Set.rangeFactorization_surjective).1 ?_
    rw [show (fun y : Set.range q => G (r y)) ∘ Set.rangeFactorization q = G from funext h1]
    exact hG
  refine ⟨Function.extend Subtype.val (fun y : Set.range q => G (r y)) 0,
    (MeasurableEmbedding.subtype_coe hR).measurable_extend h2 measurable_zero, fun g => ?_⟩
  exact (Subtype.val_injective.extend_apply _ _ (Set.rangeFactorization q g)).trans (h1 g)

/-- The laws of the first `k` columns of two stepwise uniform random matrices agree. -/
private theorem lintegral_eq_of_stepwise {μ ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsStepwiseUniform μ)
    (hν : IsStepwiseUniform ν) (k : ℕ) (hk : k ≤ n)
    {F : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (fun i => frameVector g (i.castLE hk)) ∂μ =
      ∫⁻ g, F (fun i => frameVector g (i.castLE hk)) ∂ν := by
  induction k with
  | zero =>
    have h : ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
        F (fun i => frameVector g (i.castLE hk)) = F Fin.elim0 := fun g =>
      congrArg F (Subsingleton.elim _ _)
    rw [lintegral_congr h, lintegral_congr h, lintegral_const, lintegral_const, measure_univ,
      measure_univ]
  | succ k ih =>
    have hk' : k < n := hk
    -- the function of the first `k` columns and the next one
    let Φ : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun p => F (Fin.snoc p.1 p.2)
    have hΦ : Measurable Φ := by
      refine hF.comp (Measurable.of_eval fun i => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using measurable_snd
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_fst
    have hFΦ : ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
        F (fun i => frameVector g (i.castLE hk)) =
          Φ (fun i => frameVector g (i.castLE hk'.le), frameVector g ⟨k, hk'⟩) := fun g => by
      refine congrArg F (funext fun i => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        rfl
    let a : Fin k → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single (i.castLE hk'.le) 1
    let G : Matrix.orthogonalGroup (Fin n) ℝ → ℝ≥0∞ := fun g =>
      ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range fun i : Fin k =>
          frameVector g (i.castLE hk'.le)))ᗮ) 1,
        Φ (fun i => frameVector g (i.castLE hk'.le), (v : EuclideanSpace ℝ (Fin n)))
          ∂uniformSphereMeasure _
    have hq : Continuous fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
        fun i : Fin k => frameVector g (i.castLE hk'.le) :=
      continuous_pi fun i => continuous_frameVector _
    have hG : Measurable G := by
      have h1 : G = fun g => ∫⁻ w : sphere (0 : (Submodule.span ℝ (Set.range a))ᗮ) 1,
          Φ (fun i => frameVector g (i.castLE hk'.le),
            Matrix.UnitaryGroup.toLinearIsometryEquiv g (w : EuclideanSpace ℝ (Fin n)))
              ∂uniformSphereMeasure _ := funext fun g =>
        lintegral_sphere_orthogonal_image a (Matrix.UnitaryGroup.toLinearIsometryEquiv g)
          (F := fun x => Φ (fun i => frameVector g (i.castLE hk'.le), x))
          (hΦ.comp (measurable_const.prodMk measurable_id))
      rw [h1]
      refine Measurable.lintegral_prod_right' (f := fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        sphere (0 : (Submodule.span ℝ (Set.range a))ᗮ) 1 =>
          Φ (fun i => frameVector p.1 (i.castLE hk'.le),
            Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 (p.2 : EuclideanSpace ℝ (Fin n)))) ?_
      exact hΦ.comp ((hq.measurable.comp measurable_fst).prodMk
        (measurable_orthogonalGroup_apply.comp (measurable_fst.prodMk
          (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_snd)))))
    obtain ⟨H, hH, hHG⟩ := exists_measurable_factor hq hG fun g g' h => by
      have h2 : ∀ b b' : Fin k → EuclideanSpace ℝ (Fin n), b = b' →
          ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range b))ᗮ) 1,
            Φ (b, (v : EuclideanSpace ℝ (Fin n))) ∂uniformSphereMeasure _ =
          ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range b'))ᗮ) 1,
            Φ (b', (v : EuclideanSpace ℝ (Fin n))) ∂uniformSphereMeasure _ := by
        rintro b _ rfl
        rfl
      exact h2 _ _ h
    rw [lintegral_congr hFΦ, lintegral_congr hFΦ, hμ k hk' Φ hΦ, hν k hk' Φ hΦ]
    have h3 := ih hk'.le hH
    rw [lintegral_congr hHG, lintegral_congr hHG] at h3
    exact h3

/-- **Random orthonormal frames** (J. Matoušek, *Lectures on Discrete Geometry*, Section 14.3). A
probability measure on `O(n)` is the Haar measure if and only if the columns of a random matrix can
be chosen one after the other, each of them uniformly distributed on the unit sphere of the
orthogonal complement of the previous ones. -/
theorem isStepwiseUniform_iff {μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)}
    [IsProbabilityMeasure μ] :
    IsStepwiseUniform μ ↔ μ = haarProb (Matrix.orthogonalGroup (Fin n) ℝ) := by
  refine ⟨fun h => ?_, fun h => h ▸ isStepwiseUniform_haarProb⟩
  have hq : Continuous fun g : Matrix.orthogonalGroup (Fin n) ℝ => fun i : Fin n =>
      frameVector g (i.castLE le_rfl) := continuous_pi fun i => continuous_frameVector _
  have hinj : Function.Injective fun g : Matrix.orthogonalGroup (Fin n) ℝ => fun i : Fin n =>
      frameVector g (i.castLE le_rfl) := fun g g' hg => by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (congrFun hg j)
    simpa [frameVector, Matrix.UnitaryGroup.toLinearIsometryEquiv_single] using h1
  have he := hq.measurableEmbedding hinj
  refine Measure.ext fun A hA => ?_
  have h1 := lintegral_eq_of_stepwise h isStepwiseUniform_haarProb n le_rfl
    (measurable_one.indicator (he.measurableSet_image.2 hA))
  have h2 : ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
      ((fun g : Matrix.orthogonalGroup (Fin n) ℝ => fun i : Fin n =>
        frameVector g (i.castLE le_rfl)) '' A).indicator
          (1 : (Fin n → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
          (fun i => frameVector g (i.castLE le_rfl)) = A.indicator 1 g := fun g => by
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (Set.mem_image_of_mem _ hg)]
      rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem]
      exact fun hg' => hg ((hinj.mem_set_image).1 hg')
  rwa [lintegral_congr h2, lintegral_congr h2, lintegral_indicator_one hA,
    lintegral_indicator_one hA] at h1

end TopComb
