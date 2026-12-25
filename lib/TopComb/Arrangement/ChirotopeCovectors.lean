module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The signs of determinants determine the covectors of a vector configuration

For vectors `v j`, `j ∈ ι`, in `ℝ ^ r` the *chirotope* is the family of signs of the determinants of
all `r`-tuples of the vectors. A *covector* is a family of signs `σ j` that are the signs of the
values `f (v j)` of a linear functional `f`. If the vectors span `ℝ ^ r`, the chirotope determines
the covectors.

For points `x j` in `ℝ ^ d` and the vectors `(1, x j)` the chirotope is the order type, the
covectors without zero are the partitions of the points by hyperplanes, and the nonnegative
covectors describe the faces of the convex hull.

## Main results

* `chirotope`, `IsCovector`: the definitions.
* `exists_det_functional`: a nonnegative covector that does not vanish at `j₀` can be replaced by
  one that is given by a determinant.
* `IsCovector.of_chirotope_eq`: configurations with the same chirotope have the same covectors.
* `chirotope_eq_of_enumSubset`: the chirotope is determined by one enumeration of every set of `r`
  indices.

The proof uses an extreme point of the set of normalized functionals that are nonnegative on the
configuration.

## References

* J. E. Goodman, R. Pollack, *Multidimensional sorting*, SIAM J. Comput. 12 (1983), 484–507.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

open Finset Module Set Filter

namespace TopComb

variable {ι : Type*} {r : ℕ}

/-- The signs of the determinants of the `r`-tuples of a configuration of vectors in `ℝ ^ r`. -/
noncomputable def chirotope (v : ι → Fin r → ℝ) (t : Fin r → ι) : SignType :=
  SignType.sign (Matrix.det (Matrix.of fun i => v (t i)))

/-- A family of signs is a covector of a configuration if it is the family of signs of the values of
a linear functional. -/
def IsCovector (v : ι → Fin r → ℝ) (σ : ι → SignType) : Prop :=
  ∃ f : (Fin r → ℝ) →ₗ[ℝ] ℝ, ∀ j, SignType.sign (f (v j)) = σ j

/-- The linear functional given by the determinant with one row left open. -/
noncomputable def detFunctional (v : ι → Fin r → ℝ) (t : Fin r → ι) (k : Fin r) :
    (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin r)).toMultilinearMap.toLinearMap (fun i => v (t i)) k

theorem detFunctional_apply (v : ι → Fin r → ℝ) (t : Fin r → ι) (k : Fin r) (j : ι) :
    detFunctional v t k (v j) = Matrix.det (Matrix.of fun i => v (Function.update t k j i)) := by
  change Matrix.det (Function.update (fun i => v (t i)) k (v j)) = _
  congr 1
  funext i
  change _ = v (Function.update t k j i)
  by_cases h : i = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem sign_detFunctional (v : ι → Fin r → ℝ) (t : Fin r → ι) (k : Fin r) (j : ι) :
    SignType.sign (detFunctional v t k (v j)) = chirotope v (Function.update t k j) := by
  rw [detFunctional_apply, chirotope]

/-- **Reduction to determinants**: let the vectors `v j` span `ℝ ^ r`, and let `f` be a linear
functional that is nonnegative on the configuration and positive on `v j₀`. Then a determinant with
one row left open, up to a sign, is nonnegative on the configuration, positive on `v j₀`, and zero
where `f` is zero. -/
theorem exists_det_functional [Finite ι] {v : ι → Fin r → ℝ}
    (hv : Submodule.span ℝ (Set.range v) = ⊤) (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ j, 0 ≤ f (v j))
    {j₀ : ι} (hj₀ : 0 < f (v j₀)) :
    ∃ (t : Fin r → ι) (k : Fin r) (c : ℝ), (c = 1 ∨ c = -1) ∧
      (∀ j, 0 ≤ c * detFunctional v t k (v j)) ∧ 0 < c * detFunctional v t k (v j₀) ∧
      ∀ j, f (v j) = 0 → detFunctional v t k (v j) = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- normalized functionals that are nonnegative on the configuration
  let ev : ((Fin r → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun g j => g (v j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hext : ∀ g g' : (Fin r → ℝ) →L[ℝ] ℝ, (∀ j, g (v j) = g' (v j)) → g = g' := fun g g' h =>
    ContinuousLinearMap.coe_injective (LinearMap.ext_on_range hv h)
  have hinj : Function.Injective ev := fun g g' h => hext g g' fun j => congrFun h j
  let L : Set (ι → ℝ) := {y | (∀ j, 0 ≤ y j) ∧ (∀ j, f (v j) = 0 → y j = 0) ∧ ∑ j, y j = 1}
  have hLc : IsCompact L := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun y hy =>
      ⟨hy.1, fun j => ?_⟩
    · have h1 : L = (⋂ j, {y : ι → ℝ | 0 ≤ y j}) ∩ ((⋂ j, {y : ι → ℝ | f (v j) = 0 → y j = 0}) ∩
          {y | ∑ j, y j = 1}) := by
        ext y
        simp [L]
      rw [h1]
      refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        ((isClosed_iInter fun j => ?_).inter
          (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const))
      by_cases h2 : f (v j) = 0
      · simpa [h2] using isClosed_eq (continuous_apply j) continuous_const
      · simp [h2]
    · rw [Pi.one_apply, ← hy.2.2]
      exact Finset.single_le_sum (fun i _ => hy.1 i) (Finset.mem_univ j)
  let K : Set ((Fin r → ℝ) →L[ℝ] ℝ) := ev ⁻¹' L
  have hKc : IsCompact K :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)).isCompact_preimage hLc
  have hKconv : Convex ℝ K := by
    refine Convex.linear_preimage ?_ ev
    rintro y ⟨h1, h2, h3⟩ z ⟨h1', h2', h3'⟩ a b ha hb hab
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (h1 j)) (mul_nonneg hb (h1' j))
    · simp [h2 j hj, h2' j hj]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h3, h3', mul_one, hab]
  -- an extreme point that is positive on `v j₀`
  obtain ⟨e, he, he0⟩ : ∃ e ∈ K.extremePoints ℝ, 0 < e (v j₀) := by
    by_contra hcon
    push Not at hcon
    have h1 : K ⊆ {g | g (v j₀) ≤ 0} := by
      rw [← closure_convexHull_extremePoints hKc hKconv]
      refine closure_minimal (convexHull_min hcon ?_) ?_
      · exact convex_halfSpace_le (f := fun g : (Fin r → ℝ) →L[ℝ] ℝ => g (v j₀))
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
      · exact isClosed_le (by fun_prop) continuous_const
    have hs : 0 < ∑ j, f (v j) :=
      Finset.sum_pos' (fun j _ => hf j) ⟨j₀, Finset.mem_univ _, hj₀⟩
    have h2 : (∑ j, f (v j))⁻¹ • f.toContinuousLinearMap ∈ K := by
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · exact mul_nonneg (inv_nonneg.2 hs.le) (hf j)
      · change (∑ j, f (v j))⁻¹ * f (v j) = 0
        rw [hj, mul_zero]
      · change ∑ i, (∑ j, f (v j))⁻¹ * f (v i) = 1
        rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    have h3 : (∑ j, f (v j))⁻¹ * f (v j₀) ≤ 0 := h1 h2
    exact absurd h3 (not_le.2 (mul_pos (inv_pos.2 hs) hj₀))
  obtain ⟨heK1, heK2, heK3⟩ : (∀ j, 0 ≤ e (v j)) ∧ (∀ j, f (v j) = 0 → e (v j) = 0) ∧
      ∑ j, e (v j) = 1 := he.1
  -- functionals that vanish where `e` vanishes are multiples of `e`
  have hmult : ∀ g : (Fin r → ℝ) →L[ℝ] ℝ, (∀ j, e (v j) = 0 → g (v j) = 0) →
      g = (∑ j, g (v j)) • e := by
    intro g hg
    set g' : (Fin r → ℝ) →L[ℝ] ℝ := g - (∑ j, g (v j)) • e with hg'
    have h1 : ∀ j, g' (v j) = g (v j) - (∑ j, g (v j)) * e (v j) := fun j => rfl
    have h2 : ∑ j, g' (v j) = 0 := by
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, heK3, mul_one, sub_self]
    have h3 : ∀ j, e (v j) = 0 → g' (v j) = 0 := fun j hj => by rw [h1, hg j hj, hj, mul_zero,
      sub_zero]
    obtain ⟨δ, hδ, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ * |g' (v j)| ≤ e (v j) := by
      have h4 : ∀ j, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ * |g' (v j)| ≤ e (v j) := by
        intro j
        rcases (heK1 j).eq_or_lt with h | h
        · rw [h3 j h.symm, abs_zero, ← h]
          simp
        · have h5 : Continuous fun δ : ℝ => δ * |g' (v j)| := by fun_prop
          have h6 := h5.tendsto 0
          rw [zero_mul] at h6
          exact ((h6.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
            fun _ => le_of_lt
      obtain ⟨δ, h5, h6⟩ := ((eventually_all.2 h4).and self_mem_nhdsWithin).exists
      exact ⟨δ, h6, h5⟩
    have hmem : ∀ c : ℝ, |c| ≤ δ → e + c • g' ∈ K := fun c hc => by
      have h5 : ∀ j, (e + c • g') (v j) = e (v j) + c * g' (v j) := fun _ => rfl
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · change 0 ≤ (e + c • g') (v j)
        rw [h5]
        have h6 : |c * g' (v j)| ≤ e (v j) := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (hδv j)
        linarith [neg_abs_le (c * g' (v j))]
      · change (e + c • g') (v j) = 0
        rw [h5, heK2 j hj, h3 j (heK2 j hj), mul_zero, add_zero]
      · change ∑ j, (e + c • g') (v j) = 1
        simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum, h2, heK3, mul_zero, add_zero]
    have h5 := (mem_extremePoints.1 he).2 _ (hmem δ (abs_of_pos hδ).le) _
      (hmem (-δ) (by rw [abs_neg, abs_of_pos hδ]))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h6 : δ • g' = 0 := by simpa using h5.1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_left hδ.ne')
  -- a basis from the zero set of `e` and `v j₀`
  have hv0 : v j₀ ≠ 0 := fun h => by simp [h] at he0
  obtain ⟨b, hbt, hjb, hbspan, hbli⟩ := exists_linearIndepOn_extension
    (LinearIndepOn.singleton (R := ℝ) hv0) (t := {j | e (v j) = 0} ∪ {j₀}) Set.subset_union_right
  have hj₀b : j₀ ∈ b := hjb rfl
  have hb0 : ∀ j ∈ b, j ≠ j₀ → e (v j) = 0 := fun j hj hne => (hbt hj).resolve_right hne
  have hbtop : Submodule.span ℝ (v '' b) = ⊤ := by
    by_contra hne
    obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h1 : ∀ j, (e (v j) = 0 ∨ j = j₀) → g (v j) = 0 := fun j hj =>
      LinearMap.mem_ker.1 (hg (hbspan ⟨j, hj, rfl⟩))
    have h2 := hmult g.toContinuousLinearMap fun j hj => h1 j (Or.inl hj)
    have h3 : (∑ j, g.toContinuousLinearMap (v j)) * e (v j₀) = 0 := by
      have h4 : g.toContinuousLinearMap (v j₀) = 0 := h1 j₀ (Or.inr rfl)
      rw [h2] at h4
      exact h4
    rw [(mul_eq_zero.1 h3).resolve_right he0.ne', zero_smul] at h2
    refine hg0 (LinearMap.ext fun x => ?_)
    exact congrArg (fun g : (Fin r → ℝ) →L[ℝ] ℝ => g x) h2
  let B : Basis b ℝ (Fin r → ℝ) := Basis.mk hbli (by
    rw [← Set.image_eq_range, hbtop])
  have hcard : Fintype.card b = r := by
    rw [← finrank_eq_card_basis B, finrank_fin_fun]
  let q : Fin r ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  let t : Fin r → ι := fun i => q i
  let k : Fin r := q.symm ⟨j₀, hj₀b⟩
  have htk : t k = j₀ := by simp [t, k]
  set D := detFunctional v t k with hD
  have hD0 : D (v j₀) ≠ 0 := by
    have h1 : LinearIndependent ℝ (fun i => v (t i)) := hbli.comp q q.injective
    have h2 : Function.update t k j₀ = t := by rw [← htk, Function.update_eq_self]
    rw [hD, detFunctional_apply, h2]
    have h3 : IsUnit (Matrix.of fun i => v (t i)) := Matrix.linearIndependent_row_iff_isUnit.1 h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h3).ne_zero
  -- the determinant is a multiple of `e`
  have hDe : ∀ x, D x = D (v j₀) / e (v j₀) * e x := by
    have h1 : D = (D (v j₀) / e (v j₀)) • e.toLinearMap := by
      refine LinearMap.ext_on hbtop ?_
      rintro _ ⟨j, hj, rfl⟩
      change D (v j) = D (v j₀) / e (v j₀) * e (v j)
      by_cases hjj : j = j₀
      · rw [hjj, div_mul_cancel₀ _ he0.ne']
      · rw [hb0 j hj hjj, mul_zero, hD, detFunctional_apply]
        refine Matrix.det_zero_of_row_eq (i := k) (j := q.symm ⟨j, hj⟩) (fun h => hjj ?_) ?_
        · have := q.symm.injective h
          exact (congrArg Subtype.val this).symm
        · have h2 : q.symm ⟨j, hj⟩ ≠ k := fun h => hjj
            (congrArg Subtype.val (q.symm.injective h))
          change v (Function.update t k j k) = v (Function.update t k j _)
          rw [Function.update_self, Function.update_of_ne h2]
          simp [t]
    intro x
    exact LinearMap.congr_fun h1 x
  have hzero : ∀ j, f (v j) = 0 → D (v j) = 0 := fun j hj => by rw [hDe, heK2 j hj, mul_zero]
  rcases lt_or_gt_of_ne hD0 with h | h
  · refine ⟨t, k, -1, Or.inr rfl, fun j => ?_, by linarith, hzero⟩
    have h1 : D (v j₀) / e (v j₀) * e (v j) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_neg_of_neg_of_pos h he0).le (heK1 j)
    rw [hDe]
    linarith
  · refine ⟨t, k, 1, Or.inl rfl, fun j => ?_, by linarith, hzero⟩
    rw [hDe, one_mul]
    exact mul_nonneg (div_pos h he0).le (heK1 j)

/-- The nonnegative covectors are determined by the chirotope. -/
theorem exists_functional_of_chirotope_eq [Finite ι] {v w : ι → Fin r → ℝ}
    (hv : Submodule.span ℝ (Set.range v) = ⊤) (h : chirotope v = chirotope w)
    (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ j, 0 ≤ f (v j)) :
    ∃ g : (Fin r → ℝ) →ₗ[ℝ] ℝ, ∀ j, SignType.sign (g (w j)) = SignType.sign (f (v j)) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ j₀ : ι, ∃ g : (Fin r → ℝ) →ₗ[ℝ] ℝ, (∀ j, 0 ≤ g (w j)) ∧
      (0 < f (v j₀) → 0 < g (w j₀)) ∧ ∀ j, f (v j) = 0 → g (w j) = 0 := by
    intro j₀
    by_cases hj₀ : 0 < f (v j₀)
    swap
    · exact ⟨0, by simp, fun h => absurd h hj₀, by simp⟩
    obtain ⟨t, k, c, hc, h2, h3, h4⟩ := exists_det_functional hv f hf hj₀
    have h5 : ∀ j, SignType.sign (detFunctional w t k (w j)) =
        SignType.sign (detFunctional v t k (v j)) := fun j => by
      rw [sign_detFunctional, sign_detFunctional, h]
    have h6 : ∀ j, SignType.sign (c * detFunctional w t k (w j)) =
        SignType.sign (c * detFunctional v t k (v j)) := fun j => by
      rw [sign_mul, sign_mul, h5]
    refine ⟨c • detFunctional w t k, fun j => ?_, fun _ => ?_, fun j hj => ?_⟩
    · exact sign_nonneg_iff.1 ((h6 j).symm ▸ sign_nonneg_iff.2 (h2 j))
    · exact sign_eq_one_iff.1 ((h6 j₀).trans (sign_eq_one_iff.2 h3))
    · refine mul_eq_zero_of_right c ?_
      have h7 := h5 j
      rw [h4 j hj, sign_zero] at h7
      exact sign_eq_zero_iff.1 h7
  choose g hg1 hg2 hg3 using h1
  refine ⟨∑ i, g i, fun j => ?_⟩
  rw [LinearMap.sum_apply]
  rcases (hf j).eq_or_lt with h2 | h2
  · rw [← h2, Finset.sum_eq_zero fun i _ => hg3 i j h2.symm]
  · rw [sign_pos h2, sign_pos (Finset.sum_pos' (fun i _ => hg1 i j)
      ⟨j, Finset.mem_univ _, hg2 j h2⟩)]

/-- **The chirotope determines the covectors**: let the vectors `v j` span `ℝ ^ r`. If the
determinants of all `r`-tuples of the vectors `w j` have the same signs as those of the vectors
`v j`, every covector of `v` is a covector of `w`. -/
theorem IsCovector.of_chirotope_eq [Finite ι] {v w : ι → Fin r → ℝ}
    (hv : Submodule.span ℝ (Set.range v) = ⊤) (h : chirotope v = chirotope w) {σ : ι → SignType}
    (hσ : IsCovector v σ) : IsCovector w σ := by
  classical
  obtain ⟨f, hf⟩ := hσ
  -- change the signs of the vectors on which `f` is negative
  let ε : ι → ℝ := fun j => if f (v j) < 0 then -1 else 1
  have hε : ∀ j, ε j * ε j = 1 := fun j => by
    simp only [ε]
    split_ifs <;> norm_num
  have hdet : ∀ (u : ι → Fin r → ℝ) (t : Fin r → ι),
      chirotope (fun j => ε j • u j) t = SignType.sign (∏ i, ε (t i)) * chirotope u t := by
    intro u t
    rw [chirotope, chirotope, ← sign_mul]
    congr 1
    exact Matrix.det_mul_column (fun i => ε (t i)) (Matrix.of fun i => u (t i))
  have hspan : Submodule.span ℝ (Set.range fun j => ε j • v j) = ⊤ := by
    rw [eq_top_iff, ← hv, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 : v j = ε j • ε j • v j := by rw [smul_smul, hε, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨g, hg⟩ := exists_functional_of_chirotope_eq (w := fun j => ε j • w j) hspan
    (funext fun t => by rw [hdet, hdet, h]) f fun j => by
      rw [map_smul, smul_eq_mul]
      simp only [ε]
      split_ifs with h1
      · linarith
      · rw [one_mul]
        exact not_lt.1 h1
  refine ⟨g, fun j => ?_⟩
  have h1 := hg j
  rw [g.map_smul, f.map_smul, smul_eq_mul, smul_eq_mul, sign_mul, sign_mul] at h1
  have h2 : SignType.sign (ε j) * SignType.sign (ε j) = 1 := by rw [← sign_mul, hε, sign_one]
  calc SignType.sign (g (w j)) =
        SignType.sign (ε j) * (SignType.sign (ε j) * SignType.sign (g (w j))) := by
        rw [← mul_assoc, h2, one_mul]
    _ = σ j := by rw [h1, ← mul_assoc, h2, one_mul, hf j]

/-- An enumeration of a set of `r` indices. -/
noncomputable def enumSubset (s : {s : Finset ι // s.card = r}) (i : Fin r) : ι :=
  ((Fintype.equivFinOfCardEq ((Fintype.card_coe s.1).trans s.2)).symm i).1

/-- The chirotope is determined by its values on one enumeration of every set of `r` indices. -/
theorem chirotope_eq_of_enumSubset {v w : ι → Fin r → ℝ}
    (h : ∀ s : {s : Finset ι // s.card = r},
      chirotope v (enumSubset s) = chirotope w (enumSubset s)) :
    chirotope v = chirotope w := by
  classical
  funext t
  by_cases ht : Function.Injective t
  · have hs : (Finset.univ.image t).card = r := by
      rw [Finset.card_image_of_injective _ ht, card_univ, Fintype.card_fin]
    let s : {s : Finset ι // s.card = r} := ⟨Finset.univ.image t, hs⟩
    let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s.1).trans s.2)
    let ρ : Fin r → Fin r := fun i => e ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
    have hρ : Function.Injective ρ := fun i j hij =>
      ht (congrArg Subtype.val (e.injective hij))
    let τ : Equiv.Perm (Fin r) := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρ)
    have hτ : ∀ i, enumSubset s (τ i) = t i := fun i => by
      change (e.symm (e _)).1 = _
      rw [Equiv.symm_apply_apply]
    have key : ∀ u : ι → Fin r → ℝ, chirotope u t =
        SignType.sign ((Equiv.Perm.sign τ : ℤ) : ℝ) * chirotope u (enumSubset s) := fun u => by
      rw [chirotope, chirotope, ← sign_mul, ← Matrix.det_permute]
      congr 2
      ext i j
      exact congrArg (fun k => u k j) (hτ i).symm
    rw [key, key, h]
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, t i = t j ∧ i ≠ j := by
      simpa [Function.Injective] using ht
    have key : ∀ u : ι → Fin r → ℝ, chirotope u t = 0 := fun u => by
      rw [chirotope, Matrix.det_zero_of_row_eq hne (congrArg u hij), sign_zero]
    rw [key, key]

end TopComb
