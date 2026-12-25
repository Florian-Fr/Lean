module

public import TopComb.Dimension.HopfExtension.Circle
public import TopComb.Dimension.HopfExtension.Extension
public import TopComb.Dimension.HopfExtension.SphereCriterion
public import TopComb.Dimension.HopfExtension.ZeroSphere
public import TopComb.Dimension.Morita
public import TopComb.Cech.IntegralSpheres
public import TauCeti.Geometry.Sphere.Circle

@[expose] public section

/-!
# Covering dimension, integral Čech cohomology and the product with a Euclidean space

Let `X` be paracompact Hausdorff.

* `HopfExtension.exists_extension_to_sphere`: **Hopf's extension theorem**. If `dim X ≤ n + 1`,
  `A ⊆ X` is closed and `Ȟⁿ⁺¹(X, A; ℤ) = 0`, then every map `A → Sⁿ` extends to `X`, for `n ≥ 0`.
* `hasCoveringDimLE_iff_forall_extension_to_sphere`: if `dim X ≤ n + 1`, then `dim X ≤ n` if and
  only if every map from a closed subset of `X` to `Sⁿ` extends to `X`.
* `hasCoveringDimLE_iff_forall_subsingleton_cohomology`: **Alexandroff's theorem**. If
  `dim X ≤ n + 1`, then `dim X ≤ n` if and only if `Ȟⁿ⁺¹(X, A; ℤ) = 0` for all closed `A ⊆ X`; so
  the dimension of a finite-dimensional space is the largest degree in which the integral Čech
  cohomology of a closed pair does not vanish (`exists_nontrivial_cohomology_of_coveringDim_eq`).
* `coveringDim_prod_euclideanSpace`: `dim (X × ℝᵈ) = dim X + d` for metrizable `X`
  (K. Morita, *On the dimension of product spaces*, Amer. J. Math. 75 (1953)). The dimension of `X`
  may be infinite, and `-∞` for `X = ∅`.
* `hasCoveringDimLE_prod_euclideanSpace_iff`: `dim (X × ℝᵈ) ≤ n + d` if and only if `dim X ≤ n`.
-/

open Set Topology TopologicalSpace

namespace TopComb

universe u

variable {X : Type u} [TopologicalSpace X]

/-- **Hopf's extension theorem.** Let `X` be paracompact Hausdorff with `dim X ≤ n + 1` and `A ⊆ X`
closed. If `Ȟⁿ⁺¹(X, A; ℤ) = 0`, then every map from `A` to `Sⁿ` extends to `X`. -/
theorem HopfExtension.exists_extension_to_sphere [ParacompactSpace X] [T2Space X] {n : ℕ}
    (hdim : HasCoveringDimLE X (n + 1)) {A : Set X} (hA : IsClosed A)
    (h : Subsingleton (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} (n + 1)))
    (φ : C(A, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    ∃ F : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), ∀ a : A, F a = φ a := by
  match n with
  | 0 => exact exists_zeroSphere_extension hA h φ
  | 1 =>
    let e := TauCeti.EuclideanSpace.sphereHomeomorphCircle
    obtain ⟨F, hF⟩ := exists_circle_extension hA h
      ⟨fun a => e (φ a), e.continuous.comp φ.continuous⟩
    refine ⟨⟨fun x => e.symm (F x), e.symm.continuous.comp F.continuous⟩, fun a => ?_⟩
    change e.symm (F a) = φ a
    rw [hF a]
    exact e.symm_apply_apply _
  | n + 2 => exact exists_sphere_extension hdim hA h φ

/-- **Dimension and extension of maps into spheres.** Let `X` be paracompact Hausdorff with
`dim X ≤ n + 1`. Then `dim X ≤ n` if and only if every map from a closed subset of `X` to `Sⁿ`
extends to `X`. -/
theorem hasCoveringDimLE_iff_forall_extension_to_sphere [ParacompactSpace X] [T2Space X] {n : ℕ}
    (hdim : HasCoveringDimLE X (n + 1)) :
    HasCoveringDimLE X n ↔ ∀ A : Set X, IsClosed A →
      ∀ φ : C(A, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        ∃ F : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), ∀ a : A, F a = φ a := by
  refine ⟨fun hd A hA φ => ?_, HopfExtension.hasCoveringDimLE_of_forall_sphere_extension hdim⟩
  exact exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hd
    (isEuclideanNeighborhoodRetract_sphere _ (by simp)) (isConnBelow_sphere_of_finrank (by simp))
    hA φ

/-- **Alexandroff's theorem.** Let `X` be paracompact Hausdorff with `dim X ≤ n + 1`. Then
`dim X ≤ n` if and only if `Ȟⁿ⁺¹(X, A; ℤ) = 0` for all closed subsets `A` of `X`. -/
theorem hasCoveringDimLE_iff_forall_subsingleton_cohomology [ParacompactSpace X] [T2Space X]
    {n : ℕ} (hdim : HasCoveringDimLE X (n + 1)) :
    HasCoveringDimLE X n ↔ ∀ A : Set X, IsClosed A →
      Subsingleton (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} (n + 1)) := by
  refine ⟨fun hd A _ => ?_, fun h => ?_⟩
  · exact Cech.subsingleton_cohomology_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.mpr hd)
      A _ (Nat.lt_succ_self n)
  · exact (hasCoveringDimLE_iff_forall_extension_to_sphere hdim).2 fun A hA φ =>
      HopfExtension.exists_extension_to_sphere hdim hA (h A hA) φ

/-- **The dimension is detected by integral Čech cohomology.** A nonempty paracompact Hausdorff
space of dimension `n` has a closed subset `A` with `Ȟⁿ(X, A; ℤ) ≠ 0`. -/
theorem exists_nontrivial_cohomology_of_coveringDim_eq [ParacompactSpace X] [T2Space X] {n : ℕ}
    (hd : coveringDim X = n) : ∃ A : Set X, IsClosed A ∧
      Nontrivial (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} n) := by
  have hle : HasCoveringDimLE X n := coveringDim_le_iff.1 hd.le
  cases n with
  | zero =>
    have hne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [coveringDim_of_isEmpty X] at hd
      exact WithBot.bot_ne_coe hd
    obtain ⟨x, hx⟩ := Cech.exists_reduction_ne_zero (X := X) 2
    exact ⟨∅, isClosed_empty, x, 0, fun h0 => hx (by rw [h0, map_zero])⟩
  | succ n =>
    by_contra! h
    have h1 := (hasCoveringDimLE_iff_forall_subsingleton_cohomology hle).2 h
    have h2 := coveringDim_le_iff.2 h1
    rw [hd] at h2
    have : n + 1 ≤ n := by exact_mod_cast h2
    omega

/-- **Morita's product formula**: `dim (X × ℝᵈ) = dim X + d` for metrizable `X`. -/
theorem coveringDim_prod_euclideanSpace [MetrizableSpace X] (d : ℕ) :
    coveringDim (X × EuclideanSpace ℝ (Fin d)) = coveringDim X + d := by
  by_cases h : ∃ n : ℕ, HasCoveringDimLE X n
  · classical
    have hn := Nat.find_spec h
    rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0] at hn
      exact coveringDim_prod_euclidean_eq_of_dim_le_one (hn.mono zero_le_one) d
    · obtain ⟨n, hn'⟩ : ∃ n, Nat.find h = n + 1 := ⟨_, (Nat.sub_add_cancel h0).symm⟩
      have h1 : ¬ HasCoveringDimLE X n := Nat.find_min h (by omega)
      rw [hn'] at hn
      rw [hasCoveringDimLE_iff_forall_subsingleton_cohomology hn] at h1
      push Not at h1
      obtain ⟨A, hA, h2⟩ := h1
      exact coveringDim_prod_euclidean_eq_of_nontrivial_cohomology hn hA h2 d
  · refine coveringDim_prod_euclidean_eq_of_top (coveringDim_eq_top_iff.2 ?_) d
    rwa [hasFiniteCoveringDim_iff]

/-- `dim (X × ℝᵈ) ≤ n + d` if and only if `dim X ≤ n`, for metrizable `X`. -/
theorem hasCoveringDimLE_prod_euclideanSpace_iff [MetrizableSpace X] {n d : ℕ} :
    HasCoveringDimLE (X × EuclideanSpace ℝ (Fin d)) (n + d) ↔ HasCoveringDimLE X n := by
  rw [← coveringDim_le_iff, ← coveringDim_le_iff, coveringDim_prod_euclideanSpace, Nat.cast_add]
  refine ⟨fun h => ?_, fun h => add_le_add_left h _⟩
  generalize coveringDim X = c at h ⊢
  induction c using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have h1 : a + d ≤ n + d := by exact_mod_cast h
    exact_mod_cast (ENat.add_le_add_iff_right (ENat.natCast_ne_top d)).1 h1

end TopComb
