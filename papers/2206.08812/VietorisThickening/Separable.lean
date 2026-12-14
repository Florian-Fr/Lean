module

public import VietorisThickening.OpenCover
public import TopComb.MetricThickening.FewAtoms

@[expose] public section

/-!
# Separability: Lemma 5.2 of arXiv:2206.08812

If `X` is separable, so is the space of finite probability laws on `X` with the 1-Wasserstein
metric (`separableSpace_finiteProbability`, an instance scoped to `VietorisThickening`), hence so
is every Vietoris thickening `𝒱^m(𝒰)` (`lemma_5_2`). The laws with `m` atoms are the image of
`X^m × Δ^{m−1}` under `(y, w) ↦ ∑ wᵢ δ_{yᵢ}`, which is continuous (`continuous_simplexLawOn`), so
the space of laws is a countable union of continuous images of separable spaces.
-/

noncomputable section

open Set Metric TopComb TopComb.FiniteProbability

namespace VietorisThickening

variable {X : Type*} [MetricSpace X]

namespace FiniteProbability

/-- Moving the weights: `W₁(∑ wᵢ δ_{yᵢ}, ∑ w'ᵢ δ_{yᵢ}) ≤ D ∑ |wᵢ − w'ᵢ|` when the points `yᵢ` are
pairwise at distance at most `D`. -/
theorem dist_simplexLaw_weights_le {m : ℕ} (y : Fin m → X) (w w' : Fin m → ℝ)
    (hw : w ∈ simplexWeights m) (hw' : w' ∈ simplexWeights m) {D : ℝ}
    (hD : ∀ i j, dist (y i) (y j) ≤ D) (hD0 : 0 ≤ D) :
    dist (simplexLaw y w hw) (simplexLaw y w' hw') ≤ D * ∑ i, |w i - w' i| := by
  classical
  set s : Finset X := Finset.univ.image y
  have hsub (v : Fin m → ℝ) (hv : v ∈ simplexWeights m) :
      (simplexLaw y v hv).weights.support ⊆ s := fun x hx => by
    obtain ⟨i, rfl⟩ := support_simplexLaw_subset y v hv hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hDs : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ D := fun a ha b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    exact hD i j
  refine (FiniteProbability.wasserstein1_le_mul_sum_abs _ _ hDs (hsub w hw) (hsub w' hw')).trans
    (mul_le_mul_of_nonneg_left ?_ hD0)
  have h := sum_abs_mapDomain_le y (w - w') s
  simp only [Pi.sub_apply] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weights_simplexLaw, weights_simplexLaw, ← Finsupp.sub_apply, ← Finsupp.mapDomain_sub]
  congr 3
  ext i
  simp

/-- The law `∑ wᵢ δ_{yᵢ}` as a function on `X^m × Δ^{m−1}`. -/
def simplexLawOn (m : ℕ) (q : (Fin m → X) × simplexWeights m) : FiniteProbability X :=
  simplexLaw q.1 q.2.1 q.2.2

theorem continuous_simplexLawOn (m : ℕ) : Continuous (simplexLawOn (X := X) m) := by
  rw [Metric.continuous_iff]
  rintro ⟨y, w⟩ ε hε
  set D := ∑ i, ∑ j, dist (y i) (y j)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => dist_nonneg
  have hD : ∀ i j, dist (y i) (y j) ≤ D := fun i j =>
    (Finset.single_le_sum (f := fun j => dist (y i) (y j)) (fun _ _ => dist_nonneg)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, dist (y i) (y j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ i))
  set δ := ε / (D * m + 2)
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, ?_⟩
  rintro ⟨y', w'⟩ hdist
  have hy : ∀ i, dist (y' i) (y i) < δ := fun i =>
    (dist_le_pi_dist y' y i).trans_lt ((le_max_left _ _).trans_lt hdist)
  have hw : ∀ i, |w'.1 i - w.1 i| < δ := fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist w'.1 w.1 i).trans_lt ((le_max_right _ _).trans_lt hdist)
  -- move the weights, then the atoms
  have h1 := dist_simplexLaw_weights_le y w'.1 w.1 w'.2 w.2 hD hD0
  have h2 := dist_simplexLaw_points_le y' y w'.1 w'.2
  have hsum : ∑ i, |w'.1 i - w.1 i| ≤ m * δ := by
    calc ∑ i, |w'.1 i - w.1 i| ≤ ∑ _i : Fin m, δ := Finset.sum_le_sum fun i _ => (hw i).le
      _ = m * δ := by simp
  have hpts : ∑ i, w'.1 i * dist (y' i) (y i) ≤ δ := by
    calc ∑ i, w'.1 i * dist (y' i) (y i) ≤ ∑ i, w'.1 i * δ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i).le (w'.2.1 i)
      _ = δ := by rw [← Finset.sum_mul, w'.2.2, one_mul]
  change dist (simplexLaw y' w'.1 w'.2) (simplexLaw y w.1 w.2) < ε
  calc dist (simplexLaw y' w'.1 w'.2) (simplexLaw y w.1 w.2)
      ≤ dist (simplexLaw y' w'.1 w'.2) (simplexLaw y w'.1 w'.2) +
          dist (simplexLaw y w'.1 w'.2) (simplexLaw y w.1 w.2) := dist_triangle _ _ _
    _ ≤ δ + D * (m * δ) := add_le_add (h2.trans hpts) (h1.trans
          (mul_le_mul_of_nonneg_left hsum hD0))
    _ = (D * m + 1) * δ := by ring
    _ < (D * m + 2) * δ := by nlinarith
    _ = ε := by
      rw [show δ = ε / (D * m + 2) from rfl]
      have : (0 : ℝ) < D * m + 2 := by positivity
      field_simp

omit [MetricSpace X] in
/-- Every finite law is `∑ wᵢ δ_{yᵢ}` for an enumeration `y` of its support. -/
theorem exists_eq_simplexLawOn (μ : FiniteProbability X) :
    ∃ m, ∃ q, simplexLawOn m q = μ := by
  classical
  set s := μ.weights.support
  let e := s.equivFin
  let y : Fin s.card → X := fun i => (e.symm i : X)
  have hy : Function.Injective y := fun i j h => e.symm.injective (Subtype.ext h)
  let w : Fin s.card → ℝ := fun i => μ.weights (y i)
  have hw : w ∈ simplexWeights s.card := by
    refine ⟨fun i => μ.nonneg _, ?_⟩
    have : ∑ i, w i = ∑ x : s, μ.weights x := Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [this, Finset.sum_coe_sort s (fun x => μ.weights x)]
    exact sum_weights μ
  refine ⟨s.card, (y, ⟨w, hw⟩), FiniteProbability.ext ?_⟩
  ext x
  change ((Finsupp.equivFunOnFinite.symm w).mapDomain y) x = μ.weights x
  by_cases hx : x ∈ s
  · obtain ⟨i, hi⟩ : ∃ i, y i = x := ⟨e ⟨x, hx⟩, by simp [y]⟩
    rw [← hi, Finsupp.mapDomain_apply_of_injective hy]
    simp [w]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => hx (hi ▸ (e.symm i).2)]
    exact (Finsupp.notMem_support_iff.mp hx).symm

end FiniteProbability

open FiniteProbability

/-- The space of finite probability laws on a separable metric space is separable. -/
scoped instance separableSpace_finiteProbability [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace (FiniteProbability X) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have : (univ : Set (FiniteProbability X)) = ⋃ m, range (simplexLawOn (X := X) m) :=
    (eq_univ_of_forall fun μ => by
      obtain ⟨m, q, hq⟩ := exists_eq_simplexLawOn μ
      exact mem_iUnion.mpr ⟨m, q, hq⟩).symm
  rw [this]
  exact TopologicalSpace.IsSeparable.iUnion fun m =>
    TopologicalSpace.isSeparable_range (continuous_simplexLawOn (X := X) m)

variable {ι : Type*}

/-- **Lemma 5.2.** If `X` is separable, so is the Vietoris thickening `𝒱^m(𝒰)`. -/
theorem lemma_5_2 [TopologicalSpace.SeparableSpace X] (U : ι → Set X) (hU : ⋃ i, U i = univ) :
    TopologicalSpace.SeparableSpace (Thickening U hU) :=
  inferInstance

end VietorisThickening
