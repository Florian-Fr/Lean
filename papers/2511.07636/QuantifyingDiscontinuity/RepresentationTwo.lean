module

public import QuantifyingDiscontinuity.ThickeningAction
public import QuantifyingDiscontinuity.DeletedPair

@[expose] public section

/-!
# Exact-scale maps for the two-fold sum-zero representation

The transposition acts antipodally on `W₂^{⊕d}`. An orthonormal basis therefore identifies its
angular sphere equivariantly with a geodesic sphere. The deleted square of the `(d+1)`-simplex
maps oddly to `S^d`, and the critical-scale sphere map gives the upper bound in Lemma 4.8 of
arXiv:2511.07636. In dimension one the antipodally symmetric two-point law is fixed.
-/

noncomputable section

open Set TopComb TopComb.Discontinuity TopComb.Examples
open scoped BigOperators

namespace QuantifyingDiscontinuity

/-- Orthonormal coordinates on the two-fold sum-zero representation. -/
def SumZero.twoCoordinates (d : ℕ) : SumZero 2 d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ (SumZero 2 d)).reindex
    (finCongr (by simpa using finrank_SumZero (r := 2) (d := d) (by decide)))).repr

@[simp] theorem SumZero.isometry_swap {d : ℕ} (v : SumZero 2 d) :
    SumZero.isometry (Equiv.swap 0 1) v = -v := by
  apply Subtype.ext
  ext ij
  rcases ij with ⟨i, j⟩
  have h : (v : EuclideanSpace ℝ (Fin 2 × Fin d)) (0, j) + v.1 (1, j) = 0 := by
    simpa only [Fin.sum_univ_two] using mem_SumZero_iff.mp v.2 j
  fin_cases i
  · change v.1 (1, j) = -v.1 (0, j)
    linarith
  · change v.1 (0, j) = -v.1 (1, j)
    linarith

@[simp] theorem angularPerm_swap {d : ℕ} (x : AngSphere (SumZero 2 d)) :
    AngSphere.map (SumZero.isometry (Equiv.swap 0 1)).toLinearIsometry x = -x :=
  AngSphere.ext (SumZero.isometry_swap (x : SumZero 2 d))

theorem thickeningPerm_swap {d : ℕ} {ρ : ℝ}
    (μ : MetricThickening (AngSphere (SumZero 2 d)) ρ) :
    thickeningPerm (Equiv.swap 0 1) μ = MetricThickening.map
      (fun x : AngSphere (SumZero 2 d) => -x)
      (fun x y => (AngSphere.dist_neg_neg x y).le) μ := by
  apply MetricThickening.ext
  simp only [thickeningPerm, MetricThickening.weights_map]
  congr 1
  funext x
  exact angularPerm_swap x

/-- The geodesic `n`-sphere as the angular sphere of `W₂^{⊕(n+1)}`. -/
def SumZero.twoSphereIsometry (n : ℕ) : Rips.GeoSphere n ≃ᵢ AngSphere (SumZero 2 (n + 1)) :=
  (AngSphere.geoSphereIsometry n).trans (AngSphere.mapEquiv (SumZero.twoCoordinates (n + 1)).symm)

@[simp] theorem SumZero.twoSphereIsometry_neg (n : ℕ) (x : Rips.GeoSphere n) :
    SumZero.twoSphereIsometry n (-x) = -SumZero.twoSphereIsometry n x := by
  apply AngSphere.ext
  exact (SumZero.twoCoordinates (n + 1)).symm.map_neg _

private theorem perm_two_cases (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have h : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  exact h π

private theorem equivariant_thickening_of_odd {N k d : ℕ} {ρ : ℝ}
    (g : X 2 N k → MetricThickening (AngSphere (SumZero 2 d)) ρ)
    (hg : ∀ x, g (deletedSwap x) = MetricThickening.map
      (fun z : AngSphere (SumZero 2 d) => -z)
      (fun z w => (AngSphere.dist_neg_neg z w).le) (g x)) :
    ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x) := by
  intro π x
  rcases perm_two_cases π with rfl | rfl
  · rw [thickeningPerm_one]
    rfl
  · change g (deletedSwap x) = thickeningPerm (Equiv.swap 0 1) (g x)
    rw [hg, thickeningPerm_swap]

/-- The difference of the first `d+1` barycentric coordinates of a deleted pair. -/
def simplexDifference (d : ℕ) (x : X 2 (d + 1) (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i => x.1 0 i.castSucc - x.1 1 i.castSucc)

theorem simplexDifference_ne_zero (d : ℕ) (x : X 2 (d + 1) (d + 1)) :
    simplexDifference d x ≠ 0 := by
  intro hzero
  have hcoords (i : Fin (d + 1)) : x.1 0 i.castSucc = x.1 1 i.castSucc :=
    sub_eq_zero.mp (congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) hzero)
  have hsum₀ := (x.2.1 0).1.2
  have hsum₁ := (x.2.1 1).1.2
  rw [Fin.sum_univ_castSucc] at hsum₀ hsum₁
  have hsum : ∑ i : Fin (d + 1), x.1 0 i.castSucc = ∑ i : Fin (d + 1), x.1 1 i.castSucc :=
    Finset.sum_congr rfl fun i _ => hcoords i
  apply deletedPair_ne x
  funext i
  exact Fin.lastCases (by linarith) hcoords i

theorem continuous_simplexDifference (d : ℕ) : Continuous (simplexDifference d) := by
  have hval : Continuous (fun x : X 2 (d + 1) (d + 1) => x.1) := continuous_subtype_val
  have h₀ : Continuous (fun x : X 2 (d + 1) (d + 1) => x.1 0) :=
    (continuous_apply (0 : Fin 2)).comp hval
  have h₁ : Continuous (fun x : X 2 (d + 1) (d + 1) => x.1 1) :=
    (continuous_apply (1 : Fin 2)).comp hval
  unfold simplexDifference
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => ((continuous_apply i.castSucc).comp h₀).sub
    ((continuous_apply i.castSucc).comp h₁)

theorem simplexDifference_swap (d : ℕ) (x : X 2 (d + 1) (d + 1)) :
    simplexDifference d (deletedSwap x) = -simplexDifference d x := by
  ext i
  simp [simplexDifference, sub_eq_add_neg, add_comm]

/-- Dropping the last simplex coordinate and normalizing the difference gives an odd map
from the deleted square of the `(d+1)`-simplex to `S^d`. -/
def simplexPairSphere (d : ℕ) : C(X 2 (d + 1) (d + 1), Sphere d) := by
  refine ⟨fun x => ⟨NormedSpace.normalize (simplexDifference d x), ?_⟩, ?_⟩
  · simpa using NormedSpace.norm_normalize (simplexDifference_ne_zero d x)
  · exact (((continuous_simplexDifference d).norm.inv₀
      (fun x => norm_ne_zero_iff.mpr (simplexDifference_ne_zero d x))).smul
        (continuous_simplexDifference d)).subtype_mk _

@[simp] theorem simplexPairSphere_swap (d : ℕ) (x : X 2 (d + 1) (d + 1)) :
    simplexPairSphere d (deletedSwap x) = -simplexPairSphere d x := by
  apply Subtype.ext
  change ‖simplexDifference d (deletedSwap x)‖⁻¹ • simplexDifference d (deletedSwap x) =
    -(‖simplexDifference d x‖⁻¹ • simplexDifference d x)
  rw [simplexDifference_swap, norm_neg, smul_neg]

private def antipodalPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : AngSphere E) : MetricThickening (AngSphere E) Real.pi where
  toFiniteProbability := ⟨{
    weights := Finsupp.single x (1 / 2) + Finsupp.single (-x) (1 / 2)
    nonneg := by
      classical
      intro y
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> norm_num
    total := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      norm_num }⟩
  dist_le := fun y _ z _ => AngSphere.dist_le_pi y z

private theorem antipodalPair_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : AngSphere E) : MetricThickening.map (fun y : AngSphere E => -y)
      (fun y z => (AngSphere.dist_neg_neg y z).le) (antipodalPair x) = antipodalPair x := by
  apply MetricThickening.ext
  change (Finsupp.single x (1 / 2 : ℝ) + Finsupp.single (-x) (1 / 2)).mapDomain
    (fun y : AngSphere E => -y) = _
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, neg_neg]
  exact add_comm _ _

private theorem exists_equivariant_thickening_two_one :
    ∃ g : C(X 2 2 2, MetricThickening (AngSphere (SumZero 2 1)) Real.pi),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x) := by
  let v : AngSphere (EuclideanSpace ℝ (Fin 1)) :=
    AngSphere.ofSphere ⟨EuclideanSpace.single 0 1, by simp⟩
  let w := AngSphere.mapEquiv (SumZero.twoCoordinates 1).symm v
  let μ := antipodalPair w
  refine ⟨ContinuousMap.const _ μ, equivariant_thickening_of_odd _ (fun x => ?_)⟩
  exact (antipodalPair_neg w).symm

private theorem exists_equivariant_thickening_two_succ (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : C(X 2 (n + 1 + 1) (n + 1 + 1),
        MetricThickening (AngSphere (SumZero 2 (n + 1))) (Rips.simplexAngle n)),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x) := by
  obtain ⟨u, hu⟩ := Rips.coindexGE_thickening n (Rips.simplexAngle_lt_pi hn)
    (Real.arccos_nonneg _) (Rips.coindex_simplexAngle hn)
  let e := SumZero.twoSphereIsometry n
  let T : C(MetricThickening (Rips.GeoSphere n) (Rips.simplexAngle n),
      MetricThickening (AngSphere (SumZero 2 (n + 1))) (Rips.simplexAngle n)) :=
    ⟨MetricThickening.map e (fun z w => (e.isometry.dist_eq z w).le),
      (MetricThickening.isometry_map e e.isometry).continuous⟩
  let g := (T.comp u).comp (simplexPairSphere (n + 1))
  refine ⟨g, equivariant_thickening_of_odd g (fun x => ?_)⟩
  change T (u (simplexPairSphere (n + 1) (deletedSwap x))) = _
  rw [simplexPairSphere_swap, hu]
  apply MetricThickening.ext
  change ((u (simplexPairSphere (n + 1) x)).weights.mapDomain
      (fun z : Rips.GeoSphere n => -z)).mapDomain e =
    ((u (simplexPairSphere (n + 1) x)).weights.mapDomain e).mapDomain
      (fun z : AngSphere (SumZero 2 (n + 1)) => -z)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext z
  exact SumZero.twoSphereIsometry_neg n z

/-- The upper bound in Lemma 4.8 of arXiv:2511.07636 for two factors: the critical scale
itself admits an equivariant map from the deleted square of the simplex. -/
theorem exists_equivariant_thickening_two {d : ℕ} (hd : 1 ≤ d) :
    ∃ g : C(X 2 (d + 1) (d + 1),
        MetricThickening (AngSphere (SumZero 2 d)) (Real.arccos (-1 / (d : ℝ)))),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x) := by
  rcases d with _ | d
  · omega
  rcases d with _ | n
  · have hangle : Real.arccos (-1 / ((1 : ℕ) : ℝ)) = Real.pi := by norm_num
    rw [hangle]
    exact exists_equivariant_thickening_two_one
  · have hangle : Real.arccos (-1 / ((n + 1 + 1 : ℕ) : ℝ)) =
        Rips.simplexAngle (n + 1) := by
      simp only [Rips.simplexAngle, Nat.cast_add, Nat.cast_one]
    rw [hangle]
    exact exists_equivariant_thickening_two_succ (n + 1) (by omega)

end QuantifyingDiscontinuity
