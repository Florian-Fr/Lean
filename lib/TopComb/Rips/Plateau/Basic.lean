module

public import TopComb.AlexandrovSpaces.Spheres
public import TopComb.Index.QuotientJoinFree
public import TopComb.MetricThickening.CriticalSphere.SimplexModuli
public import TopComb.MetricThickening.IsometricAction
public import TopComb.Rips.Critical.SimplexLower
public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Inscribed regular simplices, their join with the sphere, and the first plateau

The spaces of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of
Spheres*, arXiv:2612.10355, with their antipodal actions of `ℤˣ = {1, -1}`. For `m ≥ 1`, with
`E = SphereAmbient m = ℝ^{m+1}` and the unit sphere `AngSphere E` in the geodesic metric:

* `SphereThickening m r` is the Vietoris–Rips metric thickening `VR^m(S^m; r)` (Definition 2.1): the
  finitely supported probability measures whose support has geodesic diameter at most `r`, with
  the 1-Wasserstein metric. The critical scale `ζ_m = arccos (-1/(m+1))` is `Rips.simplexAngle m`.
* `SimplexSpace m` is the space `F_m` of regular `(m+1)`-simplices inscribed in `S^m`. A simplex is
  represented by the uniform measure on its vertices; these are the measures of `VR^m(S^m; ζ_m)`
  with barycenter zero (`CriticalSphere.zeroMeanLaws`). The involution is `P ↦ -P`.
  `simplexSpaceEquiv` is the bijection with the vertex sets, that is, with the sets of `m + 2` unit
  vectors with pairwise scalar products `-1/(m+1)` (`mem_regularVertexSets_iff`); it takes the
  involution to `P ↦ -P` (`coe_simplexSpaceEquiv_smul`), and all weights are `1/(m+2)`
  (`weights_simplexSpace`). `CriticalSphere.RegularFrame.simplexModuliHomeomorph m` is the
  homeomorphism `SO(m+1)/A_{m+2} ≃ₜ F_m`.
* `SimplexJoin m` is the join `J_m = S^m ∗ F_m` with the diagonal involution. The class
  `QuotientJoin.mk (x, P, t)` is the point `[x, P, 1 - t]` of the paper: `t = 1` gives the end
  `S^m`, `t = 0` the end `F_m`.
* `radonNumber m` is the Hurwitz–Radon number `R_m = ρ(2^⌊log₂(m+1)⌋)`, which is `8u + 2^v` if
  `⌊log₂(m+1)⌋ = 4u + v` with `0 ≤ v ≤ 3` (`radonNumber_eq`).

All three spaces have continuous actions of `ℤˣ`. The actions on `F_m` and `J_m` are free for
`m ≥ 1`, and so is the action on `VR^m(S^m; r)` for `r < π` (`isCancelSMul_sphereThickening`).
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Real Set
open scoped RealInnerProductSpace

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The antipodal action on the sphere and on measures -/

/-- The antipodal action on a unit sphere is free. -/
instance : IsCancelSMul ℤˣ (AngSphere E) :=
  Z2.isCancelSMul_of_ne fun x h => by
    have hd := AngSphere.dist_neg_right x x
    rw [← neg_one_units_smul, h, dist_self, sub_zero] at hd
    exact pi_pos.ne hd

/-- The barycenter is odd. -/
theorem sphereMean_smul (g : ℤˣ) (μ : FiniteProbability (AngSphere E)) :
    sphereMean (g • μ) = g • sphereMean μ := by
  rw [sphereMean, FiniteProbability.weights_smul, Finsupp.sum_mapDomain_index
    (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), sphereMean, Finsupp.sum, Finsupp.sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [coe_units_smul, smul_comm]

theorem sphereMean_neg_one_smul (μ : FiniteProbability (AngSphere E)) :
    sphereMean ((-1 : ℤˣ) • μ) = -sphereMean μ := by
  rw [sphereMean_smul, Units.neg_smul, one_smul]

/-- The antipodal action on the space of uniform measures of inscribed regular simplices, the
restriction of the action on the critical thickening. -/
instance : MulAction ℤˣ (zeroMeanLaws E) where
  smul g μ := ⟨g • μ.1, by
    have h : sphereMean μ.1.1 = 0 := μ.2
    change sphereMean (g • μ.1.1) = 0
    rw [sphereMean_smul, h, smul_zero]⟩
  one_smul μ := Subtype.ext (one_smul ℤˣ μ.1)
  mul_smul g h μ := Subtype.ext (mul_smul g h μ.1)

@[simp] theorem coe_smul_zeroMeanLaws (g : ℤˣ) (μ : zeroMeanLaws E) :
    ((g • μ : zeroMeanLaws E) : CriticalThickening E) = g • (μ : CriticalThickening E) := rfl

instance : IsIsometricSMul ℤˣ (zeroMeanLaws E) :=
  ⟨fun g => Isometry.of_dist_eq fun μ ν => dist_smul g μ.1 ν.1⟩

theorem support_smul_zeroMeanLaws [DecidableEq (AngSphere E)] (g : ℤˣ) (μ : zeroMeanLaws E) :
    (g • μ).1.1.weights.support = μ.1.1.weights.support.image (g • ·) :=
  FiniteProbability.support_smul g μ.1.1

/-! ### Regular simplices -/

/-- The vertex set of an inscribed regular simplex is a face of the Vietoris–Rips complex at the
critical scale. -/
theorem IsRegularSphereSimplex.mem_vietorisRipsLe {s : Finset (AngSphere E)}
    (hs : IsRegularSphereSimplex s) :
    s ∈ vietorisRipsLe (AngSphere E) (regularSimplexAngle E) := by
  refine ⟨Finset.card_pos.mp (by rw [hs.1]; omega), fun x hx y hy => ?_⟩
  by_cases h : x = y
  · rw [h, dist_self]
    exact arccos_nonneg _
  · rw [AngSphere.dist_eq_arccos, hs.2 x hx y hy h, regularSimplexAngle]

variable [FiniteDimensional ℝ E]

/-- In dimension at least two, an inscribed regular simplex is not mapped to itself by the
antipodal map. -/
theorem isCancelSMul_zeroMeanLaws (hE : 2 ≤ Module.finrank ℝ E) :
    IsCancelSMul ℤˣ (zeroMeanLaws E) :=
  Z2.isCancelSMul_of_ne fun μ h => by
    classical
    have hr := isRegularSphereSimplex_of_mem_zeroMeanLaws (by omega) μ.2
    obtain ⟨x, hx⟩ := μ.1.1.support_nonempty
    have hx' : -x ∈ μ.1.1.weights.support := by
      rw [← h, support_smul_zeroMeanLaws]
      exact Finset.mem_image.mpr ⟨x, hx, neg_one_units_smul x⟩
    have hne : x ≠ -x := fun he => Z2.neg_one_smul_ne x ((neg_one_units_smul x).trans he.symm)
    have hi := hr.2 x hx _ hx' hne
    rw [AngSphere.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq, x.coe_norm] at hi
    have hd : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
    have h2 := (eq_div_iff (by linarith : (Module.finrank ℝ E : ℝ) ≠ 0)).mp hi
    linarith

/-- An inscribed regular simplex is the same as its uniform measure: the support is a bijection from
`zeroMeanLaws E` to the vertex sets of inscribed regular simplices. -/
def zeroMeanLawsEquiv (hE : 0 < Module.finrank ℝ E) :
    zeroMeanLaws E ≃ {s : Finset (AngSphere E) // IsRegularSphereSimplex s} where
  toFun μ := ⟨μ.1.1.weights.support, isRegularSphereSimplex_of_mem_zeroMeanLaws hE μ.2⟩
  invFun s := regularUniformLawOfFace hE s.1 s.2.mem_vietorisRipsLe s.2
  left_inv μ := by
    have hr := isRegularSphereSimplex_of_mem_zeroMeanLaws hE μ.2
    have hm : sphereMean μ.1.1 = 0 := μ.2
    refine Subtype.ext (Subtype.ext (FiniteProbability.ext (Finsupp.ext fun x => ?_)))
    rw [weights_regularUniformLawOfFace]
    split_ifs with hx
    · rw [weights_of_regular_support hE hr μ.1.1 le_rfl hx, hm, inner_zero_right, mul_zero,
        add_zero, hr.1, one_div]
      push_cast
      rfl
    · exact (Finsupp.notMem_support_iff.mp hx).symm
  right_inv s := Subtype.ext (support_regularUniformLawOfFace hE s.1 s.2.mem_vietorisRipsLe s.2)

@[simp] theorem coe_zeroMeanLawsEquiv (hE : 0 < Module.finrank ℝ E) (μ : zeroMeanLaws E) :
    (zeroMeanLawsEquiv hE μ : Finset (AngSphere E)) = μ.1.1.weights.support := rfl

end TopComb.CriticalSphere

namespace TopComb.Rips.Plateau

open TopComb.CriticalSphere

/-! ### The spaces of the paper -/

/-- The Vietoris–Rips metric thickening `VR^m(S^m; r)` of the unit sphere in `ℝ^{m+1}` with the
geodesic metric (Definition 2.1 of arXiv:2612.10355). -/
abbrev SphereThickening (m : ℕ) (r : ℝ) := MetricThickening (AngSphere (SphereAmbient m)) r

/-- The space `F_m` of regular `(m+1)`-simplices inscribed in `S^m`, represented by the uniform
measures on their vertices, with the involution `P ↦ -P`. -/
abbrev SimplexSpace (m : ℕ) := ↥(zeroMeanLaws (SphereAmbient m))

/-- The join `J_m = S^m ∗ F_m` with the diagonal involution. -/
abbrev SimplexJoin (m : ℕ) := QuotientJoin (AngSphere (SphereAmbient m)) (SimplexSpace m)

/-- The Hurwitz–Radon number `R_m = ρ(2^⌊log₂(m+1)⌋)`. -/
def radonNumber (m : ℕ) : ℕ := TauCeti.radonHurwitz (2 ^ Nat.log 2 (m + 1))

/-- `R_m = 8u + 2^v` if `⌊log₂(m+1)⌋ = 4u + v` with `0 ≤ v ≤ 3`. -/
theorem radonNumber_eq {m u v : ℕ} (hv : v < 4) (h : Nat.log 2 (m + 1) = 4 * u + v) :
    radonNumber m = 8 * u + 2 ^ v := by
  have := Fact.mk Nat.prime_two
  rw [radonNumber, TauCeti.radonHurwitz_of_ne_zero (by positivity), Nat.padicValNat_def,
    Nat.multiplicity_prime_pow, h, TauCeti.radonHurwitzOfVal_four_mul_add u hv]

theorem radonNumber_pos (m : ℕ) : 0 < radonNumber m := by
  rw [radonNumber_eq (Nat.mod_lt _ (by norm_num)) (Nat.div_add_mod _ 4).symm]
  positivity

theorem finrank_sphereAmbient (m : ℕ) : Module.finrank ℝ (SphereAmbient m) = m + 1 := by simp

/-- The critical scale `ζ_m = arccos (-1/(m+1))` in the two notations of the library. -/
theorem regularSimplexAngle_eq (m : ℕ) :
    regularSimplexAngle (SphereAmbient m) = simplexAngle m := by
  rw [regularSimplexAngle, simplexAngle, finrank_sphereAmbient]
  push_cast
  rfl

/-- The critical thickening of `CriticalSphere` is `VR^m(S^m; ζ_m)`. -/
def criticalThickeningIsometry (m : ℕ) :
    CriticalThickening (SphereAmbient m) ≃ᵢ SphereThickening m (simplexAngle m) where
  toFun μ := ⟨μ.1, fun x hx y hy => (μ.2.2 x hx y hy).trans_eq (regularSimplexAngle_eq m)⟩
  invFun μ := ⟨μ.toFiniteProbability, μ.support_nonempty,
    fun x hx y hy => (μ.dist_le x hx y hy).trans_eq (regularSimplexAngle_eq m).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

@[simp] theorem criticalThickeningIsometry_smul (m : ℕ) (g : ℤˣ)
    (μ : CriticalThickening (SphereAmbient m)) :
    criticalThickeningIsometry m (g • μ) = g • criticalThickeningIsometry m μ :=
  MetricThickening.toFiniteProbability_injective <|
    show (g • μ).1 = (g • criticalThickeningIsometry m μ).toFiniteProbability by
      rw [MetricThickening.toFiniteProbability_smul]
      exact ComplexThickening.coe_smul g μ

@[simp] theorem toFiniteProbability_criticalThickeningIsometry (m : ℕ)
    (μ : CriticalThickening (SphereAmbient m)) :
    (criticalThickeningIsometry m μ).toFiniteProbability = μ.1 := rfl

/-! ### Vertex sets -/

/-- The vertex sets of the regular `(m+1)`-simplices inscribed in `S^m`. -/
abbrev RegularVertexSets (m : ℕ) :=
  {s : Finset (AngSphere (SphereAmbient m)) // IsRegularSphereSimplex s}

theorem mem_regularVertexSets_iff {m : ℕ} {s : Finset (AngSphere (SphereAmbient m))} :
    IsRegularSphereSimplex s ↔ s.card = m + 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      ⟪(x : SphereAmbient m), (y : SphereAmbient m)⟫ = -1 / ((m : ℝ) + 1) := by
  rw [IsRegularSphereSimplex, finrank_sphereAmbient]
  push_cast
  rfl

/-- The points of `F_m` are the vertex sets of the inscribed regular simplices. -/
def simplexSpaceEquiv (m : ℕ) : SimplexSpace m ≃ RegularVertexSets m :=
  zeroMeanLawsEquiv (by simp)

@[simp] theorem coe_simplexSpaceEquiv {m : ℕ} (P : SimplexSpace m) :
    (simplexSpaceEquiv m P : Finset (AngSphere (SphereAmbient m))) = P.1.1.weights.support := rfl

/-- The involution of `F_m` is `P ↦ -P`. -/
theorem coe_simplexSpaceEquiv_smul {m : ℕ} [DecidableEq (AngSphere (SphereAmbient m))]
    (P : SimplexSpace m) :
    (simplexSpaceEquiv m ((-1 : ℤˣ) • P) : Finset (AngSphere (SphereAmbient m))) =
      (simplexSpaceEquiv m P : Finset (AngSphere (SphereAmbient m))).image (fun x => -x) := by
  rw [coe_simplexSpaceEquiv, support_smul_zeroMeanLaws, coe_simplexSpaceEquiv]
  exact Finset.image_congr fun x _ => neg_one_units_smul x

theorem isRegularSphereSimplex_support {m : ℕ} (P : SimplexSpace m) :
    IsRegularSphereSimplex P.1.1.weights.support := (simplexSpaceEquiv m P).2

/-- The vertices of an inscribed regular simplex have weight `1/(m+2)`. -/
theorem weights_simplexSpace {m : ℕ} (P : SimplexSpace m) {x : AngSphere (SphereAmbient m)}
    (hx : x ∈ P.1.1.weights.support) : P.1.1.weights x = 1 / ((m : ℝ) + 2) := by
  have hm : sphereMean P.1.1 = 0 := P.2
  rw [weights_of_regular_support (by simp) (isRegularSphereSimplex_support P) P.1.1 le_rfl hx, hm,
    inner_zero_right, mul_zero, add_zero, finrank_sphereAmbient]
  push_cast
  ring

/-! ### Topology and freeness -/

instance (m : ℕ) : Nonempty (AngSphere (SphereAmbient m)) := ⟨referenceSimplexVertex m 0⟩

instance (m : ℕ) : Nonempty (SimplexSpace m) := ⟨referenceUniformLaw m⟩

instance (m : ℕ) : CompactSpace (SimplexSpace m) :=
  isCompact_iff_compactSpace.mp (isCompact_zeroMeanLaws (by simp))

instance (m : ℕ) : Nonempty (SimplexJoin m) :=
  ⟨QuotientJoin.mk (Classical.arbitrary _, Classical.arbitrary _, 0)⟩

/-- The involution `P ↦ -P` of `F_m` has no fixed points for `m ≥ 1`. -/
instance (m : ℕ) [NeZero m] : IsCancelSMul ℤˣ (SimplexSpace m) :=
  isCancelSMul_zeroMeanLaws (by have := NeZero.pos m; simp; omega)

theorem isCancelSMul_simplexSpace {m : ℕ} (hm : 1 ≤ m) : IsCancelSMul ℤˣ (SimplexSpace m) := by
  have : NeZero m := ⟨by omega⟩
  infer_instance

/-- The diagonal involution of `J_m` has no fixed points for `m ≥ 1`. -/
theorem isCancelSMul_simplexJoin {m : ℕ} (hm : 1 ≤ m) : IsCancelSMul ℤˣ (SimplexJoin m) := by
  have := isCancelSMul_simplexSpace hm
  infer_instance

/-- The antipodal involution of `VR^m(S^m; r)` has no fixed points for `r < π`. -/
theorem isCancelSMul_sphereThickening (m : ℕ) {r : ℝ} (hr : r < π) :
    IsCancelSMul ℤˣ (SphereThickening m r) :=
  MetricThickening.isCancelSMul_intUnits fun x => by
    rwa [neg_one_units_smul, AngSphere.dist_neg_right, dist_self, sub_zero]

end TopComb.Rips.Plateau
