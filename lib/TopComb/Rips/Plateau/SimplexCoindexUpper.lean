module

public import TopComb.Adams.RealOddFamilies
public import TopComb.Rips.Plateau.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# The coindex of the space of inscribed regular simplices is at most `R_m - 1`

Let `F_m ≅ SO(m+1)/A_{m+2}` be the space of regular `(m+1)`-simplices inscribed in `S^m`, with the
involution `P ↦ -P`, and `R_m = ρ(2^⌊log₂(m+1)⌋)`, for `m ≥ 1`.

* `exists_rotation_lift`: every odd map `f : Sⁿ → F_m`, `n ≥ 2`, has the form `f(x) = g(x) P₀` with
  a continuous map `g : Sⁿ → SO(m+1)` such that `g(-x) = g(x) h` for a rotation `h ≠ 1`, `h² = 1`;
* `exists_two_pow_dvd_of_coindexGE_simplexSpace`: then `2^{Φ(n)}` divides an integer `d` with
  `0 < d ≤ m + 1`, the dimension of the eigenspace of `h` for `-1`;
* `not_coindexGE_simplexSpace`: there is no odd map `S^{R_m} → F_m`, the upper bound in Theorem 3.1
  of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*,
  arXiv:2612.10355, for all `m ≥ 1`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Topology
open TauCeti (adamsCliffordExp)

namespace TopComb.Rips.Plateau

open Examples CriticalSphere CriticalSphere.RegularFrame

variable {m : ℕ}

/-- Rotations commute with the antipodal map of the sphere. -/
theorem rotatePoint_units_smul (g : Rotation m) (u : ℤˣ) (x : AngSphere (SphereAmbient m)) :
    rotatePoint g (u • x) = u • rotatePoint g x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [neg_one_units_smul, neg_one_units_smul]
    exact AngSphere.ext (map_neg (Matrix.toEuclideanLin g.1) (x : SphereAmbient m))

/-- The rotations act on `F_m` by maps which commute with the involution. -/
theorem rotateLaw_units_smul (g : Rotation m) (u : ℤˣ) (P : SimplexSpace m) :
    rotateLaw g (u • P) = u • rotateLaw g P := by
  classical
  apply zeroMean_eq_of_support_eq
  rw [support_rotateLaw, support_smul_zeroMeanLaws, support_smul_zeroMeanLaws, support_rotateLaw,
    Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun x _ => rotatePoint_units_smul g u x

theorem finite_simplexRotationGroup (m : ℕ) : (simplexRotationGroup m : Set (Rotation m)).Finite :=
  Set.finite_range (alternatingRotation m)

/-- The orbit map `g ↦ g P₀` from `SO(m+1)` to `F_m` is a covering map. -/
theorem isCoveringMap_rotateLaw (m : ℕ) :
    IsCoveringMap fun g : Rotation m => rotateLaw g (referenceUniformLaw m) :=
  ((simplexRotationGroup m).isQuotientCoveringMap
    (finite_simplexRotationGroup m).isDiscrete).isCoveringMap.homeomorph_comp
      (simplexModuliHomeomorph m)

/-- **The lift to the rotation group.** An odd map `f : Sⁿ → F_m`, `n ≥ 2`, is `x ↦ g(x) P₀` for a
continuous map `g : Sⁿ → SO(m+1)` with `g(-x) = g(x) h`, where `h ≠ 1` and `h² = 1`. -/
theorem exists_rotation_lift (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n) {f : C(Sphere n, SimplexSpace m)}
    (hf : ∀ x, f (-x) = (-1 : ℤˣ) • f x) :
    ∃ (g : C(Sphere n, Rotation m)) (h : Rotation m), h ≠ 1 ∧ h * h = 1 ∧
      (∀ x, rotateLaw (g x) (referenceUniformLaw m) = f x) ∧ ∀ x, g (-x) = g x * h := by
  have hE : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (Sphere n) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) (Sphere n)
  have : SimplyConnectedSpace (Sphere n) := TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  have := isCancelSMul_simplexSpace hm
  obtain ⟨x₀⟩ : Nonempty (Sphere n) := inferInstance
  obtain ⟨g₀, hg₀⟩ := rotateLaw_reference_surjective m (f x₀)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := (isCoveringMap_rotateLaw m).existsUnique_continuousMap_lifts f x₀ g₀ hg₀
  have hgf (x) : rotateLaw (g x) (referenceUniformLaw m) = f x := congrFun hg x
  let T : Set (Rotation m) :=
    {k | rotateLaw k (referenceUniformLaw m) = (-1 : ℤˣ) • referenceUniformLaw m}
  have hT : T.Finite := by
    rcases T.eq_empty_or_nonempty with h0 | ⟨k₀, hk₀⟩
    · rw [h0]; exact Set.finite_empty
    · refine ((finite_simplexRotationGroup m).image (k₀ * ·)).subset fun k hk => ?_
      exact ⟨k₀⁻¹ * k, (rotationOrbit_eq_iff k₀ k).mp (hk₀.trans hk.symm), mul_inv_cancel_left _ _⟩
  let q : Sphere n → Rotation m := fun x => (g x)⁻¹ * g (-x)
  have hq : Continuous q := g.continuous.inv.mul (g.continuous.comp continuous_neg)
  have hqT (x) : q x ∈ T := by
    change rotateLaw ((g x)⁻¹ * g (-x)) _ = _
    rw [rotateLaw_mul, hgf, hf, rotateLaw_units_smul, ← hgf, ← rotateLaw_mul, inv_mul_cancel,
      rotateLaw_one]
  have hc (x) : q x = q x₀ :=
    isPreconnected_univ.constant_of_mapsTo hT.isDiscrete hq.continuousOn (fun y _ => hqT y)
      (Set.mem_univ x) (Set.mem_univ x₀)
  have hgh (x) : g (-x) = g x * q x₀ := by
    rw [← hc x]
    exact (mul_inv_cancel_left _ _).symm
  refine ⟨g, q x₀, fun h1 => ?_, ?_, hgf, hgh⟩
  · have h2 := hqT x₀
    rw [h1] at h2
    exact Z2.neg_one_smul_ne (referenceUniformLaw m) (h2.symm.trans (rotateLaw_one _))
  · have h2 := hgh (-x₀)
    rw [neg_neg, hgh x₀, mul_assoc] at h2
    exact (mul_eq_left.mp h2.symm)

/-- An odd map `Sⁿ → F_m`, `n ≥ 2`, gives an integer `0 < d ≤ m + 1` which is divisible by
`2^{Φ(n)}`. -/
theorem exists_two_pow_dvd_of_coindexGE_simplexSpace (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n)
    (hF : Z2.CoindexGE (SimplexSpace m) n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m + 1 ∧ 2 ^ adamsCliffordExp n ∣ d := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, h, h1, h2, -, hg⟩ := exists_rotation_lift hm hn hf
  obtain ⟨d, hd, hd0, -, hdvd⟩ := Adams.exists_two_pow_adamsCliffordExp_dvd
    (f := fun x => (g x).1) (h := h.1) (continuous_subtype_val.comp g.continuous)
    (fun x => by rw [(Matrix.mem_specialOrthogonalGroup_iff.mp (g x).2).2]; exact one_ne_zero)
    (congrArg Subtype.val h2) fun x => by
      rw [hg]
      change (g x * h * h).1 = _
      rw [mul_assoc, h2, mul_one]
  exact ⟨d, hd0 fun h3 => h1 (Subtype.ext h3), hd, hdvd⟩

/-- `Φ(R_m) > ⌊log₂(m+1)⌋`. -/
theorem log_lt_adamsCliffordExp_radonNumber (m : ℕ) :
    Nat.log 2 (m + 1) < adamsCliffordExp (radonNumber m) := by
  have := Fact.mk Nat.prime_two
  have h : radonNumber m = TauCeti.radonHurwitzOfVal (Nat.log 2 (m + 1)) := by
    rw [radonNumber, TauCeti.radonHurwitz_of_ne_zero (by positivity), Nat.padicValNat_def,
      Nat.multiplicity_prime_pow]
  rw [← not_le, TauCeti.adamsCliffordExp_le_iff, h]
  exact lt_irrefl _

/-- **There is no odd map `S^{R_m} → F_m`**, for `m ≥ 1`: the bound `coind(F_m) ≤ R_m - 1` of
Theorem 3.1 of arXiv:2612.10355. -/
theorem not_coindexGE_simplexSpace (hm : 1 ≤ m) :
    ¬ Z2.CoindexGE (SimplexSpace m) (radonNumber m) := fun hF => by
  have h2 : 2 ≤ radonNumber m := by
    have hv := Nat.mod_lt (Nat.log 2 (m + 1)) (by norm_num : 0 < 4)
    have hl : 0 < Nat.log 2 (m + 1) := Nat.log_pos (by norm_num) (by omega)
    rw [radonNumber_eq hv (Nat.div_add_mod _ 4).symm]
    generalize hw : Nat.log 2 (m + 1) % 4 = v at hv ⊢
    interval_cases v <;> omega
  obtain ⟨d, hd0, hd, hdvd⟩ := exists_two_pow_dvd_of_coindexGE_simplexSpace hm h2 hF
  have h3 := Nat.le_of_dvd hd0 ((pow_dvd_pow 2 (log_lt_adamsCliffordExp_radonNumber m)).trans hdvd)
  have h4 := Nat.lt_pow_succ_log_self Nat.one_lt_two (m + 1)
  exact absurd (h3.trans hd) (not_le.mpr h4)

/-- `coind(F_m) < R_m` for `m ≥ 1`. -/
theorem coind_simplexSpace_lt (hm : 1 ≤ m) : Z2.coind (SimplexSpace m) < radonNumber m :=
  Z2.coind_lt_iff.mpr (not_coindexGE_simplexSpace hm)

end TopComb.Rips.Plateau
