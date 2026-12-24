module

public import TopComb.CechBorel.CayleyPlane.ReflectionCones

/-!
# The mapping cone `X_1`

Let `B(a, b) = |a| b` on a real inner product space `V` of dimension `n ≥ 1`. The Hopf construction
of `B` is null-homotopic, and the sphere `S^V` is a retract of its mapping cone `X`
(`TopComb.KTheory.HopfSpace.retraction`). Hence `Ȟ^*(X; R)` is free with a basis in the degrees
`0, n, 2n`, and the products of classes of positive degree vanish
(`TopComb.KTheory.HopfSpace.hasHopfRing_of_norm_smul`). For `V = ℝ` this is the space `X_1` of
Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 390).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech
open scoped OnePoint RealInnerProductSpace

namespace TopComb.KTheory

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (B : BiradialMap V) {R : Type} [CommRing R] {n : ℕ}

namespace HopfSpace

/-- The vector `(2 (|a| + r) b, |b|² - (|a| + r)²) / (|a|² + |b|² + r²)` in terms of the coordinates
of the point `[a : b : r]` of `X`, for `B(a, b) = |a| b`. -/
def retractionVector (x : HopfSpace B) : WithLp 2 (V × ℝ) :=
  x.1.2 + WithLp.toLp 2 ((poleFun x.1.1).fst.snd,
    -‖(poleFun x.1.1).fst.fst‖ - (1 - (poleFun x.1.1).snd) / 2)

theorem continuous_retractionVector : Continuous (retractionVector B) := by
  have h1 := (continuous_poleFun (V := Double V)).comp (continuous_fst' (B := B))
  have h2 := continuous_snd' (B := B)
  unfold retractionVector
  fun_prop

variable {B} in
omit [FiniteDimensional ℝ V] in
theorem retractionVector_of_mem_base {x : HopfSpace B} (hx : x ∈ base B) :
    retractionVector B x = x.1.2 := by
  have hx' : x.1.1 = ∞ := hx
  rw [retractionVector, hx', poleFun_infty]
  refine (congrArg (x.1.2 + ·) (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))).trans (add_zero _)
  · rfl
  · change -‖(0 : V)‖ - (1 - (1 : ℝ)) / 2 = 0
    simp

omit [FiniteDimensional ℝ V] in
theorem retractionVector_ne_zero (hB : ∀ a b, B.toFun (a, b) = ‖a‖ • b) (x : HopfSpace B) :
    retractionVector B x ≠ 0 := by
  rcases eq_cell_or_eq_infty B x with ⟨a, b, rfl⟩ | hx
  · intro h
    let N : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 ^ 2
    have hN : 0 < N := by positivity
    have hp : poleFun (cell B a b).1.1 = WithLp.toLp 2
        ((2 * 1 / N) • pair a b, (‖a‖ ^ 2 + ‖b‖ ^ 2 - 1 ^ 2) / N) := by
      refine (poleFun_homPoint (pair a b) 1 (by positivity) zero_le_one).trans ?_
      rw [norm_pair_sq]
    have hw : (cell B a b).1.2 = B.homValue a b 1 := rfl
    rw [retractionVector, hp, hw] at h
    have h1 : N⁻¹ • (2 : ℝ) • (‖a‖ • b) + (2 * 1 / N) • b = 0 := by
      rw [← hB]
      exact congrArg WithLp.fst h
    have h2 : N⁻¹ * (‖b‖ ^ 2 - ‖a‖ ^ 2) +
        (-‖(2 * 1 / N) • a‖ - (1 - (‖a‖ ^ 2 + ‖b‖ ^ 2 - 1 ^ 2) / N) / 2) = 0 :=
      congrArg WithLp.snd h
    have h3 : (2 * (‖a‖ + 1) / N) • b = 0 := by
      rw [← h1, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
    have hb : b = 0 := (smul_eq_zero.1 h3).resolve_left (by positivity)
    rw [hb, norm_zero, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    have h4 : (‖a‖ + 1) ^ 2 = 0 := by
      have hN' : N = ‖a‖ ^ 2 + 1 := by simp [N, hb]
      rw [hN'] at h2
      have : ‖a‖ ^ 2 + 1 ≠ 0 := by positivity
      field_simp at h2
      linarith
    have : 0 < (‖a‖ + 1) ^ 2 := by positivity
    linarith
  · rw [retractionVector_of_mem_base hx]
    intro h
    have h1 := norm_sq_of_mem_base hx
    have h2 : ‖x.1.2.fst‖ = 0 := by rw [h]; exact norm_zero
    have h3 : x.1.2.snd = 0 := by rw [h]; rfl
    rw [h2, h3] at h1
    norm_num at h1

/-- **The retraction** of the mapping cone of the Hopf construction of `B(a, b) = |a| b` onto the
sphere `S^V`. -/
def retraction (hB : ∀ a b, B.toFun (a, b) = ‖a‖ • b) : C(HopfSpace B, OnePoint V) where
  toFun x := (poleHomeomorph V).symm ⟨‖retractionVector B x‖⁻¹ • retractionVector B x,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (retractionVector_ne_zero B hB x))⟩
  continuous_toFun := (poleHomeomorph V).symm.continuous.comp <| Continuous.subtype_mk
    (((continuous_retractionVector B).norm.inv₀ fun x =>
      norm_ne_zero_iff.2 (retractionVector_ne_zero B hB x)).smul (continuous_retractionVector B)) _

theorem retraction_sphereIncl (hB : ∀ a b, B.toFun (a, b) = ‖a‖ • b) (u : OnePoint V) :
    retraction B hB (sphereIncl B u) = u := by
  refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)
  have h : retractionVector B (sphereIncl B u) = poleFun u := retractionVector_of_mem_base rfl
  change ‖retractionVector B (sphereIncl B u)‖⁻¹ • retractionVector B (sphereIncl B u) = poleFun u
  rw [h, mem_sphere_zero_iff_norm.1 (poleFun_mem u), inv_one, one_smul]

/-- **The cohomology ring of the mapping cone of the Hopf construction of `B(a, b) = |a| b`**: if
`dim V = n ≥ 1`, then `Ȟ^*(X; R)` is free with a basis `1, x, y` in the degrees `0, n, 2n`, and
`x² = 0`. -/
theorem hasHopfRing_of_norm_smul (hB : ∀ a b, B.toFun (a, b) = ‖a‖ • b) (hV : finrank ℝ V = n)
    (hn : n ≠ 0) : HasHopfRing R (HopfSpace B) n 0 := by
  let q (i : ℕ) : RelCohomology R (OnePoint V) ∅ i →ₗ[R] RelCohomology R (HopfSpace B) ∅ i :=
    relPull R (retraction B hB).continuous (empty_subset _) i
  have hq (i : ℕ) (y) : sphereRestrict B i (q i y) = y :=
    (relPull_relPull (sphereIncl B).continuous (retraction B hB).continuous continuous_id
      (retraction_sphereIncl B hB) (empty_subset _) (empty_subset _) (empty_subset _) y).trans
      (relPull_eq_self _ (fun _ => rfl) _ y)
  have hsurj (i : ℕ) : Function.Surjective (sphereRestrict (R := R) B i) := fun y => ⟨_, hq i y⟩
  refine ⟨.of_map ⟨injective_sphereRestrict B hV (by omega), hsurj 0⟩ (by
      rw [sphereRestrict_one]
      exact isModuleGenerator_one_onePoint hV hn), fun i h0 h1 h2 => ?_, ?_⟩
  · have := subsingleton_onePoint (R := R) hV h0 h1
    exact (injective_sphereRestrict (R := R) B hV h2).subsingleton
  obtain ⟨g, hg⟩ := exists_isModuleGenerator_onePoint (R := R) hV hn
  have hs : Subsingleton (RelCohomology R (OnePoint V) ∅ (n + n)) :=
    subsingleton_onePoint hV (by omega) (by omega)
  -- the group of degree `2n`
  have h2n : Function.Bijective (relForget (R := R) (empty_subset (base B)) (n + n)) := by
    obtain ⟨m, hm⟩ : ∃ m, n + n = m + 1 := ⟨n + n - 1, by omega⟩
    refine ⟨?_, fun x => (sphereRestrict_eq_zero_iff B _ x).1 (Subsingleton.elim _ _)⟩
    rw [hm, relForget_eq]
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨w, rfl⟩ := (exact_closedPair₃ (base B) (Smith.fieldCoeff.{0, 0} R) m
      (isClosed_base B) x).1 hx
    refine (exact_closedPair₂ (base B) (Smith.fieldCoeff.{0, 0} R) m (isClosed_base B) w).2 ?_
    obtain ⟨x, hx⟩ := hsurj m (relPull R (baseHomeomorph B).continuous (empty_subset _) m w)
    exact ⟨x, (bijective_baseHomeomorph B m).1 ((sphereRestrict_eq B m x).symm.trans hx)⟩
  obtain ⟨y, hy⟩ : ∃ y : RelCohomology R (HopfSpace B) ∅ (n + n), IsModuleGenerator R y := by
    obtain ⟨m, hm⟩ : ∃ m, n + n = m + 1 := ⟨n + n - 1, by omega⟩
    obtain ⟨y, hy⟩ := exists_isModuleGenerator_onePoint (R := R) (finrank_double hV)
      (by omega : n + n ≠ 0)
    have h1 : Function.Bijective (relForget (R := R)
        (empty_subset ({∞} : Set (OnePoint (Double V)))) (n + n)) := by
      rw [relForget_eq, hm]
      exact bijective_restrictMap_singleton (Smith.fieldCoeff.{0, 0} R) (∞ : OnePoint (Double V)) m
    obtain ⟨z, rfl⟩ := h1.2 y
    exact ⟨_, ((hy.of_map h1).map (bijective_relPull_proj B (n + n))).map h2n⟩
  refine ⟨q n g, y, .of_map ⟨injective_sphereRestrict B hV (by omega), hsurj n⟩
    ((hq n g).symm ▸ hg), hy, ?_⟩
  rw [zero_smul]
  exact (groupMap_cup (retraction B hB).continuous rfl g g).symm.trans
    ((congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _))

end HopfSpace

/-- **The cohomology ring of `X_1`** (Bredon, *Introduction to Compact Transformation Groups*,
Section VII.4, p. 390): `Ȟ^*(X_1; R)` is free with a basis `1, x, y` in the degrees `0, 1, 2`, and
`x² = 0`, as for the one-point union `S¹ ∨ S²`. -/
theorem hasHopfRing_reflectionCone_one :
    HasHopfRing R (ReflectionCone (EuclideanSpace ℝ (Fin 1))) 1 0 := by
  refine HopfSpace.hasHopfRing_of_norm_smul _ (fun a b => ?_) finrank_euclideanSpace_fin one_ne_zero
  change (2 * ⟪a, b⟫ * ‖a‖⁻¹) • a - ‖a‖ • b = ‖a‖ • b
  obtain rfl | ha := eq_or_ne a 0
  · simp
  have ha' := norm_ne_zero_iff.2 ha
  have h1 : ‖a‖ ^ 2 = a 0 ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have h2 : ⟪a, b⟫ = a 0 * b 0 := by simp [PiLp.inner_apply, mul_comm]
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0, h2]
  change 2 * (a 0 * b 0) * ‖a‖⁻¹ * a 0 - ‖a‖ * b 0 = ‖a‖ * b 0
  field_simp
  rw [h1]
  ring

/-- **The cohomology ring of `X_n`, `n` odd** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 390): `Ȟ^*(X_n; R)` is free with a basis `1, x, y` in the degrees
`0, n, 2n`, and the products of classes of positive degree vanish
(`TopComb.Cech.HasHopfRing.cup_eq_zero`), as for the one-point union `Sⁿ ∨ S²ⁿ`. -/
theorem hasHopfRing_reflectionCone_of_odd (hn : Odd n) :
    HasHopfRing R (ReflectionCone (EuclideanSpace ℝ (Fin n))) n 0 := by
  obtain rfl | h := eq_or_ne n 1
  · exact hasHopfRing_reflectionCone_one
  · exact hasHopfRing_reflectionCone_odd hn h

end TopComb.KTheory
