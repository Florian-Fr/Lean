module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TopComb.CompactLie.RankOneTorus

/-!
# The Lie algebra of a compact Lie group without a Klein four-group

Let `G` be a compact Lie group without a Klein four-group (`TopComb.RankOne.NoKleinFour`), let
`T` be a maximal torus with circle generator `e` (`TopComb.RankOne.IsCircleGenerator`), and let
`B` be an `Ad`-invariant inner product on `𝔤 = LeftInvariantDerivation I G`. Write `D = ad e`.

* Every weight of `e` is `2`: if `Y ≠ 0` and `D² Y = -k² Y` with `k > 0`, then `k = 2`
  (`TopComb.RankOne.weight_eq_two`). The proof follows `t = exp (π/k e)` and a Weyl element
  `g = exp (π/ω Y)` with `Ad g e = -e`; they satisfy `g² = t²` and `t⁴ = 1`, and `k = 1` would
  make `{1, g, t, gt}` a Klein four-group.
* If `D ≠ 0`, then `𝔤` has a basis `e, Y, K` with `⁅e, Y⁆ = 2K`, `⁅Y, K⁆ = 2e`, `⁅K, e⁆ = 2Y`
  (`TopComb.RankOne.exists_triple`): these are the brackets of `i, j, k` in the imaginary
  quaternions.

The first step is the existence of eigenvectors of `D²` (`TopComb.RankOne.exists_sq_eq_neg_smul`),
proved by viewing `B` as an inner product.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open Set TauCeti TauCeti.Lie
open scoped ContDiff Manifold Real InnerProductSpace

section Eigen

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Eigenvectors of the square of a skew operator**: if `B` is a symmetric positive definite
bilinear form and `A` is `B`-skew with `A ≠ 0`, then `A (A y) = -k² y` for some `y ≠ 0` and
`k > 0`. -/
theorem exists_sq_eq_neg_smul (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (A : V →ₗ[ℝ] V) (hA : ∀ x y, B (A x) y = -B x (A y))
    {x₀ : V} (hx₀ : A x₀ ≠ 0) :
    ∃ y : V, y ≠ 0 ∧ ∃ k : ℝ, 0 < k ∧ A (A y) = -(k ^ 2) • y := by
  have hnn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simp [hB x y]
      re_inner_nonneg := fun x => hnn x
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra h
        exact (hpos x h).ne' hx }
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hin : ∀ x y : V, ⟪x, y⟫_ℝ = B x y := fun _ _ => rfl
  let T : V →ₗ[ℝ] V := -(A ∘ₗ A)
  have hTx : ∀ x, T x = -A (A x) := fun _ => rfl
  have hT : T.IsSymmetric := fun x y => by
    simp only [hin, hTx, map_neg, LinearMap.neg_apply, hA, neg_neg]
  by_contra hcon
  push Not at hcon
  have hzero : ∀ i, T (hT.eigenvectorBasis rfl i) = 0 := by
    intro i
    set v := hT.eigenvectorBasis rfl i
    set μ := hT.eigenvalues rfl i
    have hv : T v = (μ : ℝ) • v := by
      rw [hT.apply_eigenvectorBasis rfl i]
      rfl
    have hv1 : B v v = 1 := by
      rw [← hin, real_inner_self_eq_norm_sq, (hT.eigenvectorBasis rfl).orthonormal.1 i, one_pow]
    have hμ : μ = B (A v) (A v) := by
      have : B (T v) v = μ := by rw [hv, LinearMap.map_smul₂, hv1, smul_eq_mul, mul_one]
      rw [← this, hTx, map_neg, LinearMap.neg_apply, hA, neg_neg]
    have hμ0 : μ = 0 := by
      by_contra hμ0
      have hμpos : 0 < μ := lt_of_le_of_ne (hμ ▸ hnn _) (Ne.symm hμ0)
      have hv0 : v ≠ 0 := by
        intro h
        rw [h, map_zero] at hv1
        exact zero_ne_one hv1
      refine hcon v hv0 (Real.sqrt μ) (Real.sqrt_pos.mpr hμpos) ?_
      rw [Real.sq_sqrt hμpos.le, neg_smul, ← hv, hTx, neg_neg]
    rw [hv, hμ0, zero_smul]
  have hT0 : T = 0 := (hT.eigenvectorBasis rfl).toBasis.ext fun i => by
    simpa using hzero i
  apply hx₀
  by_contra h
  have h1 : B (T x₀) x₀ = B (A x₀) (A x₀) := by
    rw [hTx, map_neg, LinearMap.neg_apply, hA, neg_neg]
  rw [hT0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at h1
  exact (hpos _ h).ne' h1.symm

end Eigen

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

/-- The Lie algebra of a finite-dimensional Lie group is finite-dimensional. -/
theorem finiteDimensional_lieAlgebra : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

attribute [local instance] finiteDimensional_lieAlgebra

/-- The operator `ad X = ⁅X, ·⁆` as a continuous linear map. -/
def adL (X : LeftInvariantDerivation I G) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X)

theorem adL_apply (X Y : LeftInvariantDerivation I G) : adL X Y = ⁅X, Y⁆ := by
  simp [adL]

/-- **`Ad (exp (s X)) = exp (s ad X)`**. -/
theorem Ad_lieExp_smul_apply (X Y : LeftInvariantDerivation I G) (s : ℝ) :
    Ad (I := I) (lieExp (s • X)) Y = NormedSpace.exp (s • adL X) Y := by
  rw [LeftInvariantDerivation.Ad_lieExp_apply]
  congr 2
  simp only [adL, map_smul]

/-- **Rotation formula for `Ad`**: if `⁅X, ⁅X, Y⁆⁆ = -w² Y` with `w ≠ 0`, then
`Ad (exp (s X)) Y = cos (w s) Y + (sin (w s) / w) ⁅X, Y⁆`. -/
theorem Ad_lieExp_smul_apply_of_lie_lie {X Y : LeftInvariantDerivation I G} {w : ℝ} (hw : w ≠ 0)
    (h : ⁅X, ⁅X, Y⁆⁆ = -(w ^ 2) • Y) (s : ℝ) :
    Ad (I := I) (lieExp (s • X)) Y =
      Real.cos (w * s) • Y + (Real.sin (w * s) / w) • ⁅X, Y⁆ := by
  rw [Ad_lieExp_smul_apply, ← adL_apply]
  exact exp_smul_apply_of_sq (adL X) hw (by rw [adL_apply, adL_apply, h]) s

theorem IsCircleGenerator.lieExp_two_pi {T : Subgroup G} {e : LeftInvariantDerivation I G}
    (he : IsCircleGenerator T e) : lieExp ((2 * π) • e) = 1 :=
  (he.exp_eq_one_iff _).mpr ⟨1, by simp⟩

theorem IsCircleGenerator.lieExp_pi_ne_one {T : Subgroup G} {e : LeftInvariantDerivation I G}
    (he : IsCircleGenerator T e) : lieExp (π • e) ≠ 1 := by
  rw [Ne, he.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2 : (2 * n : ℝ) = 1 := by
    have := Real.pi_pos
    field_simp at hn
    linarith
  have h2' : 2 * n = 1 := by exact_mod_cast h2
  omega

theorem IsCircleGenerator.ne_zero {T : Subgroup G} {e : LeftInvariantDerivation I G}
    (he : IsCircleGenerator T e) : e ≠ 0 := by
  rintro rfl
  exact he.lieExp_pi_ne_one (by rw [smul_zero, lieExp_zero])

/-- **An `Ad`-invariant inner product** on the Lie algebra: symmetric, positive definite,
`Ad`-invariant and `ad`-skew. -/
structure IsInvariantInnerProduct (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    Prop where
  symm : ∀ X Y : LeftInvariantDerivation I G, B X Y = B Y X
  pos : ∀ X : LeftInvariantDerivation I G, X ≠ 0 → 0 < B X X
  Ad_apply : ∀ g X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y
  lie : ∀ Z X Y : LeftInvariantDerivation I G, B ⁅Z, X⁆ Y = -B X ⁅Z, Y⁆

/-- A compact Lie group has an `Ad`-invariant inner product on its Lie algebra. -/
theorem exists_isInvariantInnerProduct [CompactSpace G] :
    ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G), IsInvariantInnerProduct B := by
  obtain ⟨B, hs, hp, hi⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  refine ⟨B, ⟨hs.eq, hp, fun g X Y => ?_, lieInvariant_of_isInvariantForm hi⟩⟩
  rw [← continuousAdjointRepresentation_apply, ← continuousAdjointRepresentation_apply]
  exact hi.apply g X Y

namespace IsInvariantInnerProduct

variable {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}

omit [T2Space G] in
theorem nonneg (hB : IsInvariantInnerProduct B) (X : LeftInvariantDerivation I G) :
    0 ≤ B X X := by
  by_cases hX : X = 0
  · simp [hX]
  · exact (hB.pos X hX).le

omit [T2Space G] in
theorem eq_zero_of_self (hB : IsInvariantInnerProduct B) {X : LeftInvariantDerivation I G}
    (h : B X X = 0) : X = 0 := by
  by_contra hX
  exact (hB.pos X hX).ne' h

omit [T2Space G] in
theorem self_lie (hB : IsInvariantInnerProduct B) (Z X : LeftInvariantDerivation I G) :
    B X ⁅Z, X⁆ = 0 := by
  have h := hB.lie Z X X
  rw [hB.symm] at h
  linarith

end IsInvariantInnerProduct

variable [CompactSpace G]

section Weight

variable {T : Subgroup G} {e : LeftInvariantDerivation I G}
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}

/-- If `D² Y = -k² Y` with `Y ≠ 0`, then `⁅Y, ⁅e, Y⁆⁆ = c e` with `c > 0`. -/
theorem exists_lie_lie_eq_smul (hT : IsMaximalTorus T) (he : IsCircleGenerator T e)
    (hB : IsInvariantInnerProduct B) {Y : LeftInvariantDerivation I G} {k : ℝ} (hk : 0 < k)
    (hY : Y ≠ 0) (h : ⁅e, ⁅e, Y⁆⁆ = -(k ^ 2) • Y) :
    ∃ c : ℝ, 0 < c ∧ ⁅Y, ⁅e, Y⁆⁆ = c • e := by
  have hDY : ⁅e, Y⁆ ≠ 0 := by
    intro h0
    rw [h0, lie_zero, eq_comm, smul_eq_zero] at h
    exact hY (h.resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hk.ne')))
  have hc : ⁅e, ⁅Y, ⁅e, Y⁆⁆⁆ = 0 := by
    rw [leibniz_lie, h, lie_self, zero_add, lie_smul, lie_self, smul_zero]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_lie_eq_zero hT he he.ne_zero hc
  refine ⟨c, ?_, hc⟩
  have h1 : B ⁅Y, ⁅e, Y⁆⁆ e = B ⁅e, Y⁆ ⁅e, Y⁆ := by
    rw [hB.lie, ← lie_skew Y e, map_neg, neg_neg]
  rw [hc, LinearMap.map_smul₂, smul_eq_mul] at h1
  have h2 := hB.pos _ hDY
  have h3 := hB.pos _ he.ne_zero
  by_contra hc0
  push Not at hc0
  nlinarith

/-- **Every weight is `2`**: for a compact Lie group without a Klein four-group, if
`⁅e, ⁅e, Y⁆⁆ = -k² Y` with `Y ≠ 0` and `k > 0`, then `k = 2`. -/
theorem weight_eq_two (hK : NoKleinFour G) (hT : IsMaximalTorus T) (he : IsCircleGenerator T e)
    (hB : IsInvariantInnerProduct B) {Y : LeftInvariantDerivation I G} {k : ℝ} (hk : 0 < k)
    (hY : Y ≠ 0) (h : ⁅e, ⁅e, Y⁆⁆ = -(k ^ 2) • Y) : k = 2 := by
  have hk0 : k ≠ 0 := hk.ne'
  have hBY := hB.self_lie e Y
  have hYY := hB.pos Y hY
  have he0 := he.ne_zero
  -- `k` is an integer, since `exp (2π e) = 1`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, k = m := by
    have h1 := Ad_lieExp_smul_apply_of_lie_lie (I := I) hk0 h (2 * π)
    rw [he.lieExp_two_pi, Ad_one, LieEquiv.refl_apply] at h1
    have h2 := congrArg (fun Z => B Z Y) h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    rw [hB.symm ⁅e, Y⁆, hBY, mul_zero, add_zero] at h2
    have hcos : Real.cos (k * (2 * π)) = 1 := by
      have := mul_right_cancel₀ hYY.ne' (h2.symm.trans (one_mul _).symm)
      exact this
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
    refine ⟨n, ?_⟩
    have := Real.pi_pos
    nlinarith
  -- the Weyl element `g` and the element `t`
  obtain ⟨c, hc, hYc⟩ := exists_lie_lie_eq_smul hT he hB hk hY h
  set w := Real.sqrt c with hw
  have hw0 : w ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hYe : ⁅Y, ⁅Y, e⁆⁆ = -(w ^ 2) • e := by
    rw [← lie_skew Y e, lie_neg, hYc, hw, Real.sq_sqrt hc.le, neg_smul]
  set g := lieExp (I := I) ((π / w) • Y) with hg
  set t := lieExp (I := I) ((π / k) • e) with ht
  have hAdg : Ad (I := I) g e = -e := by
    rw [hg, Ad_lieExp_smul_apply_of_lie_lie hw0 hYe, mul_div_cancel₀ _ hw0, Real.cos_pi,
      Real.sin_pi, zero_div, zero_smul, add_zero, neg_one_smul]
  have hAdt : Ad (I := I) t Y = -Y := by
    rw [ht, Ad_lieExp_smul_apply_of_lie_lie hk0 h, mul_div_cancel₀ _ hk0, Real.cos_pi,
      Real.sin_pi, zero_div, zero_smul, add_zero, neg_one_smul]
  have htg : t * g * t⁻¹ = g⁻¹ := by
    rw [hg, conj_lieExp, map_smul, hAdt, smul_neg, lieExp_neg]
  have hgt : g * t * g⁻¹ = t⁻¹ := by
    rw [ht, conj_lieExp, map_smul, hAdg, smul_neg, lieExp_neg]
  have hg2 : g * g = t * t := by
    have h1 : g * t = t⁻¹ * g := by
      calc g * t = (g * t * g⁻¹) * g := by group
        _ = t⁻¹ * g := by rw [hgt]
    have h2 : t * g = g⁻¹ * t := by
      calc t * g = (t * g * t⁻¹) * t := by group
        _ = g⁻¹ * t := by rw [htg]
    have h3 : g * (t * g) = t := by rw [h2, ← mul_assoc, mul_inv_cancel, one_mul]
    have h4 : g * (t * g) = t⁻¹ * (g * g) := by rw [← mul_assoc, h1, mul_assoc]
    calc g * g = t * (t⁻¹ * (g * g)) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = t * t := by rw [← h4, h3]
  have ht4 : t ^ 4 = 1 := by
    have h1 : g * (t * t) * g⁻¹ = t⁻¹ * t⁻¹ := by
      calc g * (t * t) * g⁻¹ = (g * t * g⁻¹) * (g * t * g⁻¹) := by group
        _ = t⁻¹ * t⁻¹ := by rw [hgt]
    have h2 : g * (g * g) * g⁻¹ = g * g := by group
    rw [← hg2, h2, hg2] at h1
    calc t ^ 4 = (t * t) * (t * t) := by rw [pow_succ, pow_succ, pow_two, mul_assoc, mul_assoc]
      _ = (t * t) * (t⁻¹ * t⁻¹) := by rw [← h1]
      _ = 1 := by group
  -- `t ^ 4 = exp (4π/k e) = 1` forces `k ∣ 2`
  rw [ht, lieExp_smul_pow, he.exp_eq_one_iff] at ht4
  obtain ⟨n, hn⟩ := ht4
  have hmn : (m : ℝ) * n = 2 := by
    rw [hm] at hn hk0
    field_simp at hn
    push_cast at hn
    linarith
  have hmn' : m * n = 2 := by exact_mod_cast hmn
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := hm ▸ hk
    exact_mod_cast this
  have hm2 : m = 1 ∨ m = 2 := by
    have hdvd : m ∣ 2 := ⟨n, hmn'.symm⟩
    have hle := Int.le_of_dvd (by norm_num) hdvd
    omega
  rcases hm2 with rfl | rfl
  · -- `k = 1`: `{1, g, t, g t}` is a Klein four-group
    exfalso
    have hk1 : k = 1 := by rw [hm]; norm_num
    have ht' : t = lieExp (π • e) := by rw [ht, hk1, div_one]
    have ht2 : t ^ 2 = 1 := by
      rw [ht', lieExp_smul_pow, show ((2 : ℕ) : ℝ) * π = 2 * π by norm_num, he.lieExp_two_pi]
    have htinv : t⁻¹ = t := by
      rw [← mul_eq_one_iff_inv_eq, ← pow_two, ht2]
    have hcomm : Commute g t := by
      rw [Commute, SemiconjBy]
      have := hgt
      rw [htinv] at this
      calc g * t = g * t * g⁻¹ * g := by group
        _ = t * g := by rw [this]
    have hAdt : Ad (I := I) t e = e := by
      rw [ht']
      exact Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (lie_self e) π
    have hne : -e ≠ e := by
      intro h'
      apply he0
      have : (2 : ℝ) • e = 0 := by rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel e
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    have hg2' : g ^ 2 = 1 := (pow_two g).trans (hg2.trans ((pow_two t).symm.trans ht2))
    rcases hK g t hg2' ht2 hcomm with h1 | h1 | h1
    · rw [h1, Ad_one, LieEquiv.refl_apply] at hAdg
      exact hne hAdg.symm
    · exact he.lieExp_pi_ne_one (ht' ▸ h1)
    · rw [h1, hAdt] at hAdg
      exact hne hAdg.symm
  · rw [hm]
    norm_num

end Weight

section Triple

variable {T : Subgroup G} {e : LeftInvariantDerivation I G}
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}

omit [T2Space G] [CompactSpace G] in
/-- `ad e` is skew for an invariant inner product. -/
theorem ad_skew (hB : IsInvariantInnerProduct B) (e : LeftInvariantDerivation I G)
    (X Y : LeftInvariantDerivation I G) :
    B (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) e X) Y =
      -B X (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) e Y) :=
  hB.lie e X Y

/-- A vector orthogonal to `e` and bracketing to zero with `e` is zero. -/
theorem eq_zero_of_lie_eq_zero_of_orthogonal (hT : IsMaximalTorus T) (he : IsCircleGenerator T e)
    (hB : IsInvariantInnerProduct B) {X : LeftInvariantDerivation I G} (h0 : ⁅e, X⁆ = 0)
    (hX : B X e = 0) : X = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_lie_eq_zero hT he he.ne_zero h0
  rw [LinearMap.map_smul₂, smul_eq_mul] at hX
  rcases mul_eq_zero.mp hX with h | h
  · rw [h, zero_smul]
  · exact absurd (hB.eq_zero_of_self h) he.ne_zero

/-- **The Lie algebra of a rank-one compact group**: for a compact Lie group without a Klein
four-group whose circle generator `e` does not commute with all of `𝔤`, there are `Y, K` with
`⁅e, Y⁆ = 2K`, `⁅Y, K⁆ = 2e`, `⁅K, e⁆ = 2Y`, and `𝔤` is spanned by `e, Y, K`. -/
theorem exists_triple (hK : NoKleinFour G) (hT : IsMaximalTorus T) (he : IsCircleGenerator T e)
    (hB : IsInvariantInnerProduct B) (hD : ∃ X : LeftInvariantDerivation I G, ⁅e, X⁆ ≠ 0) :
    ∃ Y K : LeftInvariantDerivation I G, ⁅e, Y⁆ = (2 : ℝ) • K ∧ ⁅Y, K⁆ = (2 : ℝ) • e ∧
      ⁅K, e⁆ = (2 : ℝ) • Y ∧ ∀ X, ∃ a b c : ℝ, X = a • e + b • Y + c • K := by
  have he0 := he.ne_zero
  obtain ⟨X₀, hX₀⟩ := hD
  obtain ⟨Y, hY, k, hk, hYk⟩ := exists_sq_eq_neg_smul B hB.symm hB.pos
    (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) e) (ad_skew hB e) (x₀ := X₀) hX₀
  change ⁅e, ⁅e, Y⁆⁆ = -(k ^ 2) • Y at hYk
  have hk2 := weight_eq_two hK hT he hB hk hY hYk
  subst hk2
  obtain ⟨c, hc, hYZ⟩ := exists_lie_lie_eq_smul hT he hB hk hY hYk
  have hYZo : B Y ⁅e, Y⁆ = 0 := hB.self_lie e Y
  obtain ⟨Z, hZ⟩ : ∃ Z, ⁅e, Y⁆ = Z := ⟨_, rfl⟩
  rw [hZ] at hYk hYZ hYZo
  have hZZ : ⁅e, Z⁆ = -(4 : ℝ) • Y := by rw [hYk]; norm_num
  have hZ0 : Z ≠ 0 := by
    intro h0
    rw [h0, lie_zero, eq_comm, smul_eq_zero] at hZZ
    exact hY (hZZ.resolve_left (by norm_num))
  -- orthogonality of `e, Y, Z`
  have heZ : B e Z = 0 := by
    rw [← hZ, ← neg_neg (B e _), ← hB.lie, lie_self, map_zero, LinearMap.zero_apply, neg_zero]
  have heY : B e Y = 0 := by
    have h1 : B e ⁅e, Z⁆ = 0 := by
      rw [← neg_neg (B e _), ← hB.lie, lie_self, map_zero, LinearMap.zero_apply, neg_zero]
    rw [hZZ, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  -- the orthogonal complement of `e, Y, Z` is zero
  let S : Submodule ℝ (LeftInvariantDerivation I G) :=
    { carrier := {X | B X e = 0 ∧ B X Y = 0 ∧ B X Z = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, LinearMap.add_apply] at ha hb ⊢
        refine ⟨?_, ?_, ?_⟩ <;> linarith [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
      zero_mem' := by simp
      smul_mem' := fun r a ha => by
        simp only [mem_ofPred_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha.1, ha.2.1, ha.2.2]
        simp }
  have hSad : ∀ X ∈ S, ⁅e, X⁆ ∈ S := by
    rintro X ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hB.lie, lie_self, map_zero, neg_zero]
    · rw [hB.lie, hZ, h3, neg_zero]
    · rw [hB.lie, hZZ, map_smul, h2, smul_zero, neg_zero]
  have hS : ∀ X ∈ S, X = 0 := by
    intro X hX
    by_contra hX0
    have hDX : ⁅e, X⁆ ≠ 0 := fun h0 => hX0 (eq_zero_of_lie_eq_zero_of_orthogonal hT he hB h0 hX.1)
    let A : S →ₗ[ℝ] S := (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) e).restrict hSad
    let B' : LinearMap.BilinForm ℝ S := B.compl₁₂ S.subtype S.subtype
    obtain ⟨⟨Y', hY'S⟩, hY'0, k', hk', hY'k⟩ := exists_sq_eq_neg_smul B'
      (fun x y => hB.symm x y) (fun x hx => hB.pos x (fun h => hx (Subtype.ext h)))
      A (fun x y => hB.lie e x y) (x₀ := ⟨X, hX⟩) (fun h => hDX (congrArg Subtype.val h))
    have hY'k' : ⁅e, ⁅e, Y'⁆⁆ = -(k' ^ 2) • Y' := congrArg Subtype.val hY'k
    have hY'0' : Y' ≠ 0 := fun h => hY'0 (Subtype.ext h)
    have hk'2 := weight_eq_two hK hT he hB hk' hY'0' hY'k'
    subst hk'2
    obtain ⟨hY'e, hY'Y, hY'Z⟩ := hY'S
    obtain ⟨Z', hZ'⟩ : ∃ Z', ⁅e, Y'⁆ = Z' := ⟨_, rfl⟩
    have hZZ' : ⁅e, Z'⁆ = -(4 : ℝ) • Y' := by rw [← hZ', hY'k']; norm_num
    have hDa : ⁅e, ⁅Y, Y'⁆⁆ = ⁅Z, Y'⁆ + ⁅Y, Z'⁆ := by rw [leibniz_lie, hZ, hZ']
    have hDs : ⁅e, ⁅Z, Y'⁆ + ⁅Y, Z'⁆⁆ = (2 : ℝ) • ⁅Z, Z'⁆ - (8 : ℝ) • ⁅Y, Y'⁆ := by
      rw [lie_add, leibniz_lie e Z Y', leibniz_lie e Y Z', hZZ, hZZ', hZ, hZ', smul_lie,
        lie_smul]
      module
    have hDb : ⁅e, ⁅Z, Z'⁆⁆ = -(4 : ℝ) • (⁅Z, Y'⁆ + ⁅Y, Z'⁆) := by
      rw [leibniz_lie e Z Z', hZZ, hZZ', smul_lie, lie_smul]
      module
    have h4ab : ⁅e, (4 : ℝ) • ⁅Y, Y'⁆ + ⁅Z, Z'⁆⁆ = 0 := by
      rw [lie_add, lie_smul, hDa, hDb]
      module
    have hBa : B ⁅Y, Y'⁆ e = 0 := by
      rw [hB.lie, ← lie_skew Y e, hZ, map_neg, neg_neg, hY'Z]
    have hBb : B ⁅Z, Z'⁆ e = 0 := by
      rw [hB.lie, ← lie_skew Z e, map_neg, neg_neg, hZZ, map_smul, smul_eq_mul, ← hZ', hB.lie,
        hZ, hY'Z, neg_zero, mul_zero]
    have hb : ⁅Z, Z'⁆ = -(4 : ℝ) • ⁅Y, Y'⁆ := by
      have := eq_zero_of_lie_eq_zero_of_orthogonal hT he hB h4ab
        (by rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hBa, hBb]; simp)
      rw [← sub_eq_zero, ← this]
      module
    have hDDa : ⁅e, ⁅e, ⁅Y, Y'⁆⁆⁆ = -((4 : ℝ) ^ 2) • ⁅Y, Y'⁆ := by
      rw [hDa, hDs, hb]
      module
    have ha0 : ⁅Y, Y'⁆ = 0 := by
      by_contra ha0
      have := weight_eq_two hK hT he hB (by norm_num) ha0 hDDa
      norm_num at this
    obtain ⟨r, hr⟩ := exists_eq_smul_of_lie_eq_zero hT he hY ha0
    apply hY'0'
    apply hB.eq_zero_of_self
    rw [show B Y' Y' = B Y' (r • Y) by rw [← hr], map_smul, hY'Y, smul_zero]
  -- normalization
  set r := 2 / Real.sqrt c with hr
  have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hs0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  refine ⟨r • Y, (r / 2) • Z, ?_, ?_, ?_, ?_⟩
  · rw [lie_smul, hZ, smul_smul]
    congr 1
    ring
  · rw [lie_smul, smul_lie, hYZ, smul_smul, smul_smul]
    congr 1
    rw [hr]
    field_simp
    rw [hsc]
  · rw [smul_lie, ← lie_skew, hZZ, neg_smul, neg_neg, smul_smul, smul_smul]
    congr 1
    ring
  · intro X
    have hY0 := hB.pos Y hY
    have hZ0' := hB.pos Z hZ0
    have he0' := hB.pos e he0
    set X' := X - (B X e / B e e) • e - (B X Y / B Y Y) • Y - (B X Z / B Z Z) • Z with hX'
    have hYe : B Y e = 0 := by rw [hB.symm, heY]
    have hZe : B Z e = 0 := by rw [hB.symm, heZ]
    have hZY : B Z Y = 0 := by rw [hB.symm, hYZo]
    have hX'S : X' ∈ S := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [hX', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, heY, heZ, hYZo, hYe, hZe, hZY, mul_zero, sub_zero]
        rw [div_mul_cancel₀ _ (by positivity), sub_self]
    have h0 := hS X' hX'S
    refine ⟨B X e / B e e, (B X Y / B Y Y) / r, (B X Z / B Z Z) / (r / 2), ?_⟩
    have hr0 : r ≠ 0 := div_ne_zero two_ne_zero hs0
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ hr0, div_mul_cancel₀ _ (by positivity)]
    rw [← sub_eq_zero, ← h0, hX']
    abel

end Triple

end TopComb.RankOne
