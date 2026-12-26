module

public import TopComb.GromovHyperbolic.Overview

/-!
# Chapter 8, Section 4: quasi-isometries, quasi-geodesics and the Morse lemma

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.4.2, pp. 289–293.

A curve `γ` on `[a, b]` is a `C`-quasi-geodesic if `IsQuasiGeodesicOn C γ (Icc a b)`. The length of
`γ` on `[s, t]` is `eVariationOn γ (Icc s t)`. The Gromov product `(x, y)_p` is
`gromovProduct p x y`.
-/

@[expose] public section

open Metric Set TauCeti TauCeti.UpperHalfPlane TopComb.GromovHyperbolic TopComb.MetricConvergence
  TopComb.QuasiIsometries
open scoped UpperHalfPlane MatrixGroups

namespace MetricGeometry

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {δ C R L a b : ℝ} {γ : ℝ → X}

/-- **Before Theorem 8.4.16** (p. 289): a metric space at finite Gromov–Hausdorff distance from a
Gromov hyperbolic space is Gromov hyperbolic. -/
theorem section_8_4_2_finite_distance (h : correspondenceEGHDist X Y ≠ ⊤) [IsGromovHyperbolic X] :
    IsGromovHyperbolic Y :=
  (isGromovHyperbolic_iff_of_correspondenceEGHDist_ne_top h).1 ‹_›

/-- **Theorem 8.4.16** (p. 289): a length space that is bi-Lipschitz equivalent to a Gromov
hyperbolic length space is Gromov hyperbolic. -/
theorem theorem_8_4_16 [IsLengthSpace X] [IsLengthSpace Y] [IsGromovHyperbolic X] (f : X ≃ Y)
    (hC : 0 < C) (hf : ∀ x y, C⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y) :
    IsGromovHyperbolic Y := by
  have h : IsQuasiIsometric X Y := ⟨_, _, f,
    (IsQuasiIsometricEmbedding.of_le (f := f) (a := C) (b := 0)
    (fun x y ↦ by linarith [(hf x y).2])
    fun x y ↦ by linarith [(inv_mul_le_iff₀ hC).1 (hf x y).1]).isQuasiIsometry
    fun y ↦ ⟨f.symm y, by rw [f.apply_symm_apply, dist_self]⟩⟩
  exact (isGromovHyperbolic_iff_of_isLengthSpace h).1 ‹_›

/-- **Corollary 8.4.17** (p. 289): Gromov hyperbolicity of length spaces persists under
quasi-isometries. -/
theorem corollary_8_4_17 [IsLengthSpace X] [IsLengthSpace Y] (h : IsQuasiIsometric X Y) :
    IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  isGromovHyperbolic_iff_of_isLengthSpace h

/-- **Corollary 8.4.17** (p. 289): for metric spaces that are not length spaces the statement does
not hold. The graph of the absolute value, with the distance of the Euclidean plane, is bi-Lipschitz
equivalent to the real line, which is `0`-hyperbolic, and is not Gromov hyperbolic. -/
theorem corollary_8_4_17_absGraph : IsGromovHyperbolicWith 0 ℝ ∧ IsQuasiIsometric ℝ AbsGraph ∧
    (∃ f : ℝ → AbsGraph, Function.Surjective f ∧
      ∀ x y, dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ 2 * dist x y) ∧
    ¬ IsGromovHyperbolic AbsGraph :=
  ⟨isGromovHyperbolicWith_zero_real, AbsGraph.isQuasiIsometric_real,
    ⟨AbsGraph.mk, AbsGraph.surjective_mk,
      fun x y ↦ ⟨AbsGraph.dist_le_dist_mk x y, AbsGraph.dist_mk_le x y⟩⟩,
    AbsGraph.not_isGromovHyperbolic⟩

/-- **Definition 8.4.18** (p. 290): a path is a `C`-quasi-geodesic if the length of every part is at
most `C` times the distance between the endpoints of the part. -/
theorem definition_8_4_18 (hγ : ContinuousOn γ (Icc a b)) : IsQuasiGeodesicOn C γ (Icc a b) ↔
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      eVariationOn γ (Icc s t) ≤ ENNReal.ofReal (C * dist (γ s) (γ t)) :=
  ⟨fun h ↦ h.eVariationOn_le, fun h ↦ ⟨hγ, h⟩⟩

/-- **After Definition 8.4.18** (p. 290): the `1`-quasi-geodesics are the shortest paths. -/
theorem definition_8_4_18_one (hγ : ContinuousOn γ (Icc a b)) : IsQuasiGeodesicOn 1 γ (Icc a b) ↔
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → eVariationOn γ (Icc s t) = edist (γ s) (γ t) :=
  isQuasiGeodesicOn_one_iff hγ

/-- **Definition 8.4.19** (p. 290): the space `X` is quasi-geodesically stable if for every `C`
there is `M` such that every `C`-quasi-geodesic belongs to the `M`-neighbourhood of a shortest path
between its endpoints. -/
theorem definition_8_4_19 : IsQuasiGeodesicallyStable X ↔ ∀ C : ℝ, ∃ M : ℝ,
    ∀ ⦃γ : ℝ → X⦄ ⦃a b : ℝ⦄ ⦃S : Set X⦄, IsQuasiGeodesicOn C γ (Icc a b) →
      IsSegment S (γ a) (γ b) → ∀ t ∈ Icc a b, ∃ x ∈ S, dist (γ t) x ≤ M :=
  Iff.rfl

/-- **Theorem 8.4.20, the Morse lemma** (p. 290), first statement: Gromov hyperbolic spaces are
quasi-geodesically stable. -/
theorem theorem_8_4_20 [IsGromovHyperbolic X] : IsQuasiGeodesicallyStable X :=
  isQuasiGeodesicallyStable

/-- **Theorem 8.4.20, the Morse lemma** (p. 290), second statement: there is a constant
`M = M(δ, C)` such that every `C`-quasi-geodesic in a `δ`-hyperbolic space belongs to the
`M`-neighbourhood of a shortest path between its endpoints. The shortest path also belongs to the
`M`-neighbourhood of the quasi-geodesic. -/
theorem theorem_8_4_20_constant (δ C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (X : Type*) [MetricSpace X], IsGromovHyperbolicWith δ X →
      ∀ ⦃γ : ℝ → X⦄ ⦃a b : ℝ⦄ ⦃S : Set X⦄, IsQuasiGeodesicOn C γ (Icc a b) →
        IsSegment S (γ a) (γ b) →
          (∀ t ∈ Icc a b, ∃ x ∈ S, dist (γ t) x ≤ M) ∧
            (a ≤ b → ∀ x ∈ S, ∃ t ∈ Icc a b, dist x (γ t) ≤ M) :=
  let ⟨M, hM, h⟩ := exists_forall_isQuasiGeodesicOn_dist_le δ C
  ⟨M, hM, fun X _ ↦ h X⟩

/-- **Lemma 8.4.22** (p. 291): let `γ` be a path of length `L` that connects two points `b` and `c`
of the sphere of radius `R` about `p` and does not enter the ball. If `L ≥ R ≥ k² δ` for a natural
number `k`, then `d(b, c) ≤ 10 k⁻¹ L`. -/
theorem lemma_8_4_22 [IsGeodesicSpace X] (h : HasThinTriangles δ X) {p : X} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hL : eVariationOn γ (Icc a b) = ENNReal.ofReal L)
    (hR : ∀ t ∈ Icc a b, R ≤ dist p (γ t)) (ha : dist p (γ a) = R) (hb : dist p (γ b) = R) {k : ℕ}
    (hk : 0 < k) (hLR : R ≤ L) (hkR : k ^ 2 * δ ≤ R) : dist (γ a) (γ b) ≤ 10 / k * L := by
  have hL0 : 0 ≤ L := (ha ▸ dist_nonneg : 0 ≤ R).trans hLR
  refine (h.dist_le_div_mul_of_curve hab hγ hL.le hR ha hb hk hLR hkR).trans ?_
  gcongr
  norm_num

/-- **Lemma 8.4.22, last statement** (p. 291): under these assumptions, if the endpoints of `γ` are
different and `γ` is a `C`-quasi-geodesic, then `C ≥ k / 10`. -/
theorem lemma_8_4_22_quasiGeodesic [IsGeodesicSpace X] (h : HasThinTriangles δ X) {p : X}
    (hab : a ≤ b) (hL : eVariationOn γ (Icc a b) = ENNReal.ofReal L)
    (hR : ∀ t ∈ Icc a b, R ≤ dist p (γ t)) (ha : dist p (γ a) = R) (hb : dist p (γ b) = R) {k : ℕ}
    (hk : 0 < k) (hLR : R ≤ L) (hkR : k ^ 2 * δ ≤ R) (hne : γ a ≠ γ b)
    (hγ : IsQuasiGeodesicOn C γ (Icc a b)) : (k : ℝ) / 10 ≤ C := by
  have h1 := lemma_8_4_22 h hab hγ.continuousOn hL hR ha hb hk hLR hkR
  have h2 := hγ.eVariationOn_le a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hd : 0 < dist (γ a) (γ b) := dist_pos.2 hne
  have hL0 : 0 < L := by
    by_contra! hL0
    exact hd.not_ge (h1.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL0))
  rw [hL] at h2
  have h3 : L ≤ C * dist (γ a) (γ b) := (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h2).resolve_right
    hL0.not_ge
  rw [div_mul_eq_mul_div, le_div_iff₀ hk'] at h1
  rw [div_le_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ hd
  linarith

/-- **Exercise 8.4.23** (pp. 291–292): let `γ₁` and `γ₂` be two hyperbolic rays that are orthogonal
to the segment `[γ₁(0) γ₂(0)]`, and let the length of this segment be `10`. Then the distance
`d(γ₁(T₁), γ₂(T₂))` is at least `T₁ + T₂`. -/
theorem exercise_8_4_23 {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : geodesicAngle g₁ (geodesicBetween (geodesicLine g₁ 0) (geodesicLine g₂ 0)) = Real.pi / 2)
    (h₂ : geodesicAngle (geodesicBetween (geodesicLine g₂ 0) (geodesicLine g₁ 0)) g₂ = Real.pi / 2)
    (hℓ : dist (geodesicLine g₁ 0) (geodesicLine g₂ 0) = 10) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (hT₂ : 0 ≤ T₂) : T₁ + T₂ ≤ dist (geodesicLine g₁ T₁) (geodesicLine g₂ T₂) := by
  refine add_le_dist_geodesicLine h₁ h₂ ?_ hT₁ hT₂
  rw [hℓ, Real.cosh_eq]
  linarith [Real.add_one_le_exp 10, Real.exp_pos (-10)]

/-- **Lemma 8.4.24** (p. 292): let `b₁` and `c₁` be closest points to `b` and `c` in the segment
`[b₁c₁]`, and `d(b₁, c₁) > 6δ`. Then `d(b, c) ≥ d(b, b₁) + d(c, c₁) - 6δ`. -/
theorem lemma_8_4_24 [IsGeodesicSpace X] (h : HasThinTriangles δ X) {b c b₁ c₁ : X} {S : Set X}
    (hS : IsSegment S b₁ c₁) (hb : ∀ x ∈ S, dist b b₁ ≤ dist b x)
    (hc : ∀ x ∈ S, dist c c₁ ≤ dist c x)
    (hd : 6 * δ < dist b₁ c₁) : dist b b₁ + dist c c₁ - 6 * δ ≤ dist b c := by
  have h1 := h.dist_add_dist_sub_le_of_infDist_eq hS
    (le_antisymm ((le_infDist hS.nonempty).2 fun _ hx ↦ hb _ hx)
      (infDist_le_dist_of_mem hS.left_mem))
    (le_antisymm ((le_infDist hS.nonempty).2 fun _ hx ↦ hc _ hx)
      (infDist_le_dist_of_mem hS.right_mem))
    hd
  linarith [h.nonneg]

/-- **Lemma 8.4.24** (p. 292): the inequality `d(b₁, c₁) ≥ 6δ` is not sufficient for `δ = 0`. In the
real line take `b = c = 1` and `b₁ = c₁ = 0`. -/
theorem lemma_8_4_24_strict : HasThinTriangles 0 ℝ ∧ IsSegment {0} (0 : ℝ) 0 ∧
    (∀ x ∈ ({0} : Set ℝ), dist (1 : ℝ) 0 ≤ dist 1 x) ∧ 6 * 0 ≤ dist (0 : ℝ) 0 ∧
    ¬ dist (1 : ℝ) 0 + dist (1 : ℝ) 0 - 6 * 0 ≤ dist (1 : ℝ) 1 := by
  refine ⟨by simpa using isGromovHyperbolicWith_zero_real.hasThinTriangles, isSegment_singleton 0,
    by simp, by simp, by simp⟩

end MetricGeometry
