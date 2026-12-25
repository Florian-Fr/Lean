module

public import TopComb.TransformationGroups.InvolutionOrder.FillingLineField
public import TopComb.TransformationGroups.InvolutionOrder.FillingRotation
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Complex functions with a given zero set of codimension two

Let `ν` be a map of `E = ℝⁿ⁺¹`, `n ≥ 2`, to a euclidean space `V` with zero set `F`, let `P_x ⊆ V`,
`x ∈ F`, be planes such that `ν` takes values close to `P_x` near `x` (relative to `|ν|`), and
`A : E → End(V)` a map such that `A_x` is a rotation of `P_x` by a right angle for `x ∈ F`.

For `z ∉ F` let `ℓ(z)` be the complex line of `w(z) = ν(z) - i A_z ν(z)` in the complexification of
`V`, and for `x ∈ F` that of the vectors `p - i A_x p`, `p ∈ P_x`. This is a continuous field of
lines on `E`. With a section `s` without zeros, `g = w / s` is a complex function with zero set `F`
and `|ν| ≤ |s| |g|`; moreover `g(z) = B_z(ν(z))` with real linear maps `B_z : V → ℂ` that depend
continuously on `z` (`TopComb.exists_quotient`).

If `ν` is smooth, then so is `z ↦ B_x(ν(z))`, and `g` can be replaced by a smooth function with the
same properties (`TopComb.exists_contDiff_of_quotient`).
-/

noncomputable section

open Set Topology Filter Metric Module

open scoped InnerProductSpace ContDiff Manifold

namespace TopComb

section Complexification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A complexification of a euclidean space**: a real linear map `c : V → ℂᴹ` with
`|a| ≤ |c(a) - i c(b)|`. -/
theorem exists_complexification (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ∃ (M : ℕ) (c : V →L[ℝ] EuclideanSpace ℂ (Fin M)),
      ∀ a b, ‖a‖ ≤ ‖c a - Complex.I • c b‖ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  let c₀ : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (finrank ℝ V)) :=
    { toFun := fun v => WithLp.toLp 2 fun i => ((e v i : ℝ) : ℂ)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun r v => by ext i; simp }
  refine ⟨_, LinearMap.toContinuousLinearMap c₀, fun a b => ?_⟩
  rw [← e.norm_map a, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h : (LinearMap.toContinuousLinearMap c₀ a - Complex.I • LinearMap.toContinuousLinearMap c₀ b)
      i = ((e a i : ℝ) : ℂ) - Complex.I * ((e b i : ℝ) : ℂ) := rfl
  rw [h]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The map `v ↦ c(v) - i c(A v)`. -/
def holPart (c : V →L[ℝ] W) (A : V →L[ℝ] V) : V →L[ℝ] W :=
  c - Complex.I • c.comp A

theorem holPart_apply (c : V →L[ℝ] W) (A : V →L[ℝ] V) (v : V) :
    holPart c A v = c v - Complex.I • c (A v) := rfl

theorem holPart_add (c : V →L[ℝ] W) {A : V →L[ℝ] V} {p : V} (h : A (A p) = -p) (a b : ℝ) :
    holPart c A (a • p + b • A p) = (a + b * Complex.I : ℂ) • holPart c A p := by
  have h1 : ∀ (r : ℝ) (w : W), r • w = (r : ℂ) • w := fun r w => (Complex.coe_smul r w).symm
  rw [holPart_apply, holPart_apply, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h,
    map_add, map_smul, map_smul, map_neg, h1, h1, h1, h1]
  generalize c p = u, c (A p) = w
  match_scalars
  · linear_combination
  · linear_combination (b : ℂ) * Complex.I_mul_I

theorem continuous_holPart (c : V →L[ℝ] W) : Continuous (holPart c) := by
  unfold holPart
  fun_prop

end Complexification

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The quotient of a map by its complex line field.** Let `ν : ℝⁿ⁺¹ → V` be a map and `A_z` a
continuous family of endomorphisms of `V`, such that at the zeros `x` of `ν` the endomorphism `A_x`
is a rotation of a plane `P_x` by a right angle, and near `x` there are nonzero vectors
`p ∈ P_x` and `p' = ν(z)`, or `p' ∈ P_z` if `ν(z) = 0`, with `|p' - p| ≤ ε |p|`. For `|z| ≥ R` let
`A_z = A₀`, and let `ν(z)`, `P_z` be in the span of `p₀`, `A₀ p₀`, where `A₀² p₀ = - p₀ ≠ 0`.

There are real linear maps `B_z : V → ℂ`, continuous in `z`, with `|ν(z)| ≤ C(z) |B_z(ν(z))|`, `C`
continuous, and `B_z(a p₀ + b A₀ p₀) = a + b i` for `|z| ≥ R + 1`. -/
theorem exists_quotient (hn : 2 ≤ n) {ν : EuclideanSpace ℝ (Fin (n + 1)) → V} (hν : Continuous ν)
    {P : EuclideanSpace ℝ (Fin (n + 1)) → Submodule ℝ V}
    {A : EuclideanSpace ℝ (Fin (n + 1)) → V →L[ℝ] V} (hAc : Continuous A)
    (hP : ∀ x, ν x = 0 → finrank ℝ (P x) = 2) (hA : ∀ x, ν x = 0 → IsPlaneRot (P x) (A x))
    (hdir : ∀ x, ν x = 0 → ∀ ε > 0, ∀ᶠ z in 𝓝 x, ∃ p ∈ P x, p ≠ 0 ∧ ∃ p' ≠ 0,
      (ν z = 0 → p' ∈ P z) ∧ (ν z ≠ 0 → p' = ν z) ∧ ‖p' - p‖ ≤ ε * ‖p‖) {R : ℝ} (hR : 0 < R)
    {p₀ : V} (hp₀ : p₀ ≠ 0) {A₀ : V →L[ℝ] V} (hA₀ : A₀ (A₀ p₀) = -p₀)
    (hAR : ∀ z, R ≤ ‖z‖ → A z = A₀)
    (hνR : ∀ z, R ≤ ‖z‖ → ν z ≠ 0 → ∃ a b : ℝ, ν z = a • p₀ + b • A₀ p₀)
    (hPR : ∀ z, R ≤ ‖z‖ → ν z = 0 → ∀ p ∈ P z, ∃ a b : ℝ, p = a • p₀ + b • A₀ p₀) :
    ∃ (B : EuclideanSpace ℝ (Fin (n + 1)) → V →L[ℝ] ℂ) (C : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      Continuous B ∧ Continuous C ∧ (∀ z, ‖ν z‖ ≤ C z * ‖B z (ν z)‖) ∧
        ∀ z, R + 1 ≤ ‖z‖ → ∀ a b : ℝ, B z (a • p₀ + b • A₀ p₀) = a + b * Complex.I := by
  obtain ⟨M, c, hc⟩ := exists_complexification V
  have hle : ∀ (A : V →L[ℝ] V) (v : V), ‖v‖ ≤ ‖holPart c A v‖ := fun A v => hc v (A v)
  have h00 : ∀ (A : V →L[ℝ] V) {v : V}, v ≠ 0 → holPart c A v ≠ 0 := fun A v hv h => by
    have h1 := hle A v
    rw [h, norm_zero] at h1
    exact hv (norm_le_zero_iff.1 h1)
  let dir : EuclideanSpace ℝ (Fin (n + 1)) → Set V := fun z =>
    {p | p ≠ 0 ∧ (ν z = 0 → p ∈ P z) ∧ (ν z ≠ 0 → p = ν z)}
  let D : EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℂ (Fin M)) := fun z =>
    holPart c (A z) '' dir z
  have key : (∀ z, (D z).Nonempty) ∧ (∀ z, ∀ w ∈ D z, w ≠ 0) ∧
      (∀ z, ∀ w ∈ D z, ∀ w' ∈ D z, ∃ ζ : ℂ, w' = ζ • w) ∧
      (∀ x, ∀ ε > 0, ∀ᶠ z in 𝓝 x, ∃ w ∈ D x, ∃ w' ∈ D z, ‖w' - w‖ ≤ ε * ‖w‖) ∧
      ∀ z, R ≤ ‖z‖ → ∀ w ∈ D z, ∃ ζ : ℂ, w = ζ • holPart c A₀ p₀ := by
    refine ⟨fun z => ?_, ?_, ?_, ?_, ?_⟩
    · by_cases h : ν z = 0
      · obtain ⟨p, hp, q, -, h0, -⟩ := hA z h
        exact ⟨_, p, ⟨fun h1 => h0 (by simp [gramDet, h1]), fun _ => hp,
          fun h' => absurd h h'⟩, rfl⟩
      · exact ⟨_, ν z, ⟨h, fun h' => absurd h' h, fun _ => rfl⟩, rfl⟩
    · rintro z _ ⟨p, hp, rfl⟩
      exact h00 _ hp.1
    · rintro z _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
      by_cases h : ν z = 0
      · obtain ⟨a, b, h1⟩ := (hA z h).exists_eq_add (hP z h) (hp.2.1 h) hp.1 (hp'.2.1 h)
        exact ⟨_, by rw [h1]; exact holPart_add c ((hA z h).apply_apply (hP z h) (hp.2.1 h)) a b⟩
      · exact ⟨1, by rw [hp.2.2 h, hp'.2.2 h, one_smul]⟩
    · intro x ε hε
      by_cases h : ν x = 0
      · let K := (‖c‖ + 1) * (‖A x‖ + 3)
        have hK : 0 < K := by positivity
        have hε' : 0 < ε / K := div_pos hε hK
        have h1 : ∀ᶠ z in 𝓝 x, ‖A z - A x‖ < min 1 (ε / K) := by
          have := (hAc.tendsto x).eventually (ball_mem_nhds _ (lt_min one_pos hε'))
          exact this.mono fun z hz => mem_ball_iff_norm.1 hz
        filter_upwards [h1, hdir x h _ hε'] with z hz ⟨p, hp, hp0, p', hp'0, hp₁, hp₂, hpp⟩
        refine ⟨_, ⟨p, ⟨hp0, fun _ => hp, fun h' => absurd h h'⟩, rfl⟩, _,
          ⟨p', ⟨hp'0, hp₁, hp₂⟩, rfl⟩, ?_⟩
        have h2 : ‖A z‖ ≤ ‖A x‖ + 1 := by
          have := norm_le_norm_add_norm_sub' (A z) (A x)
          linarith [min_le_left 1 (ε / K)]
        have h3 : ‖A z p' - A x p‖ ≤ (‖A x‖ + 2) * (ε / K * ‖p‖) := by
          have e : A z p' - A x p = A z (p' - p) + (A z - A x) p := by
            rw [map_sub, sub_apply]
            abel
          rw [e]
          refine (norm_add_le _ _).trans ?_
          have h4 : ‖A z (p' - p)‖ ≤ (‖A x‖ + 1) * (ε / K * ‖p‖) :=
            ((A z).le_opNorm _).trans (mul_le_mul h2 hpp (norm_nonneg _) (by positivity))
          have h5 : ‖(A z - A x) p‖ ≤ ε / K * ‖p‖ := ((A z - A x).le_opNorm p).trans
            (mul_le_mul_of_nonneg_right (hz.le.trans (min_le_right _ _)) (norm_nonneg _))
          linarith
        have e : holPart c (A z) p' - holPart c (A x) p =
            c (p' - p) - Complex.I • c (A z p' - A x p) := by
          rw [holPart_apply, holPart_apply, map_sub, map_sub, smul_sub]
          abel
        rw [e]
        calc ‖c (p' - p) - Complex.I • c (A z p' - A x p)‖
            ≤ ‖c (p' - p)‖ + ‖c (A z p' - A x p)‖ := by
              refine (norm_sub_le _ _).trans (le_of_eq ?_)
              rw [norm_smul, Complex.norm_I, one_mul]
          _ ≤ ‖c‖ * (ε / K * ‖p‖) + ‖c‖ * ((‖A x‖ + 2) * (ε / K * ‖p‖)) :=
              add_le_add (c.le_opNorm_of_le hpp) (c.le_opNorm_of_le h3)
          _ = ‖c‖ * (‖A x‖ + 3) * (ε / K * ‖p‖) := by ring
          _ ≤ K * (ε / K * ‖p‖) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε * ‖p‖ := by field_simp
          _ ≤ ε * ‖holPart c (A x) p‖ := mul_le_mul_of_nonneg_left (hle _ _) hε.le
      · have h1 : Continuous fun z => holPart c (A z) (ν z) :=
          ((continuous_holPart c).comp hAc).clm_apply hν
        have h2 : 0 < ε * ‖holPart c (A x) (ν x)‖ := mul_pos hε (norm_pos_iff.2 (h00 _ h))
        filter_upwards [(h1.tendsto x).eventually (ball_mem_nhds _ h2),
          hν.continuousAt.eventually_ne h] with z hz hz0
        exact ⟨_, ⟨ν x, ⟨h, fun h' => absurd h' h, fun _ => rfl⟩, rfl⟩, _,
          ⟨ν z, ⟨hz0, fun h' => absurd h' hz0, fun _ => rfl⟩, rfl⟩, (mem_ball_iff_norm.1 hz).le⟩
    · rintro z hz _ ⟨p, hp, rfl⟩
      have h1 : ∃ a b : ℝ, p = a • p₀ + b • A₀ p₀ := by
        by_cases h : ν z = 0
        · exact hPR z hz h p (hp.2.1 h)
        · rw [hp.2.2 h]
          exact hνR z hz h
      obtain ⟨a, b, rfl⟩ := h1
      exact ⟨_, by rw [hAR z hz]; exact holPart_add c hA₀ a b⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := key
  obtain ⟨s, hs, hs', hsR⟩ := exists_lineSection_eq_const hn h₁ h₂ h₃ h₄ hR (h00 _ hp₀) h₅
  have hs0 : ∀ z, (‖s z‖ ^ 2 : ℝ) ≠ 0 := fun z =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hs' z).1)
  let B : EuclideanSpace ℝ (Fin (n + 1)) → V →L[ℝ] ℂ := fun z => (‖s z‖ ^ 2 : ℝ)⁻¹ •
    ((innerSL ℂ (s z)).restrictScalars ℝ).comp (holPart c (A z))
  have hB : ∀ z v (ζ : ℂ), holPart c (A z) v = ζ • s z → B z v = ζ := fun z v ζ h => by
    change (‖s z‖ ^ 2 : ℝ)⁻¹ • ⟪s z, holPart c (A z) v⟫_ℂ = ζ
    rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.real_smul]
    have h1 : ((‖s z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs0 z)
    push_cast at h1 ⊢
    rw [mul_comm ζ]
    exact inv_mul_cancel_left₀ h1 ζ
  refine ⟨B, fun z => ‖s z‖, ?_, hs.norm, fun z => ?_, fun z hz a b => ?_⟩
  · refine ((hs.norm.pow 2).inv₀ hs0).smul (Continuous.clm_comp ?_
      ((continuous_holPart c).comp hAc))
    exact (ContinuousLinearMap.restrictScalarsL ℂ _ ℂ ℝ ℝ).continuous.comp
      ((innerSL ℂ).continuous.comp hs)
  · by_cases h : ν z = 0
    · simp [h]
    · obtain ⟨ζ, hζ⟩ := (hs' z).2 _ ⟨ν z, ⟨h, fun h' => absurd h' h, fun _ => rfl⟩, rfl⟩
      rw [hB z _ ζ hζ]
      refine (hle (A z) _).trans (le_of_eq ?_)
      rw [hζ, norm_smul, mul_comm]
  · refine hB z _ _ ?_
    rw [hsR z hz, hAR z (by linarith)]
    exact holPart_add c hA₀ a b

section Smoothing

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Smooth functions with a given zero set**: let `ν : E → V` be smooth and `g(z) = B_z(ν(z))`
with real linear maps `B_z : V → ℂ` that depend continuously on `z`, and `|ν| ≤ C |g|` with a
continuous function `C`. If `g` is equal to a smooth function `c` for `|z| ≥ R`, then there is a
smooth function `G` with the same zeros as `ν`, with `|ν| ≤ 2 |C| |G|` and `G = c` for
`|z| ≥ R + 1`. -/
theorem exists_contDiff_of_quotient {ν : E → V} (hν : ContDiff ℝ ∞ ν) {B : E → V →L[ℝ] ℂ}
    (hB : Continuous B) {C : E → ℝ} (hC : Continuous C) (hBC : ∀ z, ‖ν z‖ ≤ C z * ‖B z (ν z)‖)
    {c : E → ℂ} {R : ℝ} (hc : ∀ z, R < ‖z‖ → ContDiffAt ℝ ∞ c z)
    (hBc : ∀ z, R ≤ ‖z‖ → B z (ν z) = c z) :
    ∃ G : E → ℂ, ContDiff ℝ ∞ G ∧ (∀ z, G z = 0 ↔ ν z = 0) ∧
      (∀ z, ‖ν z‖ ≤ 2 * |C z| * ‖G z‖) ∧ ∀ z, R + 1 ≤ ‖z‖ → G z = c z := by
  classical
  let g : E → ℂ := fun z => B z (ν z)
  have hg : Continuous g := hB.clm_apply hν.continuous
  have hBC' : ∀ z, ‖ν z‖ ≤ |C z| * ‖g z‖ := fun z =>
    (hBC z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  let t : E → Set ℂ := fun z => if R + 1 ≤ ‖z‖ then {c z} else closedBall (g z) (‖g z‖ / 2)
  have ht : ∀ z, Convex ℝ (t z) := fun z => by
    by_cases h : R + 1 ≤ ‖z‖
    · simpa only [t, h, ite_true] using convex_singleton _
    · simpa only [t, h, ite_false] using convex_closedBall _ _
  have hsub : ∀ z, t z ⊆ closedBall (g z) (‖g z‖ / 2) := fun z u hu => by
    by_cases h : R + 1 ≤ ‖z‖
    · have h1 : u = c z := by simpa only [t, h, ite_true, mem_singleton_iff] using hu
      rw [h1, ← hBc z (by linarith)]
      exact mem_closedBall_self (by positivity)
    · simpa only [t, h, ite_false] using hu
  have hR : ∀ z, ‖z‖ < R + 1 → t z = closedBall (g z) (‖g z‖ / 2) := fun z hz =>
    ite_eq_right (not_le.2 hz)
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, E)) (n := ⊤) ht
    fun x => by
    by_cases hx : R < ‖x‖
    · refine ⟨{z | R < ‖z‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds hx, c,
        fun z hz => (hc z hz).contMDiffAt.contMDiffWithinAt, fun z hz => ?_⟩
      by_cases h : R + 1 ≤ ‖z‖
      · simp only [t, h, ite_true, mem_singleton_iff]
      · simp only [t, h, ite_false]
        rw [← hBc z (le_of_lt hz)]
        exact mem_closedBall_self (by positivity)
    have hx' : ∀ᶠ z in 𝓝 x, ‖z‖ < R + 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖x‖ < R + 1 by linarith)
    by_cases h0 : ν x = 0
    · have h1 : Continuous fun z => ‖B x - B z‖ * |C z| := by fun_prop
      have h2 : ∀ᶠ z in 𝓝 x, ‖B x - B z‖ * |C z| < 1 / 2 := by
        refine (h1.tendsto x).eventually (gt_mem_nhds ?_)
        simp
      refine ⟨_, inter_mem hx' h2, fun z => B x (ν z),
        ((B x).contDiff.comp hν).contMDiff.contMDiffOn, fun z hz => ?_⟩
      rw [hR z hz.1, mem_closedBall, dist_eq_norm, ← sub_apply]
      calc ‖(B x - B z) (ν z)‖ ≤ ‖B x - B z‖ * (|C z| * ‖g z‖) :=
            (B x - B z).le_opNorm_of_le (hBC' z)
        _ = ‖B x - B z‖ * |C z| * ‖g z‖ := (mul_assoc _ _ _).symm
        _ ≤ 1 / 2 * ‖g z‖ := mul_le_mul_of_nonneg_right (le_of_lt hz.2) (norm_nonneg _)
        _ = ‖g z‖ / 2 := by ring
    · have hgx : 0 < ‖g x‖ := by
        refine norm_pos_iff.2 fun h => h0 ?_
        have := hBC' x
        rwa [h, norm_zero, mul_zero, norm_le_zero_iff] at this
      have h1 : Continuous fun z => ‖g x - g z‖ - ‖g z‖ / 2 := by fun_prop
      have h2 : ∀ᶠ z in 𝓝 x, ‖g x - g z‖ - ‖g z‖ / 2 < 0 := by
        refine (h1.tendsto x).eventually (gt_mem_nhds ?_)
        rw [sub_self, norm_zero]
        linarith
      refine ⟨_, inter_mem hx' h2, fun _ => g x, contMDiffOn_const, fun z hz => ?_⟩
      rw [hR z hz.1, mem_closedBall, dist_eq_norm]
      linarith [show ‖g x - g z‖ - ‖g z‖ / 2 < 0 from hz.2]
  have hd : ∀ z, ‖G z - g z‖ ≤ ‖g z‖ / 2 := fun z => mem_closedBall_iff_norm.1 (hsub z (hG z))
  have hd' : ∀ z, ‖g z‖ ≤ 2 * ‖G z‖ := fun z => by
    have h1 := norm_sub_norm_le (g z) (G z)
    rw [norm_sub_rev] at h1
    linarith [hd z]
  have hνG : ∀ z, ‖ν z‖ ≤ 2 * |C z| * ‖G z‖ := fun z => by
    have := mul_le_mul_of_nonneg_left (hd' z) (abs_nonneg (C z))
    linarith [hBC' z]
  refine ⟨G, G.contMDiff.contDiff, fun z => ⟨fun h => ?_, fun h => ?_⟩, hνG, fun z hz => ?_⟩
  · have := hνG z
    rwa [h, norm_zero, mul_zero, norm_le_zero_iff] at this
  · have h1 : g z = 0 := by simp only [g, h, map_zero]
    have h2 := hd z
    rwa [h1, sub_zero, norm_zero, zero_div, norm_le_zero_iff] at h2
  · have := hG z
    simpa only [t, hz, ite_true, mem_singleton_iff] using this

omit [FiniteDimensional ℝ E] in
/-- If `|ν| ≤ C |G|` near a zero of `G`, then the kernel of the derivative of `G` is contained in
that of `ν`. -/
theorem fderiv_apply_eq_zero_of_norm_le {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {ν : E → V} {G : E → V'} {C : E → ℝ} {x : E}
    (hν : DifferentiableAt ℝ ν x) (hG : DifferentiableAt ℝ G x) (hC : ContinuousAt C x)
    (h : ∀ᶠ z in 𝓝 x, ‖ν z‖ ≤ C z * ‖G z‖) (hx : G x = 0) {v : E} (hv : fderiv ℝ G x v = 0) :
    fderiv ℝ ν x v = 0 := by
  have hνx : ν x = 0 := by simpa [hx] using h.self_of_nhds
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have h1 := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hx0.symm ▸ hν.hasFDerivAt :
    HasFDerivAt ν (fderiv ℝ ν x) (x + (0 : ℝ) • v)) hl).tendsto_slope
  have h2 := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hx0.symm ▸ hG.hasFDerivAt :
    HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v)) hl).tendsto_slope
  have h3 : Tendsto (fun t : ℝ => C (x + t • v)) (𝓝[≠] 0) (𝓝 (C x)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h4 : ContinuousAt (fun t : ℝ => C (x + t • v)) 0 :=
      ContinuousAt.comp (g := C) (hx0.symm ▸ hC) hl.continuousAt
    simpa [ContinuousAt] using h4
  have h5 := h3.mul h2.norm
  rw [hv, norm_zero, mul_zero] at h5
  have h7 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖ν (x + t • v)‖ ≤ C (x + t • v) * ‖G (x + t • v)‖ := by
    rw [← hx0] at h
    exact nhdsWithin_le_nhds (hl.continuousAt.eventually h)
  refine tendsto_nhds_unique h1 (squeeze_zero_norm' ?_ h5)
  filter_upwards [h7] with t ht
  simp only [slope_def_module, Function.comp_apply, hx0, hνx, hx, sub_zero, norm_smul]
  have := mul_le_mul_of_nonneg_left ht (norm_nonneg t⁻¹)
  linarith

end Smoothing

end TopComb
