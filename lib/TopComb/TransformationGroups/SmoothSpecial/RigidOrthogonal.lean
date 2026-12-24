module

public import TopComb.TransformationGroups.SmoothSpecial.Rigidity
public import TopComb.TransformationGroups.OverHigherDisksTwisted
public import TopComb.TransformationGroups.BrieskornOrthogonal

/-!
# The pair `(O(k), O(k - 1))` is rigid

Let `K` be a compact group with a surjective representation `τ : K → O(k)` and let `H` be the
isotropy group of a unit vector `e ∈ ℝᵏ`. Every representation `ρ : K → O(n)` that is transitive on
the unit sphere and has `H` as the isotropy group of a unit vector `v` is equivalent to `τ`, by a
linear map with `e ↦ v` (`TopComb.exists_linearMap_of_surjective`). Hence the pair `(K, H)` is rigid
(`TopComb.isRigidPair_of_surjective`). This applies to `K = O(n - 1)` and `H = O(n - 2)` in
`G = O(n)`, the isotropy groups of the special `O(n)`-manifolds in Sections VI.6 and VI.7 of
G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972
(`TopComb.isRigidPair_orthogonalStabilizer`).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Topology Filter Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### A functional equation -/

/-- **The functional equation of the cosine.** A continuous solution of
`c(a + b) + c(a - b) = 2 c(a) c(b)` with `c(0) = 1` and `c(π) = -1` that is different from `-1`
between `0` and `π` is the cosine. -/
theorem eq_cos_of_add_sub {c : ℝ → ℝ} (hc : Continuous c) (h0 : c 0 = 1)
    (hadd : ∀ a b, c (a + b) + c (a - b) = 2 * c a * c b) (hpi : c Real.pi = -1)
    (hne : ∀ s, 0 < s → s < Real.pi → c s ≠ -1) (s : ℝ) : c s = Real.cos s := by
  have hdouble : ∀ s, c (2 * s) = 2 * c s ^ 2 - 1 := fun s ↦ by
    have h1 := hadd s s
    rw [sub_self, h0, ← two_mul] at h1
    linarith
  have hpos : ∀ s, 0 ≤ s → s < Real.pi / 2 → 0 < c s := by
    intro s hs hs'
    by_contra hle
    obtain ⟨t, ht, ht0⟩ : (0 : ℝ) ∈ c '' Icc 0 s :=
      intermediate_value_Icc' hs hc.continuousOn ⟨not_lt.1 hle, by rw [h0]; exact zero_le_one⟩
    have ht1 : t ≠ 0 := by
      rintro rfl
      rw [h0] at ht0
      exact one_ne_zero ht0
    refine hne (2 * t) (by linarith [lt_of_le_of_ne ht.1 ht1.symm]) (by linarith [ht.2]) ?_
    rw [hdouble, ht0]
    norm_num
  have hhalf : ∀ n : ℕ, c (Real.pi / 2 ^ (n + 1)) = Real.cos (Real.pi / 2 ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, pow_one, Real.cos_pi_div_two]
      have h1 := hdouble (Real.pi / 2)
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, hpi] at h1
      have h2 : c (Real.pi / 2) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    | succ n ih =>
      have h1 : 0 < Real.pi / 2 ^ (n + 1 + 1) := by positivity
      have h2 : Real.pi / 2 ^ (n + 1 + 1) < Real.pi / 2 := by
        refine div_lt_div_of_pos_left Real.pi_pos two_pos ?_
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ < 2 ^ (n + 1 + 1) := pow_lt_pow_right₀ one_lt_two (by omega)
      have h3 : 2 * (Real.pi / 2 ^ (n + 1 + 1)) = Real.pi / 2 ^ (n + 1) := by
        rw [pow_succ _ (n + 1)]
        field_simp
      have h4 := hdouble (Real.pi / 2 ^ (n + 1 + 1))
      have h5 := Real.cos_two_mul (Real.pi / 2 ^ (n + 1 + 1))
      rw [h3, ih] at h4
      rw [h3] at h5
      have h6 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
      refine (sq_eq_sq₀ (hpos _ h1.le h2).le h6.le).1 (by linarith)
  have hmul : ∀ (n j : ℕ), c (j * (Real.pi / 2 ^ (n + 1))) =
      Real.cos (j * (Real.pi / 2 ^ (n + 1))) := by
    intro n j
    set a := Real.pi / 2 ^ (n + 1)
    induction j using Nat.twoStepInduction with
    | zero => simp [h0]
    | one =>
      rw [Nat.cast_one, one_mul]
      exact hhalf n
    | more j ih1 ih2 =>
      have h1 := hadd ((j + 1 : ℕ) * a) a
      have h2 := Real.cos_add ((j + 1 : ℕ) * a) a
      have h3 := Real.cos_sub ((j + 1 : ℕ) * a) a
      rw [show ((j + 1 : ℕ) : ℝ) * a + a = (j + 2 : ℕ) * a by push_cast; ring] at h1 h2
      rw [show ((j + 1 : ℕ) : ℝ) * a - a = j * a by push_cast; ring] at h1 h3
      rw [ih1, ih2, show c a = Real.cos a from hhalf n] at h1
      linarith
  have hnonneg : ∀ s, 0 ≤ s → c s = Real.cos s := by
    intro s hs
    have h1 : Tendsto (fun n : ℕ ↦ Real.pi / 2 ^ (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun n : ℕ ↦ (⌊s / (Real.pi / 2 ^ (n + 1))⌋₊ : ℝ) * (Real.pi / 2 ^ (n + 1)))
        atTop (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ s - Real.pi / 2 ^ (n + 1))
        (h := fun _ ↦ s) (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds
        (fun n ↦ ?_) fun n ↦ ?_
      · have h3 : 0 < Real.pi / 2 ^ (n + 1) := by positivity
        have h4 := Nat.lt_floor_add_one (s / (Real.pi / 2 ^ (n + 1)))
        rw [div_lt_iff₀ h3] at h4
        change s - Real.pi / 2 ^ (n + 1) ≤ _
        linarith
      · have h3 : 0 < Real.pi / 2 ^ (n + 1) := by positivity
        exact (le_div_iff₀ h3).1 (Nat.floor_le (div_nonneg hs h3.le))
    refine tendsto_nhds_unique ((hc.tendsto s).comp h2) ?_
    exact ((Real.continuous_cos.tendsto s).comp h2).congr fun n ↦ (hmul n _).symm
  rcases le_total 0 s with hs | hs
  · exact hnonneg s hs
  · have h1 := hadd 0 s
    rw [zero_add, zero_sub, h0] at h1
    rw [show c s = c (-s) by linarith, hnonneg _ (neg_nonneg.2 hs), Real.cos_neg]

/-! ### Equivariant maps of spheres -/

section Sphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The reflection `x ↦ x - 2 ⟨w, x⟩ w`. -/
def sphereReflection (w x : E) : E := x - (2 * ⟪w, x⟫) • w

/-- **Maps of spheres that are compatible with reflections are linear.** Let `f` be a map from the
unit sphere of `E` to the unit sphere of `F` that is continuous, injective, and satisfies
`f(-u) = -f(u)` and `f(s_w u) = s_{f(w)} f(u)` for the reflections `s_w`. Then `f` preserves the
inner products. -/
theorem inner_eq_of_sphereReflection {f : E → F} (hfc : ContinuousOn f (Metric.sphere 0 1))
    (hf1 : ∀ u, ‖u‖ = 1 → ‖f u‖ = 1) (hinj : ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → f u = f w → u = w)
    (hneg : ∀ u, ‖u‖ = 1 → f (-u) = -f u)
    (hrefl : ∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → f (sphereReflection w u) = sphereReflection (f w) (f u))
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ⟪f u, f w⟫ = ⟪u, w⟫ := by
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  set z := u - ⟪w, u⟫ • w with hz
  have hwz : ⟪w, z⟫ = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, hww, mul_one, sub_self]
  have hzz : ‖z‖ ^ 2 = 1 - ⟪w, u⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hz, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, huu, hww,
      real_inner_comm w u]
    simp only [conj_trivial]
    ring
  rcases eq_or_ne z 0 with h0 | h0
  · -- The vectors are linearly dependent.
    have h1 : u = ⟪w, u⟫ • w := sub_eq_zero.1 h0
    have h2 : ⟪w, u⟫ = 1 ∨ ⟪w, u⟫ = -1 := by
      rw [h0, norm_zero] at hzz
      exact mul_self_eq_one_iff.1 (by rw [← sq]; linarith)
    have hfw : ⟪f w, f w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf1 w hw, one_pow]
    rcases h2 with h2 | h2
    · rw [h2, one_smul] at h1
      rw [h1, hfw, hww]
    · rw [h2, neg_one_smul] at h1
      rw [h1, hneg w hw, inner_neg_left, inner_neg_left, hfw, hww]
  -- The circle through `w` and `u`.
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  obtain ⟨e, he, hee, hwe⟩ : ∃ e : E, ‖z‖ • e = z ∧ ⟪e, e⟫ = 1 ∧ ⟪w, e⟫ = 0 := by
    refine ⟨‖z‖⁻¹ • z, smul_inv_smul₀ hzn z, ?_, by rw [inner_smul_right, hwz, mul_zero]⟩
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn, one_pow]
  have hew : ⟪e, w⟫ = 0 := by rw [real_inner_comm, hwe]
  let x : ℝ → E := fun θ ↦ Real.cos θ • w + Real.sin θ • e
  have hxx : ∀ a b, ⟪x a, x b⟫ = Real.cos (a - b) := fun a b ↦ by
    simp only [x, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hww, hee, hwe,
      hew, conj_trivial, Real.cos_sub]
    ring
  have hx1 : ∀ a, ‖x a‖ = 1 := fun a ↦ by
    have h1 := hxx a a
    rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hxc : Continuous x := by fun_prop
  have hfx : Continuous fun a ↦ f (x a) :=
    hfc.comp_continuous hxc fun a ↦ mem_sphere_zero_iff_norm.2 (hx1 a)
  have hff : ∀ a, ⟪f (x a), f (x a)⟫ = 1 := fun a ↦ by
    rw [real_inner_self_eq_norm_sq, hf1 _ (hx1 a), one_pow]
  -- The reflections of the circle.
  have hrx : ∀ ψ θ, sphereReflection (x ψ) (x θ) = -x (2 * ψ - θ) := fun ψ θ ↦ by
    have h1 : 2 * Real.cos (ψ - θ) * Real.cos ψ = Real.cos (2 * ψ - θ) + Real.cos θ := by
      rw [show 2 * ψ - θ = ψ + (ψ - θ) by ring, Real.cos_add,
        show Real.cos θ = Real.cos (ψ - (ψ - θ)) by rw [sub_sub_cancel], Real.cos_sub ψ (ψ - θ)]
      ring
    have h2 : 2 * Real.cos (ψ - θ) * Real.sin ψ = Real.sin (2 * ψ - θ) + Real.sin θ := by
      rw [show 2 * ψ - θ = ψ + (ψ - θ) by ring, Real.sin_add,
        show Real.sin θ = Real.sin (ψ - (ψ - θ)) by rw [sub_sub_cancel], Real.sin_sub ψ (ψ - θ)]
      ring
    rw [sphereReflection, hxx]
    simp only [x]
    rw [smul_add, smul_smul, smul_smul, h1, h2]
    module
  have hfr : ∀ ψ θ, f (x (2 * ψ - θ)) + f (x θ) = (2 * ⟪f (x ψ), f (x θ)⟫) • f (x ψ) := by
    intro ψ θ
    have h1 := hrefl (x ψ) (x θ) (hx1 ψ) (hx1 θ)
    rw [hrx, hneg _ (hx1 _), sphereReflection] at h1
    rw [← sub_eq_zero] at h1 ⊢
    rw [← neg_eq_zero, ← h1]
    abel
  have hinv : ∀ ψ a b, ⟪f (x (2 * ψ - a)), f (x (2 * ψ - b))⟫ = ⟪f (x a), f (x b)⟫ := by
    intro ψ a b
    rw [eq_sub_of_add_eq (hfr ψ a), eq_sub_of_add_eq (hfr ψ b)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hff,
      conj_trivial, real_inner_comm (f (x ψ)) (f (x a))]
    ring
  let c : ℝ → ℝ := fun s ↦ ⟪f (x s), f (x 0)⟫
  have hc : ∀ a b, ⟪f (x a), f (x b)⟫ = c (b - a) := by
    intro a b
    have h1 := hinv (a / 2) a b
    rw [show 2 * (a / 2) - a = 0 by ring, show 2 * (a / 2) - b = a - b by ring] at h1
    have h2 := hinv 0 0 (a - b)
    rw [show 2 * (0 : ℝ) - 0 = 0 by ring, show 2 * 0 - (a - b) = b - a by ring] at h2
    rw [← h1, ← h2]
    exact real_inner_comm _ _
  have hpi : x Real.pi = -x 0 := by simp [x]
  have hcos : ∀ s, c s = Real.cos s := by
    refine eq_cos_of_add_sub (hfx.inner continuous_const) (hff 0) (fun a b ↦ ?_) ?_
      fun s hs hs' h ↦ ?_
    · have h1 := congrArg (fun y ↦ ⟪y, f (x 0)⟫) (hfr a (a - b))
      beta_reduce at h1
      rw [inner_add_left, inner_smul_left, show 2 * a - (a - b) = a + b by ring, real_inner_comm,
        real_inner_comm (f (x 0)), hc a (a - b), conj_trivial] at h1
      have h2 : c (a - b - a) = c b := by
        have h3 := hc a (a - b)
        rw [real_inner_comm, hc] at h3
        rw [← h3, show a - (a - b) = b by ring]
      rw [h2] at h1
      change c (a + b) + c (a - b) = 2 * c a * c b
      change _ = 2 * c b * c a at h1
      have h4 : ⟪f (x 0), f (x (a + b))⟫ = c (a + b) := real_inner_comm _ _
      have h5 : ⟪f (x 0), f (x (a - b))⟫ = c (a - b) := real_inner_comm _ _
      linarith
    · change ⟪f (x Real.pi), f (x 0)⟫ = -1
      rw [hpi, hneg _ (hx1 0), inner_neg_left, hff]
    · have h1 : f (x s) = f (-x 0) := by
        rw [hneg _ (hx1 0), ← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff,
          ← real_inner_self_eq_norm_sq, sub_neg_eq_add, inner_add_left, inner_add_right,
          inner_add_right, hff, hff, real_inner_comm (f (x s)), show ⟪f (x s), f (x 0)⟫ = -1 from h]
        norm_num
      have h2 := hinj _ _ (hx1 s) (by rw [norm_neg, hx1]) h1
      have h3 := hxx s 0
      rw [h2, inner_neg_left, hxx, sub_zero, sub_zero, Real.cos_zero] at h3
      have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi hs.le le_rfl hs'
      rw [Real.cos_pi] at h4
      linarith
  -- The vector `u` lies on the circle.
  have huw : u = ⟪w, u⟫ • w + ‖z‖ • e := by
    rw [he, hz]
    abel
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ, ⟪w, u⟫ = Real.cos θ ∧ ‖z‖ = Real.sin θ := by
    refine ⟨Real.arccos ⟪w, u⟫, (Real.cos_arccos ?_ ?_).symm, ?_⟩
    · nlinarith [sq_nonneg ‖z‖]
    · nlinarith [sq_nonneg ‖z‖]
    · rw [Real.sin_arccos, ← hzz, Real.sqrt_sq (norm_nonneg _)]
  have h1 : u = x θ := by
    rw [huw, hθ, hθ']
  have h2 : w = x 0 := by simp [x]
  rw [h1, h2]
  rw [hxx, sub_zero]
  exact hcos θ

end Sphere

/-! ### Representations with the isotropy group `O(k - 1)` -/

section Rep

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {k n : ℕ}
  {τ : K →* Matrix.orthogonalGroup (Fin k) ℝ} {ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ}
  {e : EuclideanSpace ℝ (Fin k)} {v : EuclideanSpace ℝ (Fin n)}

/-- **Representations with the isotropy group `O(k - 1)` are standard.** Let `τ : K → O(k)` be
surjective, let `ρ : K → O(n)` be transitive on the unit sphere, and let the unit vectors `e` and
`v` have the same isotropy group. Then `τ(k) e ↦ ρ(k) v` is linear. -/
theorem exists_linearMap_of_surjective (hτ : Continuous τ) (hτs : Surjective τ) (hρ : Continuous ρ)
    (hρt : IsSphereTransitive ρ) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hst : ∀ a, orthogonalOp τ a e = e ↔ orthogonalOp ρ a v = v) :
    ∃ T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ a, T (orthogonalOp τ a e) = orthogonalOp ρ a v := by
  classical
  have hinv : ∀ {n : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (a : K)
      (x : EuclideanSpace ℝ (Fin n)), orthogonalOp ρ a⁻¹ (orthogonalOp ρ a x) = x := fun ρ a x ↦ by
    rw [← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
    rfl
  -- All linear isometries of `ℝᵏ` are given by elements of `K`.
  have hiso : ∀ L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ∃ a : K, ∀ x, orthogonalOp τ a x = L x := fun L ↦ by
    obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq L
    obtain ⟨a, rfl⟩ := hτs A
    exact ⟨a, fun x ↦ hA x⟩
  have hs : ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 → ∃ a : K, ∀ x,
      orthogonalOp τ a x = sphereReflection w x := fun w hw ↦ by
    obtain ⟨a, ha⟩ := hiso (ℝ ∙ w)ᗮ.reflection
    refine ⟨a, fun x ↦ ?_⟩
    rw [ha, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hw,
      sphereReflection]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, neg_sub, two_smul, two_mul,
      add_smul]
  have hτt : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ∃ a : K, orthogonalOp τ a e = u :=
    fun u hu ↦ by
      obtain ⟨a, ha⟩ := hiso (ℝ ∙ (e - u))ᗮ.reflection
      exact ⟨a, by rw [ha, Submodule.reflection_sub (he.trans hu.symm)]⟩
  -- The map of the unit spheres.
  let f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := fun u ↦
    if h : ∃ a : K, orthogonalOp τ a e = u then orthogonalOp ρ h.choose v else 0
  have hfa : ∀ a, f (orthogonalOp τ a e) = orthogonalOp ρ a v := by
    intro a
    have h : ∃ b : K, orthogonalOp τ b e = orthogonalOp τ a e := ⟨a, rfl⟩
    have h1 : f (orthogonalOp τ a e) = orthogonalOp ρ h.choose v := dite_eq_left h
    have h2 : orthogonalOp τ (a⁻¹ * h.choose) e = e := by
      rw [orthogonalOp_mul_apply, h.choose_spec, hinv]
    have h3 := congrArg (orthogonalOp ρ a) ((hst _).1 h2)
    rwa [← orthogonalOp_mul_apply, mul_inv_cancel_left, ← h1] at h3
  have hfsmul : ∀ a u, ‖u‖ = 1 → f (orthogonalOp τ a u) = orthogonalOp ρ a (f u) := by
    intro a u hu
    obtain ⟨b, rfl⟩ := hτt u hu
    rw [← orthogonalOp_mul_apply, hfa, hfa, orthogonalOp_mul_apply]
  have hf1 : ∀ u, ‖u‖ = 1 → ‖f u‖ = 1 := by
    intro u hu
    obtain ⟨b, rfl⟩ := hτt u hu
    rw [hfa, norm_orthogonalOp_apply, hv]
  have hinj : ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → f u = f w → u = w := by
    intro u w hu hw h
    obtain ⟨a, rfl⟩ := hτt u hu
    obtain ⟨b, rfl⟩ := hτt w hw
    rw [hfa, hfa] at h
    have h1 : orthogonalOp ρ (b⁻¹ * a) v = v := by rw [orthogonalOp_mul_apply, h, hinv]
    have h2 := congrArg (orthogonalOp τ b) ((hst _).2 h1)
    rwa [← orthogonalOp_mul_apply, mul_inv_cancel_left] at h2
  have hsurj : ∀ y, ‖y‖ = 1 → ∃ u, ‖u‖ = 1 ∧ f u = y := by
    intro y hy
    obtain ⟨a, rfl⟩ := hρt v y hv hy
    exact ⟨_, by rw [norm_orthogonalOp_apply, he], hfa a⟩
  have hrr : ∀ w u : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 →
      sphereReflection w (sphereReflection w u) = u := by
    intro w u hw
    simp only [sphereReflection, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw]
    module
  have hneg : ∀ u, ‖u‖ = 1 → f (-u) = -f u := by
    intro u hu
    obtain ⟨u', hu', hfu'⟩ := hsurj (-f u) (by rw [norm_neg, hf1 u hu])
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    set z := u' - ⟪u, u'⟫ • u with hz
    have huz : ⟪u, z⟫ = 0 := by rw [hz, inner_sub_right, inner_smul_right, huu, mul_one, sub_self]
    have hzu : ⟪z, u⟫ = 0 := by rw [real_inner_comm, huz]
    have hz0 : z = 0 := by
      by_contra h0
      have hzn := norm_ne_zero_iff.2 h0
      obtain ⟨a, ha⟩ := hs (‖z‖⁻¹ • z) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn])
      have h1 : orthogonalOp τ a u = u := by
        rw [ha, sphereReflection, inner_smul_left, hzu, mul_zero, mul_zero, zero_smul, sub_zero]
      have h2 : orthogonalOp τ a u' = u' := hinj _ _ (by rw [norm_orthogonalOp_apply, hu']) hu' (by
        rw [hfsmul a u' hu', hfu', map_neg, ← hfsmul a u hu, h1])
      rw [ha, sphereReflection, sub_eq_self, inner_smul_left, smul_smul, smul_eq_zero] at h2
      have h3 : ⟪z, u'⟫ = ‖z‖ ^ 2 := by
        have h4 : u' = z + ⟪u, u'⟫ • u := by rw [hz, sub_add_cancel]
        rw [h4, inner_add_right, inner_smul_right, hzu, mul_zero, add_zero,
          real_inner_self_eq_norm_sq]
      rw [h3] at h2
      simp [hzn, h0] at h2
    have h1 : u' = ⟪u, u'⟫ • u := sub_eq_zero.1 hz0
    have h2 : ⟪u, u'⟫ = 1 ∨ ⟪u, u'⟫ = -1 := by
      have h3 := congrArg norm h1
      rw [norm_smul, hu', hu, mul_one, Real.norm_eq_abs] at h3
      exact (abs_eq zero_le_one).1 h3.symm
    rcases h2 with h2 | h2
    · rw [h2, one_smul] at h1
      rw [h1] at hfu'
      have h3 : f u = 0 := by
        have h5 : (2 : ℝ) • f u = 0 := by
          rw [two_smul]
          nth_rw 1 [hfu']
          exact neg_add_cancel _
        exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
      have h4 := hf1 u hu
      rw [h3, norm_zero] at h4
      exact absurd h4 zero_ne_one
    · rw [h2, neg_one_smul] at h1
      rw [← h1, hfu']
  -- The reflections correspond to reflections.
  have hrefl : ∀ w u, ‖w‖ = 1 → ‖u‖ = 1 →
      f (sphereReflection w u) = sphereReflection (f w) (f u) := by
    intro w u hw hu
    obtain ⟨a, ha⟩ := hs w hw
    have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have hfw : ⟪f w, f w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf1 w hw, one_pow]
    have h1 : ∀ x, ‖x‖ = 1 → orthogonalOp ρ a (orthogonalOp ρ a (f x)) = f x := fun x hx ↦ by
      rw [← hfsmul a x hx, ← hfsmul a _ (by rw [norm_orthogonalOp_apply, hx]), ha, ha, hrr w x hw]
    have h2 : orthogonalOp ρ a (f w) = -f w := by
      rw [← hfsmul a w hw, ha, sphereReflection, hww, ← hneg w hw]
      congr 1
      module
    rw [← ha, hfsmul a u hu]
    set y := f u - orthogonalOp ρ a (f u) with hy
    have h3 : orthogonalOp ρ a y = -y := by rw [hy, map_sub, h1 u hu, neg_sub]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, y = c • f w := by
      rcases eq_or_ne y 0 with h0 | h0
      · exact ⟨0, by rw [h0, zero_smul]⟩
      · have hyn := norm_ne_zero_iff.2 h0
        obtain ⟨x, hx, hxy⟩ := hsurj (‖y‖⁻¹ • y) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn])
        have h4 : orthogonalOp τ a x = -x := hinj _ _ (by rw [norm_orthogonalOp_apply, hx])
          (by rw [norm_neg, hx]) (by rw [hfsmul a x hx, hneg x hx, hxy, map_smul, h3, smul_neg])
        rw [ha, sphereReflection] at h4
        have h5 : x = ⟪w, x⟫ • w := by
          have h6 : (2 : ℝ) • x = (2 : ℝ) • ⟪w, x⟫ • w := by
            rw [smul_smul, two_smul]
            nth_rw 2 [← neg_neg x]
            rw [← h4]
            abel
          exact smul_right_injective _ two_ne_zero h6
        have h6 : ⟪w, x⟫ = 1 ∨ ⟪w, x⟫ = -1 := by
          have h7 := congrArg norm h5
          rw [norm_smul, hx, hw, mul_one, Real.norm_eq_abs] at h7
          exact (abs_eq zero_le_one).1 h7.symm
        have h7 : y = ‖y‖ • f x := by rw [hxy, smul_inv_smul₀ hyn]
        rcases h6 with h6 | h6
        · rw [h6, one_smul] at h5
          exact ⟨‖y‖, by rw [← h5, ← h7]⟩
        · rw [h6, neg_one_smul] at h5
          refine ⟨-‖y‖, ?_⟩
          rw [h5, hneg w hw] at h7
          rw [neg_smul, ← smul_neg, ← h7]
    have h4 : ⟪f w, y⟫ = 2 * ⟪f w, f u⟫ := by
      have h5 : ⟪f w, orthogonalOp ρ a (f u)⟫ = -⟪f w, f u⟫ := by
        rw [← inner_orthogonalOp_apply ρ a, h1 u hu, h2, inner_neg_left]
      rw [hy, inner_sub_right, h5]
      ring
    rw [hc, inner_smul_right, hfw, mul_one] at h4
    rw [sphereReflection, ← h4, ← hc, hy, sub_sub_cancel]
  -- The map is continuous on the unit sphere.
  have hfc : ContinuousOn f (Metric.sphere 0 1) := by
    let q : K → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := fun a ↦
      ⟨orthogonalOp τ a e, mem_sphere_zero_iff_norm.2 (by rw [norm_orthogonalOp_apply, he])⟩
    have hq : Continuous q :=
      ((continuous_orthogonalOp τ hτ).clm_apply continuous_const).subtype_mk _
    have hqs : Surjective q := fun u ↦
      let ⟨a, ha⟩ := hτt u.1 (mem_sphere_zero_iff_norm.1 u.2)
      ⟨a, Subtype.ext ha⟩
    have hqq : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
    rw [continuousOn_iff_continuous_domRestrict, hqq.continuous_iff]
    exact ((continuous_orthogonalOp ρ hρ).clm_apply continuous_const).congr fun a ↦ (hfa a).symm
  have hin := fun {u w} ↦ inner_eq_of_sphereReflection hfc hf1 hinj hneg hrefl (u := u) (w := w)
  -- The linear map.
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i ↦ b.norm_eq_one i
  let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.toBasis.constr ℝ fun i ↦ f (b i)
  have hT : ∀ x, T x = ∑ i, ⟪b i, x⟫ • f (b i) := fun x ↦ by
    simp only [T, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hTf : ∀ u, ‖u‖ = 1 → T u = f u := by
    intro u hu
    have h1 : ∑ i, ⟪b i, u⟫ * ⟪b i, u⟫ = 1 := by
      have h2 := b.sum_inner_mul_inner u u
      rw [real_inner_self_eq_norm_sq, hu, one_pow] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm u (b i)]
    have h2 : ⟪T u, f u⟫ = 1 := by
      rw [hT, sum_inner, ← h1]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_left, hin (hb1 i) hu, conj_trivial]
    have h3 : ⟪T u, T u⟫ = 1 := by
      rw [← h1]
      nth_rw 2 [hT]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, hT, sum_inner]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun h ↦ absurd (Finset.mem_univ i) h]
      · rw [inner_smul_left, hin (hb1 i) (hb1 i), real_inner_self_eq_norm_sq, hb1, one_pow,
          mul_one, conj_trivial]
      · rw [inner_smul_left, hin (hb1 j) (hb1 i), b.inner_eq_zero hj, mul_zero]
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, h2, h3, real_inner_comm, h2,
      real_inner_self_eq_norm_sq, hf1 u hu]
    norm_num
  exact ⟨T, fun a ↦ by rw [hTf _ (by rw [norm_orthogonalOp_apply, he]), hfa]⟩

/-- **The pair `(O(k), O(k - 1))` is rigid**, for a compact group `K` with a surjective
representation `τ : K → O(k)` and the isotropy group `H` of a unit vector. -/
theorem isRigidPair_of_surjective (hτ : Continuous τ) (hτs : Surjective τ) (he : ‖e‖ = 1)
    {H : Subgroup K} (hH : ∀ a, orthogonalOp τ a e = e ↔ a ∈ H) : IsRigidPair H := by
  intro n n' ρ ρ' hρ hρ' ht ht' v v' hv hv' hvH hvH'
  obtain ⟨T, hT⟩ := exists_linearMap_of_surjective hτ hτs hρ ht he hv
    fun a ↦ (hH a).trans (hvH a).symm
  obtain ⟨T', hT'⟩ := exists_linearMap_of_surjective hτ hτs hρ' ht' he hv'
    fun a ↦ (hH a).trans (hvH' a).symm
  have hτt : IsSphereTransitive τ := by
    intro u w hu hw
    obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq (ℝ ∙ (u - w))ᗮ.reflection
    obtain ⟨a, rfl⟩ := hτs A
    exact ⟨a, (hA u).trans (Submodule.reflection_sub (hu.trans hw.symm))⟩
  obtain ⟨Θ, hΘ, -⟩ := hτt.exists_linearIsometryEquiv ht he hv T hT
  refine ⟨T' ∘ₗ Θ.symm.toLinearEquiv.toLinearMap, fun a ↦ ?_⟩
  change T' (Θ.symm (orthogonalOp ρ a v)) = _
  rw [← hT a, ← hΘ, Θ.symm_apply_apply, hT']

end Rep

/-- **The slices of `O(n)`-manifolds with isotropy groups `O(n - 1)` and `O(n - 2)`**, as in Section
VI.7 of Bredon, *Introduction to Compact Transformation Groups*: for `n ≥ 1` the pair
`(O(n), O(n - 1))` in `O(n + 1)` is rigid. -/
theorem isRigidPair_orthogonalStabilizer {n : ℕ} (hn : 1 ≤ n) :
    IsRigidPair ((orthogonalStabilizer (n + 1) 2).subgroupOf (orthogonalStabilizer (n + 1) 1)) := by
  have : CompactSpace (orthogonalStabilizer (n + 1) 1) :=
    isCompact_iff_compactSpace.1 (isClosed_orthogonalStabilizer (n + 1) 1).isCompact
  refine isRigidPair_of_surjective (τ := (orthogonalStabilizerEquiv n 1 rfl).toMonoidHom)
    (e := EuclideanSpace.single ⟨0, hn⟩ 1) (continuous_orthogonalStabilizerEquiv rfl)
    (orthogonalStabilizerEquiv n 1 rfl).surjective (by simp) fun a ↦ ?_
  let B : Matrix.orthogonalGroup (Fin n) ℝ := orthogonalStabilizerEquiv n 1 rfl a
  -- `B e₀ = e₀` means that the first column of `B` is the first column of the identity.
  have h1 : orthogonalOp (orthogonalStabilizerEquiv n 1 rfl).toMonoidHom a
      (EuclideanSpace.single ⟨0, hn⟩ 1) = EuclideanSpace.single ⟨0, hn⟩ 1 ↔
        ∀ i, B.1 i ⟨0, hn⟩ = (1 : Matrix (Fin n) (Fin n) ℝ) i ⟨0, hn⟩ := by
    change B • (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = _ ↔ _
    rw [← (WithLp.ofLp_injective 2).eq_iff, ofLp_orthogonalGroup_smul, funext_iff]
    refine forall_congr' fun i ↦ ?_
    change (B.1 *ᵥ Pi.single ⟨0, hn⟩ 1) i = (Pi.single ⟨0, hn⟩ 1 : Fin n → ℝ) i ↔ _
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply]
  -- The second column of `a` is given by the first column of `B`.
  have h2 : ∀ i, a.1.1 i ⟨1, by omega⟩ = (shiftMatrix (n + 1) n 1 * B.1) i ⟨0, hn⟩ := fun i ↦ by
    rw [← mul_shiftMatrix_eq rfl a, mul_shiftMatrix_apply rfl]
  have h3 : ∀ i, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i ⟨1, by omega⟩ =
      (shiftMatrix (n + 1) n 1) i ⟨0, hn⟩ := fun i ↦ by
    rw [Matrix.one_apply, shiftMatrix_apply]
    simp only [Fin.ext_iff, zero_add]
  have ha := mem_orthogonalStabilizer_iff.1 a.2
  rw [h1, Subgroup.mem_subgroupOf, mem_orthogonalStabilizer_iff]
  constructor
  · intro h i j hj
    rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj | hj
    · exact ha i j (by omega)
    · rw [show j = ⟨1, by omega⟩ from Fin.ext hj, h2, h3, Matrix.mul_apply,
        Finset.sum_congr rfl fun c _ ↦ by rw [h c],
        ← Matrix.mul_apply, Matrix.mul_one]
  · intro h i
    have h4 := congrFun (congrFun (transpose_shiftMatrix_mul (a := n + 1) (b := n) (l := 1) rfl) i)
      ⟨0, hn⟩
    have h5 : B.1 = (shiftMatrix (n + 1) n 1)ᵀ * (shiftMatrix (n + 1) n 1 * B.1) := by
      rw [← Matrix.mul_assoc, transpose_shiftMatrix_mul rfl, Matrix.one_mul]
    rw [h5, ← h4, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← h2, ← h3, h c _ (by simp)]

end TopComb
