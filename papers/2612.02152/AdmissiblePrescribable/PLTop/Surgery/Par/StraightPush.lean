module

public import AdmissiblePrescribable.PLTop.Surgery.Chart

@[expose] public section

/-!
# The push-off along the straight segment (C1♭ for `q = d − 2`, (N2))

With (N2), `G` is two-piece along `[a, b] = [v_X, v_Y]` with its walls crossed transversally. So
`G`'s path can be the straight segment `γ = lineMap a b` instead of the generic two-segment path
`apexPath a c b` (`PLTop/Whitney/Path.lean`). The local structure that `exists_good_path` provides
for a generic apex comes here directly from (N2):
* `straight_loc`: a two-piece ball around every point of the segment (inside `K`);
* `straight_dense`: points with a single affine piece of `G` around them are dense along the
  segment (move off the wall along the segment, where the wall functional is nonzero).

`exists_straight_pushoff_margin` is then `exists_pushoff_margin` (`ChartPush.lean`) along
`[a, b]`, with the path parameter `segParam a b` and the uniform local structure `ChartLocal`.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

variable {p q d : ℕ}

/-- The parameter of the straight segment `[a, b]`: `(x − a)·(b − a) / |b − a|²`. -/
def segParam (a b : Fin q → ℝ) (x : Fin q → ℝ) : ℝ := ((x - a) ⬝ᵥ (b - a)) / ((b - a) ⬝ᵥ (b - a))

theorem continuous_segParam (a b : Fin q → ℝ) : Continuous (segParam a b) := by
  unfold segParam
  exact ((continuous_id.sub continuous_const).dotProduct continuous_const).div_const _

theorem segParam_lineMap {a b : Fin q → ℝ} (hab : a ≠ b) (s : ℝ) :
    segParam a b (AffineMap.lineMap a b s) = s := by
  have hne : (b - a) ⬝ᵥ (b - a) ≠ 0 := fun h0 =>
    hab (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)).symm
  rw [segParam, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
    smul_dotProduct,
    smul_eq_mul, mul_div_assoc, div_self hne, mul_one]

/-- The segment parameter is Lipschitz. -/
theorem exists_segParam_lip (a b : Fin q → ℝ) :
    ∃ L, ∀ x y, |segParam a b x - segParam a b y| ≤ L * ‖x - y‖ := by
  set f : (Fin q → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (x ⬝ᵥ (b - a)) / ((b - a) ⬝ᵥ (b - a))
      map_add' := fun x y => by rw [add_dotProduct, add_div]
      map_smul' := fun c x => by rw [smul_dotProduct, smul_eq_mul, mul_div_assoc]; rfl }
  refine ⟨‖LinearMap.toContinuousLinearMap f‖, fun x y => ?_⟩
  have e : segParam a b x - segParam a b y = f (x - y) := by
    simp only [segParam, f, LinearMap.coe_mk, AddHom.coe_mk, sub_dotProduct, sub_div]
    ring
  rw [e, ← Real.norm_eq_abs]
  exact (LinearMap.toContinuousLinearMap f).le_opNorm (x - y)

/-- An affine map on a finite-dimensional space, as a continuous one. -/
def toCAff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ᵃ[ℝ] F) : E →ᴬ[ℝ] F :=
  ⟨A, A.continuous_of_finiteDimensional⟩

@[simp] theorem toCAff_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ᵃ[ℝ] F) (x : E) :
    toCAff A x = A x := rfl

/-- (N2) along `[a, b]`: two-piece around every point, the wall crossed transversally. -/
def N2Along (G : (Fin q → ℝ) → Fin d → ℝ) (a b : Fin q → ℝ) : Prop :=
  ∀ v ∈ segment ℝ a b, ∃ U ∈ 𝓝 v, ∃ (A₁ A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
    (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ), φ.linear (b - a) ≠ 0 ∧ φ v = 0 ∧
      (∀ w ∈ U, 0 ≤ φ w → G w = A₁ w) ∧ (∀ w ∈ U, φ w ≤ 0 → G w = A₂ w)

theorem lineMap_mem_segment {a b : Fin q → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b s ∈ segment ℝ a b := by
  rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩

/-- **The local structure along the segment**, from (N2). -/
theorem straight_loc {G : (Fin q → ℝ) → Fin d → ℝ} {a b : Fin q → ℝ} (hN2 : N2Along G a b)
    {K U : Set (Fin q → ℝ)} (hUo : IsOpen U) (hUK : U ⊆ K)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b s ∈ U) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
      (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ AffineMap.lineMap a b s ∈ ball c r ∧
        ball c r ⊆ K ∧ φ c = 0 ∧ ∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x) := by
  intro s hs
  set v := AffineMap.lineMap a b s
  obtain ⟨V, hV, A₁, A₂, φ, -, hφv, h1, h2⟩ := hN2 v (lineMap_mem_segment hs)
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hUo v (hseg s hs)
  refine ⟨v, min r₀ r₁, toCAff φ, toCAff A₂, toCAff A₁, lt_min hr₀ hr₁, mem_ball_self (lt_min hr₀ hr₁),
    fun x hx => hUK (hr₁U (ball_subset_ball (min_le_right _ _) hx)), hφv, fun x hx => ?_⟩
  have hxV : x ∈ V := hr₀V (ball_subset_ball (min_le_left _ _) hx)
  exact ⟨fun h => h2 x hxV h, fun h => h1 x hxV h⟩

/-- **Single-piece points are dense along the segment**, from the transversality in (N2). -/
theorem straight_dense {G : (Fin q → ℝ) → Fin d → ℝ} {a b : Fin q → ℝ} (hN2 : N2Along G a b) :
    ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ 1 → ∃ s ∈ Ioo a' b', ∃ ρ > 0,
      ∃ A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ), ∀ x ∈ ball (AffineMap.lineMap a b s) ρ, G x = A x := by
  intro a' b' ha' hab' hb'
  set s₀ := (a' + b') / 2
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := ⟨by simp only [s₀]; linarith, by simp only [s₀]; linarith⟩
  set v₀ := AffineMap.lineMap a b s₀
  obtain ⟨V, hV, A₁, A₂, φ, hφl, hφv, h1, h2⟩ := hN2 v₀ (lineMap_mem_segment hs₀)
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.mem_nhds_iff.1 hV
  set t := min ((b' - a') / 4) (r₀ / (2 * (‖b - a‖ + 1)))
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have ht4 : t ≤ (b' - a') / 4 := min_le_left _ _
  set s := s₀ + t
  have hs : s ∈ Ioo a' b' := ⟨by simp only [s, s₀]; linarith, by simp only [s, s₀]; linarith⟩
  set w := AffineMap.lineMap a b s
  have hw : w = t • (b - a) + v₀ := by
    simp only [w, v₀, s, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module
  have hφw : φ w = t * φ.linear (b - a) := by
    rw [hw, ← vadd_eq_add, AffineMap.map_vadd, hφv, vadd_eq_add, add_zero, map_smul, smul_eq_mul]
  have hφw0 : φ w ≠ 0 := by rw [hφw]; exact mul_ne_zero ht.ne' hφl
  have hwV : w ∈ ball v₀ r₀ := by
    rw [mem_ball, dist_eq_norm, hw, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le]
    have h2' : t ≤ r₀ / (2 * (‖b - a‖ + 1)) := min_le_right _ _
    have : t * ‖b - a‖ ≤ r₀ / (2 * (‖b - a‖ + 1)) * (‖b - a‖ + 1) :=
      mul_le_mul h2' (by linarith) (norm_nonneg _) (by positivity)
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : ‖b - a‖ + 1 ≠ 0)] at this
    linarith
  have hφc : Continuous φ := φ.continuous_of_finiteDimensional
  rcases lt_or_gt_of_ne hφw0 with hneg | hpos
  · obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter (isOpen_lt hφc continuous_const))
      w ⟨hwV, hneg⟩
    exact ⟨s, hs, ρ, hρ, toCAff A₂, fun x hx =>
      h2 x (hr₀V (hρO hx).1) (le_of_lt (hρO hx).2)⟩
  · obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter (isOpen_lt continuous_const hφc))
      w ⟨hwV, hpos⟩
    exact ⟨s, hs, ρ, hρ, toCAff A₁, fun x hx =>
      h1 x (hr₀V (hρO hx).1) (le_of_lt (hρO hx).2)⟩

/-- **The push-off along the straight segment, with the uniform margin** (`exists_pushoff_margin`
for `γ = lineMap a b`, the local structure from (N2)). -/
theorem exists_straight_pushoff_margin (h : p + q = d) (hp : 0 < p) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U) (hUK : U ⊆ K)
    {a b : Fin q → ℝ} (hab : a ≠ b) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b s ∈ U)
    (hN2 : N2Along G a b)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x)
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hP₀ : 0 < (blk h P₀ (linMat Aa)).det)
    (hP₁ : 0 < (blk h P₁ (linMat Ab)).det) :
    ∃ S : Steps d p, S.N₀ = P₀ ∧ S.Nend = P₁ ∧
      (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
      (∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
        (∀ i, |z i| ≤ 1) → ∀ v ∈ K, G v ≠ G (AffineMap.lineMap a b s) + S.disp s z) ∧
      ∃ η > 0, ∃ C', 0 ≤ C' ∧ ChartLocal G (AffineMap.lineMap a b) (segParam a b) S η C' := by
  have hγc : Continuous (AffineMap.lineMap a b : ℝ → Fin q → ℝ) :=
    (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] Fin q → ℝ).continuous_of_finiteDimensional
  obtain ⟨l, hl⟩ := exists_chainOK h hp hinj hγc (straight_loc hN2 hUo hUK hseg)
    (straight_dense hN2) hρa hρb (by simpa using hAa) (by simpa using hAb) hP₀ hP₁
  have hGc : ContinuousOn G K := hGpl.continuousOn.mono hKc
  obtain ⟨S, hS0, hS1, hab', hcol, hmar⟩ := exists_steps_margin_of_chainOK hK hGc hinj
    hγc.continuousOn (fun s hs => hUK (hseg s hs)) hl
  exact ⟨S, hS0, hS1, hab', hcol, hmar _ (continuous_segParam a b)
    (fun s _ => segParam_lineMap hab s)⟩

end AdmissiblePrescribable
