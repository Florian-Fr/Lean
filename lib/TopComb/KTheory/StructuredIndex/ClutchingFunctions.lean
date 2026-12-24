module

public import TopComb.KTheory.StructuredIndex.RealCoordinates

/-!
# Clutching functions for families of real idempotents on spheres

Let `D₀`, `D₁` be real `n × n`-matrices with square one, and let `f` be a map from the unit sphere
of a real normed space `E` to the invertible real `n × n`-matrices with `f(-x) D₁ = D₀ f(x)`.
The statement `TopComb.ClutchingDivisible E M` says that the difference of the traces of `D₁` and
`D₀` is divisible by `M` for all such triples. It is shown that it is equivalent to the statement
`TopComb.PoleDivisible E 1 M` on symmetric families of type `1` on the sphere for `E`
(`TopComb.PoleDivisible.clutchingDivisible`, `TopComb.ClutchingDivisible.poleDivisible`).

A map `f` defines the family of the idempotent matrices with the blocks `l`, `m f(x)⁻¹`, `m f(x)`,
`1 - l`, where `l = (1 + s) / 2` and `m² = l (1 - l)` at the point `(s, x)`. For a family `e` a map
`f` is defined by the transport of the images of `e` along the meridians.
-/

@[expose] public section

noncomputable section

open Module Matrix Metric Set
open scoped Topology

namespace TopComb

variable (E : Type) [NormedAddCommGroup E]

/-- For real matrices `D₀`, `D₁` with square one and each map `f` from the unit sphere of `E` to
the invertible matrices with `f(-x) D₁ = D₀ f(x)`, the difference of the traces of `D₁` and `D₀` is
divisible by `M`. -/
def ClutchingDivisible (M : ℕ) : Prop :=
  ∀ (n : ℕ) (D₀ D₁ : Matrix (Fin n) (Fin n) ℝ) (f : sphere (0 : E) 1 → Matrix (Fin n) (Fin n) ℝ),
    Continuous f → (∀ x, (f x).det ≠ 0) → D₀ * D₀ = 1 → D₁ * D₁ = 1 →
      (∀ x, f (-x) * D₁ = D₀ * f x) → ∃ z : ℤ, D₁.trace - D₀.trace = M * z

variable {E}

/-- The divisibility for matrices with arbitrary finite index types. -/
theorem ClutchingDivisible.of_fintype {M : ℕ} (h : ClutchingDivisible E M) {ι : Type} [Fintype ι]
    [DecidableEq ι] {D₀ D₁ : Matrix ι ι ℝ} {f : sphere (0 : E) 1 → Matrix ι ι ℝ}
    (hf : Continuous f) (hd : ∀ x, (f x).det ≠ 0) (h0 : D₀ * D₀ = 1) (h1 : D₁ * D₁ = 1)
    (hg : ∀ x, f (-x) * D₁ = D₀ * f x) : ∃ z : ℤ, D₁.trace - D₀.trace = M * z := by
  let e := Fintype.equivFin ι
  have hm (A B : Matrix ι ι ℝ) : reindex e e A * reindex e e B = reindex e e (A * B) :=
    (submatrix_mul_equiv A B _ e.symm _)
  have ht (A : Matrix ι ι ℝ) : (reindex e e A).trace = A.trace :=
    e.symm.sum_comp fun i ↦ A i i
  have ho : reindex e e (1 : Matrix ι ι ℝ) = 1 := submatrix_one_equiv e.symm
  obtain ⟨z, hz⟩ := h _ (reindex e e D₀) (reindex e e D₁) (fun x ↦ reindex e e (f x))
    (hf.matrix_reindex e e) (fun x ↦ by rw [det_reindex_self]; exact hd x)
    (by rw [hm, h0, ho]) (by rw [hm, h1, ho]) fun x ↦ by rw [hm, hm, hg]
  exact ⟨z, by rw [← hz, ht, ht]⟩

/-! ### The family of a clutching function -/

section Family

variable {n : ℕ} (f g : E → Matrix (Fin n) (Fin n) ℝ)

/-- The first weight `(1 + s) / 2`. -/
def poleWeight (p : PoleSphere E) : ℝ := (1 + p.coords.1) / 2

/-- The second weight `√(1 - s²) / 2`. -/
def equatorWeight (p : PoleSphere E) : ℝ := √(1 - p.coords.1 ^ 2) / 2

theorem abs_fst_coords_le (p : PoleSphere E) : |p.coords.1| ≤ 1 := by
  rw [← p.norm_coords]
  exact norm_fst_le p.coords

theorem equatorWeight_mul_self (p : PoleSphere E) :
    equatorWeight p * equatorWeight p = poleWeight p * (1 - poleWeight p) := by
  have h : 0 ≤ 1 - p.coords.1 ^ 2 := by
    have := (sq_le_one_iff_abs_le_one _).2 (abs_fst_coords_le p)
    linarith
  rw [equatorWeight, poleWeight, div_mul_div_comm, Real.mul_self_sqrt h]
  ring

theorem norm_snd_coords_eq_one (p : PoleSphere E) (hp : equatorWeight p ≠ 0) :
    ‖p.coords.2‖ = 1 := by
  have h := p.norm_coords
  rw [Prod.norm_def, Real.norm_eq_abs] at h
  rcases max_choice |p.coords.1| ‖p.coords.2‖ with h1 | h1
  · refine absurd ?_ hp
    rw [h1] at h
    rw [equatorWeight, ← sq_abs, h]
    simp
  · rwa [h1] at h

/-- The idempotent matrices of a clutching function. -/
def clutchingIdem (p : PoleSphere E) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (poleWeight p • 1) (equatorWeight p • g p.coords.2) (equatorWeight p • f p.coords.2)
    ((1 - poleWeight p) • 1)

variable {f g}

theorem continuous_clutchingIdem (hf : Continuous f) (hg : Continuous g) :
    Continuous (clutchingIdem f g) := by
  have h1 : Continuous fun p : PoleSphere E ↦ p.coords.1 :=
    continuous_fst.comp PoleSphere.continuous_coords
  have h2 : Continuous fun p : PoleSphere E ↦ p.coords.2 :=
    continuous_snd.comp PoleSphere.continuous_coords
  have h3 : Continuous (poleWeight (E := E)) := (continuous_const.add h1).div_const 2
  have h4 : Continuous (equatorWeight (E := E)) :=
    ((continuous_const.sub (h1.pow 2)).sqrt).div_const 2
  exact (h3.smul continuous_const).matrix_fromBlocks (h4.smul (hg.comp h2))
    (h4.smul (hf.comp h2)) ((continuous_const.sub h3).smul continuous_const)

theorem clutchingIdem_mul_self (h1 : ∀ x, ‖x‖ = 1 → f x * g x = 1)
    (h2 : ∀ x, ‖x‖ = 1 → g x * f x = 1) (p : PoleSphere E) :
    clutchingIdem f g p * clutchingIdem f g p = clutchingIdem f g p := by
  have hw := equatorWeight_mul_self p
  have h3 : (equatorWeight p * equatorWeight p) • (g p.coords.2 * f p.coords.2) =
      (equatorWeight p * equatorWeight p) • 1 := by
    by_cases h : equatorWeight p = 0
    · rw [h, zero_mul, zero_smul, zero_smul]
    · rw [h2 _ (norm_snd_coords_eq_one p h)]
  have h4 : (equatorWeight p * equatorWeight p) • (f p.coords.2 * g p.coords.2) =
      (equatorWeight p * equatorWeight p) • 1 := by
    by_cases h : equatorWeight p = 0
    · rw [h, zero_mul, zero_smul, zero_smul]
    · rw [h1 _ (norm_snd_coords_eq_one p h)]
  rw [clutchingIdem, fromBlocks_multiply]
  simp only [smul_mul_smul_comm]
  rw [h3, h4, hw]
  simp only [mul_one, one_mul, ← add_smul]
  congr 2 <;> ring

theorem clutchingIdem_neg {D₀ D₁ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : ∀ x, ‖x‖ = 1 → f (-x) * D₁ = D₀ * f x) (h2 : ∀ x, ‖x‖ = 1 → g (-x) * D₀ = D₁ * g x)
    (p : PoleSphere E) :
    clutchingIdem f g (TwoGroup.gen • p) * fromBlocks D₁ 0 0 D₀ =
      fromBlocks D₁ 0 0 D₀ * clutchingIdem f g p := by
  have hc : (TwoGroup.gen • p).coords = (p.coords.1, -p.coords.2) := by
    refine (PoleSphere.coords_smul (-1) p).trans (Prod.ext rfl ?_)
    change (-1 : ℤˣ) • p.coords.2 = _
    rw [Units.neg_smul, one_smul]
  have hw : equatorWeight (TwoGroup.gen • p) = equatorWeight p := by
    rw [equatorWeight, hc, equatorWeight]
  have hw' : poleWeight (TwoGroup.gen • p) = poleWeight p := by
    rw [poleWeight, hc, poleWeight]
  rw [clutchingIdem, clutchingIdem, hw, hw', hc, fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_zero]
  by_cases h : equatorWeight p = 0
  · rw [h, zero_smul, zero_smul, zero_smul, zero_smul]
  · rw [h1 _ (norm_snd_coords_eq_one p h), h2 _ (norm_snd_coords_eq_one p h)]

end Family

variable [NormedSpace ℝ E]

/-- The trace of a matrix with four blocks. -/
theorem trace_four_blocks {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

omit [NormedSpace ℝ E] in
/-- **The divisibility for clutching functions follows from the divisibility for symmetric
families.** -/
theorem PoleDivisible.clutchingDivisible {M : ℕ} (h : PoleDivisible E 1 M) :
    ClutchingDivisible E M := by
  intro n D₀ D₁ f hf hd h0 h1 hg
  have hc : IsClosed (sphere (0 : E) 1) := isClosed_sphere
  have hT : TietzeExtension (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TietzeExtension (Fin n → Fin n → ℝ))
  have hu (x) : IsUnit (f x).det := isUnit_iff_ne_zero.2 (hd x)
  have hfi : Continuous fun x ↦ (f x)⁻¹ := by
    have h2 : (fun x ↦ (f x)⁻¹) = fun x ↦ ((f x).det)⁻¹ • (f x).adjugate :=
      funext fun x ↦ by rw [inv_def, Ring.inverse_eq_inv']
    rw [h2]
    exact (hf.matrix_det.inv₀ hd).smul hf.matrix_adjugate
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hc ⟨f, hf⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hc ⟨_, hfi⟩
  have hF' (x : E) (hx : ‖x‖ = 1) : F x = f ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ :=
    DFunLike.congr_fun hF ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  have hG' (x : E) (hx : ‖x‖ = 1) : G x = (f ⟨x, mem_sphere_zero_iff_norm.2 hx⟩)⁻¹ :=
    DFunLike.congr_fun hG ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  have hD : fromBlocks D₁ 0 0 D₀ * fromBlocks D₁ 0 0 D₀ = 1 := by
    rw [fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, h0, h1, fromBlocks_one]
  have hg1 (x : E) (hx : ‖x‖ = 1) : F (-x) * D₁ = D₀ * F x := by
    rw [hF' x hx, hF' (-x) (by rwa [norm_neg])]
    exact hg ⟨x, _⟩
  have hg2 (x : E) (hx : ‖x‖ = 1) : G (-x) * D₀ = D₁ * G x := by
    rw [hG' x hx, hG' (-x) (by rwa [norm_neg])]
    have h2 := hg ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    have h3 := hu (-⟨x, mem_sphere_zero_iff_norm.2 hx⟩)
    have h4 := hu ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    set a := f ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    change (f (-⟨x, mem_sphere_zero_iff_norm.2 hx⟩))⁻¹ * D₀ = D₁ * a⁻¹
    set b := f (-⟨x, mem_sphere_zero_iff_norm.2 hx⟩)
    calc b⁻¹ * D₀ = b⁻¹ * (D₀ * a) * a⁻¹ := by
          rw [← mul_assoc, mul_assoc, mul_nonsing_inv _ h4, mul_one]
      _ = D₁ * a⁻¹ := by rw [← h2, ← mul_assoc, nonsing_inv_mul _ h3, one_mul]
  obtain ⟨z, hz⟩ := h (.ofReal (fromBlocks D₁ 0 0 D₀) (clutchingIdem F G) hD
    (continuous_clutchingIdem F.continuous G.continuous)
    (clutchingIdem_mul_self
      (fun x hx ↦ by rw [hF' x hx, hG' x hx, mul_nonsing_inv _ (hu _)])
      fun x hx ↦ by rw [hF' x hx, hG' x hx, nonsing_inv_mul _ (hu _)])
    (clutchingIdem_neg hg1 hg2))
  refine ⟨-z, ?_⟩
  have h2 : clutchingIdem F G (PoleSphere.plusPole E) = fromBlocks 1 0 0 0 := by
    simp [clutchingIdem, poleWeight, equatorWeight, PoleSphere.coords_plusPole]
  have h3 : clutchingIdem F G (PoleSphere.minusPole E) = fromBlocks 0 0 0 1 := by
    simp [clutchingIdem, poleWeight, equatorWeight, PoleSphere.coords_minusPole]
  rw [SymmetricFamily.poleTrace, SymmetricFamily.fixedTrace_ofReal,
    SymmetricFamily.fixedTrace_ofReal, h2, h3, fromBlocks_multiply, fromBlocks_multiply,
    trace_four_blocks, trace_four_blocks] at hz
  simp only [mul_zero, add_zero, zero_add, mul_one, trace_zero] at hz
  have h4 : D₀.trace - D₁.trace = M * z := by exact_mod_cast hz
  push_cast
  linarith

/-! ### Transport along the meridians -/

section Transport

variable {n : ℕ}

/-- The matrix `p q + (1 - p) (1 - q)`, which maps the image of the idempotent `q` to the image of
the idempotent `p`. -/
def transportStep (p q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  p * q + (1 - p) * (1 - q)

theorem mul_transportStep {p q : Matrix (Fin n) (Fin n) ℝ} (hp : p * p = p) (hq : q * q = q) :
    p * transportStep p q = transportStep p q * q := by
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h2 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  rw [transportStep, mul_add, add_mul, ← mul_assoc, hp, ← mul_assoc, h1, zero_mul, mul_assoc p q q,
    hq, mul_assoc (1 - p), h2, mul_zero]

theorem transportStep_self {p : Matrix (Fin n) (Fin n) ℝ} (hp : p * p = p) :
    transportStep p p = 1 := by
  rw [transportStep, sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero, add_sub_cancel]

/-- The transport along a finite sequence of idempotents. -/
def transport (e : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => transportStep (e (k + 1)) (e k) * transport e k

theorem mul_transport {e : ℕ → Matrix (Fin n) (Fin n) ℝ} (he : ∀ k, e k * e k = e k) (k : ℕ) :
    e k * transport e k = transport e k * e 0 := by
  induction k with
  | zero => rw [transport, mul_one, one_mul]
  | succ k ih =>
    rw [transport, ← mul_assoc, mul_transportStep (he _) (he _), mul_assoc, ih, mul_assoc]

theorem transport_mul_of_comm {D : Matrix (Fin n) (Fin n) ℝ} {e e' : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ k, e' k * D = D * e k) (k : ℕ) : transport e' k * D = D * transport e k := by
  have h1 (k) : (1 - e' k) * D = D * (1 - e k) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, h]
  induction k with
  | zero => rw [transport, transport, mul_one, one_mul]
  | succ k ih =>
    rw [transport, transport, mul_assoc, ih, ← mul_assoc, transportStep, transportStep, add_mul,
      mul_assoc (e' _), h, ← mul_assoc, h, mul_assoc (1 - e' _), h1, ← mul_assoc, h1,
      ← mul_assoc D, mul_add, mul_assoc D (e _), mul_assoc D (1 - e _)]

theorem det_transport_ne_zero {e : ℕ → Matrix (Fin n) (Fin n) ℝ} {N : ℕ}
    (h : ∀ k < N, (transportStep (e (k + 1)) (e k)).det ≠ 0) {k : ℕ} (hk : k ≤ N) :
    (transport e k).det ≠ 0 := by
  induction k with
  | zero => rw [transport, det_one]; exact one_ne_zero
  | succ k ih =>
    rw [transport, det_mul]
    exact mul_ne_zero (h k (by omega)) (ih (by omega))

theorem continuous_transportStep {X : Type*} [TopologicalSpace X]
    {p q : X → Matrix (Fin n) (Fin n) ℝ} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x ↦ transportStep (p x) (q x) :=
  (hp.mul hq).add ((continuous_const.sub hp).mul (continuous_const.sub hq))

theorem continuous_transport {X : Type*} [TopologicalSpace X]
    {e : X → ℕ → Matrix (Fin n) (Fin n) ℝ} (he : ∀ k, Continuous fun x ↦ e x k) (k : ℕ) :
    Continuous fun x ↦ transport (e x) k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact (continuous_transportStep (he _) (he _)).mul ih

/-- For a homotopy of idempotents over a compact space the transport for a fine subdivision
consists of invertible matrices. -/
theorem exists_subdivision {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {e : X → ℝ → Matrix (Fin n) (Fin n) ℝ} (hc : Continuous fun z : X × ℝ ↦ e z.1 z.2)
    (he : ∀ x t, e x t * e x t = e x t) :
    ∃ N : ℕ, 0 < N ∧ ∀ x, ∀ k < N,
      (transportStep (e x (((k + 1 : ℕ) : ℝ) / N)) (e x ((k : ℝ) / N))).det ≠ 0 := by
  let I := Icc (0 : ℝ) 1
  let φ : X × I × I → ℝ := fun z ↦ (transportStep (e z.1 z.2.1) (e z.1 z.2.2)).det
  have hφ : Continuous φ := by
    refine (continuous_transportStep ?_ ?_).matrix_det
    · exact hc.comp (f := fun z : X × I × I ↦ (z.1, (z.2.1 : ℝ))) (by fun_prop)
    · exact hc.comp (f := fun z : X × I × I ↦ (z.1, (z.2.2 : ℝ))) (by fun_prop)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hφ) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have hN0 : (0 : ℝ) < N := (inv_pos.2 hδ).trans hN
  refine ⟨N, Nat.cast_pos.1 hN0, fun x k hk h0 ↦ ?_⟩
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hk
  have hs : ((k + 1 : ℕ) : ℝ) / N ∈ I := ⟨by positivity, (div_le_one hN0).2 hk'⟩
  have ht : (k : ℝ) / N ∈ I := ⟨by positivity, (div_le_one hN0).2 (by push_cast at hk'; linarith)⟩
  have h1 : dist ((x, ⟨_, hs⟩, ⟨_, ht⟩) : X × I × I) (x, ⟨_, ht⟩, ⟨_, ht⟩) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Subtype.dist_eq, Real.dist_eq,
      ← sub_div, Nat.cast_add, add_sub_cancel_left, Nat.cast_one, abs_of_pos (by positivity)]
    refine max_lt hδ (max_lt ?_ hδ)
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hδ hN
  have h2 := h h1
  have h3 : φ (x, ⟨_, ht⟩, ⟨_, ht⟩) = 1 := by
    change (transportStep _ _).det = 1
    rw [transportStep_self (he _ _), det_one]
  have h4 : φ (x, ⟨_, hs⟩, ⟨_, ht⟩) = 0 := h0
  rw [h3, h4] at h2
  norm_num at h2

/-- If an idempotent `p` commutes with a matrix `D` with square one, then the matrix which is `D` on
the image of `p` and the identity on the kernel has square one. -/
theorem extend_involution_mul_self {D p : Matrix (Fin n) (Fin n) ℝ} (hD : D * D = 1)
    (hp : p * p = p) (h : p * D = D * p) :
    (D * p + (1 - p)) * (D * p + (1 - p)) = 1 := by
  have h1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h2 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h3 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, h1, sub_zero]
  have h4 : D * p * (D * p) = p := by
    rw [mul_assoc, ← mul_assoc p, h, mul_assoc D p, hp, ← mul_assoc, hD, one_mul]
  have h5 : D * p * (1 - p) = 0 := by rw [mul_assoc, h2, mul_zero]
  have h6 : (1 - p) * (D * p) = 0 := by rw [← h, ← mul_assoc, h1, zero_mul]
  rw [add_mul, mul_add, mul_add, h3, h4, h5, h6, add_zero, zero_add, add_sub_cancel]

end Transport

section Meridian

theorem meridianVec_ne_zero (x : sphere (0 : E) 1) (t : ℝ) :
    ((1 - 2 * t, (t * (1 - t)) • (x : E)) : ℝ × E) ≠ 0 := by
  intro h
  have h1 : 1 - 2 * t = 0 := congrArg Prod.fst h
  have h2 : (t * (1 - t)) • (x : E) = 0 := congrArg Prod.snd h
  have h3 : t = 1 / 2 := by linarith
  have h4 : (x : E) ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 x.2]; norm_num)
  rcases smul_eq_zero.1 h2 with h5 | h5
  · rw [h3] at h5
    norm_num at h5
  · exact h4 h5

/-- The meridian through `x`, from the pole `(1, 0)` to the pole `(-1, 0)`. -/
def meridian (x : sphere (0 : E) 1) (t : ℝ) : PoleSphere E :=
  PoleSphere.normalize (1 - 2 * t, (t * (1 - t)) • (x : E)) (meridianVec_ne_zero x t)

theorem continuous_meridian : Continuous fun z : sphere (0 : E) 1 × ℝ ↦ meridian z.1 z.2 :=
  PoleSphere.continuous_normalize
    (f := fun z : sphere (0 : E) 1 × ℝ ↦ (1 - 2 * z.2, (z.2 * (1 - z.2)) • (z.1 : E)))
    (by fun_prop) fun z ↦ meridianVec_ne_zero z.1 z.2

theorem meridian_zero (x : sphere (0 : E) 1) : meridian x 0 = PoleSphere.plusPole E := by
  refine (PoleSphere.normalize_congr ?_ _).trans (PoleSphere.normalize_coords _)
  rw [PoleSphere.coords_plusPole]
  simp

theorem meridian_one (x : sphere (0 : E) 1) : meridian x 1 = PoleSphere.minusPole E := by
  refine (PoleSphere.normalize_congr ?_ _).trans (PoleSphere.normalize_coords _)
  rw [PoleSphere.coords_minusPole]
  norm_num

theorem gen_smul_meridian (x : sphere (0 : E) 1) (t : ℝ) :
    TwoGroup.gen • meridian x t = meridian (-x) t := by
  have h : ((1 - 2 * t, (t * (1 - t)) • ((-x : sphere (0 : E) 1) : E)) : ℝ × E) =
      (1 - 2 * t, (-1 : ℤˣ) • (t * (1 - t)) • (x : E)) := by
    rw [Units.neg_smul, one_smul, ← smul_neg]
    rfl
  exact (PoleSphere.smul_normalize (-1) (meridianVec_ne_zero x t)
    (h ▸ meridianVec_ne_zero (-x) t)).trans
      (PoleSphere.normalize_congr h (meridianVec_ne_zero (-x) t)).symm

end Meridian

/-- **The divisibility for symmetric families follows from the divisibility for clutching
functions.** -/
theorem ClutchingDivisible.poleDivisible [FiniteDimensional ℝ E] [Nontrivial E] {M : ℕ}
    (h : ClutchingDivisible E M) : PoleDivisible E 1 M := fun A ↦ by
  obtain ⟨n, D, e, hD, hc, he, hg, ht⟩ := A.exists_real_matrices
  obtain ⟨x₀, hx₀⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨N, hN, hdet⟩ := exists_subdivision (X := sphere (0 : E) 1)
    (e := fun x t ↦ e (meridian x t)) (hc.comp continuous_meridian) fun x t ↦ he _
  let W (x : sphere (0 : E) 1) : Matrix (Fin n) (Fin n) ℝ :=
    transport (fun k ↦ e (meridian x ((k : ℝ) / N))) N
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let p₁ := e (PoleSphere.plusPole E)
  let p₀ := e (PoleSphere.minusPole E)
  have hp₁ : p₁ * p₁ = p₁ := he _
  have hp₀ : p₀ * p₀ = p₀ := he _
  have hD₁ : p₁ * D = D * p₁ := by
    have := hg (PoleSphere.plusPole E)
    rwa [PoleSphere.twoGroup_smul_plusPole] at this
  have hD₀ : p₀ * D = D * p₀ := by
    have := hg (PoleSphere.minusPole E)
    rwa [PoleSphere.twoGroup_smul_minusPole] at this
  have hW (x) : p₀ * W x = W x * p₁ := by
    have h1 := mul_transport (e := fun k : ℕ ↦ e (meridian x ((k : ℝ) / N))) (fun k ↦ he _) N
    simp only [div_self hN0, meridian_one, Nat.cast_zero, zero_div, meridian_zero] at h1
    exact h1
  have hWg (x) : W (-x) * D = D * W x := by
    refine transport_mul_of_comm (fun k ↦ ?_) N
    rw [← gen_smul_meridian]
    exact hg _
  have hWc : Continuous W := by
    refine continuous_transport (fun k ↦ ?_) N
    exact hc.comp (continuous_meridian.comp (f := fun x : sphere (0 : E) 1 ↦ (x, (k : ℝ) / N))
      (by fun_prop))
  have hWd (x) : IsUnit (W x).det :=
    isUnit_iff_ne_zero.2 (det_transport_ne_zero (fun k hk ↦ hdet x k hk) le_rfl)
  have hW' (x) : (W x)⁻¹ * p₀ = p₁ * (W x)⁻¹ := by
    calc (W x)⁻¹ * p₀ = (W x)⁻¹ * (p₀ * W x) * (W x)⁻¹ := by
          rw [← mul_assoc, mul_assoc, mul_nonsing_inv _ (hWd x), mul_one]
      _ = p₁ * (W x)⁻¹ := by rw [hW, ← mul_assoc, nonsing_inv_mul _ (hWd x), one_mul]
  have h10 : (1 - p₁) * p₁ = 0 := by rw [sub_mul, one_mul, hp₁, sub_self]
  have h01 : p₁ * (1 - p₁) = 0 := by rw [mul_sub, mul_one, hp₁, sub_self]
  have h11 : (1 - p₁) * (1 - p₁) = 1 - p₁ := by rw [mul_sub, mul_one, h10, sub_zero]
  have h00 : (1 - p₀) * p₀ = 0 := by rw [sub_mul, one_mul, hp₀, sub_self]
  have h0' : p₀ * (1 - p₀) = 0 := by rw [mul_sub, mul_one, hp₀, sub_self]
  have h0'' : (1 - p₀) * (1 - p₀) = 1 - p₀ := by rw [mul_sub, mul_one, h00, sub_zero]
  let x₀' : sphere (0 : E) 1 := ⟨x₀, hx₀⟩
  let W₀ := W x₀'
  have hW₀ : W₀ * (1 - p₁) = (1 - p₀) * W₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul]
    exact congrArg _ (hW x₀').symm
  let f (x : sphere (0 : E) 1) := W x * p₁ + W₀ * (1 - p₁)
  have hfd (x) : (f x).det ≠ 0 := by
    have h1 : (p₁ * (W x)⁻¹ + (1 - p₁) * W₀⁻¹) * f x = 1 := by
      have a1 : p₁ * (W x)⁻¹ * (W x * p₁) = p₁ := by
        rw [mul_assoc, ← mul_assoc (W x)⁻¹, nonsing_inv_mul _ (hWd x), one_mul, hp₁]
      have a2 : p₁ * (W x)⁻¹ * (W₀ * (1 - p₁)) = 0 := by
        rw [hW₀, ← hW', mul_assoc, ← mul_assoc p₀, h0', zero_mul, mul_zero]
      have a3 : (1 - p₁) * W₀⁻¹ * (W x * p₁) = 0 := by
        have b1 : W₀⁻¹ * p₀ = p₁ * W₀⁻¹ := hW' x₀'
        rw [← hW, mul_assoc, ← mul_assoc W₀⁻¹, b1, mul_assoc p₁, ← mul_assoc (1 - p₁), h10,
          zero_mul]
      have a4 : (1 - p₁) * W₀⁻¹ * (W₀ * (1 - p₁)) = 1 - p₁ := by
        rw [mul_assoc, ← mul_assoc W₀⁻¹, nonsing_inv_mul _ (hWd x₀'), one_mul, h11]
      rw [add_mul, mul_add, mul_add, a1, a2, a3, a4, add_zero, zero_add, add_sub_cancel]
    intro h2
    have h3 := congrArg det h1
    rw [det_mul, h2, mul_zero, det_one] at h3
    exact zero_ne_one h3
  have hfg (x : sphere (0 : E) 1) :
      f (-x) * (D * p₁ + (1 - p₁)) = (D * p₀ + (1 - p₀)) * f x := by
    change (W (-x) * p₁ + W₀ * (1 - p₁)) * (D * p₁ + (1 - p₁)) =
      (D * p₀ + (1 - p₀)) * (W x * p₁ + W₀ * (1 - p₁))
    have b1 : W (-x) * p₁ * (D * p₁) = D * p₀ * (W x * p₁) := by
      rw [mul_assoc, ← mul_assoc p₁, hD₁, mul_assoc D, hp₁, ← mul_assoc, hWg, mul_assoc, mul_assoc,
        ← mul_assoc p₀, hW, mul_assoc, hp₁]
    have b2 : W (-x) * p₁ * (1 - p₁) = 0 := by rw [mul_assoc, h01, mul_zero]
    have b3 : W₀ * (1 - p₁) * (D * p₁) = 0 := by
      rw [← hD₁, mul_assoc, ← mul_assoc (1 - p₁), h10, zero_mul, mul_zero]
    have b4 : D * p₀ * (W₀ * (1 - p₁)) = 0 := by
      rw [hW₀, mul_assoc, ← mul_assoc p₀, h0', zero_mul, mul_zero]
    have b5 : (1 - p₀) * (W x * p₁) = 0 := by rw [← hW, ← mul_assoc, h00, zero_mul]
    have b6 : W₀ * (1 - p₁) * (1 - p₁) = (1 - p₀) * (W₀ * (1 - p₁)) := by
      rw [mul_assoc, h11, hW₀, ← mul_assoc, h0'']
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, b1, b2, b3, b4, b5, b6]
  obtain ⟨z, hz⟩ := h n (D * p₀ + (1 - p₀)) (D * p₁ + (1 - p₁)) f
    ((hWc.mul continuous_const).add continuous_const) hfd
    (extend_involution_mul_self hD hp₀ hD₀) (extend_involution_mul_self hD hp₁ hD₁) hfg
  refine ⟨-z, ?_⟩
  have h1 : p₀.trace = p₁.trace := by
    rw [show p₀ = W₀ * p₁ * W₀⁻¹ by
      rw [← hW x₀', mul_assoc, mul_nonsing_inv _ (hWd x₀'), mul_one], trace_mul_comm,
      ← mul_assoc, nonsing_inv_mul _ (hWd x₀'), one_mul]
  rw [trace_add, trace_add, trace_sub, trace_sub, h1] at hz
  rw [SymmetricFamily.poleTrace, ht, ht]
  have h2 : (D * p₀).trace - (D * p₁).trace = M * (-z) := by linarith
  exact_mod_cast h2

end TopComb
