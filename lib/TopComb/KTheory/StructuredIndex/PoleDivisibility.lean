module

public import TopComb.KTheory.StructuredIndex.ClutchingFunctions
public import TopComb.KTheory.StructuredIndex.LinearGroupExtension
public import TopComb.KTheory.StructuredIndex.PeriodicityStep
public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz

/-!
# Divisibility of the traces at the poles

Let `Φ(n)` be the number of the integers `1 ≤ i ≤ n` with `i ≡ 0, 1, 2, 4` modulo `8`
(`TauCeti.adamsCliffordExp`). For a real normed space `E` of dimension `n + 1` the differences of
the traces at the poles are divisible by `2 · 2 ^ Φ(n)` for the symmetric families of type `1` on
the sphere for `E` (`TopComb.poleDivisible_adamsCliffordExp`), and hence for clutching functions
(`TopComb.clutchingDivisible_adamsCliffordExp`).

In the dimensions one to four the statement follows from the ranks of the idempotents, from the
sign of the determinant on the circle and from the triviality of the second homotopy group of the
general linear groups. The other dimensions follow by periodicity.
-/

@[expose] public section

noncomputable section

open TauCeti (adamsCliffordExp)
open Module Matrix Metric Set
open scoped ComplexConjugate

namespace TopComb

/-! ### The exponent -/

/-- The number `Φ(n)` of the integers `1 ≤ i ≤ n` with `i ≡ 0, 1, 2, 4` modulo `8` is monotone. -/
theorem monotone_adamsCliffordExp : Monotone adamsCliffordExp := fun k _ h =>
  (TauCeti.adamsCliffordExp_le_iff k _).2
    (h.trans_lt ((TauCeti.adamsCliffordExp_le_iff _ _).1 le_rfl))

/-! ### Ranks -/

section Ranks

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

/-- The rank of an endomorphism which commutes with a quaternionic structure is even. -/
theorem even_finrank_range {J : H →ₗ⋆[ℂ] H} (hJ : ∀ v, J (J v) = -v) {p : H →ₗ[ℂ] H}
    (hp : ∀ v, J (p v) = p (J v)) : Even (finrank ℂ (LinearMap.range p)) := by
  let J' : LinearMap.range p →ₗ⋆[ℂ] LinearMap.range p :=
    { toFun v := ⟨J v, by
        obtain ⟨_, w, rfl⟩ := v
        exact ⟨J w, (hp w).symm⟩⟩
      map_add' v w := Subtype.ext (map_add J _ _)
      map_smul' c v := Subtype.ext (J.map_smulₛₗ _ _) }
  exact even_finrank_of_struct J' fun v ↦ Subtype.ext (hJ v)

/-- The trace of `γ p` for an involution `γ` which commutes with an idempotent `p`, in terms of the
ranks of `p` and of the idempotent `(1 + γ) p / 2`. -/
theorem trace_involution_comp {γ p : H →ₗ[ℂ] H} (hγ : ∀ v, γ (γ v) = v) (hp : ∀ v, p (p v) = p v)
    (h : ∀ v, γ (p v) = p (γ v)) : LinearMap.trace ℂ H (γ ∘ₗ p) =
      2 * finrank ℂ (LinearMap.range ((2 : ℂ)⁻¹ • (p + γ ∘ₗ p))) -
        finrank ℂ (LinearMap.range p) := by
  have h1 : ((2 : ℂ)⁻¹ • (p + γ ∘ₗ p)) ∘ₗ ((2 : ℂ)⁻¹ • (p + γ ∘ₗ p)) =
      (2 : ℂ)⁻¹ • (p + γ ∘ₗ p) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
      hp, h, hγ]
    module
  rw [← trace_eq_finrank_range h1, ← trace_eq_finrank_range (LinearMap.ext hp), map_smul, map_add,
    smul_eq_mul]
  ring

end Ranks

section Families

variable {E : Type} [NormedAddCommGroup E] {ε : ℂ}

/-- The rank of `e(x)`. -/
def SymmetricFamily.rank {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X]
    (A : SymmetricFamily X ε) (x : X) : ℕ := finrank ℂ (LinearMap.range (A.idem x).toLinearMap)

/-- The rank of `(1 + γ) e(x) / 2`. -/
def SymmetricFamily.fixedRank {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X]
    (A : SymmetricFamily X ε) (x : X) : ℕ :=
  finrank ℂ (LinearMap.range ((2 : ℂ)⁻¹ • ((A.idem x).toLinearMap +
    A.invol.toLinearMap ∘ₗ (A.idem x).toLinearMap)))

/-- The trace of `γ e` at a fixed point in terms of the ranks. -/
theorem SymmetricFamily.fixedTrace_eq {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X]
    (A : SymmetricFamily X ε) (x : X) (hx : TwoGroup.gen • x = x) :
    A.fixedTrace x = 2 * A.fixedRank x - A.rank x := by
  refine trace_involution_comp A.invol_invol (A.idem_idem x) fun v ↦ ?_
  have h := A.idem_gen_smul x v
  rw [hx] at h
  exact h.symm

theorem SymmetricFamily.poleTrace_eq (A : SymmetricFamily (PoleSphere E) ε) : A.poleTrace =
    2 * A.fixedRank (PoleSphere.minusPole E) - A.rank (PoleSphere.minusPole E) -
      (2 * A.fixedRank (PoleSphere.plusPole E) - A.rank (PoleSphere.plusPole E)) := by
  rw [SymmetricFamily.poleTrace, A.fixedTrace_eq _ (PoleSphere.twoGroup_smul_minusPole _),
    A.fixedTrace_eq _ (PoleSphere.twoGroup_smul_plusPole _)]

/-- The two ranks are even for the families of type `-1`. -/
theorem SymmetricFamily.even_ranks {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X]
    (A : SymmetricFamily X (-1)) (x : X) : Even (A.fixedRank x) ∧ Even (A.rank x) := by
  have hJ (v) : A.struct.toLinearMap (A.struct.toLinearMap v) = -v :=
    (A.struct_struct v).trans (neg_one_smul ℂ v)
  refine ⟨even_finrank_range hJ fun v ↦ ?_, even_finrank_range hJ (A.struct_idem x)⟩
  change A.struct ((2 : ℂ)⁻¹ • (A.idem x v + A.invol (A.idem x v))) =
    (2 : ℂ)⁻¹ • (A.idem x (A.struct v) + A.invol (A.idem x (A.struct v)))
  rw [map_smulₛₗ, map_add, struct_invol, struct_idem, map_inv₀, map_ofNat]

variable [NormedSpace ℝ E]

/-- The ranks of the idempotents at the poles are equal. -/
theorem SymmetricFamily.finrank_poles [Nontrivial E] (A : SymmetricFamily (PoleSphere E) ε) :
    A.rank (PoleSphere.minusPole E) = A.rank (PoleSphere.plusPole E) := by
  obtain ⟨x, hx⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  let φ : ℝ → ℂ := fun t ↦ LinearMap.trace ℂ A.space (A.idem (meridian ⟨x, hx⟩ t)).toLinearMap
  have hφ : Continuous φ := by
    let L : (A.space →L[ℂ] A.space) →ₗ[ℂ] ℂ := LinearMap.trace ℂ A.space ∘ₗ
      { toFun := fun F ↦ F.toLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h1 : Continuous L := L.continuous_of_finiteDimensional
    exact h1.comp (A.continuous_idem.comp (continuous_meridian.comp
      (f := fun t : ℝ ↦ ((⟨x, hx⟩ : sphere (0 : E) 1), t)) (by fun_prop)))
  have h1 (t) : φ t = A.rank (meridian ⟨x, hx⟩ t) :=
    trace_eq_finrank_range (LinearMap.ext (A.idem_idem _))
  have h2 : (φ 1).re = (φ 0).re := by
    refine isPreconnected_univ.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) ?_
      (Complex.continuous_re.comp hφ).continuousOn (fun t _ ↦ ?_) (mem_univ _) (mem_univ _)
    · exact Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    · exact ⟨(A.rank (meridian ⟨x, hx⟩ t) : ℕ), by
        rw [Function.comp_apply, h1]
        simp⟩
  rw [h1, h1, meridian_one, meridian_zero, Complex.natCast_re, Complex.natCast_re] at h2
  exact_mod_cast h2

variable (E) in
omit [NormedSpace ℝ E] in
theorem poleDivisible_one (ε : ℂ) : PoleDivisible E ε 1 := fun A ↦ by
  obtain ⟨z, hz⟩ := A.exists_poleTrace_eq
  exact ⟨z, by rw [hz, Nat.cast_one, one_mul]⟩

variable (E) in
omit [NormedSpace ℝ E] in
/-- The divisibility by two for families of type `-1`. -/
theorem poleDivisible_neg_two : PoleDivisible E (-1) 2 := fun A ↦ by
  obtain ⟨-, a, ha⟩ := A.even_ranks (PoleSphere.minusPole E)
  obtain ⟨-, b, hb⟩ := A.even_ranks (PoleSphere.plusPole E)
  rw [A.poleTrace_eq, ha, hb]
  exact ⟨A.fixedRank (PoleSphere.minusPole E) - a - A.fixedRank (PoleSphere.plusPole E) + b, by
    push_cast; ring⟩

variable (E) in
/-- The divisibility by two in positive dimensions. -/
theorem poleDivisible_two [Nontrivial E] (ε : ℂ) : PoleDivisible E ε 2 := fun A ↦ by
  rw [A.poleTrace_eq, A.finrank_poles]
  exact ⟨A.fixedRank (PoleSphere.minusPole E) - A.fixedRank (PoleSphere.plusPole E), by
    push_cast; ring⟩

variable (E) in
/-- The divisibility by four for families of type `-1` in positive dimensions. -/
theorem poleDivisible_neg_four [Nontrivial E] : PoleDivisible E (-1) 4 := fun A ↦ by
  obtain ⟨⟨a, ha⟩, -⟩ := A.even_ranks (PoleSphere.minusPole E)
  obtain ⟨⟨b, hb⟩, -⟩ := A.even_ranks (PoleSphere.plusPole E)
  rw [A.poleTrace_eq, A.finrank_poles, ha, hb]
  exact ⟨a - b, by push_cast; ring⟩

end Families

/-! ### Dimension two -/

/-- The determinant and the trace of a real matrix with square one. -/
theorem exists_det_trace_involution {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D * D = 1) :
    ∃ m : ℕ, D.det = (-1) ^ m ∧ D.trace = n - 2 * m := by
  let q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (2 : ℝ)⁻¹ • (LinearMap.id - toLin' D)
  have hq (v) : q (q v) = q v := by
    have h1 (v) : toLin' D (toLin' D v) = v := by
      rw [toLin'_apply, toLin'_apply, mulVec_mulVec, hD, one_mulVec]
    simp only [q, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub,
      h1]
    module
  have hp : LinearMap.IsProj (LinearMap.range q) q :=
    ⟨fun v ↦ LinearMap.mem_range_self q v, fun _ ⟨v, hv⟩ ↦ by rw [← hv]; exact hq v⟩
  have hDq : toLin' D = LinearMap.id - (2 : ℝ) • q := by
    simp only [q]
    module
  refine ⟨finrank ℝ (LinearMap.range q), ?_, ?_⟩
  · rw [← LinearMap.det_toLin', hDq]
    let e := (LinearMap.range q).prodEquivOfIsCompl (LinearMap.ker q) hp.isCompl
    have h1 : (LinearMap.id - (2 : ℝ) • q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        e.toLinearMap ∘ₗ (LinearMap.prodMap (-LinearMap.id) LinearMap.id) ∘ₗ
          e.symm.toLinearMap := by
      refine LinearMap.ext fun v ↦ ?_
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective v
      have h2 : q (a : Fin n → ℝ) = a := hp.map_id _ a.2
      have h3 : q (b : Fin n → ℝ) = 0 := b.2
      change (a + b : Fin n → ℝ) - (2 : ℝ) • q (a + b) =
        e (LinearMap.prodMap _ _ (e.symm (e (a, b))))
      rw [LinearEquiv.symm_apply_apply, map_add, h2, h3]
      change _ = (-(a : Fin n → ℝ) + b)
      module
    rw [h1, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      show (-LinearMap.id : LinearMap.range q →ₗ[ℝ] LinearMap.range q) =
        (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v ↦ (neg_one_smul ℝ v).symm,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
  · have h1 : D.trace = LinearMap.trace ℝ _ (toLin' D) := (trace_toLin'_eq D).symm
    rw [h1, hDq, map_sub, map_smul, hp.trace, LinearMap.trace_id, finrank_fin_fun, smul_eq_mul]

section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The divisibility by four in dimension two.** The sign of the determinant of a clutching
function is constant. -/
theorem clutchingDivisible_four (hE : 1 < Module.rank ℝ E) : ClutchingDivisible E 4 := by
  intro n D₀ D₁ f hf hd h0 h1 hg
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hE)
  obtain ⟨x, hx⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hconn : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hE 0 1)
  let x' : sphere (0 : E) 1 := ⟨x, hx⟩
  have hs : 0 < (f (-x')).det * (f x').det := by
    by_contra h
    have hc : Continuous fun y ↦ (f y).det * (f x').det := hf.matrix_det.mul continuous_const
    obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨-x', not_lt.1 h⟩
      ⟨x', mul_self_nonneg _⟩
    exact mul_ne_zero (hd z) (hd x') hz
  obtain ⟨a, ha, ha'⟩ := exists_det_trace_involution h0
  obtain ⟨b, hb, hb'⟩ := exists_det_trace_involution h1
  have h2 := congrArg det (hg x')
  rw [det_mul, det_mul, ha, hb] at h2
  have h3 : ((-1 : ℝ)) ^ a = (-1) ^ b := by
    rcases neg_one_pow_eq_or ℝ a with h4 | h4 <;> rcases neg_one_pow_eq_or ℝ b with h5 | h5
    · rw [h4, h5]
    · exfalso
      rw [h4, h5] at h2
      have h6 : (f (-x')).det = -(f x').det := by linarith
      rw [h6] at hs
      nlinarith [mul_self_nonneg (f x').det]
    · exfalso
      rw [h4, h5] at h2
      have h6 : (f (-x')).det = -(f x').det := by linarith
      rw [h6] at hs
      nlinarith [mul_self_nonneg (f x').det]
    · rw [h4, h5]
  have h4 : (2 : ℤ) ∣ a - b := by
    have h5 : ((-1 : ℤ)) ^ a = (-1) ^ b := by exact_mod_cast h3
    rcases Nat.even_or_odd a with h6 | h6 <;> rcases Nat.even_or_odd b with h7 | h7
    · obtain ⟨c, rfl⟩ := h6; obtain ⟨d, rfl⟩ := h7; omega
    · rw [h6.neg_one_pow, h7.neg_one_pow] at h5; omega
    · rw [h6.neg_one_pow, h7.neg_one_pow] at h5; omega
    · obtain ⟨c, rfl⟩ := h6; obtain ⟨d, rfl⟩ := h7; omega
  obtain ⟨c, hc⟩ := h4
  refine ⟨c, ?_⟩
  rw [ha', hb']
  have h5 : (a : ℝ) - b = 2 * c := by exact_mod_cast hc
  push_cast
  linarith

/-- The divisibility for clutching functions follows from the case of matrices of size at least
three. -/
theorem ClutchingDivisible.of_three_le {E : Type} [NormedAddCommGroup E] {M : ℕ}
    (h : ∀ (n : ℕ) (D₀ D₁ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
      (f : sphere (0 : E) 1 → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ),
      Continuous f → (∀ x, (f x).det ≠ 0) → D₀ * D₀ = 1 → D₁ * D₁ = 1 →
        (∀ x, f (-x) * D₁ = D₀ * f x) → ∃ z : ℤ, D₁.trace - D₀.trace = M * z) :
    ClutchingDivisible E M := by
  intro n D₀ D₁ f hf hd h0 h1 hg
  let ρ (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have hm (A B) : ρ A * ρ B = ρ (A * B) := by
    refine (submatrix_mul_equiv (fromBlocks A 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fromBlocks B 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) _ finSumFinEquiv.symm _).trans ?_
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    rfl
  have ho : ρ 1 = 1 := by
    change submatrix _ _ _ = _
    rw [fromBlocks_one]
    exact submatrix_one_equiv _
  have ht (A) : (ρ A).trace = A.trace + 3 := by
    refine (finSumFinEquiv.symm.sum_comp
      fun i ↦ fromBlocks A 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) i i).trans ?_
    simp [Fintype.sum_sum_type, trace]
  have hdet (A) : (ρ A).det = A.det := by
    rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  obtain ⟨z, hz⟩ := h n (ρ D₀) (ρ D₁) (fun x ↦ ρ (f x))
    ((hf.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_reindex _ _)
    (fun x ↦ by rw [hdet]; exact hd x) (by rw [hm, h0, ho]) (by rw [hm, h1, ho])
    fun x ↦ by rw [hm, hm, hg]
  exact ⟨z, by rw [← hz, ht, ht]; ring⟩

variable {E}

omit [NormedSpace ℝ E] in
/-- **Extension by one dimension.** The divisibility by `M` in the dimension of `E × ℝ` holds for
the clutching functions on the unit sphere of `E` which are the restrictions of maps from the unit
ball to the invertible matrices. -/
theorem ClutchingDivisible.exists_trace_eq_of_extension {M : ℕ}
    (h : ClutchingDivisible (E × ℝ) M) {ι : Type} [Fintype ι] [DecidableEq ι] {D₀ D₁ : Matrix ι ι ℝ}
    (h0 : D₀ * D₀ = 1) (h1 : D₁ * D₁ = 1) (F : C(closedBall (0 : E) 1, Matrix ι ι ℝ))
    (hF : ∀ x, (F x).det ≠ 0) (hg : ∀ x : sphere (0 : E) 1,
      F ⟨(-x : sphere (0 : E) 1), sphere_subset_closedBall (-x).2⟩ * D₁ =
        D₀ * F ⟨x, sphere_subset_closedBall x.2⟩) : ∃ z : ℤ, D₁.trace - D₀.trace = M * z := by
  have hmem (z : sphere (0 : E × ℝ) 1) : (z : E × ℝ).1 ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (norm_fst_le _).trans (mem_sphere_zero_iff_norm.1 z.2).le
  let u (z : sphere (0 : E × ℝ) 1) : closedBall (0 : E) 1 := ⟨_, hmem z⟩
  have hu : Continuous u := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  -- on the equator the extension is given by the clutching function
  have heq (z : sphere (0 : E × ℝ) 1) (hz : (z : E × ℝ).2 = 0) :
      F (u z) = D₀ * F (u (-z)) * D₁ := by
    have h2 : ‖(z : E × ℝ).1‖ = 1 := by
      have h3 := mem_sphere_zero_iff_norm.1 z.2
      rw [Prod.norm_def, hz, norm_zero, max_eq_left (norm_nonneg _)] at h3
      exact h3
    let x : sphere (0 : E) 1 := ⟨_, mem_sphere_zero_iff_norm.2 h2⟩
    have h3 : F (u z) = F ⟨x, sphere_subset_closedBall x.2⟩ := rfl
    have h4 : F (u (-z)) = F ⟨(-x : sphere (0 : E) 1), sphere_subset_closedBall (-x).2⟩ := rfl
    rw [h3, h4, mul_assoc, hg, ← mul_assoc, h0, one_mul]
  let G (z : sphere (0 : E × ℝ) 1) : Matrix (ι) (ι) ℝ :=
    if 0 ≤ (z : E × ℝ).2 then F (u z) else D₀ * F (u (-z)) * D₁
  have hdD {D : Matrix (ι) (ι) ℝ} (hD : D * D = 1) : D.det ≠ 0 := fun h2 ↦ by
    have h3 := congrArg det hD
    rw [det_mul, h2, mul_zero, det_one] at h3
    exact zero_ne_one h3
  refine h.of_fintype (f := G) ?_ (fun z ↦ ?_) h0 h1 fun z ↦ ?_
  · refine Continuous.if_le (F.continuous.comp hu)
      ((continuous_const.mul (F.continuous.comp (hu.comp continuous_neg))).mul continuous_const)
      continuous_const (continuous_snd.comp continuous_subtype_val) fun z hz ↦ heq z hz.symm
  · by_cases hz : 0 ≤ (z : E × ℝ).2
    · simp only [G, ite_eq_left hz]
      exact hF _
    · simp only [G, ite_eq_right hz]
      rw [det_mul, det_mul]
      exact mul_ne_zero (mul_ne_zero (hdD h0) (hF _)) (hdD h1)
  · have hneg : ((-z : sphere (0 : E × ℝ) 1) : E × ℝ).2 = -(z : E × ℝ).2 := rfl
    rcases lt_trichotomy (z : E × ℝ).2 0 with hz | hz | hz
    · have h2 : 0 ≤ ((-z : sphere (0 : E × ℝ) 1) : E × ℝ).2 := by rw [hneg]; linarith
      simp only [G, ite_eq_left h2, ite_eq_right (not_le.2 hz)]
      rw [← mul_assoc, ← mul_assoc, h0, one_mul]
    · have h2 : 0 ≤ ((-z : sphere (0 : E × ℝ) 1) : E × ℝ).2 := by rw [hneg, hz, neg_zero]
      simp only [G, ite_eq_left h2, ite_eq_left hz.ge]
      rw [heq z hz, ← mul_assoc, ← mul_assoc, h0, one_mul]
    · have h2 : ¬ 0 ≤ ((-z : sphere (0 : E × ℝ) 1) : E × ℝ).2 := by rw [hneg]; linarith
      simp only [G, ite_eq_right h2, ite_eq_left hz.le]
      rw [neg_neg, mul_assoc, h1, mul_one]

/-- In dimension three each clutching function is the restriction of a map from the unit ball. -/
theorem ClutchingDivisible.of_prod_real (hE : finrank ℝ E = 3) {M : ℕ}
    (h : ClutchingDivisible (E × ℝ) M) : ClutchingDivisible E M := by
  refine .of_three_le fun n D₀ D₁ f hf hd h0 h1 hg ↦ ?_
  obtain ⟨F, hF, hFf⟩ := exists_extension_det_ne_zero (by omega) hE ⟨f, hf⟩ hd
  refine h.exists_trace_eq_of_extension h0 h1 F hF fun x ↦ ?_
  rw [hFf, hFf]
  exact hg x

end

/-! ### All dimensions -/

section Main

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- The divisibility depends only on the dimension. -/
theorem PoleDivisible.of_finrank_eq {ε : ℂ} {M : ℕ} (h : PoleDivisible E ε M)
    (hE : finrank ℝ E = finrank ℝ E') : PoleDivisible E' ε M :=
  h.of_injective (ContinuousLinearEquiv.ofFinrankEq hE : E →L[ℝ] E')
    (ContinuousLinearEquiv.ofFinrankEq hE).injective

theorem finrank_signSpace : finrank ℝ SignSpace = 4 := by
  have h : finrank ℂ SignSpace = 2 := finrank_euclideanSpace_fin
  rw [← finrank_mul_finrank ℝ ℂ SignSpace, h, Complex.finrank_real_complex]

/-- The periodicity in terms of the dimension. -/
theorem PoleDivisible.of_finrank_eq_add_four {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {m : ℕ}
    (h : PoleDivisible E (-ε) (2 ^ m)) (hE : finrank ℝ E' = finrank ℝ E + 4) :
    PoleDivisible E' ε (2 ^ (m + 2)) := by
  have h1 := h.periodicity hε
  rw [show 4 * 2 ^ m = 2 ^ (m + 2) by ring] at h1
  refine h1.of_finrank_eq ?_
  rw [finrank_prod, finrank_signSpace, hE]

/-- The divisibility in the dimensions one to four. -/
theorem poleDivisible_low (hE : 0 < finrank ℝ E) (hE' : finrank ℝ E ≤ 4) :
    PoleDivisible E 1 (2 ^ (adamsCliffordExp (finrank ℝ E - 1) + 1)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos hE
  have h4 (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (hF : finrank ℝ F = 4) : PoleDivisible F 1 8 :=
    PoleDivisible.of_finrank_eq_add_four (E := PUnit.{1}) (m := 1) (.inl rfl)
      (poleDivisible_neg_two _) (by rw [hF, finrank_eq_zero_of_subsingleton])
  obtain h | h | h | h : finrank ℝ E = 1 ∨ finrank ℝ E = 2 ∨ finrank ℝ E = 3 ∨
      finrank ℝ E = 4 := by omega
  · rw [h, Nat.sub_self, TauCeti.adamsCliffordExp_zero]
    exact poleDivisible_two E 1
  · rw [h, show 2 - 1 = 1 from rfl, TauCeti.adamsCliffordExp_one]
    exact (clutchingDivisible_four E (mod_cast lt_rank_of_lt_finrank (R := ℝ) (M := E) (n := 1)
      (by omega))).poleDivisible
  · rw [h, show 3 - 1 = 2 from rfl, TauCeti.adamsCliffordExp_two]
    refine ClutchingDivisible.poleDivisible (ClutchingDivisible.of_prod_real h ?_)
    exact (h4 (E × ℝ) (by rw [finrank_prod, h, finrank_self])).clutchingDivisible
  · rw [h, show 4 - 1 = 3 from rfl, TauCeti.adamsCliffordExp_three]
    exact h4 E h

/-- **The divisibility of the traces at the poles.** Let `E` be a real normed space of dimension
`n + 1`. The differences of the traces at the poles are divisible by `2 ^ (Φ(n) + 1)` for the
symmetric families of type `1`, and by `2 ^ (Φ(n + 4) - 1)` for the symmetric families of type
`-1`, on the sphere for `E`. -/
theorem poleDivisible_adamsCliffordExp_aux (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E], finrank ℝ E = n + 1 →
      PoleDivisible E 1 (2 ^ (adamsCliffordExp n + 1)) ∧
        PoleDivisible E (-1) (2 ^ (adamsCliffordExp (n + 4) - 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ _ hE
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rcases lt_or_ge n 4 with hn | hn
    · refine ⟨?_, ?_⟩
      · have h := poleDivisible_low (E := E) (by omega) (by omega)
        rwa [hE, Nat.add_sub_cancel] at h
      · have h : adamsCliffordExp (n + 4) = 3 := by interval_cases n <;> simp
        rw [h]
        exact poleDivisible_neg_four E
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨h1, h2⟩ := ih k (by omega) (EuclideanSpace ℝ (Fin (k + 1))) finrank_euclideanSpace_fin
      have hE' : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) + 4 := by
        rw [hE, finrank_euclideanSpace_fin]
      have h3 : 3 ≤ adamsCliffordExp (k + 4) :=
        TauCeti.adamsCliffordExp_four.symm.trans_le
          (monotone_adamsCliffordExp (Nat.le_add_left 4 k))
      refine ⟨?_, ?_⟩
      · have h := h2.of_finrank_eq_add_four (.inl rfl) hE'
        rwa [show adamsCliffordExp (k + 4) - 1 + 2 = adamsCliffordExp (k + 4) + 1 by omega] at h
      · have h := PoleDivisible.of_finrank_eq_add_four (ε := -1) (.inr rfl)
          (by rwa [neg_neg]) hE'
        rwa [show adamsCliffordExp k + 1 + 2 = adamsCliffordExp (k + 4 + 4) - 1 by
          rw [show k + 4 + 4 = k + 8 by ring, TauCeti.adamsCliffordExp_add_eight]; omega] at h

/-- **The divisibility of the traces at the poles.** On the sphere for a real normed space of
dimension `n + 1` the differences of the traces at the poles are divisible by `2 · 2 ^ Φ(n)` for
the symmetric families of type `1`. -/
theorem poleDivisible_adamsCliffordExp {n : ℕ} (hE : finrank ℝ E = n + 1) :
    PoleDivisible E 1 (2 * 2 ^ adamsCliffordExp n) := by
  rw [← pow_succ']
  exact (poleDivisible_adamsCliffordExp_aux n E hE).1

/-- **The divisibility for clutching functions.** Let `D₀`, `D₁` be real matrices with square one,
and let `f` be a map from the unit sphere of a real normed space of dimension `n + 1` to the
invertible matrices with `f(-x) D₁ = D₀ f(x)`. Then the difference of the traces of `D₁` and `D₀`
is divisible by `2 · 2 ^ Φ(n)`. -/
theorem clutchingDivisible_adamsCliffordExp {n : ℕ} (hE : finrank ℝ E = n + 1) :
    ClutchingDivisible E (2 * 2 ^ adamsCliffordExp n) :=
  (poleDivisible_adamsCliffordExp hE).clutchingDivisible

end Main

end TopComb
