module

public import TopComb.CircleSigns.MinusPart

@[expose] public section

/-!
# The sign lemma for fixed components of a circle action

Let the circle act smoothly on a connected manifold `M` of dimension at least three whose tangent
bundle is stably trivial on the complement of a point. Let `z` be an element of finite order of
the circle, let `w = z²`, and let `N` be a path component of the fixed point set of `w`. At a fixed
point `p ∈ N` of the circle we choose complex coordinates of `T_p M` in which the circle acts with
the weights `m_j`, and write `z^{m_j} = ε_j ν_j` with `ε_j = ± 1`, where `ν_j` is a chosen square
root of the eigenvalue `w^{m_j}`.

* `TopComb.CircleSigns.even_sum_of_minusOrientation`: for two such points in `N` with weights `m_j`
  and `m'_j = m_j + r n_j`, where `r` is the order of `w`, the sum of the `n_j` is even, if the
  coordinates define the same orientation of the part for the eigenvalue `-1`;
* `prod_sign_eq`: the product of the signs `ε_j` is the same at the two points;
* `exists_minusOrientation`: the part for the eigenvalue `-1` is orientable over `N`.
-/

noncomputable section

open Module Set unitInterval Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TopComb.CircleSigns

/-- An element of finite order of the circle is `exp(2 π i u / r)` with `u` odd and prime to `r`. -/
theorem exists_odd_exp {w : Circle} (hw : IsOfFinOrder w) :
    ∃ (r : ℕ) (u : ℤ), 0 < r ∧ Odd u ∧ IsCoprime u r ∧ w = Circle.exp (2 * Real.pi * (u / r)) := by
  obtain ⟨n, hn, hwn⟩ := isOfFinOrder_iff_pow_eq_one.1 hw
  obtain ⟨x, rfl⟩ := Circle.exp_surjective w
  have h1 : Circle.exp (n • x) = 1 := (map_nsmul Circle.expHom n x).trans hwn
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
  let a : ℚ := k / n
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : x = 2 * Real.pi * (a.num / a.den) := by
    have h2 : ((a : ℚ) : ℝ) = a.num / a.den := by exact_mod_cast (Rat.num_div_den a).symm
    rw [← h2]
    simp only [a, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [nsmul_eq_mul] at hk
    field_simp
    linarith
  have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hc : IsCoprime a.num a.den := Int.isCoprime_iff_gcd_eq_one.2 a.reduced
  rcases Int.even_or_odd a.num with h2 | h2
  · refine ⟨a.den, a.num + a.den, a.den_pos, ?_, ?_, ?_⟩
    · refine h2.add_odd ((Int.not_even_iff_odd).1 fun h3 ↦ ?_)
      have h4 := hc.isUnit_of_dvd' h2.two_dvd h3.two_dvd
      norm_num [Int.isUnit_iff] at h4
    · simpa using hc.add_mul_left_left 1
    · rw [hx, Int.cast_add, Int.cast_natCast, add_div, div_self hd, mul_add, mul_one,
        Circle.exp_add]
      simp
  · exact ⟨a.den, a.num, a.den_pos, h2, hc, by rw [hx]⟩

theorem weightVal_eq_zpow {w : Circle} {q r : ℕ} {u : ℤ}
    (hw : w = Circle.exp (2 * Real.pi * (u / r))) (m : Fin q → ℤ) (j : Fin q) :
    weightVal m (u / r) j = ((w ^ m j : Circle) : ℂ) := by
  rw [hw, weightVal]
  congr 1
  refine Eq.trans ?_ (map_zsmul Circle.expHom (m j) _)
  change _ = Circle.exp _
  congr 1
  rw [zsmul_eq_mul]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MulAction Circle M] [ContMDiffConstSMul J ∞ Circle M]
  [ContMDiffSMul (𝓡 1) J ∞ Circle M] {q k : ℕ} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The path component of `p` in the fixed point set of `w`. -/
def fixedPart (w : Circle) (p : M) : Set M := pathComponentIn {x | w • x = x} p

omit [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ContMDiffConstSMul J ∞ Circle M] [ContMDiffSMul (𝓡 1) J ∞ Circle M] in
theorem mem_fixedPart_of_path {w : Circle} {p : M} {γ : I → M} (hγ : Continuous γ)
    (h0 : γ 0 ∈ fixedPart w p) (hw : ∀ s, w • γ s = γ s) (s : I) : γ s ∈ fixedPart w p := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  rw [fixedPart, ← pathComponentIn_congr h0]
  exact (isPathConnected_range hγ).subset_pathComponentIn ⟨0, rfl⟩
    (range_subset_iff.2 hw) ⟨s, rfl⟩

omit [SecondCountableTopology M] [FiniteDimensional ℝ W] [ContMDiffConstSMul J ∞ Circle M]
  [ContMDiffSMul (𝓡 1) J ∞ Circle M] in
/-- If `w` acts non-trivially, then the tangent bundle has a framing over an invariant set that
contains all fixed points of `w`. -/
theorem exists_framing_of_smul_ne {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
    (h : HasFraming J U V W) (hd : 3 ≤ finrank ℝ E) {w : Circle} {y₁ : M} (hy : w • y₁ ≠ y₁) :
    ∃ A : Set M, Nonempty (TangentFraming J A V W) ∧ ∀ x, w • x = x → ∀ c : Circle, c • x ∈ A := by
  refine ⟨_, exists_tangentFraming_compl hU h
    (isPathConnected_compl_point J (by omega) y₀).nonempty y₁, fun x hx c hc ↦ hy ?_⟩
  rw [← mem_singleton_iff.1 hc, smul_smul, mul_comm, mul_smul, hx]

/-- **The parity of the change of the weights along `N`.** Let `p` and `p'` be fixed points of the
circle in the same path component of the fixed point set of `w = exp(2 π i u / r)`, with weights
`m_j` and `m'_j = m_j + r n_j`. If the coordinates define the same orientation of the part for the
eigenvalue `-1`, then the sum of the `n_j` is even. -/
theorem even_sum_of_minusOrientation {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
    (h : HasFraming J U V W) (hd : 3 ≤ finrank ℝ E) {r : ℕ} (hr : 0 < r) {u : ℤ} (hu : Odd u)
    (hur : IsCoprime u r) {w : Circle} (hw : w = Circle.exp (2 * Real.pi * (u / r))) {p₀ : M}
    (O : MinusOrientation J w (fixedPart w p₀) k) {p p' : M} (hp : p ∈ fixedPart w p₀)
    (hp' : p' ∈ fixedPart w p₀) {m m' n : Fin q → ℤ} (hn : ∀ j, m' j - m j = r * n j)
    {e e' : ((Fin q → ℂ) × F) ≃L[ℝ] E} (he : IsWeightFrame J m p e)
    (he' : IsWeightFrame J m' p' e') {η : Fin q → ℂ} (hη : ∀ j, η j = weightVal m (u / r) j)
    (τ τ' : Fin k ≃ {j // η j = -1})
    (hO : O.pos p ((e : _ →L[ℝ] E) ∘L minusIncl F τ))
    (hO' : O.pos p' ((e' : _ →L[ℝ] E) ∘L minusIncl F τ')) : Even (∑ j, n j) := by
  obtain rfl : η = weightVal m (u / r) := funext hη
  -- a path in the fixed point set and a framing
  obtain ⟨A, ⟨θ⟩, γ, hγ, h0, h1, hγw, hγA⟩ : ∃ A : Set M, Nonempty (TangentFraming J A V W) ∧
      ∃ γ : I → M, Continuous γ ∧ γ 0 = p ∧ γ 1 = p' ∧ (∀ s, w • γ s = γ s) ∧
        ∀ (c : Circle) s, c • γ s ∈ A := by
    have hne (y : M) := (isPathConnected_compl_point J (by omega) y).nonempty
    by_cases hy : ∃ y₁ : M, w • y₁ ≠ y₁
    · obtain ⟨y₁, hy⟩ := hy
      obtain ⟨A, hA, hA'⟩ := exists_framing_of_smul_ne hU h hd hy
      have hj : JoinedIn {x | w • x = x} p p' := JoinedIn.trans (JoinedIn.symm hp) hp'
      exact ⟨A, hA, hj.somePath, hj.somePath.continuous, hj.somePath.source, hj.somePath.target,
        hj.somePath_mem, fun c s ↦ hA' _ (hj.somePath_mem s) c⟩
    · push Not at hy
      obtain ⟨y₁, γ, hγ, h0, h1, h2⟩ : ∃ (y₁ : M) (γ : I → M), Continuous γ ∧ γ 0 = p ∧
          γ 1 = p' ∧ ∀ (c : Circle) s, c • γ s ≠ y₁ := by
        by_cases hpp : p = p'
        · obtain ⟨y₁, hy₁⟩ := hne p
          exact ⟨y₁, fun _ ↦ p, continuous_const, rfl, hpp, fun c _ h ↦ hy₁ (by
            rw [mem_singleton_iff, ← h, he.smul_eq])⟩
        · exact exists_path_forall_smul_ne hd hpp he
      exact ⟨_, exists_tangentFraming_compl hU h (hne y₀) y₁, γ, hγ, h0, h1, fun s ↦ hy _, h2⟩
  subst h0 h1
  subst hw
  obtain ⟨K, K', Q, h, hQ, hh, hhb, hhw, hh0, hh1⟩ :=
    exists_weightSquare θ hr hu hur hn hγ hγw hγA he he'
  refine hQ.even_sum_iff.2 ?_
  have h1η (j) : ‖weightVal m (u / r) j‖ = 1 := Circle.norm_coe _
  obtain ⟨T, hKT, hT⟩ := exists_minus_block h1η τ hQ.commute
  rw [← hT]
  have hβ : Function.Injective (minusIncl F τ) :=
    Function.LeftInverse.injective (minusProj_minusIncl τ)
  have hf (s) : IsMinusFrame J (Circle.exp (2 * Real.pi * (u / r))) (γ s)
      (h s ∘L minusIncl F τ) := .transport hβ (diagMap_eq_neg_iff h1η τ) (hhb s) (hhw s)
  have h2 := O.pos_path γ (fun s ↦ h s ∘L minusIncl F τ) hγ
    (mem_fixedPart_of_path hγ hp hγw) (fun v ↦ hh _) hf
  have h3 : h 0 ∘L minusIncl F τ = (e : _ →L[ℝ] E) ∘L minusIncl F τ :=
    ContinuousLinearMap.ext fun z ↦ hh0 _
  have h4 : h 1 ∘L minusIncl F τ = ((e' : _ →L[ℝ] E) ∘L minusIncl F τ) ∘L T :=
    ContinuousLinearMap.ext fun z ↦ (hh1 _).trans (congrArg e' (hKT z))
  have hf' : IsMinusFrame J (Circle.exp (2 * Real.pi * (u / r))) (γ 1)
      ((e' : _ →L[ℝ] E) ∘L minusIncl F τ) :=
    .transport hβ (diagMap_eq_neg_iff h1η τ) e'.bijective fun v ↦ by
      have h5 : weightRot F m' (u / r) = diagMap (weightVal m (u / r)) 1 := by
        rw [← show weightVal m' (u / r) = weightVal m (u / r) from funext hQ.weightVal_eq]
        rfl
      change dAct J _ (γ 1) (e' v) = e' _
      rw [he'.dAct_apply, ← h5, weightRot_apply]
  have h5 : O.pos (γ 1) ((e' : _ →L[ℝ] E) ∘L minusIncl F τ) := by
    obtain ⟨S, hS, hS'⟩ := exists_minusIncl_eq (F := F) τ τ'
    have h6 : (e' : _ →L[ℝ] E) ∘L minusIncl F τ' = ((e' : _ →L[ℝ] E) ∘L minusIncl F τ) ∘L S :=
      ContinuousLinearMap.ext fun z ↦ congrArg e' (hS' z)
    rw [h6] at hO'
    exact ((O.pos_comp_iff _ hp' _ hf' S hS.ne').1 hO').2 hS
  have h6 : LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) ≠ 0 := by
    obtain ⟨T', h7, h8⟩ := hf'.exists_comp_eq (hf 1)
    have h9 : T = T' := ContinuousLinearMap.ext fun z ↦ hf'.injective
      (congrArg (fun S : (Fin k → ℂ) →L[ℝ] E ↦ S z) (h4.symm.trans h7))
    rwa [h9]
  simp only [h3, h4] at h2
  exact ((O.pos_comp_iff _ hp' _ hf' T h6).1 (h2.1 hO)).1 h5

/-- **The sign lemma.** Let `z` be an element of finite order of the circle and `N` a path component
of the fixed point set of `w = z²`, with an orientation of the part for the eigenvalue `-1` of `w`.
Let `p` and `p'` be fixed points of the circle in `N`, with weights `m_j` and `m'_j`, let `ν_j` be
square roots of the eigenvalues of `w`, the same at both points, and let `z^{m_j} = ε_j ν_j` and
`z^{m'_j} = ε'_j ν_j` with signs `ε_j` and `ε'_j`. If the coordinates with `ν_j² = -1` are
positively oriented at both points, then `∏ ε_j = ∏ ε'_j`. -/
theorem prod_sign_eq {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ) (h : HasFraming J U V W)
    (hd : 3 ≤ finrank ℝ E) {z : Circle} (hz : IsOfFinOrder z) {p₀ : M}
    (O : MinusOrientation J (z ^ 2) (fixedPart (z ^ 2) p₀) k) {p p' : M}
    (hp : p ∈ fixedPart (z ^ 2) p₀) (hp' : p' ∈ fixedPart (z ^ 2) p₀) {m m' : Fin q → ℤ}
    {e e' : ((Fin q → ℂ) × F) ≃L[ℝ] E} (he : IsWeightFrame J m p e)
    (he' : IsWeightFrame J m' p' e') {ν ε ε' : Fin q → ℂ} (hε : ∀ j, ε j * ε j = 1)
    (hε' : ∀ j, ε' j * ε' j = 1) (hm : ∀ j, ((z ^ m j : Circle) : ℂ) = ε j * ν j)
    (hm' : ∀ j, ((z ^ m' j : Circle) : ℂ) = ε' j * ν j) (τ τ' : Fin k ≃ {j // ν j ^ 2 = -1})
    (hO : O.pos p ((e : _ →L[ℝ] E) ∘L minusIncl F τ))
    (hO' : O.pos p' ((e' : _ →L[ℝ] E) ∘L minusIncl F τ')) :
    ∏ j, ε j = ∏ j, ε' j := by
  obtain ⟨r, u, hr, hu, hur, hw⟩ := exists_odd_exp (hz.pow (n := 2))
  have hval {m : Fin q → ℤ} {ε : Fin q → ℂ} (hε : ∀ j, ε j * ε j = 1)
      (hm : ∀ j, ((z ^ m j : Circle) : ℂ) = ε j * ν j) (j) : (((z ^ 2) ^ m j : Circle) : ℂ) =
        ν j ^ 2 := by
    rw [← zpow_natCast z 2, zpow_comm, zpow_natCast, Circle.coe_pow, hm]
    linear_combination ν j ^ 2 * hε j
  -- the weights agree modulo `r`
  have hdvd (j) : (r : ℤ) ∣ m' j - m j := by
    have h1 : (z ^ 2) ^ (m' j - m j) = 1 := by
      rw [zpow_sub, mul_inv_eq_one]
      exact Circle.ext ((hval hε' hm' j).trans (hval hε hm j).symm)
    rw [hw] at h1
    obtain ⟨l, hl⟩ := Circle.exp_eq_one.1 ((map_zsmul Circle.expHom (m' j - m j) _).trans h1)
    refine hur.symm.dvd_of_dvd_mul_right ⟨l, ?_⟩
    have h2 : (r : ℝ) ≠ 0 := by positivity
    have h3 := Real.pi_ne_zero
    rw [zsmul_eq_mul] at hl
    field_simp at hl
    exact_mod_cast (by linarith : ((m' j - m j : ℤ) : ℝ) * u = r * l)
  choose n hn using hdvd
  have heven := even_sum_of_minusOrientation hU h hd hr hu hur hw O hp hp' hn he he'
    (η := fun j ↦ ν j ^ 2) (fun j ↦ by
      rw [← hval hε hm j, weightVal_eq_zpow hw]) τ τ' hO hO'
  -- the quotient of the products is a power of `z^r = ± 1`
  have hzr : (z ^ r) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hw]
    refine (map_nsmul Circle.expHom r _).symm.trans (Circle.exp_eq_one.2 ⟨u, ?_⟩)
    rw [nsmul_eq_mul]
    field_simp
  have hprod : ∏ j, z ^ (m' j - m j) = 1 := by
    simp only [hn, zpow_mul, zpow_natCast]
    have h2 (s : Finset (Fin q)) : ∏ j ∈ s, (z ^ r) ^ n j = (z ^ r) ^ ∑ j ∈ s, n j := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
    rw [h2]
    obtain ⟨l, hl⟩ := heven
    rw [hl, ← two_mul, zpow_mul, zpow_ofNat, hzr, one_zpow]
  have hν (j) : ν j ≠ 0 := fun h1 ↦ Circle.coe_ne_zero (z ^ m j) (by rw [hm, h1, mul_zero])
  have h1 : ∏ j, ε' j = (∏ j, ε j) * ∏ j, ((z ^ (m' j - m j) : Circle) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ mul_right_cancel₀ (hν j) ?_
    rw [← hm', show m' j = (m' j - m j) + m j by ring, zpow_add, Circle.coe_mul, hm]
    rw [add_sub_cancel_right]
    ring
  have h2 : ∏ j, ((z ^ (m' j - m j) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_one, ← hprod]
    exact (map_prod Circle.coeHom (fun j ↦ z ^ (m' j - m j)) Finset.univ).symm
  rw [h1, h2, mul_one]

/-! ### The orientation of the part for the eigenvalue `-1` -/

variable (J) in
/-- A linear map `b : ℂ^k → T_x M`, as a family of tangent vectors. -/
def frameTuple (x : M) (b : (Fin k → ℂ) →L[ℝ] E) : (Fin k → ℂ) → TangentBundle J M :=
  fun v ↦ tangentAt J x (b v)

variable (J k) in
/-- The space of the frames over a set. -/
def frameSet (w : Circle) (N : Set M) : Set ((Fin k → ℂ) → TangentBundle J M) :=
  {f | ∃ x ∈ N, ∃ b, IsMinusFrame J w x b ∧ f = frameTuple J x b}

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] [MulAction Circle M]
  [ContMDiffConstSMul J ∞ Circle M] [ContMDiffSMul (𝓡 1) J ∞ Circle M] in
theorem frameTuple_injective {x x' : M} {b b' : (Fin k → ℂ) →L[ℝ] E}
    (h : frameTuple J x b = frameTuple J x' b') : x = x' ∧ b = b' := by
  obtain rfl : x = x' := congrArg TotalSpace.proj (congrFun h 0)
  exact ⟨rfl, ContinuousLinearMap.ext fun v ↦
    TotalSpace.mk_injective (E := TangentSpace J) x (congrFun h v)⟩

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  [ContMDiffConstSMul J ∞ Circle M] [ContMDiffSMul (𝓡 1) J ∞ Circle M] in
/-- Paths of frames are paths in the space of frames. -/
theorem joinedIn_frameSet_iff [IsManifold J 1 M] {w : Circle} {N : Set M} {x x' : M}
    {b b' : (Fin k → ℂ) →L[ℝ] E} :
    JoinedIn (frameSet J k w N) (frameTuple J x b) (frameTuple J x' b') ↔
      ∃ (γ : I → M) (c : I → (Fin k → ℂ) →L[ℝ] E), Continuous γ ∧ (∀ s, γ s ∈ N) ∧
        (∀ v, Continuous fun s ↦ tangentAt J (γ s) (c s v)) ∧
        (∀ s, IsMinusFrame J w (γ s) (c s)) ∧ γ 0 = x ∧ γ 1 = x' ∧ c 0 = b ∧ c 1 = b' := by
  constructor
  · rintro ⟨P, hP⟩
    choose γ hγ c hc hPc using hP
    have h1 (v) : Continuous fun s ↦ tangentAt J (γ s) (c s v) :=
      ((continuous_apply v).comp P.continuous).congr fun s ↦ congrFun (hPc s) v
    obtain ⟨h2, h3⟩ := frameTuple_injective ((hPc 0).symm.trans P.source)
    obtain ⟨h4, h5⟩ := frameTuple_injective ((hPc 1).symm.trans P.target)
    exact ⟨γ, c, (FiberBundle.continuous_proj E (TangentSpace J)).comp (h1 0), hγ, h1, hc, h2, h4,
      h3, h5⟩
  · rintro ⟨γ, c, -, hγ, hc, hf, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨⟨fun s ↦ frameTuple J (γ s) (c s), continuous_pi hc⟩, rfl, rfl⟩,
      fun s ↦ ⟨γ s, hγ s, c s, hf s, rfl⟩⟩

omit [SecondCountableTopology M] in
/-- **The part for the eigenvalue `-1` is orientable.** Let `w` be an element of finite order of the
circle and `N` the path component of a fixed point `p` of the circle in the fixed point set of `w`.
The part for the eigenvalue `-1` of `w` has an orientation over `N` in which the coordinates at `p`
are positively oriented. -/
theorem exists_minusOrientation {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
    (h : HasFraming J U V W) (hd : 3 ≤ finrank ℝ E) {w : Circle} (hwf : IsOfFinOrder w) {p : M}
    {m : Fin q → ℤ} {e : ((Fin q → ℂ) × F) ≃L[ℝ] E} (he : IsWeightFrame J m p e)
    (τ : Fin k ≃ {j // ((w ^ m j : Circle) : ℂ) = -1}) :
    ∃ O : MinusOrientation J w (fixedPart w p) k, O.pos p ((e : _ →L[ℝ] E) ∘L minusIncl F τ) := by
  classical
  have : IsManifold J 1 M := .of_le (n := ∞) (by simp)
  rcases k.eq_zero_or_pos with rfl | hk
  · refine ⟨⟨fun _ _ ↦ True, fun x _ b _ T _ ↦ ?_, fun _ _ _ _ _ _ ↦ Iff.rfl⟩, trivial⟩
    rw [LinearMap.det_eq_one_of_subsingleton]
    simp
  -- `w` acts non-trivially
  obtain ⟨y₁, hy₁⟩ : ∃ y : M, w • y ≠ y := by
    by_contra hy
    push Not at hy
    obtain ⟨j, hj⟩ := τ ⟨0, hk⟩
    have h1 := he.dAct_apply w (Pi.single j 1, 0)
    have h2 : dAct J w p = 1 := by
      rw [dAct, show (fun y : M ↦ w • y) = id from funext hy, mfderiv_id]
      rfl
    rw [h2] at h1
    have h3 := congrFun (congrArg Prod.fst (e.injective h1)) j
    simp only [Pi.single_eq_same, mul_one, hj] at h3
    norm_num at h3
  obtain ⟨A, ⟨θ⟩, hA⟩ := exists_framing_of_smul_ne hU h hd hy₁
  obtain ⟨r, u, hr, hu, hur, hw⟩ := exists_odd_exp hwf
  let η : Fin q → ℂ := fun j ↦ ((w ^ m j : Circle) : ℂ)
  have h1η (j) : ‖η j‖ = 1 := Circle.norm_coe _
  have hη : weightVal m (u / r) = η := funext fun j ↦ weightVal_eq_zpow hw m j
  let β : (Fin k → ℂ) →L[ℝ] (Fin q → ℂ) × F := minusIncl F τ
  have hβ : Function.Injective β := Function.LeftInverse.injective (minusProj_minusIncl τ)
  have hβa := diagMap_eq_neg_iff (F := F) h1η τ
  let N := fixedPart w p
  have hN (x) (hx : x ∈ N) : w • x = x := pathComponentIn_subset hx
  have hpN : p ∈ N := mem_pathComponentIn_self (he.smul_eq w)
  let b₀ : (Fin k → ℂ) →L[ℝ] E := (e : _ →L[ℝ] E) ∘L β
  have hb₀ : IsMinusFrame J w p b₀ := .transport hβ hβa e.bijective fun v ↦
    (he.dAct_apply w v).trans (congrArg e (Prod.ext rfl (one_smul ℝ _).symm))
  have hdetu {T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} (hT : IsUnit T) :
      LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ))
      (ContinuousLinearMap.isUnit_iff_bijective.1 hT))).ne_zero
  have hdetm (T T' : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)) :
      LinearMap.det (T ∘L T' : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) =
        LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) *
          LinearMap.det (T' : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) := LinearMap.det_comp _ _
  -- the loops of frames at `p`
  have hloop (T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)) (hT : JoinedIn (frameSet J k w N)
      (frameTuple J p b₀) (frameTuple J p (b₀ ∘L T))) :
      0 < LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) := by
    obtain ⟨γ, c, hγ, hγN, hc, hf, h0, h1, hc0, hc1⟩ := joinedIn_frameSet_iff.1 hT
    obtain ⟨K, K', Q, h, hQ, hh, hhb, hhw, hh0, hh1⟩ :=
      exists_weightSquare θ hr hu hur (n := 0) (m := m) (m' := m) (fun j ↦ by simp) hγ
        (fun s ↦ hw ▸ hN _ (hγN s)) (fun c s ↦ hA _ (hN _ (hγN s)) c) (h0.symm ▸ he)
        (h1.symm ▸ he)
    have h2 := hQ.even_sum_iff.1 (by simp)
    have h3 : weightRot F m (u / r) = diagMap η 1 := by rw [← hη]; rfl
    obtain ⟨T', hKT, hT'⟩ := exists_minus_block h1η τ (h3 ▸ hQ.commute)
    rw [hη, ← hT'] at h2
    rw [← hw, h3] at hhw
    have hf' (s) : IsMinusFrame J w (γ s) (h s ∘L β) := .transport hβ hβa (hhb s) (hhw s)
    obtain ⟨S, hS, -⟩ := (hf' 1).exists_comp_eq (hf 1)
    have h4 := det_pos_of_frame_paths θ (fun s ↦ by simpa using hA _ (hN _ (hγN s)) 1)
      (fun v ↦ hh _) hc hf' hf (T₀ := .id ℝ _) (T₁ := S)
      (by rw [hc0]; exact ContinuousLinearMap.ext fun z ↦ (hh0 _).symm) hS (by
        rw [ContinuousLinearMap.coe_id, LinearMap.det_id]; exact one_pos)
    have h5 : T = T' ∘L S := ContinuousLinearMap.ext fun z ↦ hb₀.injective (by
      have h6 := congrArg (fun R : (Fin k → ℂ) →L[ℝ] E ↦ R z) (hc1.symm.trans hS)
      exact h6.trans ((hh1 _).trans (congrArg e (hKT (S z)))))
    rw [h5, hdetm]
    exact mul_pos h2 h4
  -- a change of the frame at `p`
  have hchange (T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ))
      (hT : 0 < LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ))) :
      JoinedIn (frameSet J k w N) (frameTuple J p b₀) (frameTuple J p (b₀ ∘L T)) := by
    obtain ⟨S, hS, hS0, hS1, hSu, -, -⟩ := exists_path_of_idempotent (E := 1) (T := T)
      (mul_one 1) (by rw [mul_one, one_mul]) (by rwa [blockMap_one_right])
    rw [blockMap_one_right] at hS1
    refine joinedIn_frameSet_iff.2 ⟨fun _ ↦ p, fun s ↦ b₀ ∘L S s, continuous_const, fun _ ↦ hpN,
      fun v ↦ ?_, fun s ↦ hb₀.comp (hdetu (hSu s)), rfl, rfl, ?_, by simp only [hS1]⟩
    · exact (FiberBundle.continuous_totalSpaceMk E (TangentSpace J) p).comp
        (b₀.continuous.comp (hS.clm_apply continuous_const))
    · simp only [hS0]; rfl
  -- the transport to a point of `N`
  have htrans (x) (hx : x ∈ N) : ∃ g : E →L[ℝ] E, IsMinusFrame J w x (g ∘L b₀) ∧
      ∀ T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ), LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] _) ≠ 0 →
        (JoinedIn (frameSet J k w N) (frameTuple J p b₀) (frameTuple J x ((g ∘L b₀) ∘L T)) ↔
          0 < LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ))) := by
    obtain ⟨γ, hγ⟩ : JoinedIn {x | w • x = x} p x := hx
    obtain ⟨-, h, -, -, -, -, -, -, hh, hhb, hhw, hh0⟩ := exists_transport θ hwf γ.continuous hγ
      fun s ↦ by simpa using hA _ (hγ s) 1
    have hf {c : (Fin k → ℂ) →L[ℝ] E} (hc : IsMinusFrame J w p c) (s) :
        IsMinusFrame J w (γ s) (h s ∘L c) := .transport hc.injective (a := dAct J w p)
      (fun v ↦ (hc.mem_range_iff v).symm) (hhb s) (by simpa using hhw s)
    have hj {c : (Fin k → ℂ) →L[ℝ] E} (hc : IsMinusFrame J w p c) : JoinedIn (frameSet J k w N)
        (frameTuple J p c) (frameTuple J x (h 1 ∘L c)) :=
      joinedIn_frameSet_iff.2 ⟨γ, fun s ↦ h s ∘L c, γ.continuous, mem_fixedPart_of_path γ.continuous
        (by simpa using hpN) hγ, fun v ↦ hh _, hf hc, γ.source, γ.target,
        by simp only [hh0]; rfl, rfl⟩
    refine ⟨h 1, by simpa using hf hb₀ 1, fun T hT ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩⟩
    · exact hloop T (h1.trans (hj (hb₀.comp hT)).symm)
    · exact (hchange T h1).trans (hj (hb₀.comp hT))
  refine ⟨⟨fun x b ↦ JoinedIn (frameSet J k w N) (frameTuple J p b₀) (frameTuple J x b),
    fun x hx b hb T hT ↦ ?_, fun γ b hγ hγN hb hf ↦ ?_⟩,
    JoinedIn.refl ⟨p, hpN, b₀, hb₀, rfl⟩⟩
  · obtain ⟨g, hg, hgT⟩ := htrans x hx
    obtain ⟨S, rfl, hS⟩ := hg.exists_comp_eq hb
    have h1 := hgT (S ∘L T) (by rw [hdetm]; exact mul_ne_zero hS hT)
    refine h1.trans ?_
    rw [hgT S hS, hdetm, mul_pos_iff]
    have h2 := hS.lt_or_gt
    have h3 := hT.lt_or_gt
    constructor
    · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
      · exact iff_of_true h4 h5
      · exact iff_of_false h4.not_gt h5.not_gt
    · intro h4
      rcases h2 with h2 | h2
      · exact Or.inr ⟨h2, h3.resolve_right fun h5 ↦ h2.not_gt (h4.2 h5)⟩
      · exact Or.inl ⟨h2, h4.1 h2⟩
  · have h1 : JoinedIn (frameSet J k w N) (frameTuple J (γ 0) (b 0)) (frameTuple J (γ 1) (b 1)) :=
      joinedIn_frameSet_iff.2 ⟨γ, b, hγ, hγN, hb, hf, rfl, rfl, rfl, rfl⟩
    exact ⟨fun h2 ↦ h2.trans h1, fun h2 ↦ h2.trans h1.symm⟩

end TopComb.CircleSigns
