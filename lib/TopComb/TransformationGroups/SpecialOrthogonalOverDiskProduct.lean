module

public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskTwisted
public import TopComb.TransformationGroups.SigmaSpaceSpheres

/-!
# `O(n + 1) ×_{O(n)} Σ_1^{2n-1} ≈ Sⁿ × S^{2n-1}`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise V.7
(p. 295): `X_k = O(n + 1) ×_{O(n)} Σ_k^{2n-1} ≈ Sⁿ × S^{2n-1}` for odd `k`.

Since `Σ_1^{2n-1} = S^{2n-1} ⊆ ℝⁿ × ℝⁿ` (`TopComb.SigmaSpace.oneEquiv`), `[g, (u, v)] ↦
(g e₀, g u, g v)` identifies `X_1` with the unit sphere bundle of `TSⁿ ⊕ TSⁿ`,

  `TopComb.TangentPairs n = {(p, U, V) ∈ (ℝⁿ⁺¹)³ | |p| = 1, p · U = p · V = 0, |U|² + |V|² = 1}`

(`TopComb.twistedSigmaOneHomeomorph`). This bundle is trivial: writing `z = U + iV ∈ ℂⁿ⁺¹`, the
complex linear map `T_p(z) = z - (e₀ · z) w_p`, `w_p = e₀ - i (p - (p · e₀) e₀)`, carries
`{z | p · z = 0}` isomorphically onto `{z | e₀ · z = 0} = ℂⁿ`, with inverse
`S_p(y) = y - ((p · y)/(p · w_p)) w_p` (`p · w_p = a - i (1 - a²) ≠ 0`, `a = p · e₀`); here `·` is
the complex bilinear dot product (`TopComb.trivT`, `TopComb.trivS`). After normalization this
gives `TopComb.TangentPairs n ≃ₜ Sⁿ × S^{2n-1}` (`TopComb.tangentPairsHomeomorph`).

* `TopComb.roundSphereHomeomorph`: `S^{2n-1} ⊆ ℝⁿ × ℝⁿ` is the unit sphere of `ℝ²ⁿ`.
* `TopComb.nonempty_homeomorph_twistedSigma_sphere_prod`: `X_k ≈ Sⁿ × S^{2n-1}` for odd `k`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### `S^{2n-1}` as the unit sphere of `ℝ²ⁿ` -/

section Append

/-- The vector `(u, v) ∈ ℝ²ⁿ` of `u, v ∈ ℝⁿ`. -/
def appendVec (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun i => Fin.append u.ofLp v.ofLp (finCongr (two_mul n) i)

/-- The first half of a vector of `ℝ²ⁿ`. -/
def appendFst (w : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => w.ofLp ((finCongr (two_mul n)).symm (Fin.castAdd n i))

/-- The second half of a vector of `ℝ²ⁿ`. -/
def appendSnd (w : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => w.ofLp ((finCongr (two_mul n)).symm (Fin.natAdd n i))

theorem norm_sq_appendVec (u v : EuclideanSpace ℝ (Fin n)) :
    ‖appendVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change ∑ i, (Fin.append u.ofLp v.ofLp (finCongr (two_mul n) i)) ^ 2 = _
  rw [(finCongr (two_mul n)).sum_comp (fun j => (Fin.append u.ofLp v.ofLp j) ^ 2),
    Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem appendFst_appendVec (u v : EuclideanSpace ℝ (Fin n)) : appendFst (appendVec u v) = u := by
  refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
  change Fin.append u.ofLp v.ofLp ((finCongr (two_mul n))
    ((finCongr (two_mul n)).symm (Fin.castAdd n i))) = u.ofLp i
  rw [Equiv.apply_symm_apply, Fin.append_left]

theorem appendSnd_appendVec (u v : EuclideanSpace ℝ (Fin n)) : appendSnd (appendVec u v) = v := by
  refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
  change Fin.append u.ofLp v.ofLp ((finCongr (two_mul n))
    ((finCongr (two_mul n)).symm (Fin.natAdd n i))) = v.ofLp i
  rw [Equiv.apply_symm_apply, Fin.append_right]

theorem appendVec_appendFst (w : EuclideanSpace ℝ (Fin (2 * n))) :
    appendVec (appendFst w) (appendSnd w) = w := by
  refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
  change Fin.append (appendFst w).ofLp (appendSnd w).ofLp (finCongr (two_mul n) i) = w.ofLp i
  obtain ⟨j, rfl⟩ := (finCongr (two_mul n)).symm.surjective i
  rw [Equiv.apply_symm_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

theorem norm_sq_appendFst_add (w : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖appendFst w‖ ^ 2 + ‖appendSnd w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← norm_sq_appendVec, appendVec_appendFst]

theorem continuous_appendVec :
    Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      appendVec q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    obtain ⟨j, rfl⟩ := (finCongr (two_mul n)).symm.surjective i
    rw [Equiv.apply_symm_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

theorem continuous_appendFst : Continuous (appendFst (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

theorem continuous_appendSnd : Continuous (appendSnd (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

theorem norm_appendVec_roundSphere (p : RoundSphere n) : ‖appendVec p.val.1 p.val.2‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [one_pow, norm_sq_appendVec]
  exact p.val_mem

theorem norm_sq_appendFst_sphere (w : sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) :
    ‖appendFst w.1‖ ^ 2 + ‖appendSnd w.1‖ ^ 2 = 1 := by
  rw [norm_sq_appendFst_add, mem_sphere_zero_iff_norm.1 w.2, one_pow]

variable (n) in
/-- **`S^{2n-1} ⊆ ℝⁿ × ℝⁿ` is the unit sphere of `ℝ²ⁿ`.** -/
def roundSphereHomeomorph :
    RoundSphere n ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 where
  toFun p := ⟨appendVec p.val.1 p.val.2, mem_sphere_zero_iff_norm.2 (norm_appendVec_roundSphere p)⟩
  invFun w := RoundSphere.mk (appendFst w.1) (appendSnd w.1) (norm_sq_appendFst_sphere w)
  left_inv p := RoundSphere.val_injective (by
    change (appendFst (appendVec p.val.1 p.val.2), appendSnd (appendVec p.val.1 p.val.2)) = p.val
    rw [appendFst_appendVec, appendSnd_appendVec])
  right_inv w := Subtype.ext (appendVec_appendFst w.1)
  continuous_toFun := (continuous_appendVec.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := RoundSphere.continuous_mk (continuous_appendFst.comp continuous_subtype_val)
    (continuous_appendSnd.comp continuous_subtype_val) _

end Append

/-! ### The trivialization of `TSⁿ ⊗ ℂ` -/

section Triv

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "e₀" => sphereBasePoint n

/-- `T_p(U + iV) = (U + iV) - (e₀ · (U + iV))(e₀ - i q)`, `q = p - (e₀ · p) e₀`, as a pair of real
vectors. -/
def trivT (p U V : E) : E × E :=
  (U - ⟪e₀, U⟫ • e₀ - ⟪e₀, V⟫ • (p - ⟪e₀, p⟫ • e₀),
    V - ⟪e₀, V⟫ • e₀ + ⟪e₀, U⟫ • (p - ⟪e₀, p⟫ • e₀))

/-- The denominator `|p · w_p|² = a² + (1 - a²)²`, `a = e₀ · p`. -/
def trivDen (p : E) : ℝ :=
  ⟪e₀, p⟫ ^ 2 + (1 - ⟪e₀, p⟫ ^ 2) ^ 2

theorem trivDen_pos (p : E) : 0 < trivDen p := by
  unfold trivDen
  rcases eq_or_ne ⟪e₀, p⟫ 0 with h | h
  · rw [h]; norm_num
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    positivity

/-- The real part of `κ = (p · y)/(p · w_p)`. -/
def trivK₁ (p Y₁ Y₂ : E) : ℝ :=
  (⟪p, Y₁⟫ * ⟪e₀, p⟫ - ⟪p, Y₂⟫ * (1 - ⟪e₀, p⟫ ^ 2)) / trivDen p

/-- The imaginary part of `κ = (p · y)/(p · w_p)`. -/
def trivK₂ (p Y₁ Y₂ : E) : ℝ :=
  (⟪p, Y₁⟫ * (1 - ⟪e₀, p⟫ ^ 2) + ⟪p, Y₂⟫ * ⟪e₀, p⟫) / trivDen p

/-- `S_p(Y₁ + iY₂) = y - κ w_p` with `κ = (p · y)/(p · w_p)`, as a pair of real vectors. -/
def trivS (p Y₁ Y₂ : E) : E × E :=
  (Y₁ - trivK₁ p Y₁ Y₂ • e₀ - trivK₂ p Y₁ Y₂ • (p - ⟪e₀, p⟫ • e₀),
    Y₂ - trivK₂ p Y₁ Y₂ • e₀ + trivK₁ p Y₁ Y₂ • (p - ⟪e₀, p⟫ • e₀))

theorem inner_e₀_trivT_fst (p U V : E) : ⟪e₀, (trivT p U V).1⟫ = 0 := by
  simp only [trivT, inner_sub_right, real_inner_smul_right,
    inner_sphereBasePoint_self]
  ring

theorem inner_e₀_trivT_snd (p U V : E) : ⟪e₀, (trivT p U V).2⟫ = 0 := by
  simp only [trivT, inner_sub_right, inner_add_right, real_inner_smul_right,
    inner_sphereBasePoint_self]
  ring

theorem inner_trivS_fst {p : E} (hp : ‖p‖ = 1) (Y₁ Y₂ : E) : ⟪p, (trivS p Y₁ Y₂).1⟫ = 0 := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hpe : ⟪p, e₀⟫ = ⟪e₀, p⟫ := real_inner_comm _ _
  have hD := (trivDen_pos p).ne'
  simp only [trivS, trivK₁, trivK₂, inner_sub_right, real_inner_smul_right, hpp, hpe]
  field_simp
  unfold trivDen
  ring

theorem inner_trivS_snd {p : E} (hp : ‖p‖ = 1) (Y₁ Y₂ : E) : ⟪p, (trivS p Y₁ Y₂).2⟫ = 0 := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hpe : ⟪p, e₀⟫ = ⟪e₀, p⟫ := real_inner_comm _ _
  have hD := (trivDen_pos p).ne'
  simp only [trivS, trivK₁, trivK₂, inner_sub_right, inner_add_right, real_inner_smul_right, hpp,
    hpe]
  field_simp
  unfold trivDen
  ring

/-- **`T_p ∘ S_p` is the identity on `ℂⁿ = {e₀ · y = 0}`.** -/
theorem trivT_trivS (p : E) {Y₁ Y₂ : E} (h₁ : ⟪e₀, Y₁⟫ = 0) (h₂ : ⟪e₀, Y₂⟫ = 0) :
    trivT p (trivS p Y₁ Y₂).1 (trivS p Y₁ Y₂).2 = (Y₁, Y₂) := by
  have he : ⟪e₀, p - ⟪e₀, p⟫ • e₀⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, inner_sphereBasePoint_self, mul_one, sub_self]
  simp only [trivT, trivS, inner_sub_right, inner_add_right, real_inner_smul_right,
    inner_sphereBasePoint_self, h₁, h₂, he]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

/-- **`S_p ∘ T_p` is the identity on `{p · z = 0}`.** -/
theorem trivS_trivT {p U V : E} (hp : ‖p‖ = 1) (hU : ⟪p, U⟫ = 0) (hV : ⟪p, V⟫ = 0) :
    trivS p (trivT p U V).1 (trivT p U V).2 = (U, V) := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hpe : ⟪p, e₀⟫ = ⟪e₀, p⟫ := real_inner_comm _ _
  have hD := (trivDen_pos p).ne'
  set a := ⟪e₀, p⟫ with ha
  set U₀ := ⟪e₀, U⟫
  set V₀ := ⟪e₀, V⟫
  have hP₁ : ⟪p, (trivT p U V).1⟫ = -a * U₀ - (1 - a ^ 2) * V₀ := by
    simp only [trivT, inner_sub_right, real_inner_smul_right, hpp, hpe, hU, ← ha]
    ring
  have hP₂ : ⟪p, (trivT p U V).2⟫ = -a * V₀ + (1 - a ^ 2) * U₀ := by
    simp only [trivT, inner_sub_right, inner_add_right, real_inner_smul_right, hpp, hpe, hV, ← ha]
    ring
  have hκ₁ : trivK₁ p (trivT p U V).1 (trivT p U V).2 = -U₀ := by
    rw [trivK₁, hP₁, hP₂, div_eq_iff hD, trivDen, ← ha]
    ring
  have hκ₂ : trivK₂ p (trivT p U V).1 (trivT p U V).2 = -V₀ := by
    rw [trivK₂, hP₁, hP₂, div_eq_iff hD, trivDen, ← ha]
    ring
  rw [trivS, hκ₁, hκ₂]
  refine Prod.ext ?_ ?_ <;> simp only [trivT] <;> module

theorem trivT_smul (p U V : E) (c : ℝ) :
    trivT p (c • U) (c • V) = (c • (trivT p U V).1, c • (trivT p U V).2) := by
  simp only [trivT, real_inner_smul_right]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

theorem trivS_smul (p Y₁ Y₂ : E) (c : ℝ) :
    trivS p (c • Y₁) (c • Y₂) = (c • (trivS p Y₁ Y₂).1, c • (trivS p Y₁ Y₂).2) := by
  have h₁ : trivK₁ p (c • Y₁) (c • Y₂) = c * trivK₁ p Y₁ Y₂ := by
    simp only [trivK₁, real_inner_smul_right]; ring
  have h₂ : trivK₂ p (c • Y₁) (c • Y₂) = c * trivK₂ p Y₁ Y₂ := by
    simp only [trivK₂, real_inner_smul_right]; ring
  simp only [trivS, h₁, h₂]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

theorem trivT_zero (p : E) : trivT p 0 0 = (0, 0) := by
  simp [trivT]

theorem trivS_zero (p : E) : trivS p 0 0 = (0, 0) := by
  simp [trivS, trivK₁, trivK₂]

theorem continuous_trivT : Continuous fun q : E × E × E => trivT q.1 q.2.1 q.2.2 := by
  unfold trivT
  fun_prop

theorem continuous_trivS : Continuous fun q : E × E × E => trivS q.1 q.2.1 q.2.2 := by
  have hD : Continuous fun q : E × E × E => trivDen q.1 := by
    unfold trivDen; fun_prop
  have hκ₁ : Continuous fun q : E × E × E => trivK₁ q.1 q.2.1 q.2.2 :=
    Continuous.div (by fun_prop) hD fun q => (trivDen_pos _).ne'
  have hκ₂ : Continuous fun q : E × E × E => trivK₂ q.1 q.2.1 q.2.2 :=
    Continuous.div (by fun_prop) hD fun q => (trivDen_pos _).ne'
  unfold trivS
  fun_prop

end Triv

/-! ### Normalizing pairs of vectors -/

section PairScale

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The factor `(|Y₁|² + |Y₂|²)^{-1/2}` normalizing `(Y₁, Y₂)`. -/
def pairScale (Y₁ Y₂ : F) : ℝ :=
  (√(‖Y₁‖ ^ 2 + ‖Y₂‖ ^ 2))⁻¹

omit [NormedSpace ℝ F] in
theorem pairScale_pos {Y₁ Y₂ : F} (h : 0 < ‖Y₁‖ ^ 2 + ‖Y₂‖ ^ 2) : 0 < pairScale Y₁ Y₂ :=
  inv_pos.2 (Real.sqrt_pos.2 h)

theorem norm_sq_pairScale {Y₁ Y₂ : F} (h : 0 < ‖Y₁‖ ^ 2 + ‖Y₂‖ ^ 2) :
    ‖pairScale Y₁ Y₂ • Y₁‖ ^ 2 + ‖pairScale Y₁ Y₂ • Y₂‖ ^ 2 = 1 := by
  rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add,
    Real.norm_of_nonneg (pairScale_pos h).le, pairScale, inv_pow, Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

theorem pairScale_smul {c : ℝ} (hc : 0 < c) (Y₁ Y₂ : F) :
    pairScale (c • Y₁) (c • Y₂) = c⁻¹ * pairScale Y₁ Y₂ := by
  rw [pairScale, pairScale, norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg hc.le, mul_inv]

omit [NormedSpace ℝ F] in
theorem pairScale_eq_one {Y₁ Y₂ : F} (h : ‖Y₁‖ ^ 2 + ‖Y₂‖ ^ 2 = 1) : pairScale Y₁ Y₂ = 1 := by
  rw [pairScale, h, Real.sqrt_one, inv_one]

omit [NormedSpace ℝ F] in
theorem continuous_pairScale {Z : Type*} [TopologicalSpace Z] {f g : Z → F} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ z, 0 < ‖f z‖ ^ 2 + ‖g z‖ ^ 2) :
    Continuous fun z => pairScale (f z) (g z) :=
  ((hf.norm.pow 2).add (hg.norm.pow 2)).sqrt.inv₀ fun z => (Real.sqrt_pos.2 (h z)).ne'

omit [NormedSpace ℝ F] in
theorem norm_sq_add_pos {Y₁ Y₂ : F} (h : ¬(Y₁ = 0 ∧ Y₂ = 0)) : 0 < ‖Y₁‖ ^ 2 + ‖Y₂‖ ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h0 => h ⟨?_, ?_⟩
  · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [sq_nonneg ‖Y₂‖]) (sq_nonneg _)))
  · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [sq_nonneg ‖Y₁‖]) (sq_nonneg _)))

end PairScale

/-! ### The unit sphere bundle of `TSⁿ ⊕ TSⁿ` -/

section TangentPairs

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "e₀" => sphereBasePoint n

/-- The last `n` coordinates of a vector of `ℝⁿ⁺¹`. -/
def consTail (v : E) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => v.ofLp i.succ

theorem consTail_zeroCons (u : EuclideanSpace ℝ (Fin n)) : consTail (zeroCons u) = u :=
  (WithLp.ofLp_injective 2) (funext fun i => zeroCons_succ_apply u i)

theorem zeroCons_consTail {v : E} (h : ⟪e₀, v⟫ = 0) : zeroCons (consTail v) = v := by
  refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [sphereBasePoint, EuclideanSpace.inner_single_left] at h
    simpa using h.symm
  · rfl

theorem continuous_consTail : Continuous (consTail (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

theorem norm_zeroCons (u : EuclideanSpace ℝ (Fin n)) : ‖zeroCons u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_zeroCons]

theorem norm_consTail {v : E} (h : ⟪e₀, v⟫ = 0) : ‖consTail v‖ = ‖v‖ := by
  rw [← norm_zeroCons, zeroCons_consTail h]

theorem norm_sphereBasePoint : ‖e₀‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_sphereBasePoint_self, Real.sqrt_one]

variable (n) in
/-- The points `(p, U, V)` of `ℝⁿ⁺¹ × ℝⁿ⁺¹ × ℝⁿ⁺¹` with `|p| = 1`, `p · U = p · V = 0` and
`|U|² + |V|² = 1`: the unit sphere bundle of `TSⁿ ⊕ TSⁿ`. -/
def tangentPairsSet : Set (E × E × E) :=
  {q | ‖q.1‖ = 1 ∧ ⟪q.1, q.2.1⟫ = 0 ∧ ⟪q.1, q.2.2⟫ = 0 ∧ ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2 = 1}

variable (n) in
/-- **The unit sphere bundle of `TSⁿ ⊕ TSⁿ`.** -/
abbrev TangentPairs : Type :=
  tangentPairsSet n

theorem trivT_pos (q : TangentPairs n) :
    0 < ‖(trivT q.1.1 q.1.2.1 q.1.2.2).1‖ ^ 2 + ‖(trivT q.1.1 q.1.2.1 q.1.2.2).2‖ ^ 2 := by
  obtain ⟨hp, hU, hV, hUV⟩ := q.2
  refine norm_sq_add_pos fun h => ?_
  have h0 : (q.1.2.1, q.1.2.2) = ((0 : E), (0 : E)) := by
    rw [← trivS_trivT hp hU hV, h.1, h.2, trivS_zero]
  rw [Prod.mk.injEq] at h0
  rw [h0.1, h0.2] at hUV
  simp at hUV

theorem trivS_pos (x : sphere (0 : E) 1 × RoundSphere n) :
    0 < ‖(trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).1‖ ^ 2 +
      ‖(trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).2‖ ^ 2 := by
  refine norm_sq_add_pos fun h => ?_
  have h0 : (zeroCons x.2.val.1, zeroCons x.2.val.2) = ((0 : E), (0 : E)) := by
    rw [← trivT_trivS x.1.1 (inner_sphereBasePoint_zeroCons _)
      (inner_sphereBasePoint_zeroCons _), h.1, h.2, trivT_zero]
  have h1 := x.2.val_mem
  change ‖x.2.val.1‖ ^ 2 + ‖x.2.val.2‖ ^ 2 = 1 at h1
  rw [Prod.mk.injEq] at h0
  rw [← norm_zeroCons, ← norm_zeroCons x.2.val.2, h0.1, h0.2] at h1
  simp at h1

theorem norm_sq_tangentPairsTo (q : TangentPairs n) :
    ‖pairScale (trivT q.1.1 q.1.2.1 q.1.2.2).1 (trivT q.1.1 q.1.2.1 q.1.2.2).2 •
        consTail (trivT q.1.1 q.1.2.1 q.1.2.2).1‖ ^ 2 +
      ‖pairScale (trivT q.1.1 q.1.2.1 q.1.2.2).1 (trivT q.1.1 q.1.2.1 q.1.2.2).2 •
        consTail (trivT q.1.1 q.1.2.1 q.1.2.2).2‖ ^ 2 = 1 := by
  rw [norm_smul, norm_smul, norm_consTail (inner_e₀_trivT_fst _ _ _),
    norm_consTail (inner_e₀_trivT_snd _ _ _), ← norm_smul, ← norm_smul]
  exact norm_sq_pairScale (trivT_pos q)

/-- `(p, U, V) ↦ (p, normalized T_p(U, V))`. -/
def tangentPairsTo (q : TangentPairs n) : sphere (0 : E) 1 × RoundSphere n :=
  (⟨q.1.1, mem_sphere_zero_iff_norm.2 q.2.1⟩,
    RoundSphere.mk
      (pairScale (trivT q.1.1 q.1.2.1 q.1.2.2).1 (trivT q.1.1 q.1.2.1 q.1.2.2).2 •
        consTail (trivT q.1.1 q.1.2.1 q.1.2.2).1)
      (pairScale (trivT q.1.1 q.1.2.1 q.1.2.2).1 (trivT q.1.1 q.1.2.1 q.1.2.2).2 •
        consTail (trivT q.1.1 q.1.2.1 q.1.2.2).2)
      (norm_sq_tangentPairsTo q))

theorem mem_tangentPairsSet_of (x : sphere (0 : E) 1 × RoundSphere n) :
    (x.1.1,
      pairScale (trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).1
        (trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).2 •
        (trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).1,
      pairScale (trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).1
        (trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).2 •
        (trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2)).2) ∈ tangentPairsSet n := by
  have hp : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.1.2
  refine ⟨hp, ?_, ?_, norm_sq_pairScale (trivS_pos x)⟩
  · rw [real_inner_smul_right, inner_trivS_fst hp, mul_zero]
  · rw [real_inner_smul_right, inner_trivS_snd hp, mul_zero]

/-- `(p, (u, v)) ↦ (p, normalized S_p(u, v))`. -/
def tangentPairsOf (x : sphere (0 : E) 1 × RoundSphere n) : TangentPairs n :=
  ⟨_, mem_tangentPairsSet_of x⟩

theorem tangentPairsOf_tangentPairsTo (q : TangentPairs n) :
    tangentPairsOf (tangentPairsTo q) = q := by
  obtain ⟨⟨p, U, V⟩, hp, hU, hV, hUV⟩ := q
  set Y := trivT p U V with hY
  set s := pairScale Y.1 Y.2
  have hs : 0 < s := pairScale_pos (trivT_pos ⟨(p, U, V), hp, hU, hV, hUV⟩)
  have h1 : zeroCons (s • consTail Y.1) = s • Y.1 := by
    rw [zeroCons_smul, zeroCons_consTail (inner_e₀_trivT_fst _ _ _)]
  have h2 : zeroCons (s • consTail Y.2) = s • Y.2 := by
    rw [zeroCons_smul, zeroCons_consTail (inner_e₀_trivT_snd _ _ _)]
  have hS : trivS p (s • Y.1) (s • Y.2) = (s • U, s • V) := by
    rw [trivS_smul, hY, trivS_trivT hp hU hV]
  have hc : pairScale (s • U) (s • V) = s⁻¹ := by
    rw [pairScale_smul hs, pairScale_eq_one hUV, mul_one]
  refine Subtype.ext ?_
  change (p, pairScale (trivS p (zeroCons (s • consTail Y.1)) (zeroCons (s • consTail Y.2))).1
      (trivS p (zeroCons (s • consTail Y.1)) (zeroCons (s • consTail Y.2))).2 •
      (trivS p (zeroCons (s • consTail Y.1)) (zeroCons (s • consTail Y.2))).1,
    pairScale (trivS p (zeroCons (s • consTail Y.1)) (zeroCons (s • consTail Y.2))).1
      (trivS p (zeroCons (s • consTail Y.1)) (zeroCons (s • consTail Y.2))).2 •
      (trivS p (zeroCons (s • consTail Y.1)) (zeroCons (s • consTail Y.2))).2) = (p, U, V)
  rw [h1, h2, hS, hc, inv_smul_smul₀ hs.ne', inv_smul_smul₀ hs.ne']

theorem tangentPairsTo_tangentPairsOf (x : sphere (0 : E) 1 × RoundSphere n) :
    tangentPairsTo (tangentPairsOf x) = x := by
  obtain ⟨⟨p, hp⟩, w⟩ := x
  set S := trivS p (zeroCons w.val.1) (zeroCons w.val.2) with hS
  set s := pairScale S.1 S.2
  have hs : 0 < s := pairScale_pos (trivS_pos (⟨p, hp⟩, w))
  have hT : trivT p (s • S.1) (s • S.2) = (s • zeroCons w.val.1, s • zeroCons w.val.2) := by
    rw [trivT_smul, hS, trivT_trivS p (inner_sphereBasePoint_zeroCons _)
      (inner_sphereBasePoint_zeroCons _)]
  have hw : ‖zeroCons w.val.1‖ ^ 2 + ‖zeroCons w.val.2‖ ^ 2 = 1 := by
    rw [norm_zeroCons, norm_zeroCons]; exact w.val_mem
  have hc : pairScale (s • zeroCons w.val.1) (s • zeroCons w.val.2) = s⁻¹ := by
    rw [pairScale_smul hs, pairScale_eq_one hw, mul_one]
  refine Prod.ext rfl (RoundSphere.val_injective ?_)
  change (pairScale (trivT p (s • S.1) (s • S.2)).1 (trivT p (s • S.1) (s • S.2)).2 •
      consTail (trivT p (s • S.1) (s • S.2)).1,
    pairScale (trivT p (s • S.1) (s • S.2)).1 (trivT p (s • S.1) (s • S.2)).2 •
      consTail (trivT p (s • S.1) (s • S.2)).2) = w.val
  rw [hT, hc]
  dsimp only
  rw [← zeroCons_smul, ← zeroCons_smul, consTail_zeroCons, consTail_zeroCons,
    inv_smul_smul₀ hs.ne', inv_smul_smul₀ hs.ne']

theorem continuous_tangentPairsTo : Continuous (tangentPairsTo (n := n)) := by
  have hT : Continuous fun q : TangentPairs n => trivT q.1.1 q.1.2.1 q.1.2.2 :=
    continuous_trivT.comp continuous_subtype_val
  have hs := continuous_pairScale (continuous_fst.comp hT) (continuous_snd.comp hT) trivT_pos
  refine ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (RoundSphere.continuous_mk (hs.smul (continuous_consTail.comp (continuous_fst.comp hT)))
      (hs.smul (continuous_consTail.comp (continuous_snd.comp hT))) _)

theorem continuous_tangentPairsOf : Continuous (tangentPairsOf (n := n)) := by
  have hS : Continuous fun x : sphere (0 : E) 1 × RoundSphere n =>
      trivS x.1.1 (zeroCons x.2.val.1) (zeroCons x.2.val.2) :=
    continuous_trivS.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_zeroCons.comp (continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd))).prodMk
      (continuous_zeroCons.comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_snd)))))
  have hs := continuous_pairScale (continuous_fst.comp hS) (continuous_snd.comp hS) trivS_pos
  exact ((continuous_subtype_val.comp continuous_fst).prodMk
    ((hs.smul (continuous_fst.comp hS)).prodMk (hs.smul (continuous_snd.comp hS)))).subtype_mk _

variable (n) in
/-- **The unit sphere bundle of `TSⁿ ⊕ TSⁿ` is trivial**: it is homeomorphic to
`Sⁿ × S^{2n-1}`. -/
def tangentPairsHomeomorph : TangentPairs n ≃ₜ sphere (0 : E) 1 × RoundSphere n where
  toFun := tangentPairsTo
  invFun := tangentPairsOf
  left_inv := tangentPairsOf_tangentPairsTo
  right_inv := tangentPairsTo_tangentPairsOf
  continuous_toFun := continuous_tangentPairsTo
  continuous_invFun := continuous_tangentPairsOf

end TangentPairs

/-! ### `X_1` as the unit sphere bundle of `TSⁿ ⊕ TSⁿ` -/

section TwistedOne

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "e₀" => sphereBasePoint n
local notation "O₊" => orthogonalGroup (Fin (n + 1)) ℝ
local notation "H" => stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)

/-- `O(n) ≅ O(n + 1)_{e₀}` acts on `S^{2n-1} ⊆ ℝⁿ × ℝⁿ`. -/
instance stabilizerMulActionRoundSphere : MulAction H (RoundSphere n) :=
  MulAction.compHom _ (stabilizerSphereMulEquiv (n := n)).toMonoidHom

instance : CompactSpace (RoundSphere n) :=
  (roundSphereHomeomorph n).symm.compactSpace

theorem mem_tangentPairsSet_smul (g : O₊) (x : RoundSphere n) :
    (g • e₀, g • zeroCons x.val.1, g • zeroCons x.val.2) ∈ tangentPairsSet n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_orthogonalGroup_smul, norm_sphereBasePoint]
  · rw [inner_orthogonalGroup_smul, inner_sphereBasePoint_zeroCons]
  · rw [inner_orthogonalGroup_smul, inner_sphereBasePoint_zeroCons]
  · rw [norm_orthogonalGroup_smul, norm_orthogonalGroup_smul, norm_zeroCons, norm_zeroCons]
    exact x.val_mem

/-- `[g, (u, v)] ↦ (g e₀, g u, g v)`. -/
def twistedRoundTo : TwistedProduct H (RoundSphere n) → TangentPairs n :=
  TwistedProduct.lift (fun g x => ⟨_, mem_tangentPairsSet_smul g x⟩) fun g h x => by
    refine Subtype.ext ?_
    change ((g * h) • e₀, (g * h) • zeroCons x.val.1, (g * h) • zeroCons x.val.2) =
      (g • e₀, g • zeroCons (stabilizerSphereMulEquiv h • x.val.1),
        g • zeroCons (stabilizerSphereMulEquiv h • x.val.2))
    rw [mul_smul, mul_smul, mul_smul, stabilizer_smul_sphereBasePoint, stabilizer_smul_zeroCons,
      stabilizer_smul_zeroCons]

theorem twistedRoundTo_mk (g : O₊) (x : RoundSphere n) :
    (twistedRoundTo (TwistedProduct.mk g x)).1 =
      (g • e₀, g • zeroCons x.val.1, g • zeroCons x.val.2) :=
  congrArg Subtype.val (TwistedProduct.lift_mk _ _ g x)

theorem twistedRoundTo_injective : Function.Injective (twistedRoundTo (n := n)) := by
  intro z z'
  induction z using TwistedProduct.ind with | hp g x => ?_
  induction z' using TwistedProduct.ind with | hp g' x' => ?_
  intro h
  have h' := congrArg Subtype.val h
  rw [twistedRoundTo_mk, twistedRoundTo_mk, Prod.mk.injEq, Prod.mk.injEq] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  have hs : g⁻¹ * g' ∈ stabilizer O₊ e₀ := by
    rw [mem_stabilizer_iff, mul_smul, ← h0, inv_smul_smul]
  set k : H := ⟨_, hs⟩
  have key : ∀ u u' : EuclideanSpace ℝ (Fin n), g • zeroCons u = g' • zeroCons u' →
      u = stabilizerSphereMulEquiv k • u' := fun u u' hu => zeroCons_injective (by
    rw [← stabilizer_smul_zeroCons]
    change zeroCons u = (g⁻¹ * g') • zeroCons u'
    rw [mul_smul, ← hu, inv_smul_smul])
  have hx : x = k • x' := RoundSphere.val_injective (Prod.ext (key _ _ h1) (key _ _ h2))
  rw [hx, ← TwistedProduct.mk_mul_smul]
  congr 1
  change g * (g⁻¹ * g') = g'
  rw [mul_inv_cancel_left]

theorem twistedRoundTo_surjective : Function.Surjective (twistedRoundTo (n := n)) := by
  rintro ⟨⟨p, U, V⟩, hp, hU, hV, hUV⟩
  obtain ⟨g, hg⟩ : p ∈ orbit O₊ e₀ := by
    rw [orbit_single_zero_eq_sphere]
    exact mem_sphere_zero_iff_norm.2 hp
  change g • e₀ = p at hg
  have hu : ⟪e₀, g⁻¹ • U⟫ = 0 := by
    rw [← inner_orthogonalGroup_smul g, smul_inv_smul, hg, hU]
  have hv : ⟪e₀, g⁻¹ • V⟫ = 0 := by
    rw [← inner_orthogonalGroup_smul g, smul_inv_smul, hg, hV]
  have hn : ‖consTail (g⁻¹ • U)‖ ^ 2 + ‖consTail (g⁻¹ • V)‖ ^ 2 = 1 := by
    rw [norm_consTail hu, norm_consTail hv, norm_orthogonalGroup_smul, norm_orthogonalGroup_smul,
      hUV]
  refine ⟨TwistedProduct.mk g (RoundSphere.mk _ _ hn), Subtype.ext ?_⟩
  rw [twistedRoundTo_mk, RoundSphere.val_mk, zeroCons_consTail hu, zeroCons_consTail hv,
    smul_inv_smul, smul_inv_smul, hg]

theorem continuous_twistedRoundTo : Continuous (twistedRoundTo (n := n)) := by
  have hx : Continuous fun q : O₊ × RoundSphere n => q.2.val :=
    continuous_subtype_val.comp continuous_snd
  exact TwistedProduct.continuous_lift (Continuous.subtype_mk
    ((continuous_fst.smul continuous_const).prodMk
      ((continuous_fst.smul (continuous_zeroCons.comp (continuous_fst.comp hx))).prodMk
        (continuous_fst.smul (continuous_zeroCons.comp (continuous_snd.comp hx))))) _)

instance : CompactSpace (TwistedProduct H (RoundSphere n)) :=
  Function.Surjective.compactSpace TwistedProduct.continuous_mk' fun z => by
    obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
    exact ⟨(g, a), rfl⟩

variable (n) in
/-- **`O(n + 1) ×_{O(n)} S^{2n-1}` is the unit sphere bundle of `TSⁿ ⊕ TSⁿ`**, by
`[g, (u, v)] ↦ (g e₀, g u, g v)`. -/
def twistedRoundHomeomorph : TwistedProduct H (RoundSphere n) ≃ₜ TangentPairs n :=
  continuous_twistedRoundTo.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨twistedRoundTo_injective, twistedRoundTo_surjective⟩)

variable (n) in
/-- **`X_1 = O(n + 1) ×_{O(n)} Σ_1^{2n-1}` is the unit sphere bundle of `TSⁿ ⊕ TSⁿ`.** -/
def twistedSigmaOneHomeomorph : TwistedSigma n 1 ≃ₜ TangentPairs n :=
  (TwistedProduct.mapHomeomorph (SigmaSpace.oneEquiv (n := n)).toHomeomorph
    fun h a => (SigmaSpace.oneEquiv (n := n)).map_smul' (stabilizerSphereMulEquiv h) a).trans
    (twistedRoundHomeomorph n)

/-- **`O(n + 1) ×_{O(n)} Σ_k^{2n-1} ≈ Sⁿ × S^{2n-1}` for odd `k`** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise V.7 (p. 295)). -/
theorem nonempty_homeomorph_twistedSigma_sphere_prod {k : ℤ} (hk : Odd k) :
    Nonempty (TwistedSigma n k ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_twistedSigma (n := n) (k := k) (l := 1) (by
    obtain ⟨m, rfl⟩ := hk
    exact ⟨-m, by ring⟩)
  exact ⟨(e.toHomeomorph.trans (twistedSigmaOneHomeomorph n)).trans
    ((tangentPairsHomeomorph n).trans
      ((Homeomorph.refl _).prodCongr (roundSphereHomeomorph n)))⟩

end TwistedOne

end TopComb
