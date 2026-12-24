module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.Scalars
public import TopComb.TransformationGroups.OrbitStructure
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Pairs of vectors over `ℂ` or `ℍ` and their Gram matrices

The linear model of the `U(n)`-spaces and `Sp(n)`-spaces of Exercise V.6 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 294. Let `K` be `ℂ` or
`ℍ` and `n = r + 2`. The group `U_n(K)` acts on the pairs `M = (u, v)` of vectors of `Kⁿ`
(`TopComb.UnitaryKnot.Pair`). The hermitian Gram matrix of a pair is recorded by

  `γ(M) = (r, w) ∈ ℝ × E`, `E = ℝ ⊕ K`, `r = |u|² + |v|²`, `w = (|u|² - |v|², 2 u* v)`

(`TopComb.UnitaryKnot.pairGram`). The image of `γ` is the cone `|w| ≤ r`
(`TopComb.UnitaryKnot.gramCone`), and `γ` induces a homeomorphism of the orbit space onto the cone
(`TopComb.UnitaryKnot.gramHomeomorph`). The orbit types are
(`TopComb.UnitaryKnot.orbitTypeOf_pair`):

* `U_n/U_{n-2}` for `|w| < r`, when `u` and `v` are independent;
* `U_n/U_{n-1}` for `|w| = r > 0`;
* `U_n/U_n` for `r = 0`.

The positive square root of the Gram matrix gives a section `TopComb.UnitaryKnot.gramSection` of
`γ`, continuous for `r > 0`. For `w = r h(x)`, where `h(x) = (|x₀|² - |x₁|², 2 x₀ x₁*)` is the Hopf
map of the unit sphere of `K²` (`TopComb.UnitaryKnot.hopf`), its isotropy group is that of the
vector `x` (`TopComb.UnitaryKnot.stabilizer_gramSection_hopf`).
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Topology

namespace TopComb

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K] {r : ℕ}

/-! ### The euclidean space `ℝ ⊕ K` and the cone -/

section Cone

variable (K) in
/-- **The euclidean space `E = ℝ ⊕ K`**, of dimension `d + 1`. -/
abbrev ESpace : Type := WithLp 2 (ℝ × K)

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem norm_sq_eSpace (w : ESpace K) : ‖w‖ ^ 2 = w.fst ^ 2 + ‖w.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

variable (K) in
/-- The cone `{(r, w) | |w| ≤ r}`. -/
def gramCone : Set (ℝ × ESpace K) := {p | ‖p.2‖ ≤ p.1}

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem isClosed_gramCone : IsClosed (gramCone K) :=
  isClosed_le (by fun_prop) (by fun_prop)

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem gramCone_nonneg {p : ℝ × ESpace K} (hp : p ∈ gramCone K) : 0 ≤ p.1 :=
  (norm_nonneg _).trans hp

end Cone

/-! ### Pairs of vectors -/

variable (K r) in
/-- **The pairs of vectors of `Kⁿ`**, with the diagonal action of `U_n(K)`. -/
def Pair : Type := Vec K r × Vec K r

namespace Pair

instance : NormedAddCommGroup (Pair K r) := inferInstanceAs (NormedAddCommGroup (Vec K r × Vec K r))

instance : NormedSpace ℝ (Pair K r) := inferInstanceAs (NormedSpace ℝ (Vec K r × Vec K r))

instance : FiniteDimensional ℝ (Pair K r) :=
  inferInstanceAs (FiniteDimensional ℝ (Vec K r × Vec K r))

instance : MulAction (Un K r) (Pair K r) where
  smul g M := (g.1 *ᵥ M.1, g.1 *ᵥ M.2)
  one_smul _ := Prod.ext (one_mulVec _) (one_mulVec _)
  mul_smul g h _ := Prod.ext (mul_mulVec g h _) (mul_mulVec g h _)

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem smul_def (g : Un K r) (M : Pair K r) : g • M = (g.1 *ᵥ M.1, g.1 *ᵥ M.2) := rfl

instance : ContinuousSMul (Un K r) (Pair K r) := by
  refine ⟨Continuous.prodMk ?_ ?_⟩
  · exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
      (continuous_fst.comp continuous_snd)
  · exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
      (continuous_snd.comp continuous_snd)

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem stabilizer_eq (M : Pair K r) :
    stabilizer (Un K r) M = vecStab M.1 ⊓ vecStab M.2 := by
  ext g
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

end Pair

/-- **The Gram matrix `(r, w)` of a pair** `(u, v)`: `r = |u|² + |v|²` and
`w = (|u|² - |v|², 2 u* v)`. -/
def pairGram (M : Pair K r) : ℝ × ESpace K :=
  (normSq M.1 + normSq M.2, WithLp.toLp 2 (normSq M.1 - normSq M.2, (2 : ℝ) • (star M.1 ⬝ᵥ M.2)))

theorem continuous_pairGram : Continuous (pairGram : Pair K r → ℝ × ESpace K) := by
  have h₁ : Continuous fun M : Pair K r => normSq M.1 := continuous_normSq.comp continuous_fst
  have h₂ : Continuous fun M : Pair K r => normSq M.2 := continuous_normSq.comp continuous_snd
  have h₃ : Continuous fun M : Pair K r => star M.1 ⬝ᵥ M.2 := continuous_dotProduct
  exact (h₁.add h₂).prodMk ((WithLp.prod_continuous_toLp 2 ℝ K).comp
    ((h₁.sub h₂).prodMk (h₃.const_smul (2 : ℝ))))

theorem pairGram_mem (M : Pair K r) : pairGram M ∈ gramCone K := by
  have h := norm_dotProduct_sq_le M.1 M.2
  have h₁ := normSq_nonneg M.1
  have h₂ := normSq_nonneg M.2
  refine (abs_le_of_sq_le_sq' ?_ (add_nonneg h₁ h₂)).2
  rw [norm_sq_eSpace]
  change (normSq M.1 - normSq M.2) ^ 2 + ‖(2 : ℝ) • (star M.1 ⬝ᵥ M.2)‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linear_combination 4 * h

/-- The Gram matrix is invariant. -/
theorem pairGram_smul (g : Un K r) (M : Pair K r) : pairGram (g • M) = pairGram M := by
  simp only [pairGram, Pair.smul_def, normSq_mulVec, star_mulVec_dotProduct]

omit [UnitaryScalars K] in
theorem pairGram_eq_iff {M M' : Pair K r} : pairGram M = pairGram M' ↔
    normSq M.1 = normSq M'.1 ∧ normSq M.2 = normSq M'.2 ∧
      star M.1 ⬝ᵥ M.2 = star M'.1 ⬝ᵥ M'.2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => by simp only [pairGram, h₁, h₂, h₃]⟩
  have h₁ : normSq M.1 + normSq M.2 = normSq M'.1 + normSq M'.2 := congrArg Prod.fst h
  have h₂ : normSq M.1 - normSq M.2 = normSq M'.1 - normSq M'.2 :=
    congrArg (fun p : ℝ × ESpace K => p.2.fst) h
  have h₃ : (2 : ℝ) • (star M.1 ⬝ᵥ M.2) = (2 : ℝ) • (star M'.1 ⬝ᵥ M'.2) :=
    congrArg (fun p : ℝ × ESpace K => p.2.snd) h
  exact ⟨by linarith, by linarith, smul_right_injective _ two_ne_zero h₃⟩

/-- **The orbits are the fibres of the Gram matrix.** -/
theorem exists_smul_eq_of_pairGram_eq {M M' : Pair K r} (h : pairGram M = pairGram M') :
    ∃ g : Un K r, g • M = M' := by
  obtain ⟨h₁, h₂, h₃⟩ := pairGram_eq_iff.1 h
  obtain ⟨g, hg, hg'⟩ := exists_unitary_pair h₁ h₂ h₃
  exact ⟨g, Prod.ext hg hg'⟩

omit [UnitaryScalars K] in
theorem pairGram_fst_eq_zero {M : Pair K r} (h : (pairGram M).1 = 0) : M = 0 := by
  have h₁ := normSq_nonneg M.1
  have h₂ := normSq_nonneg M.2
  have h₃ : normSq M.1 + normSq M.2 = 0 := h
  exact Prod.ext (normSq_eq_zero.1 (by linarith)) (normSq_eq_zero.1 (by linarith))

/-! ### Vectors of `K²` -/

section TwoVec

/-- **The vector `(x₀, x₁, 0, …, 0)`** of `Kⁿ`. -/
def twoVec (x : K × K) : Vec K r := Sum.elim ![x.1, x.2] 0

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem normSq_twoVec (x : K × K) : normSq (twoVec x : Vec K r) = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  simp [normSq, twoVec, Fintype.sum_sum_type, Fin.sum_univ_two]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem dotProduct_twoVec (x : K × K) (v : Vec K r) :
    star (twoVec x : Vec K r) ⬝ᵥ v = star x.1 * v (Sum.inl 0) + star x.2 * v (Sum.inl 1) := by
  simp [dotProduct, twoVec, Fintype.sum_sum_type, Fin.sum_univ_two]

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem continuous_twoVec : Continuous (twoVec : K × K → Vec K r) := by
  refine continuous_pi fun i => ?_
  rcases i with i | i
  · fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  · exact continuous_const

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem twoVec_injective : Injective (twoVec : K × K → Vec K r) := fun _ _ h =>
  Prod.ext (congrFun h (Sum.inl 0)) (congrFun h (Sum.inl 1))

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem baseVec_zero : baseVec K r 0 = twoVec (1, 0) := by
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [baseVec, twoVec]
  · simp [baseVec, twoVec]

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem baseVec_one : baseVec K r 1 = twoVec (0, 1) := by
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [baseVec, twoVec]
  · simp [baseVec, twoVec]

theorem eq_twoVec {v : Vec K r} (h : stabTwo K r ≤ vecStab v) :
    v = twoVec (v (Sum.inl 0), v (Sum.inl 1)) := by
  funext i
  rcases i with i | i
  · fin_cases i <;> rfl
  · exact stabTwo_le_iff.1 h i

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
/-- The action on `x₀ e₀ + x₁ e₁`. -/
theorem mulVec_twoVec (A : Un K r) (x : K × K) (i : Fin 2 ⊕ Fin r) :
    (A.1 *ᵥ twoVec x) i =
      (A.1 *ᵥ baseVec K r 0) i * x.1 + (A.1 *ᵥ baseVec K r 1) i * x.2 := by
  simp [mulVec, dotProduct, twoVec, baseVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    Pi.single_apply]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem stabTwo_le_twoVec (x : K × K) : stabTwo K r ≤ vecStab (twoVec x) := fun A hA => by
  funext i
  rw [mulVec_twoVec, mem_vecStab.1 hA.1, mem_vecStab.1 hA.2, baseVec_zero, baseVec_one]
  rcases i with i | i
  · fin_cases i <;> simp [twoVec]
  · simp [twoVec]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem mulVec_mul_right (A : Un K r) (v : Vec K r) (c : K) :
    (A.1 *ᵥ fun i => v i * c) = fun i => (A.1 *ᵥ v) i * c := by
  funext i
  simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem vecStab_le_mul_right (v : Vec K r) (c : K) : vecStab v ≤ vecStab fun i => v i * c :=
  fun A hA => by rw [mem_vecStab, mulVec_mul_right, mem_vecStab.1 hA]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem vecStab_mul_right (v : Vec K r) {c : K} (hc : c ≠ 0) :
    vecStab (fun i => v i * c) = vecStab v := by
  refine le_antisymm ?_ (vecStab_le_mul_right v c)
  have h := vecStab_le_mul_right (fun i => v i * c) c⁻¹
  simpa only [mul_assoc, mul_inv_cancel₀ hc, mul_one] using h

/-- The isotropy group of a unit vector is a conjugate of `U_{n-1}(K)`. -/
theorem orbitType_vecStab {v : Vec K r} (hv : normSq v = 1) :
    OrbitType.mk (vecStab v) = OrbitType.mk (stabOne K r) := by
  obtain ⟨A, hA, -⟩ := exists_unitary_mulVec_eq (u := baseVec K r 0) (w := v)
    (by rw [hv, baseVec_zero, normSq_twoVec]; simp)
  refine (orbitType_mk_eq_mk_iff.2 ⟨A, ?_⟩).symm
  rw [stabOne, vecStab_map_conj, hA]

end TwoVec

/-! ### The Hopf map -/

section Hopf

variable (K) in
/-- The unit sphere of `K²`. -/
def TwoSphere : Set (K × K) := {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1}

/-- **The Hopf map** `h(x) = (|x₀|² - |x₁|², 2 x₀ x₁*)`, `K² → ℝ ⊕ K`. -/
def hopf (x : K × K) : ESpace K :=
  WithLp.toLp 2 (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2, (2 : ℝ) • (x.1 * star x.2))

theorem continuous_hopf : Continuous (hopf : K × K → ESpace K) := by
  unfold hopf
  have := continuous_star' K
  fun_prop

theorem norm_hopf (x : K × K) : ‖hopf x‖ = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eSpace]
  change (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2) ^ 2 + ‖(2 : ℝ) • (x.1 * star x.2)‖ ^ 2 = _
  rw [norm_smul, norm_mul, norm_star, Real.norm_eq_abs, abs_two]
  ring

theorem norm_hopf_of_mem {x : K × K} (hx : x ∈ TwoSphere K) : ‖hopf x‖ = 1 :=
  (norm_hopf x).trans hx

/-- **The Hopf map is onto the unit sphere** of `ℝ ⊕ K`. -/
theorem exists_hopf_eq {w : ESpace K} (hw : ‖w‖ = 1) : ∃ x ∈ TwoSphere K, hopf x = w := by
  have h := norm_sq_eSpace w
  rw [hw, one_pow] at h
  by_cases h₁ : w.fst = -1
  · have h₂ : w.snd = 0 := by
      rw [h₁] at h
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    refine ⟨(0, 1), by simp [TwoSphere], ?_⟩
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · simp [hopf, h₁]
    · simp [hopf, h₂]
  · have h₃ : 0 < 1 + w.fst := by
      have : -1 ≤ w.fst := by nlinarith [sq_nonneg ‖w.snd‖]
      rcases this.eq_or_lt with h' | h'
      · exact absurd h'.symm h₁
      · linarith
    set s := Real.sqrt ((1 + w.fst) / 2) with hs
    have hs₀ : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs₂ : s ^ 2 = (1 + w.fst) / 2 := Real.sq_sqrt (by linarith)
    have hn : ‖star w.snd * ofR K (2 * s)⁻¹‖ ^ 2 = (1 - w.fst) / 2 := by
      rw [norm_mul, norm_star, norm_ofR, mul_pow, sq_abs, inv_pow, mul_pow, hs₂]
      field_simp
      nlinarith
    have hn' : ‖ofR K s‖ ^ 2 = (1 + w.fst) / 2 := by rw [norm_ofR, sq_abs, hs₂]
    refine ⟨(ofR K s, star w.snd * ofR K (2 * s)⁻¹), ?_, ?_⟩
    · change ‖ofR K s‖ ^ 2 + ‖star w.snd * ofR K (2 * s)⁻¹‖ ^ 2 = 1
      rw [hn, hn']
      ring
    · refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
      · change ‖ofR K s‖ ^ 2 - ‖star w.snd * ofR K (2 * s)⁻¹‖ ^ 2 = w.fst
        rw [hn, hn']
        ring
      · change (2 : ℝ) • (ofR K s * star (star w.snd * ofR K (2 * s)⁻¹)) = w.snd
        rw [star_mul, star_ofR, star_star, ← mul_assoc, ← map_mul, Algebra.smul_def, ← mul_assoc,
          ← map_mul]
        have : 2 * (s * (2 * s)⁻¹) = 1 := by field_simp
        rw [this, map_one, one_mul]

/-- **The fibres of the Hopf map** are the orbits of the unit scalars. -/
theorem eq_mul_of_hopf_eq {x y : K × K} (hx : x ∈ TwoSphere K) (hy : y ∈ TwoSphere K)
    (h : hopf x = hopf y) :
    ∃ c : K, ‖c‖ = 1 ∧ y = (x.1 * c, x.2 * c) := by
  have h₁ : ‖x.1‖ ^ 2 - ‖x.2‖ ^ 2 = ‖y.1‖ ^ 2 - ‖y.2‖ ^ 2 := congrArg WithLp.fst h
  have h₂ : x.1 * star x.2 = y.1 * star y.2 :=
    smul_right_injective K (two_ne_zero (α := ℝ)) (congrArg WithLp.snd h)
  have h₃ : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx
  have h₄ : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 = 1 := hy
  have e₁ : x.1 * star x.1 = y.1 * star y.1 := by
    rw [mul_star_self, mul_star_self]
    congr 1
    linarith
  have e₂ : x.2 * star x.2 = y.2 * star y.2 := by
    rw [mul_star_self, mul_star_self]
    congr 1
    linarith
  have h₅ : x.2 * star x.1 = y.2 * star y.1 := by
    have := congrArg star h₂
    rwa [star_mul, star_mul, star_star, star_star] at this
  have h₆ : star y.1 * y.1 + star y.2 * y.2 = 1 := by
    rw [star_mul_self, star_mul_self, ← map_add, h₄, map_one]
  set c := star x.1 * y.1 + star x.2 * y.2 with hc
  have hy₁ : y.1 = x.1 * c := by
    rw [hc, mul_add, ← mul_assoc, ← mul_assoc, e₁, h₂, mul_assoc, mul_assoc, ← mul_add, h₆, mul_one]
  have hy₂ : y.2 = x.2 * c := by
    rw [hc, mul_add, ← mul_assoc, ← mul_assoc, e₂, h₅, mul_assoc, mul_assoc, ← mul_add, h₆, mul_one]
  refine ⟨c, ?_, Prod.ext hy₁ hy₂⟩
  rw [hy₁, hy₂, norm_mul, norm_mul, mul_pow, mul_pow, ← add_mul, h₃, one_mul] at h₄
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₄

theorem hopf_mul_right (x : K × K) {c : K} (hc : ‖c‖ = 1) : hopf (x.1 * c, x.2 * c) = hopf x := by
  have h : x.1 * c * star (x.2 * c) = x.1 * star x.2 := by
    rw [star_mul, mul_assoc, ← mul_assoc c, mul_star_self, hc, one_pow, map_one, one_mul]
  simp only [hopf, h, norm_mul, hc, mul_one]

end Hopf

/-! ### The square root of a Gram matrix -/

section Section

/-- The square root `√((r² - |w|²)/4)` of the determinant of a Gram matrix. -/
def rootDet (p : ℝ × ESpace K) : ℝ := Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2) / 2

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem continuous_rootDet : Continuous (rootDet : ℝ × ESpace K → ℝ) := by
  unfold rootDet
  fun_prop

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem rootDet_nonneg (p : ℝ × ESpace K) : 0 ≤ rootDet p := by
  unfold rootDet
  positivity

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem four_mul_rootDet_sq {p : ℝ × ESpace K} (hp : p ∈ gramCone K) :
    4 * rootDet p ^ 2 = p.1 ^ 2 - p.2.fst ^ 2 - ‖p.2.snd‖ ^ 2 := by
  rw [rootDet, div_pow, Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hp 2)),
    norm_sq_eSpace]
  ring

/-- **The section of `γ`**: the pair of the columns of the positive square root
`(A + √δ)/√(r + 2√δ)` of the Gram matrix `A = ((r + t)/2, z/2; z*/2, (r - t)/2)`, `w = (t, z)`. -/
def gramSection (p : ℝ × ESpace K) : Pair K r :=
  (twoVec (ofR K (((p.1 + p.2.fst) / 2 + rootDet p) / Real.sqrt (p.1 + 2 * rootDet p)),
      (2 * Real.sqrt (p.1 + 2 * rootDet p))⁻¹ • star p.2.snd),
    twoVec ((2 * Real.sqrt (p.1 + 2 * rootDet p))⁻¹ • p.2.snd,
      ofR K (((p.1 - p.2.fst) / 2 + rootDet p) / Real.sqrt (p.1 + 2 * rootDet p))))

theorem star_real_smul (t : ℝ) (a : K) : star (t • a) = t • star a := by
  rw [Algebra.smul_def, star_mul, star_ofR, ← ofR_comm, Algebra.smul_def]

theorem pairGram_gramSection {p : ℝ × ESpace K} (hp : p ∈ gramCone K) :
    pairGram (gramSection p : Pair K r) = p := by
  have h0 := gramCone_nonneg hp
  have hd := four_mul_rootDet_sq hp
  have hs0 := rootDet_nonneg p
  rcases h0.eq_or_lt with h | h
  · have h1 : p.2 = 0 := norm_le_zero_iff.1 (h ▸ hp)
    obtain ⟨p₁, p₂⟩ := p
    obtain rfl : (0 : ℝ) = p₁ := h
    obtain rfl : p₂ = 0 := h1
    have h2 : rootDet ((0 : ℝ), (0 : ESpace K)) = 0 := by simp [rootDet]
    have h3 : (gramSection ((0 : ℝ), (0 : ESpace K)) : Pair K r) = (0, 0) := by
      refine Prod.ext ?_ ?_ <;> funext i <;> rcases i with i | i <;>
        [(fin_cases i <;> simp [gramSection, h2, twoVec]); simp [gramSection, twoVec];
          (fin_cases i <;> simp [gramSection, h2, twoVec]); simp [gramSection, twoVec]]
    rw [h3]
    refine Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) <;>
      simp [pairGram, normSq]
  · set s := rootDet p with hs
    have hq : 0 < p.1 + 2 * s := by linarith
    set q := Real.sqrt (p.1 + 2 * s) with hqd
    have hq0 : 0 < q := Real.sqrt_pos.2 hq
    have hq2 : q ^ 2 = p.1 + 2 * s := Real.sq_sqrt hq.le
    have n₁ : normSq (gramSection p : Pair K r).1 = (p.1 + p.2.fst) / 2 := by
      rw [gramSection, normSq_twoVec, norm_ofR, sq_abs, norm_smul, norm_star, mul_pow,
        Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, div_pow, ← hs, ← hqd, hq2]
      field_simp
      linear_combination hd
    have n₂ : normSq (gramSection p : Pair K r).2 = (p.1 - p.2.fst) / 2 := by
      rw [gramSection, normSq_twoVec, norm_ofR, sq_abs, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, div_pow, ← hs, ← hqd, hq2]
      field_simp
      linear_combination hd
    have n₃ : (2 : ℝ) • (star (gramSection p : Pair K r).1 ⬝ᵥ (gramSection p : Pair K r).2) =
        p.2.snd := by
      rw [gramSection, dotProduct_twoVec]
      change (2 : ℝ) • (star (ofR K _) * ((2 * q)⁻¹ • p.2.snd) +
        star ((2 * q)⁻¹ • star p.2.snd) * ofR K _) = _
      rw [star_ofR, star_real_smul, star_star, ← ofR_comm, ← Algebra.smul_def, ← Algebra.smul_def,
        ← hs, ← hqd, smul_smul, smul_smul, ← add_smul, smul_smul]
      convert one_smul ℝ p.2.snd using 2
      field_simp
      linear_combination -2 * hq2
    refine Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ n₃))
    · change normSq _ + normSq _ = p.1
      rw [n₁, n₂]
      ring
    · change normSq _ - normSq _ = p.2.fst
      rw [n₁, n₂]
      ring

theorem continuousOn_gramSection :
    ContinuousOn (gramSection : ℝ × ESpace K → Pair K r) {p | 0 < p.1} := by
  have h₀ : Continuous fun p : ℝ × ESpace K => rootDet p := continuous_rootDet
  have h₁ : ContinuousOn (fun p : ℝ × ESpace K => (Real.sqrt (p.1 + 2 * rootDet p)))
      {p | 0 < p.1} := by fun_prop
  have h₂ : ∀ p : ℝ × ESpace K, p ∈ {p : ℝ × ESpace K | 0 < p.1} →
      Real.sqrt (p.1 + 2 * rootDet p) ≠ 0 := fun p hp => by
    have h3 := rootDet_nonneg p
    have h4 : 0 < p.1 := hp
    exact (Real.sqrt_pos.2 (by linarith)).ne'
  have h₃ : ∀ t : ℝ, ContinuousOn (fun p : ℝ × ESpace K =>
      ofR K (((p.1 + t * p.2.fst) / 2 + rootDet p) / Real.sqrt (p.1 + 2 * rootDet p)))
      {p | 0 < p.1} := fun t =>
    (continuous_algebraMap ℝ K).comp_continuousOn (ContinuousOn.div (by fun_prop) h₁ h₂)
  have h₄ : ContinuousOn (fun p : ℝ × ESpace K => (2 * Real.sqrt (p.1 + 2 * rootDet p))⁻¹)
      {p | 0 < p.1} := (continuousOn_const.mul h₁).inv₀ fun p hp =>
        mul_ne_zero two_ne_zero (h₂ p hp)
  have h₅ : Continuous fun p : ℝ × ESpace K => star p.2.snd :=
    (continuous_star' K).comp (by fun_prop)
  have h₆ : Continuous fun p : ℝ × ESpace K => p.2.snd := by fun_prop
  refine ContinuousOn.prodMk (continuous_twoVec.comp_continuousOn (ContinuousOn.prodMk ?_ ?_))
    (continuous_twoVec.comp_continuousOn (ContinuousOn.prodMk ?_ ?_))
  · simpa only [one_mul] using h₃ 1
  · exact h₄.smul h₅.continuousOn
  · exact h₄.smul h₆.continuousOn
  · simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h₃ (-1)

variable (K r) in
theorem range_pairGram : range (pairGram : Pair K r → ℝ × ESpace K) = gramCone K :=
  Subset.antisymm (range_subset_iff.2 pairGram_mem) fun _ hp => ⟨_, pairGram_gramSection hp⟩

/-! ### The isotropy groups -/

omit [UnitaryScalars K] in
theorem stabTwo_le_gramSection (p : ℝ × ESpace K) :
    stabTwo K r ≤ stabilizer (Un K r) (gramSection p : Pair K r) := by
  rw [Pair.stabilizer_eq]
  exact le_inf (stabTwo_le_twoVec _) (stabTwo_le_twoVec _)

/-- The columns `(a, z*)` and `(z, b)` with `|z|² ≠ a b` span `K²`. -/
theorem stabilizer_columns {a b : ℝ} {z : K} (h : a * b ≠ ‖z‖ ^ 2) :
    vecStab (twoVec (ofR K a, star z) : Vec K r) ⊓ vecStab (twoVec (z, ofR K b)) =
      stabTwo K r := by
  refine le_antisymm (fun A hA => ?_) (le_inf (stabTwo_le_twoVec _) (stabTwo_le_twoVec _))
  have h₀ : ofR K (a * b - ‖z‖ ^ 2) ≠ 0 := by
    rw [← map_zero (ofR K)]
    exact fun h' => h (sub_eq_zero.1 (ofR_injective h'))
  have h₁ : A ∈ vecStab fun i => (twoVec (ofR K a, star z) : Vec K r) i * ofR K b -
      (twoVec (z, ofR K b) : Vec K r) i * star z := by
    rw [mem_vecStab]
    have := congrArg₂ (· - ·) (vecStab_le_mul_right _ (ofR K b) hA.1)
      (vecStab_le_mul_right _ (star z) hA.2)
    exact (mulVec_sub _ _ _).trans this
  have h₂ : A ∈ vecStab fun i => (twoVec (z, ofR K b) : Vec K r) i * ofR K a -
      (twoVec (ofR K a, star z) : Vec K r) i * z := by
    rw [mem_vecStab]
    have := congrArg₂ (· - ·) (vecStab_le_mul_right _ (ofR K a) hA.2)
      (vecStab_le_mul_right _ z hA.1)
    exact (mulVec_sub _ _ _).trans this
  refine ⟨?_, ?_⟩
  · change A ∈ vecStab _
    rw [← vecStab_mul_right _ h₀]
    convert h₁ using 2
    funext i
    rcases i with i | i
    · fin_cases i
      · simp [baseVec, twoVec, mul_star_self]
      · exact (mul_eq_zero_of_left rfl _).trans (sub_eq_zero.2 (ofR_comm b (star z)).symm).symm
    · simp [baseVec, twoVec]
  · change A ∈ vecStab _
    rw [← vecStab_mul_right _ h₀]
    convert h₂ using 2
    funext i
    rcases i with i | i
    · fin_cases i
      · exact (mul_eq_zero_of_left rfl _).trans (sub_eq_zero.2 (ofR_comm a z).symm).symm
      · simp [baseVec, twoVec, star_mul_self, ← map_mul, mul_comm]
    · simp [baseVec, twoVec]

/-- **For `|w| < r` the isotropy group is `U_{n-2}(K)`.** -/
theorem stabilizer_gramSection {p : ℝ × ESpace K} (hp : ‖p.2‖ < p.1) :
    stabilizer (Un K r) (gramSection p : Pair K r) = stabTwo K r := by
  have h0 : 0 < p.1 := (norm_nonneg _).trans_lt hp
  have hd := four_mul_rootDet_sq (show p ∈ gramCone K from hp.le)
  have hs : 0 < rootDet p := div_pos (Real.sqrt_pos.2 (sub_pos.2
    (pow_lt_pow_left₀ hp (norm_nonneg _) two_ne_zero))) two_pos
  rw [Pair.stabilizer_eq]
  have hq0 : 0 < Real.sqrt (p.1 + 2 * rootDet p) := Real.sqrt_pos.2 (by linarith)
  have h := stabilizer_columns (r := r) (K := K)
    (a := ((p.1 + p.2.fst) / 2 + rootDet p) / Real.sqrt (p.1 + 2 * rootDet p))
    (b := ((p.1 - p.2.fst) / 2 + rootDet p) / Real.sqrt (p.1 + 2 * rootDet p))
    (z := (2 * Real.sqrt (p.1 + 2 * rootDet p))⁻¹ • p.2.snd) (by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine sub_ne_zero.1 (ne_of_gt (hs.trans_eq ?_))
      have hq2 := Real.sq_sqrt (show 0 ≤ p.1 + 2 * rootDet p by linarith)
      rw [mul_comm 2] at hq2 ⊢
      field_simp
      rw [hq2]
      linear_combination hd)
  rwa [star_real_smul] at h

/-- For `w = r h(x)` the section is `√r (x x₀*, x x₁*)`. -/
theorem gramSection_hopf {t : ℝ} (ht : 0 < t) {x : K × K} (hx : x ∈ TwoSphere K) :
    (gramSection (t, t • hopf x) : Pair K r) =
      (fun i => (twoVec x : Vec K r) i * (Real.sqrt t • star x.1),
        fun i => (twoVec x : Vec K r) i * (Real.sqrt t • star x.2)) := by
  have h₁ : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx
  have hs : rootDet (t, t • hopf x) = 0 := by
    simp [rootDet, norm_smul, norm_hopf_of_mem hx]
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have e₁ : (t • hopf x).fst = t * (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2) := rfl
  have e₂ : (t • hopf x).snd = t • (2 : ℝ) • (x.1 * star x.2) := rfl
  have e₃ : (2 * Real.sqrt t)⁻¹ * (t * 2) = Real.sqrt t := by
    field_simp
    exact hq2.symm
  have e₄ : (t + t * (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2)) / 2 / Real.sqrt t = Real.sqrt t * ‖x.1‖ ^ 2 := by
    field_simp
    rw [hq2]
    linear_combination -t * h₁
  have e₅ : (t - t * (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2)) / 2 / Real.sqrt t = Real.sqrt t * ‖x.2‖ ^ 2 := by
    field_simp
    rw [hq2]
    linear_combination -t * h₁
  refine Prod.ext ?_ ?_ <;> funext i <;> rcases i with i | i
  · fin_cases i
    · simp only [gramSection, hs, e₁, twoVec, mul_zero, add_zero, e₄]
      change ofR K _ = x.1 * (Real.sqrt t • star x.1)
      rw [mul_smul_comm, mul_star_self, Algebra.smul_def, ← map_mul]
    · simp only [gramSection, hs, e₂, twoVec, mul_zero, add_zero]
      change (2 * Real.sqrt t)⁻¹ • star (t • (2 : ℝ) • (x.1 * star x.2)) =
        x.2 * (Real.sqrt t • star x.1)
      rw [star_real_smul, star_real_smul, star_mul, star_star, smul_smul, smul_smul, mul_assoc,
        e₃, mul_smul_comm]
  · simp [gramSection, twoVec]
  · fin_cases i
    · simp only [gramSection, hs, e₂, twoVec, mul_zero, add_zero]
      change (2 * Real.sqrt t)⁻¹ • (t • (2 : ℝ) • (x.1 * star x.2)) =
        x.1 * (Real.sqrt t • star x.2)
      rw [smul_smul, smul_smul, mul_assoc, e₃, mul_smul_comm]
    · simp only [gramSection, hs, e₁, twoVec, mul_zero, add_zero, e₅]
      change ofR K _ = x.2 * (Real.sqrt t • star x.2)
      rw [mul_smul_comm, mul_star_self, Algebra.smul_def, ← map_mul]
  · simp [gramSection, twoVec]

/-- **For `w = r h(x)` the isotropy group is that of the vector `x`.** -/
theorem stabilizer_gramSection_hopf {t : ℝ} (ht : 0 < t) {x : K × K} (hx : x ∈ TwoSphere K) :
    stabilizer (Un K r) (gramSection (t, t • hopf x) : Pair K r) = vecStab (twoVec x) := by
  rw [Pair.stabilizer_eq, gramSection_hopf ht hx]
  refine le_antisymm ?_ (le_inf (vecStab_le_mul_right _ _) (vecStab_le_mul_right _ _))
  have hq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  by_cases h : x.1 = 0
  · refine inf_le_right.trans (vecStab_mul_right _
      (smul_ne_zero hq (star_ne_zero.2 fun h' => ?_))).le
    have h₁ : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx
    simp [h, h'] at h₁
  · exact inf_le_left.trans (vecStab_mul_right _
      (smul_ne_zero hq (star_ne_zero.2 h))).le

end Section

/-! ### The orbit types -/

variable (r) in
/-- **The orbit types of pairs of vectors**: `U_n/U_{n-2}` for `|w| < r`, `U_n/U_{n-1}` for
`|w| = r > 0` and `U_n/U_n` for `r = 0`. -/
def coneStructure (p : ℝ × ESpace K) : OrbitType (Un K r) :=
  open Classical in
  if p.1 = 0 then OrbitType.mk ⊤
  else if ‖p.2‖ = p.1 then OrbitType.mk (stabOne K r)
  else OrbitType.mk (stabTwo K r)

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem coneStructure_zero {p : ℝ × ESpace K} (h : p.1 = 0) :
    coneStructure r p = OrbitType.mk ⊤ := by
  rw [coneStructure, ite_eq_left h]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem coneStructure_boundary {p : ℝ × ESpace K} (h : 0 < p.1) (h' : ‖p.2‖ = p.1) :
    coneStructure r p = OrbitType.mk (stabOne K r) := by
  rw [coneStructure, ite_eq_right h.ne', ite_eq_left h']

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem coneStructure_interior {p : ℝ × ESpace K} (h : ‖p.2‖ < p.1) :
    coneStructure r p = OrbitType.mk (stabTwo K r) := by
  rw [coneStructure, ite_eq_right ((norm_nonneg _).trans_lt h).ne', ite_eq_right h.ne]

theorem exists_eq_smul_hopf {p : ℝ × ESpace K} (h : 0 < p.1) (h' : ‖p.2‖ = p.1) :
    ∃ x ∈ TwoSphere K, p = (p.1, p.1 • hopf x) := by
  obtain ⟨x, hx, hw⟩ := exists_hopf_eq (w := p.1⁻¹ • p.2)
    (by rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, h', inv_mul_cancel₀ h.ne'])
  exact ⟨x, hx, Prod.ext rfl (by rw [hw, smul_smul, mul_inv_cancel₀ h.ne', one_smul])⟩

/-- **The orbit type of a pair of vectors is determined by its Gram matrix.** -/
theorem orbitTypeOf_pair (M : Pair K r) :
    orbitTypeOf (Un K r) M = coneStructure r (pairGram M) := by
  have hmem := pairGram_mem M
  rcases (gramCone_nonneg hmem).eq_or_lt with h | h
  · rw [coneStructure_zero h.symm, orbitTypeOf, pairGram_fst_eq_zero h.symm]
    congr 1
    refine eq_top_iff.2 fun g _ => ?_
    exact Prod.ext (mulVec_zero g.1) (mulVec_zero g.1)
  obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq
    (M := gramSection (pairGram M)) (M' := M) (pairGram_gramSection hmem)
  rcases (show ‖(pairGram M).2‖ ≤ (pairGram M).1 from hmem).eq_or_lt with h' | h'
  · obtain ⟨x, hx, he⟩ := exists_eq_smul_hopf h h'
    rw [coneStructure_boundary h h', ← hg, orbitTypeOf_smul, orbitTypeOf, he,
      stabilizer_gramSection_hopf h hx, orbitType_vecStab ((normSq_twoVec x).trans hx)]
  · rw [coneStructure_interior h', ← hg, orbitTypeOf_smul, orbitTypeOf, stabilizer_gramSection h']

/-! ### The orbit space -/

/-- The Gram matrix is a proper map: `|(u, v)|² ≤ r`. -/
theorem isProperMap_pairGram : IsProperMap (pairGram : Pair K r → ℝ × ESpace K) := by
  have : ProperSpace (Pair K r) := FiniteDimensional.proper ℝ _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_pairGram, fun C hC => ?_⟩
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : Pair K r) (1 + |R|)).of_isClosed_subset
    (hC.isClosed.preimage continuous_pairGram) fun M hM => ?_
  have h1 : ‖pairGram M‖ ≤ R := mem_closedBall_zero_iff.1 (hR hM)
  have h2 : normSq M.1 + normSq M.2 ≤ |R| :=
    (le_abs_self _).trans ((norm_fst_le (pairGram M)).trans (h1.trans (le_abs_self R)))
  have h3 (v : Vec K r) (hv : normSq v ≤ |R|) : ‖v‖ ≤ 1 + |R| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h4 := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
    have h5 : ‖v i‖ ^ 2 ≤ |R| := h4.trans hv
    nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i), abs_nonneg R]
  rw [mem_closedBall_zero_iff]
  exact max_le (h3 _ (by linarith [normSq_nonneg M.2])) (h3 _ (by linarith [normSq_nonneg M.1]))

variable (K r) in
/-- **The orbit space of the pairs of vectors is the cone** `{(r, w) | |w| ≤ r}`. -/
def gramHomeomorph : orbitRel.Quotient (Un K r) (Pair K r) ≃ₜ gramCone K :=
  (Equiv.ofBijective (Quotient.lift (fun M : Pair K r => (⟨pairGram M, pairGram_mem M⟩ :
      gramCone K)) fun M M' h => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
        exact Subtype.ext (pairGram_smul g M'))
    ⟨fun a b hab => by
        induction a using Quotient.inductionOn with
        | h M =>
        induction b using Quotient.inductionOn with
        | h M' =>
        obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (congrArg Subtype.val hab).symm
        exact Quotient.sound (orbitRel_apply.2 ⟨g, hg⟩),
      fun p => ⟨Quotient.mk _ (gramSection p), Subtype.ext (pairGram_gramSection p.2)⟩⟩
  ).toHomeomorphOfContinuousClosed
    ((continuous_pairGram.subtype_mk _).quotient_lift _) fun C hC => by
      have hcl : IsClosed (pairGram '' (Quotient.mk (orbitRel (Un K r) (Pair K r)) ⁻¹' C)) :=
        isProperMap_pairGram.isClosedMap _ (hC.preimage continuous_quotient_mk')
      convert hcl.preimage continuous_subtype_val using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨M, rfl⟩ := Quotient.mk_surjective q
        exact ⟨M, hq, rfl⟩
      · rintro ⟨M, hM, hMp⟩
        exact ⟨Quotient.mk _ M, hM, Subtype.ext hMp⟩

theorem coe_gramHomeomorph_mk (M : Pair K r) :
    (gramHomeomorph K r (Quotient.mk _ M) : ℝ × ESpace K) = pairGram M :=
  rfl

theorem orbitStructure_eq_coneStructure (q : orbitRel.Quotient (Un K r) (Pair K r)) :
    orbitStructure (Un K r) q = coneStructure r (gramHomeomorph K r q : ℝ × ESpace K) := by
  induction q using Quotient.inductionOn with
  | h M => rw [orbitStructure_mk, orbitTypeOf_pair, coe_gramHomeomorph_mk]

end UnitaryKnot

end TopComb
