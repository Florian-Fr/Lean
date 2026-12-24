module

public import TopComb.TransformationGroups.BrieskornVariety
public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic
public import TauCeti.Algebra.Group.AddChar
public import TauCeti.Analysis.Complex.RootsOfUnity.Circle

/-!
# `W_k^3 ≅ L(k, 1)`

The Brieskorn variety `W_k^3 = {z ∈ ℂ³ | z₀^k + z₁² + z₂² = 0, ‖z‖ = 1}`
(`TopComb.Brieskorn ![k, 2, 2]`) is homeomorphic to the lens space `L(k, 1)`
(`TauCeti.LensSpace k ![1, 1]`, the orbit space of `S³ ⊆ ℂ²` under `x ↦ ζ x`, `ζ^k = 1`), for
`k ≥ 1`. This is the last assertion of Corollary V.9.3 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 275.

* `TopComb.lensBrieskornPoly k`: the polynomial map `Φ : ℂ² → ℂ³`,
  `Φ(a, b) = (a b̄, (a^k - b̄^k)/2, (a^k + b̄^k)/(2i))`. With `u = z₁ + i z₂`, `v = z₁ - i z₂`
  the equation reads `z₀^k + u v = 0`, and `Φ` is `(a, b) ↦ (a b̄, a^k, -b̄^k)` in the
  coordinates `(z₀, u, v)`.
* `Φ` lands in the variety `z₀^k + z₁² + z₂² = 0`, is onto it
  (`TopComb.exists_lensBrieskornPoly_eq`), its fibres are the orbits of `x ↦ ω x`, `ω^k = 1`
  (`TopComb.exists_root_of_lensBrieskornPoly_eq`), and it intertwines the scalings
  `x ↦ s x` and `z ↦ (s² z₀, s^k z₁, s^k z₂)` (`TopComb.lensBrieskornPoly_smul`).
* `TopComb.lensBrieskornMap k`: `x ↦ Φ(t x)` for the unique `t > 0` with `‖Φ(t x)‖ = 1`, a map
  `S³ → W_k^3`; it is invariant under the lens rotations and induces the homeomorphism
  `TopComb.lensSpaceHomeomorphBrieskorn k : L(k, 1) ≃ₜ W_k^3`.
-/

@[expose] public section

noncomputable section

open Set Function Metric TauCeti ComplexConjugate

namespace TopComb

variable (k : ℕ)

/-- **The polynomial map** `Φ(a, b) = (a b̄, (a^k - b̄^k)/2, (a^k + b̄^k)/(2i))` from `ℂ²`
to `ℂ³`. -/
def lensBrieskornPoly (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![x 0 * conj (x 1), (x 0 ^ k - conj (x 1) ^ k) / 2,
    (x 0 ^ k + conj (x 1) ^ k) / (2 * Complex.I)]

/-- The weights `(2, k, k)` of the scaling of `ℂ³` matching `x ↦ s x` on `ℂ²`. -/
def lensBrieskornWeight : Fin 3 → ℕ := ![2, k, k]

@[simp]
theorem lensBrieskornPoly_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    lensBrieskornPoly k x 0 = x 0 * conj (x 1) :=
  rfl

@[simp]
theorem lensBrieskornPoly_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    lensBrieskornPoly k x 1 = (x 0 ^ k - conj (x 1) ^ k) / 2 :=
  rfl

@[simp]
theorem lensBrieskornPoly_apply_two (x : EuclideanSpace ℂ (Fin 2)) :
    lensBrieskornPoly k x 2 = (x 0 ^ k + conj (x 1) ^ k) / (2 * Complex.I) :=
  rfl

theorem continuous_lensBrieskornPoly : Continuous (lensBrieskornPoly k) := by
  have h0 : Continuous fun x : EuclideanSpace ℂ (Fin 2) => x 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun x : EuclideanSpace ℂ (Fin 2) => x 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0.mul (Complex.continuous_conj.comp h1)
  · exact ((h0.pow k).sub ((Complex.continuous_conj.comp h1).pow k)).div_const _
  · exact ((h0.pow k).add ((Complex.continuous_conj.comp h1).pow k)).div_const _

/-- **`Φ` lands in the variety** `z₀^k + z₁² + z₂² = 0`. -/
theorem lensBrieskornPoly_sum (x : EuclideanSpace ℂ (Fin 2)) :
    ∑ i, lensBrieskornPoly k x i ^ (![k, 2, 2] : Fin 3 → ℕ) i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [lensBrieskornPoly_apply_zero, lensBrieskornPoly_apply_one,
    lensBrieskornPoly_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hI : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
  rw [div_pow, div_pow, hI, mul_pow]
  ring

/-- **`Φ` intertwines the scalings**: `Φ(s x) = (s² z₀, s^k z₁, s^k z₂)` for `z = Φ(x)`. -/
theorem lensBrieskornPoly_smul (s : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    lensBrieskornPoly k (s • x) = wscale (lensBrieskornWeight k) s (lensBrieskornPoly k x) := by
  ext i
  fin_cases i <;>
    simp [lensBrieskornWeight, Complex.conj_ofReal, mul_pow] <;> ring

/-- **`Φ` vanishes only at `0`**, for `k ≥ 1`. -/
theorem lensBrieskornPoly_ne_zero [NeZero k] {x : EuclideanSpace ℂ (Fin 2)} (hx : x ≠ 0) :
    lensBrieskornPoly k x ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
  have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
  simp only [lensBrieskornPoly_apply_one, lensBrieskornPoly_apply_two, PiLp.zero_apply,
    div_eq_zero_iff, OfNat.ofNat_ne_zero, mul_eq_zero, Complex.I_ne_zero, or_self,
    or_false] at h1 h2
  have ha : x 0 ^ k = 0 := by linear_combination (h1 + h2) / 2
  have hb : conj (x 1) ^ k = 0 := by linear_combination (h2 - h1) / 2
  rw [pow_eq_zero_iff (NeZero.ne k)] at ha hb
  rw [map_eq_zero] at hb
  exact hx (by ext i; fin_cases i <;> simp [ha, hb])

/-- **`Φ` is onto the variety** `z₀^k + z₁² + z₂² = 0`, for `k ≥ 1`. -/
theorem exists_lensBrieskornPoly_eq [NeZero k] {z : EuclideanSpace ℂ (Fin 3)}
    (hz : ∑ i, z i ^ (![k, 2, 2] : Fin 3 → ℕ) i = 0) :
    ∃ x : EuclideanSpace ℂ (Fin 2), lensBrieskornPoly k x = z := by
  rw [Fin.sum_univ_three] at hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hz
  -- `u = z₁ + i z₂`, `v = z₁ - i z₂`, `u v = -z₀^k`.
  obtain ⟨u, hu⟩ : ∃ u, u = z 1 + Complex.I * z 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = z 1 - Complex.I * z 2 := ⟨_, rfl⟩
  have huv : u * v = -z 0 ^ k := by
    rw [hu, hv]
    linear_combination hz - z 2 ^ 2 * Complex.I_sq
  have hk : k ≠ 0 := NeZero.ne k
  -- Points `x` with `x 0 ^ k = u`, `conj (x 1) ^ k = -v` and `x 0 * conj (x 1) = z 0`.
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℂ, a ^ k = u ∧ b ^ k = -v ∧ a * b = z 0 := by
    by_cases hu0 : u = 0
    · have hz0 : z 0 = 0 := by
        have : z 0 ^ k = 0 := by rw [← neg_eq_zero, ← huv, hu0, zero_mul]
        exact pow_eq_zero_iff hk |>.1 this
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-v) (Nat.pos_of_ne_zero hk)
      exact ⟨0, c, by rw [hu0, zero_pow hk], hc, by rw [hz0, zero_mul]⟩
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hk)
      have ha0 : a ≠ 0 := by rintro rfl; exact hu0 (by rw [← ha, zero_pow hk])
      refine ⟨a, z 0 / a, ha, ?_, by field_simp⟩
      rw [div_pow, ha, div_eq_iff hu0]
      linear_combination huv
  refine ⟨WithLp.toLp 2 ![a, conj b], ?_⟩
  ext i
  fin_cases i
  · simp [hab]
  · simp only [Fin.mk_one, lensBrieskornPoly_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.conj_conj, ha, hb, hu, hv]
    ring
  · simp only [Fin.reduceFinMk, lensBrieskornPoly_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.conj_conj, ha, hb, hu, hv]
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    ring

/-- **The fibres of `Φ` are the orbits of `x ↦ ω x`, `ω^k = 1`**, for `k ≥ 1`. -/
theorem exists_root_of_lensBrieskornPoly_eq [NeZero k] {x y : EuclideanSpace ℂ (Fin 2)}
    (h : lensBrieskornPoly k x = lensBrieskornPoly k y) :
    ∃ ω : ℂ, ω ^ k = 1 ∧ y = ω • x := by
  have hk : k ≠ 0 := NeZero.ne k
  have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
  have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
  simp only [lensBrieskornPoly_apply_zero, lensBrieskornPoly_apply_one,
    lensBrieskornPoly_apply_two] at h0 h1 h2
  have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have ha : x 0 ^ k = y 0 ^ k := by
    field_simp at h1 h2
    linear_combination (h1 + h2) / 2
  have hb : conj (x 1) ^ k = conj (y 1) ^ k := by
    field_simp at h1 h2
    linear_combination (h2 - h1) / 2
  have hb' : x 1 ^ k = y 1 ^ k := by
    simpa only [← map_pow, (RingHom.injective _).eq_iff] using hb
  by_cases hx0 : x 0 = 0
  · have hy0 : y 0 = 0 := by
      rw [hx0, zero_pow hk, eq_comm, pow_eq_zero_iff hk] at ha
      exact ha
    by_cases hx1 : x 1 = 0
    · have hy1 : y 1 = 0 := by
        rw [hx1, zero_pow hk, eq_comm, pow_eq_zero_iff hk] at hb'
        exact hb'
      refine ⟨1, one_pow k, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hy0, hx1, hy1]
    · refine ⟨y 1 / x 1, by rw [div_pow, ← hb', div_self (pow_ne_zero k hx1)], ?_⟩
      ext i
      fin_cases i
      · simp [hx0, hy0]
      · simp [div_mul_cancel₀ _ hx1]
  · refine ⟨y 0 / x 0, by rw [div_pow, ← ha, div_self (pow_ne_zero k hx0)], ?_⟩
    have hn : ‖y 0 / x 0‖ = 1 := by
      have : ‖y 0 / x 0‖ ^ k = 1 := by
        rw [← norm_pow, div_pow, ← ha, div_self (pow_ne_zero k hx0), norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).1 this
    ext i
    fin_cases i
    · simp [div_mul_cancel₀ _ hx0]
    · -- `conj (y 1) = x 0 conj (x 1) / y 0` and `conj (x 0 / y 0) = y 0 / x 0`.
      have hy0 : y 0 ≠ 0 := by
        intro hy0
        rw [hy0, zero_pow hk, pow_eq_zero_iff hk] at ha
        exact hx0 ha
      have hc : conj (x 0 / y 0) = y 0 / x 0 := by
        rw [← inv_div, map_inv₀, ← Complex.inv_eq_conj hn, inv_inv]
      have hy1 : y 1 = conj (x 0 / y 0) * x 1 := by
        have h' : conj (y 1) = x 0 * conj (x 1) / y 0 := by
          rw [h0]
          field_simp
        calc y 1 = conj (conj (y 1)) := (Complex.conj_conj _).symm
          _ = conj (x 0 / y 0) * x 1 := by
            rw [h', map_div₀, map_mul, map_div₀, Complex.conj_conj]
            ring
      simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
      rw [hy1, hc]

/-- **`Φ` is invariant under the lens rotations** `x ↦ ζ x`, `ζ^k = 1`, of `L(k, 1)`. -/
theorem lensBrieskornPoly_lensRotation [NeZero k] (a : Multiplicative (ZMod k))
    (x : EuclideanSpace ℂ (Fin 2)) :
    lensBrieskornPoly k (lensRotation k (![1, 1] : Fin 2 → (ZMod k)ˣ) a x) =
      lensBrieskornPoly k x := by
  set ζ : ℂ := (ZMod.toCircle a.toAdd : ℂ) with hζ
  have h0 : lensRotation k (![1, 1] : Fin 2 → (ZMod k)ˣ) a x 0 = ζ * x 0 := by
    simp [hζ]
  have h1 : lensRotation k (![1, 1] : Fin 2 → (ZMod k)ˣ) a x 1 = ζ * x 1 := by
    simp [hζ]
  have hn : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, hζ, Circle.normSq_coe, Complex.ofReal_one]
  have hk : ζ ^ k = 1 := by
    rw [hζ, ← Circle.coe_pow, AddChar.pow_char_eq_one, Circle.coe_one]
  have hk' : conj ζ ^ k = 1 := by rw [← map_pow, hk, map_one]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, lensBrieskornPoly_apply_zero, h0, h1, map_mul]
    linear_combination x 0 * conj (x 1) * hn
  · simp only [Fin.mk_one, lensBrieskornPoly_apply_one, h0, h1, map_mul, mul_pow, hk, hk',
      one_mul]
  · simp only [Fin.reduceFinMk, lensBrieskornPoly_apply_two, h0, h1, map_mul, mul_pow, hk, hk',
      one_mul]

/-! ### The homeomorphism `L(k, 1) ≅ W_k^3` -/

section Map

variable [NeZero k]

theorem lensBrieskornWeight_ne_zero (j : Fin 3) : lensBrieskornWeight k j ≠ 0 := by
  fin_cases j <;> simp [lensBrieskornWeight, NeZero.ne k]

/-- `x ↦ Φ(t x)` for the unique `t > 0` with `‖Φ(t x)‖ = 1`. -/
def lensBrieskornNormalize (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 3) :=
  wscale (lensBrieskornWeight k) (normTime (lensBrieskornWeight k) (lensBrieskornPoly k x))
    (lensBrieskornPoly k x)

omit [NeZero k] in
theorem lensBrieskornNormalize_eq (x : EuclideanSpace ℂ (Fin 2)) :
    lensBrieskornNormalize k x =
      lensBrieskornPoly k (normTime (lensBrieskornWeight k) (lensBrieskornPoly k x) • x) :=
  (lensBrieskornPoly_smul k _ x).symm

theorem lensBrieskornNormalize_mem {x : EuclideanSpace ℂ (Fin 2)} (hx : x ≠ 0) :
    lensBrieskornNormalize k x ∈ Brieskorn.brieskornSet (![k, 2, 2] : Fin 3 → ℕ) :=
  ⟨(normTime_spec (lensBrieskornWeight_ne_zero k) (lensBrieskornPoly_ne_zero k hx)).2, by
    rw [lensBrieskornNormalize_eq]
    exact lensBrieskornPoly_sum k _⟩

/-- **The map `S³ → W_k^3`**, `x ↦ Φ(t x)` with `‖Φ(t x)‖ = 1`. -/
def lensBrieskornMap (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Brieskorn (![k, 2, 2] : Fin 3 → ℕ) :=
  ⟨lensBrieskornNormalize k x, lensBrieskornNormalize_mem k (ne_zero_of_mem_unit_sphere x)⟩

theorem continuous_lensBrieskornMap : Continuous (lensBrieskornMap k) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  intro x
  have hx : (x : EuclideanSpace ℂ (Fin 2)) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hΦ : Continuous fun y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      lensBrieskornPoly k y :=
    (continuous_lensBrieskornPoly k).comp continuous_subtype_val
  have ht : ContinuousAt (fun y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      normTime (lensBrieskornWeight k) (lensBrieskornPoly k y)) x :=
    ContinuousAt.comp (g := normTime (lensBrieskornWeight k))
      (continuousAt_normTime (lensBrieskornWeight_ne_zero k) (lensBrieskornPoly_ne_zero k hx))
      hΦ.continuousAt
  exact ContinuousAt.comp (g := fun p : ℝ × EuclideanSpace ℂ (Fin 3) =>
      wscale (lensBrieskornWeight k) p.1 p.2)
    (continuous_wscale _).continuousAt (ht.prodMk hΦ.continuousAt)

theorem lensBrieskornNormalize_lensRotation (a : Multiplicative (ZMod k))
    (y : EuclideanSpace ℂ (Fin 2)) :
    lensBrieskornNormalize k (lensRotation k (![1, 1] : Fin 2 → (ZMod k)ˣ) a y) =
      lensBrieskornNormalize k y := by
  rw [lensBrieskornNormalize, lensBrieskornNormalize, lensBrieskornPoly_lensRotation]

theorem lensBrieskornMap_lensRotation (a : Multiplicative (ZMod k))
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensBrieskornMap k (lensRotation k (![1, 1] : Fin 2 → (ZMod k)ˣ) a • x) =
      lensBrieskornMap k x := by
  apply Subtype.ext
  have h := lensBrieskornNormalize_lensRotation k a (x : EuclideanSpace ℂ (Fin 2))
  rw [← LinearIsometryEquiv.coe_smul_unitSphere] at h
  exact h

/-- **The map `L(k, 1) → W_k^3`** induced by `lensBrieskornMap`. -/
def lensSpaceToBrieskorn : LensSpace k ![1, 1] → Brieskorn (![k, 2, 2] : Fin 3 → ℕ) :=
  LensSpace.lift k ![1, 1] (lensBrieskornMap k) (lensBrieskornMap_lensRotation k)

theorem lensSpaceToBrieskorn_mk (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceToBrieskorn k (LensSpace.mk k ![1, 1] x) = lensBrieskornMap k x :=
  LensSpace.lift_mk _ _ _ _ _

theorem continuous_lensSpaceToBrieskorn : Continuous (lensSpaceToBrieskorn k) := by
  refine (LensSpace.isOpenQuotientMap_mk k ![1, 1]).isQuotientMap.continuous_iff.2 ?_
  have : lensSpaceToBrieskorn k ∘ LensSpace.mk k ![1, 1] = lensBrieskornMap k :=
    funext (lensSpaceToBrieskorn_mk k)
  rw [this]
  exact continuous_lensBrieskornMap k

theorem injective_lensSpaceToBrieskorn : Injective (lensSpaceToBrieskorn k) := by
  intro p q hpq
  induction p using LensSpace.inductionOn with | h x => ?_
  induction q using LensSpace.inductionOn with | h y => ?_
  rw [lensSpaceToBrieskorn_mk, lensSpaceToBrieskorn_mk] at hpq
  have h := congrArg Subtype.val hpq
  change lensBrieskornNormalize k x = lensBrieskornNormalize k y at h
  rw [lensBrieskornNormalize_eq, lensBrieskornNormalize_eq] at h
  set tx := normTime (lensBrieskornWeight k) (lensBrieskornPoly k x)
  set ty := normTime (lensBrieskornWeight k) (lensBrieskornPoly k y)
  have htx : 0 < tx := normTime_pos (lensBrieskornWeight_ne_zero k)
    (lensBrieskornPoly_ne_zero k (ne_zero_of_mem_unit_sphere x))
  have hty : 0 < ty := normTime_pos (lensBrieskornWeight_ne_zero k)
    (lensBrieskornPoly_ne_zero k (ne_zero_of_mem_unit_sphere y))
  obtain ⟨ω, hωk, hω⟩ := exists_root_of_lensBrieskornPoly_eq k h.symm
  have hωn : ‖ω‖ = 1 := by
    have : ‖ω‖ ^ k = 1 := by rw [← norm_pow, hωk, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne k)).1 this
  have hxn : ‖(x : EuclideanSpace ℂ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere x |>.trans (by simp)
  have hyn : ‖(y : EuclideanSpace ℂ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere y |>.trans (by simp)
  have htt : tx = ty := by
    have := congrArg norm hω
    rw [norm_smul, norm_smul, norm_smul, hωn, hxn, hyn, Real.norm_of_nonneg htx.le,
      Real.norm_of_nonneg hty.le] at this
    linarith
  have hxy : (x : EuclideanSpace ℂ (Fin 2)) = ω • (y : EuclideanSpace ℂ (Fin 2)) := by
    rw [htt, smul_comm] at hω
    exact smul_right_injective _ hty.ne' hω
  let ωc : Circle := ⟨ω, mem_sphere_zero_iff_norm.2 hωn⟩
  have hωc : ωc ^ k = 1 := Circle.ext (by rw [Circle.coe_pow, Circle.coe_one]; exact hωk)
  obtain ⟨j, hj⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one hωc
  refine (LensSpace.mk_eq_mk_iff k ![1, 1] x y).2 ⟨Multiplicative.ofAdd j, ?_⟩
  rw [hxy]
  ext i
  fin_cases i <;> simp [hj, ωc]

theorem surjective_lensSpaceToBrieskorn : Surjective (lensSpaceToBrieskorn k) := by
  intro z
  obtain ⟨p, hp⟩ := exists_lensBrieskornPoly_eq k z.2.2
  have hz : ‖(z : EuclideanSpace ℂ (Fin 3))‖ = 1 := z.2.1
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h0 : lensBrieskornPoly k 0 = 0 := by
      ext i
      fin_cases i <;> simp [zero_pow (NeZero.ne k)]
    rw [h0] at hp
    rw [← hp, norm_zero] at hz
    exact zero_ne_one hz
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp0
  let x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨‖p‖⁻¹ • p, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hr.ne']⟩
  have hpx : p = ‖p‖ • (x : EuclideanSpace ℂ (Fin 2)) := by
    simp only [x, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hΦ : lensBrieskornPoly k p = wscale (lensBrieskornWeight k) ‖p‖ (lensBrieskornPoly k x) := by
    conv_lhs => rw [hpx]
    exact lensBrieskornPoly_smul k _ _
  have ht : normTime (lensBrieskornWeight k) (lensBrieskornPoly k x) = ‖p‖ :=
    normTime_eq (lensBrieskornWeight_ne_zero k)
      (lensBrieskornPoly_ne_zero k (ne_zero_of_mem_unit_sphere x)) hr (by rw [← hΦ, hp, hz])
  refine ⟨LensSpace.mk k ![1, 1] x, Subtype.ext ?_⟩
  rw [lensSpaceToBrieskorn_mk]
  show lensBrieskornNormalize k x = z
  rw [lensBrieskornNormalize, ht, ← hΦ, hp]

/-- **`L(k, 1) ≅ W_k^3`**, `k ≥ 1`: the lens space `L(k, 1)` is homeomorphic to the Brieskorn
variety `z₀^k + z₁² + z₂² = 0`, `‖z‖ = 1`. -/
def lensSpaceHomeomorphBrieskorn : LensSpace k ![1, 1] ≃ₜ Brieskorn (![k, 2, 2] : Fin 3 → ℕ) :=
  (continuous_lensSpaceToBrieskorn k).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨injective_lensSpaceToBrieskorn k, surjective_lensSpaceToBrieskorn k⟩)

theorem lensSpaceHomeomorphBrieskorn_mk (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceHomeomorphBrieskorn k (LensSpace.mk k ![1, 1] x) = lensBrieskornMap k x :=
  lensSpaceToBrieskorn_mk k x

end Map

end TopComb
