module

public import TopComb.BrieskornFibres.SectorMaps

@[expose] public section

/-!
# Pairs of roots of unity and the sector maps

Let `V` be the compact fibre of `f = x_u^p + x_v^q + ∑ zⱼ²`, `p, q ≥ 3`, and let the group
`ℤ/p × ℤ/q` act by `(α, β) · x = (…, e^{2πiα/p} x_u, e^{2πiβ/q} x_v, …)`
(`TopComb.BrieskornFibres.pairRoot`). Consider the coordinates `u` and `v` of the vectors `Q_φ(x)`,
`π ≤ φ ≤ 3π`.

* `TopComb.BrieskornFibres.exists_int_of_phases`: if both coordinates are positive for `Q_φ(x)` and
  for `Q_{φ'}(g x)`, `g = (α, β)`, then `α` and `β` are the residue classes of integers
  `A, B ∈ {-1, 0, 1}` with `|A - B| ≤ 1`.
* `TopComb.BrieskornFibres.baseMap_sphereMap_not_pos`: the coordinates of `Q_π(g J(y))` are not both
  positive unless `α, β ∈ {0, 1}`.
-/

noncomputable section

open Set Function

open scoped Real

namespace TopComb.BrieskornFibres

/-! ### Arithmetic of the arguments -/

theorem toCircle_eq_exp {p : ℕ} [NeZero p] (α : ZMod p) :
    ((ZMod.toCircle α : Circle) : ℂ) = Complex.exp ((2 * π * α.val / p : ℝ) * Complex.I) := by
  rw [ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- **Two points of the open sector.** Let `σ_p(e^{iφ/p} w) > 0` and
`σ_p(e^{iφ'/p} e^{2πiα/p} w) > 0`. Then `α` is the residue class of an integer `A` with
`|φ' - φ + 2πA| < 2π`. -/
theorem exists_int_of_phase {p : ℕ} [NeZero p] (hp : 3 ≤ p) {w : ℂ} {φ φ' : ℝ} (α : ZMod p)
    (h : 0 < sectorFn p (Complex.exp ((φ / p : ℝ) * Complex.I) * w))
    (h' : 0 < sectorFn p (Complex.exp ((φ' / p : ℝ) * Complex.I) *
      ((ZMod.toCircle α : Circle) * w))) :
    ∃ A : ℤ, (A : ZMod p) = α ∧ |φ' - φ + 2 * π * A| < 2 * π := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have e : Complex.exp ((φ' / p : ℝ) * Complex.I) * ((ZMod.toCircle α : Circle) * w) =
      Complex.exp (((φ' - φ + 2 * π * α.val) / p : ℝ) * Complex.I) *
        (Complex.exp ((φ / p : ℝ) * Complex.I) * w) := by
    rw [toCircle_eq_exp, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e] at h'
  obtain ⟨n, hn⟩ := exists_int_of_sectorFn_pos hp h h'
  refine ⟨α.val - p * n, by push_cast; simp, ?_⟩
  have h₁ : φ' - φ + 2 * π * ((α.val - p * n : ℤ) : ℝ) =
      p * ((φ' - φ + 2 * π * α.val) / p - 2 * π * n) := by
    push_cast
    field_simp
    ring
  rw [h₁, abs_mul, abs_of_pos hp0]
  calc (p : ℝ) * _ < p * (2 * π / p) := mul_lt_mul_of_pos_left hn hp0
    _ = 2 * π := by field_simp

/-- **The integers of two phases**: `|δ + 2πA| < 2π`, `|δ + 2πB| < 2π` and `|δ| ≤ 2π` give
`A, B ∈ {-1, 0, 1}` and `|A - B| ≤ 1`. -/
theorem int_bounds {δ : ℝ} {A B : ℤ} (hδ : |δ| ≤ 2 * π) (hA : |δ + 2 * π * A| < 2 * π)
    (hB : |δ + 2 * π * B| < 2 * π) :
    (-1 ≤ A ∧ A ≤ 1) ∧ (-1 ≤ B ∧ B ≤ 1) ∧ A - B ≤ 1 ∧ B - A ≤ 1 := by
  have hπ := Real.pi_pos
  obtain ⟨d₁, d₂⟩ := abs_le.1 hδ
  obtain ⟨a₁, a₂⟩ := abs_lt.1 hA
  obtain ⟨b₁, b₂⟩ := abs_lt.1 hB
  have key (n : ℤ) (h : 2 * π * (n : ℝ) < 2 * π * 2) : n ≤ 1 := by
    have h₁ : (n : ℝ) < 2 := lt_of_mul_lt_mul_left h (by positivity)
    have h₂ : n < (2 : ℤ) := by exact_mod_cast h₁
    omega
  have k₁ := key A (by linarith)
  have k₂ := key (-A) (by push_cast; linarith)
  have k₃ := key B (by linarith)
  have k₄ := key (-B) (by push_cast; linarith)
  exact ⟨⟨by omega, k₁⟩, ⟨by omega, k₃⟩, key (A - B) (by push_cast; linarith),
    key (B - A) (by push_cast; linarith)⟩

/-- **The rotated arms**: if `σ_p(e^{2πiα/p} |y| e^{± iπ/p}) > 0`, then `α = 0` or `α = 1`. -/
theorem eq_zero_or_one_of_sectorArm {p : ℕ} [NeZero p] (hp : 3 ≤ p) {y : ℝ} (α : ZMod p)
    (h : 0 < sectorFn p ((ZMod.toCircle α : Circle) * sectorArm p y)) : α = 0 ∨ α = 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hy : y ≠ 0 := by
    rintro rfl
    have : sectorArm p 0 = ((0 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [sectorArm]
    rw [this, mul_comm, sectorFn_smul p le_rfl, zero_mul] at h
    exact lt_irrefl _ h
  -- the base point `e^{iπ/p}`
  have h₁ : 0 < sectorFn p (sectorArm p 1) := by
    simpa using sectorFn_sectorArm (by omega : 2 ≤ p) one_ne_zero
  have harm (t : ℝ) (ht : 0 < t) : sectorArm p t = t * sectorArm p 1 := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      simp [sectorArm, abs_of_pos ht]
    · rw [Complex.im_ofReal_mul]
      simp [sectorArm]
  have hone : sectorArm p 1 = Complex.exp ((π / p : ℝ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp [sectorArm]
    · rw [Complex.exp_ofReal_mul_I_im]
      simp [sectorArm]
  have hneg (t : ℝ) (ht : t < 0) : sectorArm p t =
      (-t : ℝ) * (Complex.exp ((-(2 * π / p) : ℝ) * Complex.I) * sectorArm p 1) := by
    rw [hone, ← Complex.exp_add, show ((-(2 * π / p) : ℝ) : ℂ) * Complex.I +
      (π / p : ℝ) * Complex.I = (-(π / p) : ℝ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      simp [sectorArm, abs_of_neg ht]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      simp [sectorArm]
  -- an integer near `ψ p / 2π`
  have key (s : ℤ) (ψ : ℝ) (hψ : ψ = 2 * π * (α.val - s) / p)
      (h' : 0 < sectorFn p (Complex.exp (ψ * Complex.I) * sectorArm p 1)) : α = s := by
    obtain ⟨n, hn⟩ := exists_int_of_sectorFn_pos hp h₁ h'
    have e : ψ - 2 * π * n = 2 * π / p * ((α.val - s - p * n : ℤ) : ℝ) := by
      rw [hψ]
      push_cast
      field_simp
    have hpos : 0 < 2 * π / p := by positivity
    rw [e, abs_mul, abs_of_pos hpos, mul_lt_iff_lt_one_right hpos] at hn
    have h₂ : (α.val - s - p * n : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn)
    have h₃ : ((α.val - s - p * n : ℤ) : ZMod p) = 0 := by rw [h₂, Int.cast_zero]
    push_cast at h₃
    simpa [sub_eq_zero] using h₃
  rcases lt_or_gt_of_ne hy with h₂ | h₂
  · right
    rw [hneg y h₂, mul_left_comm, sectorFn_smul p (by linarith), ← mul_assoc, toCircle_eq_exp,
      ← Complex.exp_add] at h
    have h₃ := key 1 (2 * π * (α.val - (1 : ℤ)) / p) rfl (by
      have h₄ := pos_of_mul_pos_right h (by linarith : 0 ≤ -y)
      convert h₄ using 4
      push_cast
      ring)
    rw [h₃, Int.cast_one]
  · left
    rw [harm y h₂, mul_left_comm, sectorFn_smul p h₂.le, toCircle_eq_exp] at h
    have h₃ := key 0 (2 * π * (α.val - (0 : ℤ)) / p) rfl (by
      have h₄ := pos_of_mul_pos_right h h₂.le
      convert h₄ using 4
      push_cast
      ring)
    rw [h₃, Int.cast_zero]

/-! ### The group `ℤ/p × ℤ/q` -/

section Pairs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [hz : ∀ i, NeZero (a i)] {u v : ι}
  {p q : ℕ} [NeZero p] [NeZero q]

theorem toCircle_pow (α : ZMod p) : ((ZMod.toCircle α : Circle) : ℂ) ^ p = 1 := by
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    AddChar.map_zero_eq_one, Circle.coe_one]

variable (a) in
/-- **The pair of roots of unity** `(e^{2πiα/p}, e^{2πiβ/q})` on the coordinates `u` and `v`. -/
def pairRoot (huv : u ≠ v) (hu : a u = p) (hv : a v = q) (g : ZMod p × ZMod q) : rootFamily a :=
  ⟨fun i => if i = u then (ZMod.toCircle g.1 : Circle) else
    if i = v then (ZMod.toCircle g.2 : Circle) else 1, fun i => by
      by_cases h₁ : i = u
      · subst h₁
        simp only [ite_true, hu]
        exact toCircle_pow _
      · by_cases h₂ : i = v
        · subst h₂
          simp only [h₁, ite_false, ite_true, hv]
          exact toCircle_pow _
        · simp [h₁, h₂]⟩

variable {huv : u ≠ v} {hu : a u = p} {hv : a v = q}

omit [Fintype ι] hz in
theorem pairRoot_left (g : ZMod p × ZMod q) :
    (pairRoot a huv hu hv g).1 u = (ZMod.toCircle g.1 : Circle) := ite_eq_left rfl

omit [Fintype ι] hz in
theorem pairRoot_right (g : ZMod p × ZMod q) :
    (pairRoot a huv hu hv g).1 v = (ZMod.toCircle g.2 : Circle) :=
  (ite_eq_right huv.symm).trans (ite_eq_left rfl)

omit [Fintype ι] hz in
theorem pairRoot_add (g g' : ZMod p × ZMod q) :
    pairRoot a huv hu hv (g + g') = pairRoot a huv hu hv g * pairRoot a huv hu hv g' := by
  refine Subtype.ext (funext fun i => ?_)
  change ite _ _ _ = (ite _ _ _ : ℂ) * ite _ _ _
  split_ifs
  · rw [Prod.fst_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  · rw [Prod.snd_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  · rw [one_mul]

omit [Fintype ι] hz in
theorem pairRoot_zero : pairRoot a huv hu hv 0 = 1 := by
  refine Subtype.ext (funext fun i => ?_)
  change ite _ _ _ = (1 : ℂ)
  split_ifs
  · rw [Prod.fst_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  · rw [Prod.snd_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  · rfl

variable (u v) in
/-- The vectors with positive coordinates `u` and `v`. -/
def bothPos (y : EuclideanSpace ℝ ι) : Prop := 0 < y u ∧ 0 < y v

omit [Fintype ι] hz [DecidableEq ι] in
/-- **The phases of `x` and `g x`**, `g = (α, β)`: if the coordinates `u`, `v` of `Q_φ(x)` and of
`Q_{φ'}(g x)`, `π ≤ φ, φ' ≤ 3π`, are positive, then `α` and `β` are the classes of integers
`A, B ∈ {-1, 0, 1}` with `|A - B| ≤ 1`. -/
theorem exists_int_of_phases [DecidableEq ι] (hp : 3 ≤ p) (hq : 3 ≤ q) {x : EuclideanSpace ℂ ι}
    {φ φ' : ℝ} (h₁ : π ≤ φ) (h₂ : φ ≤ 3 * π) (h₁' : π ≤ φ') (h₂' : φ' ≤ 3 * π)
    (g : ZMod p × ZMod q) (h : bothPos u v (sectorVec a φ x))
    (h' : bothPos u v (sectorVec a φ' (diagMul (pairRoot a huv hu hv g).1 x))) :
    ∃ A B : ℤ, (A : ZMod p) = g.1 ∧ (B : ZMod q) = g.2 ∧ (-1 ≤ A ∧ A ≤ 1) ∧ (-1 ≤ B ∧ B ≤ 1) ∧
      A - B ≤ 1 ∧ B - A ≤ 1 := by
  have e₁ : (pairRoot a huv hu hv g).1 u = (ZMod.toCircle g.1 : Circle) := pairRoot_left g
  have e₂ : (pairRoot a huv hu hv g).1 v = (ZMod.toCircle g.2 : Circle) := pairRoot_right g
  have k₁ : 0 < sectorFn (a u) (_ * ((pairRoot a huv hu hv g).1 u * x u)) := h'.1
  have k₂ : 0 < sectorFn (a v) (_ * ((pairRoot a huv hu hv g).1 v * x v)) := h'.2
  have k₃ := h.1
  have k₄ := h.2
  rw [sectorVec_apply] at k₃ k₄
  rw [e₁, hu] at k₁
  rw [e₂, hv] at k₂
  rw [hu] at k₃
  rw [hv] at k₄
  obtain ⟨A, hA, hA'⟩ := exists_int_of_phase hp g.1 k₃ k₁
  obtain ⟨B, hB, hB'⟩ := exists_int_of_phase hq g.2 k₄ k₂
  exact ⟨A, B, hA, hB, int_bounds (abs_le.2 ⟨by linarith, by linarith⟩) hA' hB'⟩

/-- **The coordinates `u` and `v` of `Q_π(g J(y))`**, `g = (α, β)`, are not both positive unless
`α, β ∈ {0, 1}`. -/
theorem baseMap_sphereMap_not_pos (ha : ∀ i, 2 ≤ a i) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (g : ZMod p × ZMod q) (y : Punct ι)
    (h : bothPos u v (baseMap ha (rootMap (pairRoot a huv hu hv g) (sphereMap ha y))).1) :
    (g.1 = 0 ∨ g.1 = 1) ∧ (g.2 = 0 ∨ g.2 = 1) := by
  obtain ⟨r, hr, h₁⟩ := exists_baseMap_sphereMap ha (pairRoot a huv hu hv g) y u
  obtain ⟨s, hs, h₂⟩ := exists_baseMap_sphereMap ha (pairRoot a huv hu hv g) y v
  have k₁ := h.1
  have k₂ := h.2
  rw [h₁, pairRoot_left, hu] at k₁
  rw [h₂, pairRoot_right, hv] at k₂
  exact ⟨eq_zero_or_one_of_sectorArm hp _ (pos_of_mul_pos_right k₁ hr.le),
    eq_zero_or_one_of_sectorArm hq _ (pos_of_mul_pos_right k₂ hs.le)⟩

end Pairs

end TopComb.BrieskornFibres
