module

public import TopComb.TransformationGroups.SigmaSpaceBasic

/-!
# `Σ_0^{2n-1} ≈ S^{n-1} × Sⁿ` and `Σ_1^{2n-1} ≈ S^{2n-1}`

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 50–51.

* `TopComb.SphereProd n`: `S^{n-1} × Sⁿ ⊆ ℝⁿ × (ℝ × ℝⁿ)`, with `O(n)` acting diagonally and on
  `Sⁿ ⊆ ℝ × ℝⁿ = ℝⁿ⁺¹` through the standard inclusion `O(n) ⊆ O(n + 1)` (on the last `n`
  coordinates).
* `TopComb.SigmaSpace.zeroEquiv`: since `φ⁰` is the identity, `Σ_0^{2n-1} ≈ S^{n-1} × Sⁿ` as
  `O(n)`-spaces; the two copies of `Dⁿ` are the upper and lower hemispheres of `Sⁿ`.
* `TopComb.RoundSphere n`: the unit sphere `S^{2n-1}` of `ℝ²ⁿ = ℝⁿ × ℝⁿ`, with the diagonal
  action of `O(n)`.
* `TopComb.SigmaSpace.oneEquiv`: `Σ_1^{2n-1} ≈ S^{2n-1}` as `O(n)`-spaces. As in the book, the
  first copy is attached through `φ'(x, y) = (x, θ_x(y))`, which extends over `S^{n-1} × Dⁿ`:
  `(x, y) ↦ (x, θ_x(y))/√(1 + |y|²)` on the first copy and `(x, y) ↦ (y, x)/√(1 + |y|²)` on the
  second copy, onto the parts `|u| ≥ |v|` and `|u| ≤ |v|` of `S^{2n-1}`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### `S^{n-1} × Sⁿ` -/

variable (n) in
/-- The subset `S^{n-1} × Sⁿ` of `ℝⁿ × (ℝ × ℝⁿ)`. -/
def sphereProdSet : Set (EuclideanSpace ℝ (Fin n) × (ℝ × EuclideanSpace ℝ (Fin n))) :=
  {p | ‖p.1‖ = 1 ∧ p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 = 1}

variable (n) in
/-- **The `O(n)`-space `S^{n-1} × Sⁿ`**, `Sⁿ ⊆ ℝ × ℝⁿ`, with the diagonal action, `O(n)` acting on
`Sⁿ` through the standard inclusion `O(n) ⊆ O(n + 1)`. -/
def SphereProd : Type := sphereProdSet n

instance : TopologicalSpace (SphereProd n) := inferInstanceAs (TopologicalSpace (sphereProdSet n))

instance : T2Space (SphereProd n) := inferInstanceAs (T2Space (sphereProdSet n))

namespace SphereProd

/-- The underlying point of `ℝⁿ × (ℝ × ℝⁿ)`. -/
def val (p : SphereProd n) : EuclideanSpace ℝ (Fin n) × (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Subtype.val (p : sphereProdSet n)

theorem val_injective : Function.Injective (val : SphereProd n → _) := Subtype.val_injective

theorem continuous_val : Continuous (val : SphereProd n → _) := continuous_subtype_val

theorem val_mem (p : SphereProd n) : p.val ∈ sphereProdSet n := (p : sphereProdSet n).2

/-- The point `(x, (t, v))` of `S^{n-1} × Sⁿ`. -/
def mk (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1)
    (h : t ^ 2 + ‖v‖ ^ 2 = 1) : SphereProd n :=
  (⟨(x, (t, v)), hx, h⟩ : sphereProdSet n)

@[simp] theorem val_mk (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) (h : t ^ 2 + ‖v‖ ^ 2 = 1) : (mk x t v hx h).val = (x, (t, v)) :=
  rfl

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {x v : Z → EuclideanSpace ℝ (Fin n)}
    {t : Z → ℝ} (hx : Continuous x) (ht : Continuous t) (hv : Continuous v)
    (hx1 : ∀ z, ‖x z‖ = 1) (h : ∀ z, t z ^ 2 + ‖v z‖ ^ 2 = 1) :
    Continuous fun z => mk (x z) (t z) (v z) (hx1 z) (h z) :=
  (hx.prodMk (ht.prodMk hv)).subtype_mk (p := fun q => q ∈ sphereProdSet n) _

end SphereProd

instance : MulAction (orthogonalGroup (Fin n) ℝ) (SphereProd n) where
  smul A p := SphereProd.mk (A • p.val.1) p.val.2.1 (A • p.val.2.2)
    ((norm_orthogonalGroup_smul A _).trans p.val_mem.1)
    (by rw [norm_orthogonalGroup_smul]; exact p.val_mem.2)
  one_smul p := SphereProd.val_injective (by
    change ((1 : orthogonalGroup (Fin n) ℝ) • p.val.1, (p.val.2.1,
      (1 : orthogonalGroup (Fin n) ℝ) • p.val.2.2)) = p.val
    rw [one_smul, one_smul])
  mul_smul A B p := SphereProd.val_injective (by
    change ((A * B) • p.val.1, (p.val.2.1, (A * B) • p.val.2.2)) =
      (A • B • p.val.1, (p.val.2.1, A • B • p.val.2.2))
    rw [mul_smul, mul_smul])

theorem SphereProd.val_smul (A : orthogonalGroup (Fin n) ℝ) (p : SphereProd n) :
    (A • p).val = (A • p.val.1, (p.val.2.1, A • p.val.2.2)) :=
  rfl

/-! ### `Σ_0^{2n-1} ≈ S^{n-1} × Sⁿ` -/

theorem one_sub_norm_sq_nonneg {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) :
    0 ≤ 1 - ‖v‖ ^ 2 :=
  sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hv)

theorem sqrt_one_sub_sq_add {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) (s : ℝ)
    (hs : s ^ 2 = 1) : (s * √(1 - ‖v‖ ^ 2)) ^ 2 + ‖v‖ ^ 2 = 1 := by
  rw [mul_pow, hs, one_mul, Real.sq_sqrt (one_sub_norm_sq_nonneg hv)]
  ring

/-- The map of `S^{n-1} × Dⁿ` onto a hemisphere of `S^{n-1} × Sⁿ`: `(x, y) ↦ (x, (s √(1 - |y|²),
y))` for `s = ±1`. -/
def SigmaPiece.toHemisphere (s : ℝ) (hs : s ^ 2 = 1) : C(SigmaPiece n, SphereProd n) :=
  ⟨fun p => SphereProd.mk p.fst (s * √(1 - ‖p.snd‖ ^ 2)) p.snd p.norm_fst
    (sqrt_one_sub_sq_add p.norm_snd_le s hs),
    SphereProd.continuous_mk SigmaPiece.continuous_fst
      (continuous_const.mul ((continuous_const.sub
        ((continuous_norm.comp SigmaPiece.continuous_snd).pow 2)).sqrt))
      SigmaPiece.continuous_snd _ _⟩

theorem SigmaPiece.toHemisphere_val (s : ℝ) (hs : s ^ 2 = 1) (p : SigmaPiece n) :
    (SigmaPiece.toHemisphere s hs p).val = (p.fst, (s * √(1 - ‖p.snd‖ ^ 2), p.snd)) :=
  rfl

namespace SigmaSpace

section Desc

variable {k : ℤ} {Z : Type*} [TopologicalSpace Z]

/-- **Injectivity of an induced map out of `Σ_k^{2n-1}`.** -/
theorem injective_desc (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((sigmaPhi n ^ k) a).val) (hq : Function.Injective q)
    (hp : ∀ x, x ∉ sigmaTorus n → ∀ y, y ∉ sigmaTorus n → p x = p y → x = y)
    (hpq : ∀ x, x ∉ sigmaTorus n → ∀ y, p x ≠ q y) : Function.Injective (desc p q h) :=
  AdjunctionSpace.injective_desc p q (fun a => h (SigmaTorus.ofMem a.1 a.2)) hq
    (fun x hx y hy => hp x hx y hy) hpq

/-- **Surjectivity of an induced map out of `Σ_k^{2n-1}`.** -/
theorem surjective_desc (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((sigmaPhi n ^ k) a).val)
    (hpq : ∀ z, (∃ x, p x = z) ∨ ∃ y, q y = z) : Function.Surjective (desc p q h) :=
  AdjunctionSpace.surjective_desc p q (fun a => h (SigmaTorus.ofMem a.1 a.2)) hpq

/-- **A bijective induced map from `Σ_k^{2n-1}` to a Hausdorff space** is a homeomorphism. -/
def homeomorphOfDesc [T2Space Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((sigmaPhi n ^ k) a).val)
    (hb : Function.Bijective (desc p q h)) : SigmaSpace n k ≃ₜ Z :=
  AdjunctionSpace.homeomorphOfDesc p q (fun a => h (SigmaTorus.ofMem a.1 a.2)) hb

theorem homeomorphOfDesc_apply [T2Space Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((sigmaPhi n ^ k) a).val)
    (hb : Function.Bijective (desc p q h)) (z : SigmaSpace n k) :
    homeomorphOfDesc p q h hb z = desc p q h z :=
  rfl

end Desc

variable (n) in
theorem zeroGlue (a : SigmaTorus n) :
    SigmaPiece.toHemisphere 1 (one_pow 2) a.val =
      SigmaPiece.toHemisphere (-1) (by norm_num) ((sigmaPhi n ^ (0 : ℤ)) a).val := by
  rw [zpow_zero, Homeomorph.one_apply]
  refine SphereProd.val_injective ?_
  rw [SigmaPiece.toHemisphere_val, SigmaPiece.toHemisphere_val,
    show ‖a.val.snd‖ = 1 from a.val_mem]
  simp

variable (n) in
/-- The map `Σ_0^{2n-1} → S^{n-1} × Sⁿ`: the first copy onto the upper hemisphere, the second
onto the lower hemisphere. -/
def zeroMap : C(SigmaSpace n 0, SphereProd n) :=
  desc (SigmaPiece.toHemisphere 1 (one_pow 2)) (SigmaPiece.toHemisphere (-1) (by norm_num))
    (zeroGlue n)

theorem zeroMap_bijective : Function.Bijective (zeroMap n) := by
  have hval : ∀ (s : ℝ) (hs : s ^ 2 = 1) (p : SigmaPiece n),
      (SigmaPiece.toHemisphere s hs p).val = (p.fst, (s * √(1 - ‖p.snd‖ ^ 2), p.snd)) :=
    fun _ _ _ => rfl
  have hinj : ∀ (s : ℝ) (hs : s ^ 2 = 1),
      Function.Injective (SigmaPiece.toHemisphere (n := n) s hs) :=
    fun _ _ p q h => by
      have := congrArg SphereProd.val h
      rw [hval, hval] at this
      simp only [Prod.mk.injEq] at this
      exact SigmaPiece.ext this.1 this.2.2
  refine ⟨injective_desc _ _ _ (hinj _ _) (fun p _ q _ h => hinj _ _ h) ?_,
    surjective_desc _ _ _ fun w => ?_⟩
  · intro p hp q h
    have h1 := congrArg (fun w : SphereProd n => w.val.2.1) h
    simp only [hval] at h1
    have hlt : ‖p.snd‖ < 1 := lt_of_le_of_ne p.norm_snd_le hp
    have hpos : 0 < √(1 - ‖p.snd‖ ^ 2) :=
      Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero))
    have := Real.sqrt_nonneg (1 - ‖q.snd‖ ^ 2)
    linarith
  · obtain ⟨⟨x, t, v⟩, hx, h⟩ := w
    have hv : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg t, norm_nonneg v]
    have hs : √(1 - ‖v‖ ^ 2) = |t| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    rcases le_total 0 t with ht | ht
    · refine .inl ⟨SigmaPiece.mk x v hx hv, SphereProd.val_injective ?_⟩
      rw [hval]
      simp only [SigmaPiece.mk_fst, SigmaPiece.mk_snd, hs, abs_of_nonneg ht, one_mul]
      rfl
    · refine .inr ⟨SigmaPiece.mk x v hx hv, SphereProd.val_injective ?_⟩
      rw [hval]
      simp only [SigmaPiece.mk_fst, SigmaPiece.mk_snd, hs, abs_of_nonpos ht, neg_one_mul, neg_neg]
      rfl

/-- **`Σ_0^{2n-1} ≈ S^{n-1} × Sⁿ` as `O(n)`-spaces** (Bredon, p. 50), with the diagonal action
and `O(n)` acting on `Sⁿ` through the standard inclusion `O(n) ⊆ O(n + 1)`. -/
def zeroEquiv :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n 0) (SphereProd n) where
  toHomeomorph := homeomorphOfDesc _ _ (zeroGlue n) zeroMap_bijective
  map_smul' A z := by
    rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact SphereProd.val_injective (by
        change (A • p.fst, (1 * √(1 - ‖A • p.snd‖ ^ 2), A • p.snd)) = _
        rw [norm_orthogonalGroup_smul]
        rfl)
    · exact SphereProd.val_injective (by
        change (A • p.fst, (-1 * √(1 - ‖A • p.snd‖ ^ 2), A • p.snd)) = _
        rw [norm_orthogonalGroup_smul]
        rfl)

end SigmaSpace

/-! ### `S^{2n-1}` -/

variable (n) in
/-- The unit sphere `S^{2n-1}` of `ℝⁿ × ℝⁿ = ℝ²ⁿ`. -/
def roundSphereSet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

variable (n) in
/-- **The `O(n)`-space `S^{2n-1} ⊆ ℝⁿ × ℝⁿ`**, with the diagonal action. -/
def RoundSphere : Type := roundSphereSet n

instance : TopologicalSpace (RoundSphere n) := inferInstanceAs (TopologicalSpace (roundSphereSet n))

instance : T2Space (RoundSphere n) := inferInstanceAs (T2Space (roundSphereSet n))

namespace RoundSphere

/-- The underlying point of `ℝⁿ × ℝⁿ`. -/
def val (p : RoundSphere n) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  Subtype.val (p : roundSphereSet n)

theorem val_injective : Function.Injective (val : RoundSphere n → _) := Subtype.val_injective

theorem val_mem (p : RoundSphere n) : p.val ∈ roundSphereSet n := (p : roundSphereSet n).2

/-- The point `(u, v)` of `S^{2n-1}`. -/
def mk (u v : EuclideanSpace ℝ (Fin n)) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) : RoundSphere n :=
  (⟨(u, v), h⟩ : roundSphereSet n)

@[simp] theorem val_mk (u v : EuclideanSpace ℝ (Fin n)) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    (mk u v h).val = (u, v) :=
  rfl

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {u v : Z → EuclideanSpace ℝ (Fin n)}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ z, ‖u z‖ ^ 2 + ‖v z‖ ^ 2 = 1) :
    Continuous fun z => mk (u z) (v z) (h z) :=
  (hu.prodMk hv).subtype_mk (p := fun q => q ∈ roundSphereSet n) _

end RoundSphere

instance : MulAction (orthogonalGroup (Fin n) ℝ) (RoundSphere n) where
  smul A p := RoundSphere.mk (A • p.val.1) (A • p.val.2)
    (by rw [norm_orthogonalGroup_smul, norm_orthogonalGroup_smul]; exact p.val_mem)
  one_smul p := RoundSphere.val_injective (by
    change ((1 : orthogonalGroup (Fin n) ℝ) • p.val.1, (1 : orthogonalGroup (Fin n) ℝ) • p.val.2) =
      p.val
    rw [one_smul, one_smul])
  mul_smul A B p := RoundSphere.val_injective (by
    change ((A * B) • p.val.1, (A * B) • p.val.2) = (A • B • p.val.1, A • B • p.val.2)
    rw [mul_smul, mul_smul])

/-! ### `Σ_1^{2n-1} ≈ S^{2n-1}` -/

/-- The scale factor `1/√(1 + |y|²)`. -/
def sphereScale (y : EuclideanSpace ℝ (Fin n)) : ℝ := (√(1 + ‖y‖ ^ 2))⁻¹

theorem one_add_norm_sq_pos (y : EuclideanSpace ℝ (Fin n)) : 0 < 1 + ‖y‖ ^ 2 := by
  positivity

theorem sphereScale_pos (y : EuclideanSpace ℝ (Fin n)) : 0 < sphereScale y :=
  inv_pos.2 (Real.sqrt_pos.2 (one_add_norm_sq_pos y))

theorem continuous_sphereScale : Continuous (sphereScale (n := n)) :=
  ((continuous_const.add (continuous_norm.pow 2)).sqrt).inv₀ fun y =>
    (Real.sqrt_pos.2 (one_add_norm_sq_pos y)).ne'

theorem sphereScale_sq (y : EuclideanSpace ℝ (Fin n)) :
    sphereScale y ^ 2 * (1 + ‖y‖ ^ 2) = 1 := by
  rw [sphereScale, inv_pow, Real.sq_sqrt (one_add_norm_sq_pos y).le]
  exact inv_mul_cancel₀ (one_add_norm_sq_pos y).ne'

/-- If `a > 0`, `b ≥ 0` and `a² + b² = 1`, then `1/√(1 + (b/a)²) = a`. -/
theorem sphereScale_eq {a : ℝ} (ha : 0 < a) {y : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hy : ‖y‖ = b / a) (hab : a ^ 2 + b ^ 2 = 1) : sphereScale y = a := by
  have h : 1 + ‖y‖ ^ 2 = (a⁻¹) ^ 2 := by
    rw [hy, div_pow, inv_pow]
    field_simp
    linarith
  rw [sphereScale, h, Real.sqrt_sq (inv_nonneg.2 ha.le), inv_inv]

theorem norm_sq_add_of_scale {x y z : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hz : ‖z‖ = ‖y‖) : ‖sphereScale y • x‖ ^ 2 + ‖sphereScale y • z‖ ^ 2 = 1 := by
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_of_nonneg (sphereScale_pos y).le, hx, hz]
  linear_combination sphereScale_sq y

/-- The map of the first copy: `(x, y) ↦ (x, θ_x(y))/√(1 + |y|²)`. -/
def SigmaPiece.toRoundFirst : C(SigmaPiece n, RoundSphere n) :=
  ⟨fun p => RoundSphere.mk (sphereScale p.snd • p.fst)
    (sphereScale p.snd • sigmaTheta p.fst p.snd)
      (norm_sq_add_of_scale p.norm_fst (norm_sigmaTheta p.norm_fst p.snd)),
    RoundSphere.continuous_mk
      ((continuous_sphereScale.comp SigmaPiece.continuous_snd).smul SigmaPiece.continuous_fst)
      ((continuous_sphereScale.comp SigmaPiece.continuous_snd).smul (continuous_sigmaTheta.comp
        (SigmaPiece.continuous_fst.prodMk SigmaPiece.continuous_snd))) _⟩

/-- The map of the second copy: `(x, y) ↦ (y, x)/√(1 + |y|²)`. -/
def SigmaPiece.toRoundSecond : C(SigmaPiece n, RoundSphere n) :=
  ⟨fun p => RoundSphere.mk (sphereScale p.snd • p.snd) (sphereScale p.snd • p.fst)
      ((add_comm _ _).trans (norm_sq_add_of_scale p.norm_fst rfl)),
    RoundSphere.continuous_mk
      ((continuous_sphereScale.comp SigmaPiece.continuous_snd).smul SigmaPiece.continuous_snd)
      ((continuous_sphereScale.comp SigmaPiece.continuous_snd).smul SigmaPiece.continuous_fst)
      _⟩

theorem SigmaPiece.toRoundFirst_val (p : SigmaPiece n) :
    (SigmaPiece.toRoundFirst p).val =
      (sphereScale p.snd • p.fst, sphereScale p.snd • sigmaTheta p.fst p.snd) :=
  rfl

theorem SigmaPiece.toRoundSecond_val (p : SigmaPiece n) :
    (SigmaPiece.toRoundSecond p).val = (sphereScale p.snd • p.snd, sphereScale p.snd • p.fst) :=
  rfl

namespace SigmaSpace

variable (n) in
theorem oneGlue (a : SigmaTorus n) :
    SigmaPiece.toRoundFirst a.val = SigmaPiece.toRoundSecond ((sigmaPhi n ^ (1 : ℤ)) a).val := by
    rw [zpow_one]
    refine RoundSphere.val_injective ?_
    rw [SigmaPiece.toRoundFirst_val, SigmaPiece.toRoundSecond_val]
    have h1 : ‖((sigmaPhi n) a).val.snd‖ = ‖a.val.snd‖ := by
      change ‖a.fst‖ = ‖a.snd‖
      rw [a.norm_fst, a.norm_snd]
    have h2 : sphereScale ((sigmaPhi n) a).val.snd = sphereScale a.val.snd := by
      unfold sphereScale
      rw [h1]
    rw [h2]
    rfl

variable (n) in
/-- The map `Σ_1^{2n-1} → S^{2n-1}`. -/
def oneMap : C(SigmaSpace n 1, RoundSphere n) :=
  desc SigmaPiece.toRoundFirst SigmaPiece.toRoundSecond (oneGlue n)

/-- Cancelling a positive scale factor. -/
theorem eq_of_smul_eq {c : ℝ} (hc : 0 < c) {u v : EuclideanSpace ℝ (Fin n)}
    (h : c • u = c • v) : u = v :=
  smul_right_injective _ hc.ne' h

theorem oneMap_bijective : Function.Bijective (oneMap n) := by
  -- norms of the two components
  have hn1 : ∀ p : SigmaPiece n, ‖sphereScale p.snd • p.fst‖ = sphereScale p.snd := fun p => by
    rw [norm_smul, p.norm_fst, mul_one, Real.norm_of_nonneg (sphereScale_pos _).le]
  have hn2 : ∀ p : SigmaPiece n,
      ‖sphereScale p.snd • sigmaTheta p.fst p.snd‖ = sphereScale p.snd * ‖p.snd‖ := fun p => by
    rw [norm_smul, norm_sigmaTheta p.norm_fst, Real.norm_of_nonneg (sphereScale_pos _).le]
  have hn3 : ∀ p : SigmaPiece n,
      ‖sphereScale p.snd • p.snd‖ = sphereScale p.snd * ‖p.snd‖ := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (sphereScale_pos _).le]
  refine ⟨injective_desc _ _ _ ?_ ?_ ?_, surjective_desc _ _ _ fun w => ?_⟩
  · intro p q h
    have h' := congrArg RoundSphere.val h
    rw [SigmaPiece.toRoundSecond_val, SigmaPiece.toRoundSecond_val, Prod.mk.injEq] at h'
    have hs : sphereScale p.snd = sphereScale q.snd := by
      rw [← hn1 p, ← hn1 q, h'.2]
    rw [hs] at h'
    exact SigmaPiece.ext (eq_of_smul_eq (sphereScale_pos _) h'.2)
      (eq_of_smul_eq (sphereScale_pos _) h'.1)
  · intro p _ q _ h
    have h' := congrArg RoundSphere.val h
    rw [SigmaPiece.toRoundFirst_val, SigmaPiece.toRoundFirst_val, Prod.mk.injEq] at h'
    have hs : sphereScale p.snd = sphereScale q.snd := by
      rw [← hn1 p, ← hn1 q, h'.1]
    rw [hs] at h'
    have hx := eq_of_smul_eq (sphereScale_pos _) h'.1
    have hy := eq_of_smul_eq (sphereScale_pos _) h'.2
    rw [hx] at hy
    refine SigmaPiece.ext hx ?_
    rw [← sigmaTheta_sigmaTheta p.norm_fst p.snd, hx, hy,
      sigmaTheta_sigmaTheta q.norm_fst]
  · intro p hp q h
    have h' := congrArg RoundSphere.val h
    rw [SigmaPiece.toRoundFirst_val, SigmaPiece.toRoundSecond_val, Prod.mk.injEq] at h'
    have hlt : ‖p.snd‖ < 1 := lt_of_le_of_ne p.norm_snd_le hp
    have e1 := congrArg norm h'.1
    have e2 := congrArg norm h'.2
    rw [hn1, hn3] at e1
    rw [hn2, hn1] at e2
    have hq := q.norm_snd_le
    have hsp := sphereScale_pos p.snd
    have hsq := sphereScale_pos q.snd
    nlinarith [mul_le_mul_of_nonneg_left hq hsq.le, mul_lt_mul_of_pos_left hlt hsp]
  · obtain ⟨⟨u, v⟩, h⟩ := w
    change ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 at h
    rcases lt_or_ge ‖v‖ ‖u‖ with huv | huv
    · -- the first copy
      have hu : 0 < ‖u‖ := (norm_nonneg v).trans_lt huv
      have hx : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu.ne']
      let x := ‖u‖⁻¹ • u
      let y := sigmaTheta x (‖u‖⁻¹ • v)
      have hy : ‖y‖ = ‖v‖ / ‖u‖ := by
        rw [norm_sigmaTheta hx, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
      have hy1 : ‖y‖ ≤ 1 := by
        rw [hy, div_le_one hu]
        exact huv.le
      have hs : sphereScale y = ‖u‖ := sphereScale_eq hu hy h
      refine .inl ⟨SigmaPiece.mk x y hx hy1, RoundSphere.val_injective ?_⟩
      rw [SigmaPiece.toRoundFirst_val]
      simp only [SigmaPiece.mk_fst, SigmaPiece.mk_snd, hs, y, sigmaTheta_sigmaTheta hx, x,
        smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
      rfl
    · -- the second copy
      have hv : 0 < ‖v‖ := by
        by_contra h0
        have h0' : ‖v‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
        have : ‖u‖ = 0 := le_antisymm (h0' ▸ huv) (norm_nonneg _)
        rw [this, h0'] at h
        norm_num at h
      have hx : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
      have hy : ‖‖v‖⁻¹ • u‖ = ‖u‖ / ‖v‖ := by
        rw [norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
      have hy1 : ‖‖v‖⁻¹ • u‖ ≤ 1 := by
        rw [hy, div_le_one hv]
        exact huv
      have hs : sphereScale (‖v‖⁻¹ • u) = ‖v‖ := sphereScale_eq hv hy (by linarith)
      refine .inr ⟨SigmaPiece.mk _ _ hx hy1, RoundSphere.val_injective ?_⟩
      rw [SigmaPiece.toRoundSecond_val]
      simp only [SigmaPiece.mk_fst, SigmaPiece.mk_snd, hs, smul_smul, mul_inv_cancel₀ hv.ne',
        one_smul]
      rfl

/-- **`Σ_1^{2n-1} ≈ S^{2n-1}` as `O(n)`-spaces** (Bredon, p. 51): the case `k = 1` gives the linear
action of `O(n)` on `S^{2n-1} ⊆ ℝⁿ × ℝⁿ`, diagonal on `ℝⁿ × ℝⁿ`. -/
def oneEquiv :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n 1) (RoundSphere n) where
  toHomeomorph := homeomorphOfDesc _ _ (oneGlue n) oneMap_bijective
  map_smul' A z := by
    rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine RoundSphere.val_injective ?_
      change (sphereScale (A • p.snd) • (A • p.fst),
        sphereScale (A • p.snd) • sigmaTheta (A • p.fst) (A • p.snd)) =
        (A • (sphereScale p.snd • p.fst), A • (sphereScale p.snd • sigmaTheta p.fst p.snd))
      rw [smul_comm A (sphereScale p.snd) p.fst, smul_comm A (sphereScale p.snd),
        ← smul_sigmaTheta, sphereScale, sphereScale, norm_orthogonalGroup_smul]
    · refine RoundSphere.val_injective ?_
      change (sphereScale (A • p.snd) • (A • p.snd), sphereScale (A • p.snd) • (A • p.fst)) =
        (A • (sphereScale p.snd • p.snd), A • (sphereScale p.snd • p.fst))
      rw [smul_comm A (sphereScale p.snd) p.fst, smul_comm A (sphereScale p.snd),
        sphereScale, sphereScale, norm_orthogonalGroup_smul]

end SigmaSpace

end TopComb
