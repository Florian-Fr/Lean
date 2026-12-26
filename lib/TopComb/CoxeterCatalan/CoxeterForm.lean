module

public import TopComb.CoxeterCatalan.MovedSpace

/-!
# The bilinear form of an isometry

Let `c` be a linear isometry of a real inner product space `V` of finite dimension and `M(c)` its
moved space, the image of `1 - c`. For `x, y ∈ M(c)` let
`E x y = ⟪x, z⟫`, where `z - c z = y`; this does not depend on `z`. So `E x y = ⟪x, (1 - c)⁻¹ y⟫`,
and `E x y + E y x = ⟪x, y⟫`. For a Coxeter element `c` of a Weyl group this is, up to factors, the
Euler form of the representations of a Dynkin quiver.

* `TopComb.CoxeterCatalan.coxForm`: the form `E`.
* `TopComb.CoxeterCatalan.coxForm_add_swap`: `E x y + E y x = ⟪x, y⟫`.
* `TopComb.CoxeterCatalan.AbsLE.coxForm_eq`: if `w ≤ c`, the form of `w` is the restriction of the
  form of `c`.
* `TopComb.CoxeterCatalan.mem_movedSpace_vrefl_mul_iff`: for `x, v ∈ M(c)`, `v ≠ 0`, the moved space
  of the product of the reflection at `v` with `c` contains `x` if and only if `E x v = 0`. So the
  product of the reflections at `v` and `x` is below `c` if and only if `E x v = 0`.
-/

@[expose] public section

open Module Submodule
open scoped RealInnerProductSpace

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {c g w : V ≃ₗᵢ[ℝ] V} {u v x y z : V}

theorem mem_movedSpace_iff_sub : y ∈ movedSpace c ↔ ∃ z, z - c z = y := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    change -z - c (-z) = c z - z
    rw [map_neg]
    abel
  · rintro ⟨z, rfl⟩
    exact neg_sub (c z) z ▸ neg_mem (apply_sub_mem_movedSpace c z)

theorem sub_apply_mem_movedSpace (c : V ≃ₗᵢ[ℝ] V) (z : V) : z - c z ∈ movedSpace c :=
  mem_movedSpace_iff_sub.2 ⟨z, rfl⟩

open Classical in
/-- **The bilinear form of an isometry** `c`: for `x, y` in the moved space it is
`⟪x, (1 - c)⁻¹ y⟫`. -/
noncomputable def coxForm (c : V ≃ₗᵢ[ℝ] V) (x y : V) : ℝ :=
  if h : ∃ z, z - c z = y then ⟪x, h.choose⟫ else 0

/-- The defining property of the form. -/
theorem coxForm_sub (hx : x ∈ movedSpace c) (z : V) : coxForm c x (z - c z) = ⟪x, z⟫ := by
  have h : ∃ z', z' - c z' = z - c z := ⟨z, rfl⟩
  rw [coxForm, dite_eq_left h, ← sub_eq_zero, ← inner_sub_right]
  refine inner_eq_zero_of_mem hx ?_
  have h₁ := h.choose_spec
  rw [map_sub]
  generalize h.choose = z' at *
  rw [← sub_eq_zero] at h₁ ⊢
  rw [← neg_eq_zero, ← h₁]
  abel

theorem coxForm_add_left (x x' y : V) : coxForm c (x + x') y = coxForm c x y + coxForm c x' y := by
  unfold coxForm
  split_ifs
  · exact inner_add_left _ _ _
  · simp

theorem coxForm_smul_left (a : ℝ) (x y : V) : coxForm c (a • x) y = a * coxForm c x y := by
  unfold coxForm
  split_ifs
  · exact real_inner_smul_left _ _ _
  · simp

theorem coxForm_neg_left (x y : V) : coxForm c (-x) y = -coxForm c x y := by
  rw [← neg_one_smul ℝ x, coxForm_smul_left, neg_one_mul]

theorem coxForm_add_right (hx : x ∈ movedSpace c) (hy : y ∈ movedSpace c)
    (hz : z ∈ movedSpace c) : coxForm c x (y + z) = coxForm c x y + coxForm c x z := by
  obtain ⟨u, rfl⟩ := mem_movedSpace_iff_sub.1 hy
  obtain ⟨v, rfl⟩ := mem_movedSpace_iff_sub.1 hz
  have : u - c u + (v - c v) = (u + v) - c (u + v) := by
    rw [map_add]
    abel
  rw [this, coxForm_sub hx, coxForm_sub hx, coxForm_sub hx, inner_add_right]

theorem coxForm_smul_right (hx : x ∈ movedSpace c) (hy : y ∈ movedSpace c) (a : ℝ) :
    coxForm c x (a • y) = a * coxForm c x y := by
  obtain ⟨u, rfl⟩ := mem_movedSpace_iff_sub.1 hy
  rw [smul_sub, ← map_smul, coxForm_sub hx, coxForm_sub hx, real_inner_smul_right]

theorem coxForm_neg_right (hx : x ∈ movedSpace c) (hy : y ∈ movedSpace c) :
    coxForm c x (-y) = -coxForm c x y := by
  rw [← neg_one_smul ℝ y, coxForm_smul_right hx hy, neg_one_mul]

theorem coxForm_zero_right (hx : x ∈ movedSpace c) : coxForm c x 0 = 0 := by
  have := coxForm_sub hx 0
  rwa [map_zero, sub_zero, inner_zero_right] at this

/-- **The symmetrization of the form is the inner product.** -/
theorem coxForm_add_swap (hx : x ∈ movedSpace c) (hy : y ∈ movedSpace c) :
    coxForm c x y + coxForm c y x = ⟪x, y⟫ := by
  obtain ⟨u, hu⟩ := mem_movedSpace_iff_sub.1 hx
  obtain ⟨v, hv⟩ := mem_movedSpace_iff_sub.1 hy
  have h₁ : coxForm c x y = ⟪x, v⟫ := hv ▸ coxForm_sub hx v
  have h₂ : coxForm c y x = ⟪y, u⟫ := hu ▸ coxForm_sub hy u
  rw [h₁, h₂, ← hu, ← hv]
  simp only [inner_sub_left, inner_sub_right, c.inner_map_map]
  rw [real_inner_comm u v, real_inner_comm u (c v)]
  ring

theorem coxForm_self (hx : x ∈ movedSpace c) : coxForm c x x = ⟪x, x⟫ / 2 := by
  linarith [coxForm_add_swap hx hx]

/-- The form of a conjugate. -/
theorem coxForm_conj (hx : x ∈ movedSpace c) (hy : y ∈ movedSpace c) :
    coxForm (g * c * g⁻¹) (g x) (g y) = coxForm c x y := by
  obtain ⟨u, rfl⟩ := mem_movedSpace_iff_sub.1 hy
  have : g (u - c u) = g u - (g * c * g⁻¹) (g u) := by
    rw [mul_apply, mul_apply, inv_apply_apply, map_sub]
  rw [this, coxForm_sub (mem_movedSpace_conj.2 hx), coxForm_sub hx, g.inner_map_map]

/-- The form of the inverse is the form with the arguments exchanged. -/
theorem coxForm_inv (hx : x ∈ movedSpace c) (hy : y ∈ movedSpace c) :
    coxForm c⁻¹ x y = coxForm c y x := by
  have h := coxForm_add_swap hx hy
  obtain ⟨u, rfl⟩ := mem_movedSpace_iff_sub.1 hy
  have h₁ : u - c u = -(c u) - c⁻¹ (-(c u)) := by
    rw [map_neg, inv_apply_apply]
    abel
  rw [coxForm_sub hx, inner_sub_right] at h
  rw [h₁, coxForm_sub (by rwa [movedSpace_inv]), ← h₁, inner_neg_right]
  linarith

variable [FiniteDimensional ℝ V]

/-- **The form of an element below `c` is the restriction of the form of `c`.** -/
theorem AbsLE.coxForm_eq (h : AbsLE w c) (hx : x ∈ movedSpace w) (hy : y ∈ movedSpace w) :
    coxForm w x y = coxForm c x y := by
  obtain ⟨u, rfl⟩ := mem_movedSpace_iff_sub.1 hy
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.1 ((h.fixedSpace_sup_eq_top ▸ mem_top :
    u ∈ fixedSpace w ⊔ fixedSpace (w⁻¹ * c)))
  have h₁ : p + q - w (p + q) = q - w q := by
    rw [map_add, mem_fixedSpace.1 hp]
    abel
  rw [h₁, coxForm_sub hx, ← mem_fixedSpace_inv_mul.1 hq, coxForm_sub (h.movedSpace_le hx)]

/-- **The form and the reflections**: the moved space of `r c`, where `r` is the reflection at
`v ∈ M(c)`, consists of the vectors `x ∈ M(c)` with `E x v = 0`. -/
theorem mem_movedSpace_vrefl_mul_iff (hv0 : v ≠ 0) (hv : v ∈ movedSpace c) (hx : x ∈ movedSpace c) :
    x ∈ movedSpace (vrefl v * c) ↔ coxForm c x v = 0 := by
  have hr : AbsLE (vrefl v) c := (absLE_vrefl_iff hv0).2 hv
  have hF : ∀ u, u ∈ fixedSpace (vrefl v * c) ↔ c u - u ∈ ℝ ∙ v := fun u => by
    have := hr.apply_eq_iff (x := u)
    rw [movedSpace_vrefl hv0] at this
    rw [← this, ← AbsLE.mem_fixedSpace_inv_mul, vrefl_inv]
  obtain ⟨z, hz⟩ := mem_movedSpace_iff_sub.1 hv
  have h₁ : coxForm c x v = ⟪x, z⟫ := hz ▸ coxForm_sub hx z
  rw [h₁]
  constructor
  · intro h
    refine inner_eq_zero_of_mem h (mem_fixedSpace.1 ((hF z).2 ?_))
    rw [← neg_sub, hz]
    exact neg_mem (mem_span_singleton_self v)
  · intro h
    rw [← orthogonal_fixedSpace, mem_orthogonal']
    intro u hu
    obtain ⟨a, ha⟩ := mem_span_singleton.1 ((hF u).1 hu)
    have h₂ : c (u + a • z) = u + a • z := by
      rw [map_add, map_smul, ← sub_eq_zero]
      have : c u + a • c z - (u + a • z) = (c u - u) - a • (z - c z) := by
        rw [smul_sub]
        abel
      rw [this, hz, ha, sub_self]
    have h₃ := inner_eq_zero_of_mem hx h₂
    rw [inner_add_right, real_inner_smul_right, h, mul_zero, add_zero] at h₃
    exact h₃

/-- The moved space of `c r`, where `r` is the reflection at `v ∈ M(c)`, consists of the vectors
`x ∈ M(c)` with `E v x = 0`. -/
theorem mem_movedSpace_mul_vrefl_iff (hv0 : v ≠ 0) (hv : v ∈ movedSpace c) (hx : x ∈ movedSpace c) :
    x ∈ movedSpace (c * vrefl v) ↔ coxForm c v x = 0 := by
  have h : (c * vrefl v)⁻¹ = vrefl v * c⁻¹ := by rw [mul_inv_rev, vrefl_inv]
  rw [← coxForm_inv hx hv, ← movedSpace_inv, h]
  exact mem_movedSpace_vrefl_mul_iff hv0 (by rwa [movedSpace_inv]) (by rwa [movedSpace_inv])

/-- The product of the reflections at `v` and `x` is below `c` if and only if `E x v = 0`. -/
theorem absLE_vrefl_mul_vrefl_iff (hv0 : v ≠ 0) (hx0 : x ≠ 0) (hv : v ∈ movedSpace c)
    (hx : x ∈ movedSpace c) (hne : x ∉ ℝ ∙ v) :
    AbsLE (vrefl v * vrefl x) c ↔ coxForm c x v = 0 := by
  have hr : AbsLE (vrefl v) c := (absLE_vrefl_iff hv0).2 hv
  rw [← mem_movedSpace_vrefl_mul_iff hv0 hv hx, ← absLE_vrefl_iff hx0]
  constructor
  · intro h
    have h₁ : AbsLE (vrefl v) (vrefl v * vrefl x) := by
      have h₂ : movedRank (vrefl v * vrefl x) = 2 := by
        have := (movedRank_prod_eq_length_iff (l := [v, x])).2 (by
          have h₃ := (LinearIndependent.pair_iff' (x := v) (y := x) hv0).2 fun a ha =>
            hne (mem_span_singleton.2 ⟨a, ha⟩)
          convert h₃ using 1
          funext i
          fin_cases i <;> rfl)
        simpa using this
      rw [AbsLE, vrefl_inv, vrefl_mul_cancel_left, movedRank_vrefl hv0, movedRank_vrefl hx0, h₂]
    have := h₁.inv_mul_mono h
    rwa [vrefl_inv, vrefl_mul_cancel_left] at this
  · intro h
    rw [← vrefl_inv v] at h
    exact (hr.mul_of_inv_mul h).2

end TopComb.CoxeterCatalan
