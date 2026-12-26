module

public import TopComb.Arrangement.Deligne.ReflectionGroup
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The moved space of an isometry and the absolute order of the orthogonal group

Let `V` be a real inner product space of finite dimension. The moved space `M(g)` of a linear
isometry `g` is the image of `g - 1`; it is the orthogonal complement of the space of the fixed
vectors. Its dimension is the least number of reflections with product `g`.

* `TopComb.CoxeterCatalan.movedSpace`, `TopComb.CoxeterCatalan.movedRank`: the moved space and its
  dimension.
* `TopComb.CoxeterCatalan.movedRank_vrefl_mul`: if `v ≠ 0` is in the moved space of `g`, then the
  product of `g` with the reflection at `v` has a moved space of dimension one less.
* `TopComb.CoxeterCatalan.movedRank_prod_eq_length_iff`: **a product of `k` reflections has a moved
  space of dimension `k` if and only if the normal vectors are linearly independent** (R. Carter).
* `TopComb.CoxeterCatalan.AbsLE`: the relation `g ≤ h` if `dim M(g) + dim M(g⁻¹ h) = dim M(h)`.
* `TopComb.CoxeterCatalan.AbsLE.eq_of_movedSpace_eq`: **an isometry below `h` is determined by its
  moved space** (T. Brady and C. Watt).
* `TopComb.CoxeterCatalan.exists_absLE_movedSpace_eq`: every subspace of `M(h)` is the moved space
  of an isometry below `h`.
* `TopComb.CoxeterCatalan.OrthogonalOrder.iicOrderIso`: **the interval `[1, h]` of the absolute
  order of the orthogonal group is isomorphic to the lattice of the subspaces of `M(h)`.**

## References

* R. W. Carter, *Conjugacy classes in the Weyl group*, Compositio Math. 25 (1972), 1–59.
* T. Brady and C. Watt, *A partial order on the orthogonal group*, Comm. Algebra 30 (2002),
  3749–3754.
-/

@[expose] public section

open Module Submodule
open scoped RealInnerProductSpace

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Moved and fixed vectors -/

/-- **The moved space** of a linear isometry `g`: the image of `g - 1`. -/
noncomputable def movedSpace (g : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V :=
  LinearMap.range ((g.toLinearEquiv : V →ₗ[ℝ] V) - LinearMap.id)

/-- The space of the fixed vectors of a linear isometry. -/
noncomputable def fixedSpace (g : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V :=
  LinearMap.ker ((g.toLinearEquiv : V →ₗ[ℝ] V) - LinearMap.id)

variable {g h k : V ≃ₗᵢ[ℝ] V} {v w x y : V}

theorem mem_movedSpace : v ∈ movedSpace g ↔ ∃ x, g x - x = v := Iff.rfl

theorem apply_sub_mem_movedSpace (g : V ≃ₗᵢ[ℝ] V) (x : V) : g x - x ∈ movedSpace g := ⟨x, rfl⟩

theorem mem_fixedSpace : x ∈ fixedSpace g ↔ g x = x := by
  change g x - x = 0 ↔ _
  exact sub_eq_zero

theorem mul_apply (g h : V ≃ₗᵢ[ℝ] V) (x : V) : (g * h) x = g (h x) := rfl

theorem one_apply (x : V) : (1 : V ≃ₗᵢ[ℝ] V) x = x := rfl

@[simp] theorem inv_apply_apply (g : V ≃ₗᵢ[ℝ] V) (x : V) : g⁻¹ (g x) = x := g.symm_apply_apply x

theorem apply_inv_apply (g : V ≃ₗᵢ[ℝ] V) (x : V) : g (g⁻¹ x) = x := g.apply_symm_apply x

theorem inner_apply_left (g : V ≃ₗᵢ[ℝ] V) (x y : V) : ⟪g x, y⟫ = ⟪x, g⁻¹ y⟫ := by
  rw [← g.inner_map_map x, apply_inv_apply]

/-- The fixed vectors are the vectors orthogonal to the moved space. -/
theorem orthogonal_movedSpace (g : V ≃ₗᵢ[ℝ] V) : (movedSpace g)ᗮ = fixedSpace g := by
  ext x
  rw [mem_orthogonal, mem_fixedSpace]
  constructor
  · intro hx
    have h₁ : ∀ y, ⟪y, g⁻¹ x - x⟫ = 0 := fun y => by
      have := hx _ (apply_sub_mem_movedSpace g y)
      rw [inner_sub_left, inner_apply_left] at this
      rw [inner_sub_right, this]
    have h₂ : g⁻¹ x = x := sub_eq_zero.1 (inner_self_eq_zero.1 (h₁ (g⁻¹ x - x)))
    rw [← h₂, apply_inv_apply, h₂]
  · rintro hx _ ⟨y, rfl⟩
    change ⟪g y - y, x⟫ = 0
    rw [inner_sub_left, sub_eq_zero]
    nth_rw 1 [← hx]
    exact g.inner_map_map y x

theorem inner_eq_zero_of_mem (hx : x ∈ movedSpace g) (hy : g y = y) : ⟪x, y⟫ = 0 := by
  have := mem_fixedSpace.2 hy
  rw [← orthogonal_movedSpace] at this
  exact mem_orthogonal _ _ |>.1 this x hx

@[simp] theorem movedSpace_one : movedSpace (1 : V ≃ₗᵢ[ℝ] V) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  exact (mem_bot ℝ).2 (sub_self x)

theorem movedSpace_eq_bot_iff : movedSpace g = ⊥ ↔ g = 1 := by
  refine ⟨fun hg => LinearIsometryEquiv.ext fun x => ?_, fun hg => hg ▸ movedSpace_one⟩
  have := apply_sub_mem_movedSpace g x
  rw [hg, mem_bot] at this
  exact sub_eq_zero.1 this

@[simp] theorem movedSpace_inv (g : V ≃ₗᵢ[ℝ] V) : movedSpace g⁻¹ = movedSpace g := by
  have key : ∀ g : V ≃ₗᵢ[ℝ] V, movedSpace g⁻¹ ≤ movedSpace g := by
    rintro g _ ⟨x, rfl⟩
    refine ⟨-(g⁻¹ x), ?_⟩
    change g (-(g⁻¹ x)) - -(g⁻¹ x) = g⁻¹ x - x
    rw [map_neg, apply_inv_apply]
    abel
  refine le_antisymm (key g) ?_
  have := key g⁻¹
  rwa [inv_inv] at this

theorem movedSpace_mul_le (g h : V ≃ₗᵢ[ℝ] V) :
    movedSpace (g * h) ≤ movedSpace g ⊔ movedSpace h := by
  rintro _ ⟨x, rfl⟩
  have : g (h x) - x = (g (h x) - h x) + (h x - x) := by abel
  change g (h x) - x ∈ _
  rw [this]
  exact add_mem (mem_sup_left (apply_sub_mem_movedSpace g _))
    (mem_sup_right (apply_sub_mem_movedSpace h _))

theorem movedSpace_conj (g h : V ≃ₗᵢ[ℝ] V) :
    movedSpace (h * g * h⁻¹) = (movedSpace g).map (h.toLinearEquiv : V →ₗ[ℝ] V) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, apply_sub_mem_movedSpace g (h⁻¹ x), ?_⟩
    change h (g (h⁻¹ x) - h⁻¹ x) = h (g (h⁻¹ x)) - x
    rw [map_sub, apply_inv_apply]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨h x, ?_⟩
    change h (g (h⁻¹ (h x))) - h x = h (g x - x)
    rw [map_sub, inv_apply_apply]

theorem mem_movedSpace_conj : h v ∈ movedSpace (h * g * h⁻¹) ↔ v ∈ movedSpace g := by
  rw [movedSpace_conj]
  constructor
  · rintro ⟨w, hw, h₁⟩
    exact h.injective h₁ ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-! ### Reflections -/

theorem vrefl_inv (v : V) : (vrefl v)⁻¹ = vrefl v := inv_eq_of_mul_eq_one_left (vrefl_mul_self v)

@[simp] theorem vrefl_vrefl (v x : V) : vrefl v (vrefl v x) = x :=
  Submodule.reflection_reflection (Submodule.span ℝ {v})ᗮ x

@[simp] theorem vrefl_mul_cancel_left (v : V) (g : V ≃ₗᵢ[ℝ] V) : vrefl v * (vrefl v * g) = g := by
  rw [← mul_assoc, vrefl_mul_self, one_mul]

theorem vrefl_eq_self_iff (hv : v ≠ 0) : vrefl v x = x ↔ ⟪v, x⟫ = 0 := by
  rw [vrefl_apply, sub_eq_self, smul_eq_zero, or_iff_left hv, div_eq_zero_iff,
    or_iff_left (inner_self_ne_zero.2 hv), mul_eq_zero, or_iff_right two_ne_zero]

theorem movedSpace_vrefl (hv : v ≠ 0) : movedSpace (vrefl v) = ℝ ∙ v := by
  ext w
  rw [mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨-(2 * ⟪v, x⟫ / ⟪v, v⟫), ?_⟩
    change _ = vrefl v x - x
    rw [vrefl_apply, neg_smul]
    abel
  · rintro ⟨a, rfl⟩
    refine ⟨(-a / 2) • v, ?_⟩
    change vrefl v ((-a / 2) • v) - (-a / 2) • v = _
    rw [map_smul, vrefl_self hv, smul_neg, ← neg_smul, ← sub_smul]
    congr 1
    ring

/-- If `v = g x - x`, the reflection at `v` maps `g x` to `x`. -/
theorem vrefl_sub_apply (g : V ≃ₗᵢ[ℝ] V) (x : V) : vrefl (g x - x) (g x) = x :=
  reflection_sub (g.norm_map x)

/-- The dimension of the moved space. It is the codimension of the space of the fixed vectors, and
the least number of reflections with product `g`. -/
noncomputable def movedRank (g : V ≃ₗᵢ[ℝ] V) : ℕ := finrank ℝ (movedSpace g)

@[simp] theorem movedRank_one : movedRank (1 : V ≃ₗᵢ[ℝ] V) = 0 := by
  rw [movedRank, movedSpace_one, finrank_bot]

@[simp] theorem movedRank_inv (g : V ≃ₗᵢ[ℝ] V) : movedRank g⁻¹ = movedRank g := by
  rw [movedRank, movedSpace_inv, movedRank]

theorem movedRank_conj (g h : V ≃ₗᵢ[ℝ] V) : movedRank (h * g * h⁻¹) = movedRank g := by
  rw [movedRank, movedSpace_conj]
  exact h.toLinearEquiv.finrank_map_eq _

theorem movedRank_vrefl (hv : v ≠ 0) : movedRank (vrefl v) = 1 := by
  rw [movedRank, movedSpace_vrefl hv, finrank_span_singleton hv]

/-- Conjugation by an element: the moved ranks of `g h` and `h g` agree. -/
theorem movedRank_mul_comm (g h : V ≃ₗᵢ[ℝ] V) : movedRank (g * h) = movedRank (h * g) := by
  rw [← movedRank_conj (h * g) g]
  congr 1
  group

variable [FiniteDimensional ℝ V]

theorem orthogonal_fixedSpace (g : V ≃ₗᵢ[ℝ] V) : (fixedSpace g)ᗮ = movedSpace g := by
  rw [← orthogonal_movedSpace, orthogonal_orthogonal]

theorem movedRank_add_finrank_fixedSpace (g : V ≃ₗᵢ[ℝ] V) :
    movedRank g + finrank ℝ (fixedSpace g) = finrank ℝ V := by
  rw [← orthogonal_movedSpace]
  exact finrank_add_finrank_orthogonal _

@[simp] theorem movedRank_eq_zero_iff : movedRank g = 0 ↔ g = 1 := by
  rw [movedRank, finrank_eq_zero, movedSpace_eq_bot_iff]

theorem movedRank_mul_le (g h : V ≃ₗᵢ[ℝ] V) :
    movedRank (g * h) ≤ movedRank g + movedRank h :=
  (finrank_mono (movedSpace_mul_le g h)).trans (finrank_add_le_finrank_add_finrank _ _)

/-- **Splitting off a reflection.** If `v ≠ 0` is in the moved space of `g`, then the product of `g`
with the reflection at `v` has a moved space of dimension one less. -/
theorem movedRank_vrefl_mul (hv : v ≠ 0) (hg : v ∈ movedSpace g) :
    movedRank (vrefl v * g) + 1 = movedRank g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := mem_movedSpace.1 hg
    have h₁ : fixedSpace g ≤ fixedSpace (vrefl v * g) := fun y hy => by
      rw [mem_fixedSpace] at hy ⊢
      rw [mul_apply, hy, vrefl_eq_self_iff hv]
      exact inner_eq_zero_of_mem hg hy
    have h₂ : x ∈ fixedSpace (vrefl v * g) := by
      rw [mem_fixedSpace, mul_apply, ← hx]
      exact vrefl_sub_apply g x
    have h₃ : x ∉ fixedSpace g := fun h₃ => hv (by rw [← hx, mem_fixedSpace.1 h₃, sub_self])
    have h₄ := finrank_lt_finrank_of_lt (lt_of_le_of_ne h₁ fun e => h₃ (e ▸ h₂))
    have h₅ := movedRank_add_finrank_fixedSpace g
    have h₆ := movedRank_add_finrank_fixedSpace (vrefl v * g)
    omega
  · have := movedRank_mul_le (vrefl v) (vrefl v * g)
    rw [vrefl_mul_cancel_left, movedRank_vrefl hv] at this
    omega

theorem movedRank_mul_vrefl (hv : v ≠ 0) (hg : v ∈ movedSpace g) :
    movedRank (g * vrefl v) + 1 = movedRank g := by
  rw [movedRank_mul_comm]
  exact movedRank_vrefl_mul hv hg

/-! ### Products of reflections -/

omit [FiniteDimensional ℝ V] in
theorem movedSpace_prod_vrefl_le (l : List V) :
    movedSpace (l.map vrefl).prod ≤ span ℝ {v | v ∈ l} := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    refine (movedSpace_mul_le _ _).trans (sup_le ?_ (ih.trans (span_mono fun w hw => by
      exact List.mem_cons_of_mem _ hw)))
    by_cases hv : v = 0
    · have : vrefl v = 1 := LinearIsometryEquiv.ext fun x => by
        rw [vrefl_apply, hv, smul_zero, sub_zero, one_apply]
      rw [this, movedSpace_one]
      exact bot_le
    · rw [movedSpace_vrefl hv, span_singleton_le_iff_mem]
      exact subset_span List.mem_cons_self

theorem movedRank_prod_vrefl_le (l : List V) : movedRank (l.map vrefl).prod ≤ l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine (movedRank_mul_le _ _).trans ?_
    by_cases hv : v = 0
    · have : vrefl v = 1 := LinearIsometryEquiv.ext fun x => by
        rw [vrefl_apply, hv, smul_zero, sub_zero, one_apply]
      rw [this, movedRank_one]
      omega
    · rw [movedRank_vrefl hv]
      omega

/-- The moved space of a product of reflections at linearly independent vectors is the span of these
vectors. -/
theorem movedSpace_prod_vrefl {l : List V} (hl : LinearIndependent ℝ l.get) :
    movedSpace (l.map vrefl).prod = span ℝ {v | v ∈ l} := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hl' : LinearIndependent ℝ (Fin.cons v l.get : Fin (l.length + 1) → V) := by
      convert hl using 1
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    rw [linearIndependent_finCons] at hl'
    have hr : Set.range l.get = {w | w ∈ l} := Set.range_list_get l
    rw [hr] at hl'
    have hv : v ≠ 0 := fun h0 => hl'.2 (h0 ▸ zero_mem _)
    refine le_antisymm (movedSpace_prod_vrefl_le _) ?_
    set h := (l.map vrefl).prod
    have ih := ih hl'.1
    rw [List.map_cons, List.prod_cons]
    have key : fixedSpace (vrefl v * h) ≤ fixedSpace h ⊓ fixedSpace (vrefl v) := by
      intro x hx
      rw [mem_fixedSpace, mul_apply] at hx
      have h₁ : h x = vrefl v x := by rw [← hx, vrefl_vrefl, hx]
      have h₂ : h x - x ∈ movedSpace h := apply_sub_mem_movedSpace h x
      have h₃ : vrefl v x - x ∈ movedSpace (vrefl v) := apply_sub_mem_movedSpace _ x
      rw [movedSpace_vrefl hv, ← h₁] at h₃
      rw [ih] at h₂
      have h₄ : h x - x = 0 := by
        by_contra h0
        obtain ⟨a, ha⟩ := mem_span_singleton.1 h₃
        have ha0 : a ≠ 0 := fun h1 => h0 (by rw [← ha, h1, zero_smul])
        refine hl'.2 ?_
        rw [← inv_smul_smul₀ ha0 v, ha]
        exact smul_mem _ _ h₂
      refine ⟨mem_fixedSpace.2 (sub_eq_zero.1 h₄), mem_fixedSpace.2 ?_⟩
      rw [← h₁]
      exact sub_eq_zero.1 h₄
    have h₁ := orthogonal_le key
    rw [orthogonal_fixedSpace] at h₁
    refine le_trans (span_le.2 fun w hw => ?_) h₁
    rcases List.mem_cons.1 hw with rfl | hw
    · refine orthogonal_le inf_le_right ?_
      rw [orthogonal_fixedSpace, movedSpace_vrefl hv]
      exact mem_span_singleton_self w
    · refine orthogonal_le inf_le_left ?_
      rw [orthogonal_fixedSpace, ih]
      exact subset_span hw

/-- **Carter's criterion.** A product of `k` reflections has a moved space of dimension `k` if and
only if the normal vectors of the reflections are linearly independent (R. W. Carter, *Conjugacy
classes in the Weyl group*, 1972). -/
theorem movedRank_prod_eq_length_iff {l : List V} :
    movedRank (l.map vrefl).prod = l.length ↔ LinearIndependent ℝ l.get := by
  have hr : Set.range l.get = {w | w ∈ l} := Set.range_list_get l
  constructor
  · intro h
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin, Set.finrank, hr, ← h]
    exact finrank_mono (movedSpace_prod_vrefl_le l)
  · intro h
    rw [movedRank, movedSpace_prod_vrefl h, ← hr, finrank_span_eq_card h, Fintype.card_fin]

/-! ### The absolute order -/

/-- The absolute order of the isometries: `g ≤ h` if `dim M(g) + dim M(g⁻¹ h) = dim M(h)`. -/
def AbsLE (g h : V ≃ₗᵢ[ℝ] V) : Prop := movedRank g + movedRank (g⁻¹ * h) = movedRank h

namespace AbsLE

omit [FiniteDimensional ℝ V] in
theorem refl (g : V ≃ₗᵢ[ℝ] V) : AbsLE g g := by simp [AbsLE]

omit [FiniteDimensional ℝ V] in
theorem one_left (g : V ≃ₗᵢ[ℝ] V) : AbsLE 1 g := by simp [AbsLE]

theorem trans (h₁ : AbsLE g h) (h₂ : AbsLE h k) : AbsLE g k := by
  have h₃ := movedRank_mul_le (g⁻¹ * h) (h⁻¹ * k)
  have h₄ := movedRank_mul_le g (g⁻¹ * k)
  rw [mul_inv_cancel_left] at h₄
  rw [mul_assoc, mul_inv_cancel_left] at h₃
  unfold AbsLE at *
  omega

theorem antisymm (h₁ : AbsLE g h) (h₂ : AbsLE h g) : g = h := by
  have h₃ : movedRank (g⁻¹ * h) = 0 := by
    unfold AbsLE at *
    omega
  exact inv_mul_eq_one.1 (movedRank_eq_zero_iff.1 h₃)

omit [FiniteDimensional ℝ V] in
theorem movedRank_le (h₁ : AbsLE g h) : movedRank g ≤ movedRank h := by
  unfold AbsLE at h₁
  omega

omit [FiniteDimensional ℝ V] in
/-- The order can be tested with the quotient on the other side. -/
theorem iff_right : AbsLE g h ↔ movedRank g + movedRank (h * g⁻¹) = movedRank h := by
  rw [AbsLE, movedRank_mul_comm]

omit [FiniteDimensional ℝ V] in
theorem conj_iff (k : V ≃ₗᵢ[ℝ] V) : AbsLE (k * g * k⁻¹) (k * h * k⁻¹) ↔ AbsLE g h := by
  have : (k * g * k⁻¹)⁻¹ * (k * h * k⁻¹) = k * (g⁻¹ * h) * k⁻¹ := by group
  rw [AbsLE, AbsLE, this, movedRank_conj, movedRank_conj, movedRank_conj]

theorem sup_eq (h₁ : AbsLE g h) : movedSpace g ⊔ movedSpace (g⁻¹ * h) = movedSpace h := by
  have h₂ := movedSpace_mul_le g (g⁻¹ * h)
  rw [mul_inv_cancel_left] at h₂
  refine (eq_of_le_of_finrank_le h₂ ?_).symm
  exact (finrank_add_le_finrank_add_finrank _ _).trans h₁.le

theorem movedSpace_le (h₁ : AbsLE g h) : movedSpace g ≤ movedSpace h := h₁.sup_eq ▸ le_sup_left

theorem movedSpace_inv_mul_le (h₁ : AbsLE g h) : movedSpace (g⁻¹ * h) ≤ movedSpace h :=
  h₁.sup_eq ▸ le_sup_right

theorem disjoint (h₁ : AbsLE g h) : Disjoint (movedSpace g) (movedSpace (g⁻¹ * h)) := by
  rw [disjoint_iff, ← finrank_eq_zero (R := ℝ)]
  have h₂ := finrank_sup_add_finrank_inf_eq (movedSpace g) (movedSpace (g⁻¹ * h))
  rw [h₁.sup_eq] at h₂
  have h₃ : finrank ℝ (movedSpace g) + finrank ℝ (movedSpace (g⁻¹ * h)) =
    finrank ℝ (movedSpace h) := h₁
  omega

/-- Every vector is a sum of a fixed vector of `g` and a fixed vector of `g⁻¹ h`. -/
theorem fixedSpace_sup_eq_top (h₁ : AbsLE g h) : fixedSpace g ⊔ fixedSpace (g⁻¹ * h) = ⊤ := by
  rw [← orthogonal_eq_bot_iff, ← inf_orthogonal, orthogonal_fixedSpace, orthogonal_fixedSpace]
  exact h₁.disjoint.eq_bot

omit [FiniteDimensional ℝ V] in
/-- The fixed vectors of `g⁻¹ h` are the vectors on which `g` and `h` agree. -/
theorem mem_fixedSpace_inv_mul : x ∈ fixedSpace (g⁻¹ * h) ↔ h x = g x := by
  rw [mem_fixedSpace, mul_apply]
  exact ⟨fun h₁ => by rw [← h₁, apply_inv_apply, h₁], fun h₁ => by rw [h₁, inv_apply_apply]⟩

/-- If `g ≤ h`, then `g` and `h` agree on `x` if and only if `h x - x` is in the moved space of `g`.
-/
theorem apply_eq_iff (h₁ : AbsLE g h) : h x = g x ↔ h x - x ∈ movedSpace g := by
  refine ⟨fun h₂ => h₂ ▸ apply_sub_mem_movedSpace g x, fun h₂ => ?_⟩
  rw [← mem_fixedSpace_inv_mul, mem_fixedSpace, ← sub_eq_zero]
  refine disjoint_def.1 h₁.disjoint _ ?_ (apply_sub_mem_movedSpace _ x)
  have h₃ : (g⁻¹ * h) x - x = g⁻¹ (h x - x) + (g⁻¹ x - x) := by
    rw [map_sub, mul_apply]
    abel
  rw [h₃]
  have h₄ : ∀ w ∈ movedSpace g, g⁻¹ w ∈ movedSpace g := fun w hw => by
    have h₅ := apply_sub_mem_movedSpace g⁻¹ w
    rw [movedSpace_inv] at h₅
    simpa using add_mem h₅ hw
  have h₅ := apply_sub_mem_movedSpace g⁻¹ x
  rw [movedSpace_inv] at h₅
  exact add_mem (h₄ _ h₂) h₅

/-- **An isometry below `h` is determined by its moved space** (T. Brady and C. Watt, *A partial
order on the orthogonal group*, 2002). -/
theorem eq_of_movedSpace_eq (hg : AbsLE g k) (hh : AbsLE h k) (e : movedSpace g = movedSpace h) :
    g = h := by
  refine LinearIsometryEquiv.ext fun x => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 ((hg.fixedSpace_sup_eq_top ▸ mem_top :
    x ∈ fixedSpace g ⊔ fixedSpace (g⁻¹ * k)))
  have h₁ : h y = y := by
    rw [← mem_fixedSpace, ← orthogonal_movedSpace, ← e, orthogonal_movedSpace]
    exact hy
  have h₂ := mem_fixedSpace_inv_mul.1 hz
  have h₃ : k z = h z := by
    rw [hh.apply_eq_iff, ← e, ← hg.apply_eq_iff]
    exact h₂
  rw [map_add, map_add, mem_fixedSpace.1 hy, h₁, ← h₂, h₃]

theorem eq_of_movedRank_le (h₁ : AbsLE g h) (h₂ : movedRank h ≤ movedRank g) : g = h := by
  have h₃ : movedRank (g⁻¹ * h) = 0 := by
    unfold AbsLE at h₁
    omega
  exact inv_mul_eq_one.1 (movedRank_eq_zero_iff.1 h₃)

omit [FiniteDimensional ℝ V] in
/-- If `g ≤ h`, then `g⁻¹ h ≤ h`. -/
theorem inv_mul (h₁ : AbsLE g h) : AbsLE (g⁻¹ * h) h := by
  have h₂ : (g⁻¹ * h)⁻¹ * h = h⁻¹ * g * h⁻¹⁻¹ := by group
  rw [AbsLE, h₂, movedRank_conj, add_comm]
  exact h₁

omit [FiniteDimensional ℝ V] in
theorem mul_inv (h₁ : AbsLE g h) : AbsLE (h * g⁻¹) h := by
  have h₂ : (h * g⁻¹)⁻¹ * h = g := by group
  rw [AbsLE, h₂, add_comm]
  exact iff_right.1 h₁

/-- Let `g ≤ h ≤ k`. Then `g⁻¹ h ≤ g⁻¹ k`. -/
theorem inv_mul_mono (h₁ : AbsLE g h) (h₂ : AbsLE h k) : AbsLE (g⁻¹ * h) (g⁻¹ * k) := by
  have h₃ := h₁.trans h₂
  have h₄ : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold AbsLE at *
  rw [h₄]
  omega

/-- The complement reverses the order: if `g ≤ h ≤ k`, then `h⁻¹ k ≤ g⁻¹ k`. -/
theorem inv_mul_anti (h₁ : AbsLE g h) (h₂ : AbsLE h k) : AbsLE (h⁻¹ * k) (g⁻¹ * k) := by
  have h₃ := (h₁.inv_mul_mono h₂).inv_mul
  rwa [show (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k by group] at h₃

/-- If `g ≤ k` and `h ≤ g⁻¹ k`, then `g ≤ g h ≤ k`. -/
theorem mul_of_inv_mul (h₁ : AbsLE g k) (h₂ : AbsLE h (g⁻¹ * k)) :
    AbsLE g (g * h) ∧ AbsLE (g * h) k := by
  have h₃ := movedRank_mul_le g h
  have h₄ := movedRank_mul_le (g * h) ((g * h)⁻¹ * k)
  rw [mul_inv_cancel_left] at h₄
  have h₅ : h⁻¹ * (g⁻¹ * k) = (g * h)⁻¹ * k := by group
  unfold AbsLE at *
  rw [h₅] at h₂
  rw [inv_mul_cancel_left]
  omega

end AbsLE

/-- A reflection is below `g` if and only if its normal vector is in the moved space of `g`. -/
theorem absLE_vrefl_iff (hv : v ≠ 0) : AbsLE (vrefl v) g ↔ v ∈ movedSpace g := by
  constructor
  · intro h
    refine h.movedSpace_le ?_
    rw [movedSpace_vrefl hv]
    exact mem_span_singleton_self v
  · intro h
    rw [AbsLE, vrefl_inv, movedRank_vrefl hv, add_comm]
    exact movedRank_vrefl_mul hv h

/-- Every subspace of the moved space of `h` is the moved space of an isometry below `h`. -/
theorem exists_absLE_movedSpace_eq {U : Submodule ℝ V} (hU : U ≤ movedSpace h) :
    ∃ g, AbsLE g h ∧ movedSpace g = U := by
  induction hn : finrank ℝ U generalizing U with
  | zero =>
    rw [finrank_eq_zero] at hn
    exact ⟨1, AbsLE.one_left h, by rw [hn, movedSpace_one]⟩
  | succ n ih =>
    have hU0 : U ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hn
      omega
    -- a hyperplane `U'` of `U`
    obtain ⟨u, hu, hu0⟩ := exists_mem_ne_zero_of_ne_bot hU0
    have h₁ := finrank_add_inf_finrank_orthogonal ((span_singleton_le_iff_mem u U).2 hu)
    rw [finrank_span_singleton hu0] at h₁
    set U' := (ℝ ∙ u)ᗮ ⊓ U
    obtain ⟨g, hg, hgU⟩ := ih (U := U') (inf_le_right.trans hU) (by omega)
    -- the line in `U` and in the moved space of the complement
    have h₂ : U' ⊔ (U ⊓ movedSpace (g⁻¹ * h)) = U := by
      rw [inf_comm, ← hgU, ← sup_inf_assoc_of_le _ (hgU.le.trans inf_le_right), hg.sup_eq]
      exact inf_eq_right.2 hU
    have h₃ : U ⊓ movedSpace (g⁻¹ * h) ≠ ⊥ := by
      intro h₄
      rw [h₄, sup_bot_eq] at h₂
      rw [h₂] at h₁
      omega
    obtain ⟨w, ⟨hwU, hw⟩, hw0⟩ := exists_mem_ne_zero_of_ne_bot h₃
    obtain ⟨h₅, h₆⟩ := hg.mul_of_inv_mul ((absLE_vrefl_iff hw0).2 hw)
    refine ⟨g * vrefl w, h₆, eq_of_le_of_finrank_le ?_ ?_⟩
    · refine (movedSpace_mul_le _ _).trans (sup_le (hgU.le.trans inf_le_right) ?_)
      rw [movedSpace_vrefl hw0]
      exact (span_singleton_le_iff_mem _ _).2 hwU
    · have h₇ : finrank ℝ (movedSpace g) + movedRank (g⁻¹ * (g * vrefl w)) =
        finrank ℝ (movedSpace (g * vrefl w)) := h₅
      rw [inv_mul_cancel_left, movedRank_vrefl hw0, hgU] at h₇
      omega

/-- **The order below `h` is the inclusion of the moved spaces.** -/
theorem absLE_iff_movedSpace_le (hg : AbsLE g k) (hh : AbsLE h k) :
    AbsLE g h ↔ movedSpace g ≤ movedSpace h := by
  refine ⟨AbsLE.movedSpace_le, fun h₁ => ?_⟩
  obtain ⟨g', h₂, h₃⟩ := exists_absLE_movedSpace_eq h₁
  rwa [← (h₂.trans hh).eq_of_movedSpace_eq hg h₃]

variable (V) in
/-- **The orthogonal group of `V` as a poset with the absolute order.** -/
def OrthogonalOrder : Type _ := V ≃ₗᵢ[ℝ] V

namespace OrthogonalOrder

/-- The element of the absolute order given by an isometry. -/
def of : (V ≃ₗᵢ[ℝ] V) ≃ OrthogonalOrder V := Equiv.refl _

/-- The isometry given by an element of the absolute order. -/
def val : OrthogonalOrder V ≃ (V ≃ₗᵢ[ℝ] V) := Equiv.refl _

omit [FiniteDimensional ℝ V] in
@[simp] theorem val_of (g : V ≃ₗᵢ[ℝ] V) : val (of g) = g := rfl

instance : PartialOrder (OrthogonalOrder V) where
  le g h := AbsLE (val g) (val h)
  le_refl g := AbsLE.refl _
  le_trans _ _ _ := AbsLE.trans
  le_antisymm _ _ := AbsLE.antisymm

theorem le_iff {g h : OrthogonalOrder V} : g ≤ h ↔ AbsLE (val g) (val h) := Iff.rfl

/-- **The theorem of Brady and Watt.** The interval `[1, h]` of the absolute order of the orthogonal
group is isomorphic to the lattice of the subspaces of the moved space of `h`. An isometry
corresponds to its moved space. (T. Brady and C. Watt, *A partial order on the orthogonal group*,
2002.) -/
noncomputable def iicOrderIso (h : V ≃ₗᵢ[ℝ] V) : Set.Iic (of h) ≃o Set.Iic (movedSpace h) :=
  RelIso.ofSurjective
    { toFun := fun g => ⟨movedSpace (val g.1), AbsLE.movedSpace_le g.2⟩
      inj' := fun a b e => Subtype.ext
        (AbsLE.eq_of_movedSpace_eq a.2 b.2 (congrArg Subtype.val e))
      map_rel_iff' := fun {a b} => (absLE_iff_movedSpace_le a.2 b.2).symm } fun U => by
        obtain ⟨g, h₁, h₂⟩ := exists_absLE_movedSpace_eq U.2
        exact ⟨⟨of g, h₁⟩, Subtype.ext h₂⟩

end OrthogonalOrder

end TopComb.CoxeterCatalan
