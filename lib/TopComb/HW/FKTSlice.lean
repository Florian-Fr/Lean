module

public import TopComb.HW.FKTFace

@[expose] public section

/-!
# Step B of Weber's theorem: projections of a face from a point

* `projMap A ℓ x = (ℓ x)⁻¹ • A x`: projective maps; `projRew`: the reweighting of convex
  combinations under them (`sum_projRew`, `sum_projRew_mul`).
* `oppProj τ γ`: the projection from the face spanned by `γ` onto the opposite face
  `face (τ ∖ γ)`; it is constant along the rays from a point `b` of the first face
  (`oppProj_lineMap`). `radFar`: the radial projection from `b` onto the far facets
  (`radFar_spec`).
* `outerSlice`: the outer part `slice ∩ {Gf ≥ 1}` of Weber's slice (`weberSlice`,
  `HW/FKTFace.lean`; `outerSlice_eq`).
-/

noncomputable section

open Set Finset Module

namespace TopComb.HW

/-! ### Projective maps and their vertex interpolation -/

section ProjInterp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The projective map `x ↦ (ℓ x)⁻¹ • A x`. -/
def projMap (A : E →ᵃ[ℝ] F) (ℓ : E →ᵃ[ℝ] ℝ) (x : E) : F := (ℓ x)⁻¹ • A x

variable {A : E →ᵃ[ℝ] F} {ℓ : E →ᵃ[ℝ] ℝ}

theorem exists_pos_weight {κ : Type*} {s : Finset κ} {w : κ → ℝ}
    (hw1 : ∑ p ∈ s, w p = 1) : ∃ q ∈ s, 0 < w q := by
  by_contra h
  push Not at h
  have : ∑ p ∈ s, w p ≤ 0 := Finset.sum_nonpos fun p hp => h p hp
  linarith

/-- The reweighting `ŵ_p ∝ w_p / ℓ p`. -/
def projRew (ℓ : E →ᵃ[ℝ] ℝ) (s : Finset E) (w : E → ℝ) (p : E) : ℝ :=
  w p / ℓ p / ∑ q ∈ s, w q / ℓ q

theorem sum_div_ell_pos {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) : 0 < ∑ q ∈ s, w q / ℓ q := by
  obtain ⟨q, hq, hwq⟩ := exists_pos_weight hw1
  exact Finset.sum_pos' (fun p hp => div_nonneg (hw0 p hp) (hpos p hp).le)
    ⟨q, hq, div_pos hwq (hpos q hq)⟩

theorem projRew_nonneg {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) : ∀ p ∈ s, 0 ≤ projRew ℓ s w p :=
  fun p hp => div_nonneg (div_nonneg (hw0 p hp) (hpos p hp).le) (sum_div_ell_pos hw0 hw1 hpos).le

theorem sum_projRew {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) : ∑ p ∈ s, projRew ℓ s w p = 1 := by
  unfold projRew
  rw [← Finset.sum_div, div_self (sum_div_ell_pos hw0 hw1 hpos).ne']

theorem sum_projRew_mul {s : Finset E} {w : E → ℝ} (hw1 : ∑ p ∈ s, w p = 1)
    (hpos : ∀ p ∈ s, 0 < ℓ p) :
    ∑ p ∈ s, projRew ℓ s w p * ℓ p = (∑ q ∈ s, w q / ℓ q)⁻¹ := by
  simp only [projRew]
  rw [Finset.sum_congr rfl fun p hp => show w p / ℓ p / (∑ q ∈ s, w q / ℓ q) * ℓ p =
      w p / (∑ q ∈ s, w q / ℓ q) by field_simp [(hpos p hp).ne']]
  rw [← Finset.sum_div, hw1, one_div]

end ProjInterp

/-! ### The projection onto the opposite face, and the radial projection onto the far facets -/

section Opp

variable {N : ℕ}

theorem mem_face_of {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (h0 : ∀ i, 0 ≤ x i)
    (hz : ∀ i ∉ σ, x i = 0) (h1 : ∑ i ∈ σ, x i = 1) : x ∈ face σ := by
  refine ⟨⟨h0, ?_⟩, fun i hi => ?_⟩
  · rw [← h1]; exact (Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => hz v hv).symm
  · by_contra hiσ; exact (Finset.mem_filter.1 hi).2 (hz i hiσ)

/-- The projection from the face spanned by `γ` onto the opposite face `τ ∖ γ`. -/
def oppProj (τ γ : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (∑ i ∈ τ \ γ, x i)⁻¹ • fun i => if i ∈ τ \ γ then x i else 0

/-- The numerator of `oppProj`. -/
def oppNum (τ γ : Finset (Fin (N + 1))) : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
  (LinearMap.pi fun i => if i ∈ τ \ γ then LinearMap.proj i else 0).toAffineMap

/-- The denominator of `oppProj`. -/
def oppDen (τ γ : Finset (Fin (N + 1))) : (Fin (N + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i ∈ τ \ γ, (LinearMap.proj i : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

variable {τ γ : Finset (Fin (N + 1))}

theorem oppDen_apply (x : Fin (N + 1) → ℝ) : oppDen τ γ x = ∑ i ∈ τ \ γ, x i := by
  simp [oppDen]

theorem oppProj_eq_projMap (x : Fin (N + 1) → ℝ) :
    oppProj τ γ x = projMap (oppNum τ γ) (oppDen τ γ) x := by
  rw [projMap, oppDen_apply, oppProj]
  congr 1
  funext i
  simp only [oppNum, LinearMap.coe_toAffineMap, LinearMap.pi_apply]
  split_ifs <;> simp

/-- `oppProj` is constant along the rays from a point vanishing on `τ ∖ γ`. -/
theorem oppProj_lineMap {b : Fin (N + 1) → ℝ} (hb : ∀ i ∈ τ \ γ, b i = 0)
    (x : Fin (N + 1) → ℝ) {t : ℝ} (ht : t ≠ 0) :
    oppProj τ γ (AffineMap.lineMap b x t) = oppProj τ γ x := by
  have hc : ∀ i ∈ τ \ γ, (AffineMap.lineMap b x t) i = t * x i := fun i hi => by
    simp [AffineMap.lineMap_apply_module, hb i hi]
  unfold oppProj
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
  set S := ∑ i ∈ τ \ γ, x i
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · rw [hc i hi, mul_inv, show t⁻¹ * S⁻¹ * (t * x i) = (t⁻¹ * t) * (S⁻¹ * x i) by ring,
      inv_mul_cancel₀ ht, one_mul]
  · simp

theorem oppProj_mem_face {x : Fin (N + 1) → ℝ} (hx : x ∈ face τ)
    (hpos : 0 < ∑ i ∈ τ \ γ, x i) : oppProj τ γ x ∈ face (τ \ γ) := by
  refine mem_face_of (fun i => ?_) (fun i hi => ?_) ?_
  · simp only [oppProj, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact mul_nonneg (inv_nonneg.2 hpos.le) (hx.1.1 i)
    · simp
  · simp only [oppProj, Pi.smul_apply, smul_eq_mul, hi, ↓reduceIte, mul_zero]
  · simp only [oppProj, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun i hi =>
      (show (if i ∈ τ \ γ then x i else 0) = x i by simp only [hi, ↓reduceIte]),
      inv_mul_cancel₀ hpos.ne']

theorem oppProj_apply_eq_zero {x : Fin (N + 1) → ℝ} {i : Fin (N + 1)} (hx : x i = 0) :
    oppProj τ γ x i = 0 := by
  simp [oppProj, hx]

/-- The radial projection from `b` onto the far facets of the face (where the first coordinate
of the carrier `γ` of `b` reaches `0`): `(1 - m)⁻¹ • (x - m • b)`, `m = min_{e ∈ γ} x e / b e`. -/
def radFar (γ : Finset (Fin (N + 1))) (hγ : γ.Nonempty) (b x : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  (1 - γ.inf' hγ fun e => x e / b e)⁻¹ • (x - (γ.inf' hγ fun e => x e / b e) • b)

/-- **The radial projection.** For `b ∈ face τ`, positive on `γ ⊆ τ` and `0` on `τ ∖ γ`, and
`x ∈ face τ` off the face `γ`, the minimum `m` is in `[0,1)`, `radFar x = lineMap b x (1 - m)⁻¹`,
and it lies on a facet of `τ` opposite a vertex of `γ`. -/
theorem radFar_spec {b : Fin (N + 1) → ℝ} (hbτ : b ∈ face τ) (hγ : γ.Nonempty)
    (hbpos : ∀ e ∈ γ, 0 < b e) (hγτ : γ ⊆ τ) (hbγ : ∀ i ∈ τ \ γ, b i = 0)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face τ) (hpos : 0 < ∑ i ∈ τ \ γ, x i) :
    (0 ≤ γ.inf' hγ (fun e => x e / b e) ∧ γ.inf' hγ (fun e => x e / b e) < 1) ∧
    radFar γ hγ b x = AffineMap.lineMap b x (1 - γ.inf' hγ fun e => x e / b e)⁻¹ ∧
    ∃ e ∈ γ, radFar γ hγ b x ∈ face (τ.erase e) := by
  classical
  set m := γ.inf' hγ fun e => x e / b e with hm
  have hb1 : ∑ e ∈ γ, b e = 1 := by
    rw [← sum_face hbτ, ← Finset.sum_sdiff hγτ, Finset.sum_eq_zero hbγ, zero_add]
  have hx1 : ∑ e ∈ γ, x e < 1 := by
    have := sum_face hx
    rw [← Finset.sum_sdiff hγτ] at this
    linarith
  obtain ⟨e, he, hme⟩ := Finset.exists_mem_eq_inf' hγ fun e => x e / b e
  have hm0 : 0 ≤ m := by rw [← hm] at hme; rw [hme]; exact div_nonneg (hx.1.1 e) (hbpos e he).le
  have hmle : ∀ i ∈ γ, m * b i ≤ x i := fun i hi => by
    have := Finset.inf'_le (fun e => x e / b e) hi
    rw [← hm] at this
    rwa [le_div_iff₀ (hbpos i hi)] at this
  have hm1 : m < 1 := by
    by_contra h
    push Not at h
    have : ∑ e ∈ γ, b e ≤ ∑ e ∈ γ, x e := Finset.sum_le_sum fun i hi =>
      le_trans (le_mul_of_one_le_left (hbpos i hi).le h) (hmle i hi)
    linarith
  have h1m : 0 < 1 - m := by linarith
  have hxb : ∀ i, m * b i ≤ x i := fun i => by
    by_cases hi : i ∈ γ
    · exact hmle i hi
    · by_cases hiτ : i ∈ τ
      · rw [hbγ i (Finset.mem_sdiff.2 ⟨hiτ, hi⟩), mul_zero]; exact hx.1.1 i
      · rw [zero_of_mem_face hbτ hiτ, mul_zero]; exact hx.1.1 i
  refine ⟨⟨hm0, hm1⟩, ?_, e, he, ?_⟩
  · simp only [radFar, ← hm, AffineMap.lineMap_apply_module]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  · refine mem_face_of (fun i => ?_) (fun i hi => ?_) ?_
    · simp only [radFar, ← hm, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 h1m.le) (by linarith [hxb i])
    · simp only [radFar, ← hm, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hie : i = e
      · subst hie
        rw [← hm] at hme
        rw [hme, div_mul_cancel₀ _ (hbpos i he).ne', sub_self, mul_zero]
      · have hiτ : i ∉ τ := fun h => hi (Finset.mem_erase.2 ⟨hie, h⟩)
        rw [zero_of_mem_face hx hiτ, zero_of_mem_face hbτ hiτ]; ring
    · have hxe : x e - m * b e = 0 := by
        rw [← hm] at hme; rw [hme, div_mul_cancel₀ _ (hbpos e he).ne', sub_self]
      have hsum : ∑ i ∈ τ, (x i - m * b i) = 1 - m := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_face hx, sum_face hbτ, mul_one]
      simp only [radFar, ← hm, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_erase τ (f := fun i => x i - m * b i) hxe, hsum,
        inv_mul_cancel₀ h1m.ne']

end Opp

/-! ### `C₁`: Lemma 4 in the outer part of Weber's slice -/

section Slice

variable {N : ℕ}

theorem mem_face_erase_of {σ : Finset (Fin (N + 1))} {a : Fin (N + 1) → ℝ} {i : Fin (N + 1)}
    (ha : a ∈ face σ) (hai : a i = 0) : a ∈ face (σ.erase i) := by
  refine mem_face_of ha.1.1 (fun j hj => ?_) ?_
  · by_cases hji : j = i
    · rw [hji]; exact hai
    · exact zero_of_mem_face ha fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
  · rw [← sum_face ha]; exact Finset.sum_erase σ hai

end Slice


/-! ### `C₁` in the image -/

section OuterSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The outer part of Weber's slice through `Λ`: the points `x ∈ T` with `φ x ≥ 1` whose segment
from `b` meets `Λ`. -/
def outerSlice (T : Set E) (b : E) (Λ : Set E) (φ : E → ℝ) : Set E :=
  {x | x ∈ T ∧ 1 ≤ φ x ∧ ∃ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap b x t ∈ Λ}

/-- For a function `Gf` homogeneous about `b` with the level set `{Gf ≥ 1}` of `φ` and
`Λ ⊆ {Gf = 1}`, the outer part of the slice is `weberSlice ∩ {Gf ≥ 1}`. -/
theorem outerSlice_eq {T Λ : Set E} {b : E} {Gf φ : E → ℝ} (hbT : b ∈ T)
    (hhom : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hlev : ∀ x ∈ T, 1 ≤ Gf x ↔ 1 ≤ φ x) (hΛ : ∀ x ∈ Λ, Gf x = 1) :
    outerSlice T b Λ φ = weberSlice T b Gf Λ ∩ {x | 1 ≤ Gf x} := by
  ext x
  constructor
  · rintro ⟨hxT, hφ, t, ht, hz⟩
    have hG : 1 ≤ Gf x := (hlev x hxT).2 hφ
    have h1 : t * Gf x = 1 := by rw [← hhom x hxT t ⟨ht.1.le, ht.2⟩]; exact hΛ _ hz
    have ht' : t = (Gf x)⁻¹ := eq_inv_of_mul_eq_one_left h1
    refine ⟨⟨hxT, Or.inr ?_⟩, hG⟩
    rw [radProj, ← ht']
    exact hz
  · rintro ⟨⟨hxT, hx⟩, hG⟩
    have hG' : 1 ≤ Gf x := hG
    have hxb : x ≠ b := fun h => by
      rw [h, apply_centre_of_hom hbT hhom] at hG'; linarith
    exact ⟨hxT, (hlev x hxT).1 hG', (Gf x)⁻¹,
      ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hG'⟩, hx.resolve_left hxb⟩

end OuterSlice

end TopComb.HW
