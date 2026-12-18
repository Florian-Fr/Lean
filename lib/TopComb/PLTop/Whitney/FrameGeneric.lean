module

public import TopComb.PLTop.Whitney.RailMid

@[expose] public section

/-!
# Generic frames over the core

In the middle of the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) the
frame of the thin tube is `Mb b + κ b • colMap v`: a given frame `Mb` (the interpolation of the
box frame of `F` and the slab frame), a scalar `κ` vanishing on the rigid parts of the core (the
edges `σ = 0`, `σ = 2` and the junctions with the lifted planar rail), and a correction with
columns `v`. This file proves that generic columns give the pointwise condition of
`injOn_railTube` (`PLTop/Whitney/RailTube.lean`) wherever `κ ≠ 0`, and that generic parameters of
the segment rail make the two directions of the core independent.

* `frameMap_eq_zero_of_cols`: the frame map of `c₁ = U a`, `c₂ = U b` and `M` is injective if
  `c₁`, `c₂` are independent and each column of `M` is outside the span of the range of `U` and
  the earlier columns.
* `dimH_image_inv_lin_le`: the dimension count of `dimH_image_lin_le`
  (`PLTop/Whitney/RailMid.lean`) with a Lipschitz factor `κ⁻¹`, where `κ ≠ 0`.
* `exists_generic_cols`: the columns are chosen one after the other; for finitely many families
  (strata of the core with `m` parameters and `n` spanning vectors) the bad choices of the column
  `j` form a set of dimension `≤ m + n + j < dim V`.
* `exists_bad_indep`: the vectors `x ↦ λ x e' + r₁ x` and `x ↦ μ₁ x c' + μ₂ x e' + r₂ x`, affine
  in `π = (c', e')`, are independent at every parameter `x` for `π` outside a set of dimension
  `≤ dim X + 2 + dim V`, if no degenerate combination vanishes.
-/

noncomputable section

open Set Metric Module
open scoped NNReal ENNReal

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Columns -/

/-- The linear map `z ↦ Σ zᵢ vᵢ` with columns `v`. -/
def colMap {p' : ℕ} (v : Fin p' → V) : (Fin p' → ℝ) →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin p' → ℝ) →L[ℝ] ℝ).smulRight (v i)

theorem colMap_apply {p' : ℕ} (v : Fin p' → V) (z : Fin p' → ℝ) :
    colMap v z = ∑ i, z i • v i := by
  simp [colMap]

theorem colMap_single {p' : ℕ} (v : Fin p' → V) (j : Fin p') :
    colMap v (Pi.single j 1) = v j := by
  rw [colMap_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem colMap_update_of_eq_zero {p' : ℕ} (v : Fin p' → V) {j : Fin p'} (w : V)
    {z : Fin p' → ℝ} (hz : z j = 0) : colMap (Function.update v j w) z = colMap v z := by
  rw [colMap_apply, colMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne i j with rfl | h
  · rw [hz, zero_smul, zero_smul]
  · rw [Function.update_of_ne h]

/-- Extension by zero from the first `j` coordinates. -/
def extLow (p' j : ℕ) : (Fin j → ℝ) →L[ℝ] (Fin p' → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i => if h : (i : ℕ) < j then z ⟨i, h⟩ else 0
      map_add' := fun z z' => by
        funext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a z => by
        funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

theorem extLow_apply (p' j : ℕ) (z : Fin j → ℝ) (i : Fin p') :
    extLow p' j z i = if h : (i : ℕ) < j then z ⟨i, h⟩ else 0 := rfl

theorem extLow_restrict {p' j : ℕ} (hj : j ≤ p') {z : Fin p' → ℝ}
    (hz : ∀ l : Fin p', j ≤ (l : ℕ) → z l = 0) :
    extLow p' j (fun i : Fin j => z (Fin.castLE hj i)) = z := by
  funext i
  rw [extLow_apply]
  split_ifs with h
  · rfl
  · exact (hz i (not_lt.1 h)).symm

/-- **Injectivity column by column.** If `c₁ = U a` and `c₂ = U b` are independent and every
column `M eⱼ` is outside the span of the range of `U` and the columns `M eₗ`, `l < j`, the frame
map of `c₁`, `c₂` and `M` is injective. -/
theorem frameMap_eq_zero_of_cols {n p' : ℕ} {U : (Fin n → ℝ) →L[ℝ] V}
    {M : (Fin p' → ℝ) →L[ℝ] V} {a b : Fin n → ℝ}
    (hind : ∀ x y : ℝ, x • U a + y • U b = 0 → x = 0 ∧ y = 0)
    (hcol : ∀ (j : Fin p') (y : Fin n → ℝ) (z : Fin p' → ℝ), (∀ l, j ≤ l → z l = 0) →
      M (Pi.single j 1) ≠ U y + M z)
    {v : ℝ × ℝ} {z : Fin p' → ℝ} (h : frameMap (U a) (U b) M v z = 0) : v = 0 ∧ z = 0 := by
  classical
  unfold frameMap at h
  have hz : z = 0 := by
    by_contra hne
    have hS : (Finset.univ.filter fun i => z i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    set j := (Finset.univ.filter fun i => z i ≠ 0).max' hS with hj
    have hzj : z j ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2
    have hgt : ∀ l, j < l → z l = 0 := fun l hl => by
      by_contra hl'
      exact absurd (Finset.le_max' _ l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl'⟩))
        (not_le.2 hl)
    set z' := z - z j • (Pi.single j 1 : Fin p' → ℝ) with hz'
    have hz'0 : ∀ l, j ≤ l → (-(z j)⁻¹ • z') l = 0 := by
      intro l hl
      simp only [hz', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rcases hl.lt_or_eq with hl | hl
      · rw [hgt l hl, Pi.single_eq_of_ne hl.ne']; ring
      · subst hl; rw [Pi.single_eq_same]; ring
    apply hcol j (-(z j)⁻¹ • (v.1 • a + v.2 • b)) (-(z j)⁻¹ • z') hz'0
    have e : z = z' + z j • (Pi.single j 1 : Fin p' → ℝ) := by rw [hz']; abel
    rw [e, map_add, map_smul] at h
    have h2 : z j • M (Pi.single j 1) = -(v.1 • U a + v.2 • U b + M z') := by
      rw [eq_neg_iff_add_eq_zero, ← h]; abel
    calc M (Pi.single j 1) = (z j)⁻¹ • (z j • M (Pi.single j 1)) := by
          rw [smul_smul, inv_mul_cancel₀ hzj, one_smul]
      _ = _ := by rw [h2]; simp only [map_smul, map_add]; module
  subst hz
  rw [map_zero, add_zero] at h
  obtain ⟨h1, h2⟩ := hind v.1 v.2 h
  exact ⟨Prod.ext h1 h2, rfl⟩

/-! ### Dimension counts with a factor `κ⁻¹` -/

theorem norm_smul_sub_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a a' : ℝ) (u u' : E) : ‖a • u - a' • u'‖ ≤ |a - a'| * ‖u‖ + |a'| * ‖u - u'‖ := by
  have e : a • u - a' • u' = (a - a') • u + a' • (u - u') := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- **Dimension count with a factor `κ⁻¹`.** If `κ`, `A` and `b` are Lipschitz and `A`, `b` are
bounded on `P`, the set of `κ(x)⁻¹ (A x y + b x)` with `x ∈ P`, `κ x ≠ 0`, has Hausdorff dimension
`≤ dim X + dim W`. -/
theorem dimH_image_inv_lin_le {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set X} {κ : X → ℝ} {A : X → W →L[ℝ] E}
    {b : X → E} {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hκ : ∀ x ∈ P, ∀ x' ∈ P, |κ x - κ x'| ≤ L * dist x x')
    (hA : ∀ x ∈ P, ∀ x' ∈ P, ‖A x - A x'‖ ≤ L * dist x x') (hAb : ∀ x ∈ P, ‖A x‖ ≤ C)
    (hb : ∀ x ∈ P, ∀ x' ∈ P, ‖b x - b x'‖ ≤ L * dist x x') (hbb : ∀ x ∈ P, ‖b x‖ ≤ C) :
    dimH {e : E | ∃ x ∈ P, κ x ≠ 0 ∧ ∃ y, e = (κ x)⁻¹ • (A x y + b x)} ≤
      (finrank ℝ X + finrank ℝ W : ℕ) := by
  set Pn : ℕ → Set X := fun k => P ∩ {x | 1 / ((k : ℝ) + 1) ≤ |κ x|} with hPn
  have hsub : {e : E | ∃ x ∈ P, κ x ≠ 0 ∧ ∃ y, e = (κ x)⁻¹ • (A x y + b x)} ⊆
      ⋃ k : ℕ, {e : E | ∃ x ∈ Pn k, ∃ y,
        e = ((κ x)⁻¹ • (A x : W →ₗ[ℝ] E)) y + (κ x)⁻¹ • b x} := by
    rintro e ⟨x, hx, hκx, y, rfl⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hκx)
    refine mem_iUnion.2 ⟨k, x, ⟨hx, hk.le⟩, y, ?_⟩
    simp [smul_add]
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun k => ?_
  set K : ℝ := (k : ℝ) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hne : ∀ x ∈ Pn k, κ x ≠ 0 := fun x hx h0 => by
    have h1 : 1 / K ≤ |κ x| := hx.2
    rw [h0, abs_zero] at h1
    have : 0 < 1 / K := by positivity
    linarith
  have hinv : ∀ x ∈ Pn k, |(κ x)⁻¹| ≤ K := fun x hx => by
    have h1 : 1 / K ≤ |κ x| := hx.2
    rw [abs_inv]
    exact inv_le_of_inv_le₀ hK0 (by rwa [one_div] at h1)
  have hinvL : ∀ x ∈ Pn k, ∀ x' ∈ Pn k, |(κ x)⁻¹ - (κ x')⁻¹| ≤ K ^ 2 * L * dist x x' := by
    intro x hx x' hx'
    rw [inv_sub_inv (hne x hx) (hne x' hx'), abs_div, abs_mul, div_eq_mul_inv, mul_inv,
      ← abs_inv, ← abs_inv]
    calc |κ x' - κ x| * (|(κ x)⁻¹| * |(κ x')⁻¹|) ≤ (L * dist x x') * (K * K) :=
          mul_le_mul (by rw [abs_sub_comm]; exact hκ x hx.1 x' hx'.1)
            (mul_le_mul (hinv x hx) (hinv x' hx') (abs_nonneg _) hK0.le) (by positivity)
            (by positivity)
      _ = K ^ 2 * L * dist x x' := by ring
  have hLA : 0 ≤ K ^ 2 * L * C + K * L := by positivity
  refine dimH_image_lin_le (LA := K ^ 2 * L * C + K * L) (MA := K * C)
    (Lb := K ^ 2 * L * C + K * L) hLA (by positivity) hLA (fun x hx x' hx' y => ?_)
    (fun x hx y => ?_) (fun x hx x' hx' => ?_)
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h1 : ‖A x y‖ ≤ C * ‖y‖ :=
      ((A x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hAb x hx.1) (norm_nonneg _))
    have h2 : ‖A x y - A x' y‖ ≤ L * dist x x' * ‖y‖ := by
      rw [← sub_apply]
      exact ((A x - A x').le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hA x hx.1 x' hx'.1) (norm_nonneg _))
    calc |(κ x)⁻¹ - (κ x')⁻¹| * ‖A x y‖ + |(κ x')⁻¹| * ‖A x y - A x' y‖
        ≤ (K ^ 2 * L * dist x x') * (C * ‖y‖) + K * (L * dist x x' * ‖y‖) :=
          add_le_add (mul_le_mul (hinvL x hx x' hx') h1 (norm_nonneg _) (by positivity))
            (mul_le_mul (hinv x' hx') h2 (norm_nonneg _) hK0.le)
      _ = (K ^ 2 * L * C + K * L) * dist x x' * ‖y‖ := by ring
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, norm_smul, Real.norm_eq_abs]
    calc |(κ x)⁻¹| * ‖A x y‖ ≤ K * (C * ‖y‖) :=
          mul_le_mul (hinv x hx) (((A x).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right (hAb x hx.1) (norm_nonneg _))) (norm_nonneg _) hK0.le
      _ = K * C * ‖y‖ := by ring
  · refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    calc |(κ x)⁻¹ - (κ x')⁻¹| * ‖b x‖ + |(κ x')⁻¹| * ‖b x - b x'‖
        ≤ (K ^ 2 * L * dist x x') * C + K * (L * dist x x') :=
          add_le_add (mul_le_mul (hinvL x hx x' hx') (hbb x hx.1) (norm_nonneg _)
            (by positivity)) (mul_le_mul (hinv x' hx') (hb x hx.1 x' hx'.1) (norm_nonneg _)
            hK0.le)
      _ = (K ^ 2 * L * C + K * L) * dist x x' := by ring

/-! ### Generic columns -/

/-- **Bad columns over one family.** The columns `w` with `Mb x eⱼ + κ x w` in the span of the
range of `U x` and the columns `l < j` of `Mb x + κ x colMap v`, for some `x ∈ P` with
`κ x ≠ 0`, form a set of dimension `≤ m + (n + j)`. -/
theorem dimH_bad_col_le [FiniteDimensional ℝ V] {m n p' : ℕ} {P : Set (Fin m → ℝ)}
    {U : (Fin m → ℝ) → (Fin n → ℝ) →L[ℝ] V} {Mb : (Fin m → ℝ) → (Fin p' → ℝ) →L[ℝ] V}
    {κ : (Fin m → ℝ) → ℝ} {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hU : ∀ x ∈ P, ∀ x' ∈ P, ‖U x - U x'‖ ≤ L * dist x x') (hUb : ∀ x ∈ P, ‖U x‖ ≤ C)
    (hM : ∀ x ∈ P, ∀ x' ∈ P, ‖Mb x - Mb x'‖ ≤ L * dist x x') (hMb : ∀ x ∈ P, ‖Mb x‖ ≤ C)
    (hκ : ∀ x ∈ P, ∀ x' ∈ P, |κ x - κ x'| ≤ L * dist x x') (hκb : ∀ x ∈ P, |κ x| ≤ C)
    (v : Fin p' → V) (j : Fin p') :
    dimH {w : V | ∃ x ∈ P, κ x ≠ 0 ∧ ∃ (y : Fin n → ℝ) (z : Fin p' → ℝ),
      (∀ l, j ≤ l → z l = 0) ∧
        Mb x (Pi.single j 1) + κ x • w = U x y + (Mb x + κ x • colMap v) z} ≤
      (m + (n + j) : ℕ) := by
  set W := (Fin n → ℝ) × (Fin j → ℝ)
  set E₀ : W →L[ℝ] (Fin p' → ℝ) :=
    (extLow p' j).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin j → ℝ)) with hE₀
  set A : (Fin m → ℝ) → W →L[ℝ] V := fun x =>
    (U x).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin j → ℝ)) +
      (Mb x + κ x • colMap v).comp E₀ with hAdef
  set b : (Fin m → ℝ) → V := fun x => -Mb x (Pi.single j 1) with hbdef
  set c₀ := ‖E₀‖ with hc₀
  set cv := ‖colMap v‖ with hcv
  set c₁ := ‖(Pi.single j 1 : Fin p' → ℝ)‖ with hc₁
  set T := 1 + (1 + cv) * c₀ + c₁ with hT
  have hc₁0 : 0 ≤ c₁ := norm_nonneg _
  have hcc : 0 ≤ (1 + cv) * c₀ := by positivity
  have hT1 : 1 ≤ T := by linarith
  have hTa : 1 + (1 + cv) * c₀ ≤ T := by linarith
  have hTc : c₁ ≤ T := by linarith
  have hsub : {w : V | ∃ x ∈ P, κ x ≠ 0 ∧ ∃ (y : Fin n → ℝ) (z : Fin p' → ℝ),
      (∀ l, j ≤ l → z l = 0) ∧
        Mb x (Pi.single j 1) + κ x • w = U x y + (Mb x + κ x • colMap v) z} ⊆
      {e : V | ∃ x ∈ P, κ x ≠ 0 ∧ ∃ y, e = (κ x)⁻¹ • (A x y + b x)} := by
    rintro w ⟨x, hx, hκx, y, z, hz, he⟩
    refine ⟨x, hx, hκx, (y, fun i : Fin j => z (Fin.castLE j.isLt.le i)), ?_⟩
    have hz' : E₀ (y, fun i : Fin j => z (Fin.castLE j.isLt.le i)) = z := by
      simp only [hE₀, ContinuousLinearMap.comp_apply]
      exact extLow_restrict j.isLt.le fun l hl => hz l hl
    have hA : A x (y, fun i : Fin j => z (Fin.castLE j.isLt.le i)) =
        U x y + (Mb x + κ x • colMap v) z := by
      have e : A x (y, fun i : Fin j => z (Fin.castLE j.isLt.le i)) = U x y +
          (Mb x + κ x • colMap v) (E₀ (y, fun i : Fin j => z (Fin.castLE j.isLt.le i))) := rfl
      rw [e, hz']
    rw [hA, ← he, hbdef]
    simp only [add_neg_cancel_comm, smul_smul, inv_mul_cancel₀ hκx, one_smul]
  refine (dimH_mono hsub).trans ?_
  have hfin : finrank ℝ (Fin m → ℝ) + finrank ℝ W = m + (n + j) := by
    simp [W, Module.finrank_prod]
  rw [← hfin]
  have hAx : ∀ x x', ‖A x - A x'‖ ≤ ‖U x - U x'‖ + (‖Mb x - Mb x'‖ + |κ x - κ x'| * cv) * c₀ := by
    intro x x'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have e : (A x - A x') w = (U x - U x') w.1 + (Mb x - Mb x') (E₀ w) +
        (κ x - κ x') • colMap v (E₀ w) := by
      have e1 : ∀ x'', A x'' w = U x'' w.1 + Mb x'' (E₀ w) + κ x'' • colMap v (E₀ w) :=
        fun x'' => by
          change U x'' w.1 + (Mb x'' + κ x'' • colMap v) (E₀ w) = _
          rw [add_apply, smul_apply, add_assoc]
      rw [sub_apply, e1, e1, sub_apply, sub_apply]
      module
    rw [e]
    have h1 : ‖(U x - U x') w.1‖ ≤ ‖U x - U x'‖ * ‖w‖ :=
      ((U x - U x').le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg _))
    have hE : ‖E₀ w‖ ≤ c₀ * ‖w‖ := E₀.le_opNorm w
    have h2 : ‖(Mb x - Mb x') (E₀ w)‖ ≤ ‖Mb x - Mb x'‖ * (c₀ * ‖w‖) :=
      ((Mb x - Mb x').le_opNorm _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
    have h3 : ‖(κ x - κ x') • colMap v (E₀ w)‖ ≤ |κ x - κ x'| * (cv * (c₀ * ‖w‖)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (((colMap v).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hE (norm_nonneg _))) (abs_nonneg _)
    calc _ ≤ ‖(U x - U x') w.1‖ + ‖(Mb x - Mb x') (E₀ w)‖ +
          ‖(κ x - κ x') • colMap v (E₀ w)‖ := norm_add₃_le
      _ ≤ ‖U x - U x'‖ * ‖w‖ + ‖Mb x - Mb x'‖ * (c₀ * ‖w‖) +
          |κ x - κ x'| * (cv * (c₀ * ‖w‖)) := add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  have hAb : ∀ x ∈ P, ‖A x‖ ≤ C * T := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [hAdef, add_apply, ContinuousLinearMap.comp_apply, smul_apply]
    have hE : ‖E₀ w‖ ≤ c₀ * ‖w‖ := E₀.le_opNorm w
    have h1 : ‖U x w.1‖ ≤ C * ‖w‖ := ((U x).le_opNorm _).trans
      (mul_le_mul (hUb x hx) (norm_fst_le w) (norm_nonneg _) hC)
    have h2 : ‖Mb x (E₀ w)‖ ≤ C * (c₀ * ‖w‖) := ((Mb x).le_opNorm _).trans
      (mul_le_mul (hMb x hx) hE (norm_nonneg _) hC)
    have h3 : ‖κ x • colMap v (E₀ w)‖ ≤ C * (cv * (c₀ * ‖w‖)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hκb x hx) (((colMap v).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hE (norm_nonneg _))) (norm_nonneg _) hC
    calc _ ≤ ‖U x w.1‖ + (‖Mb x (E₀ w)‖ + ‖κ x • colMap v (E₀ w)‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ C * ‖w‖ + (C * (c₀ * ‖w‖) + C * (cv * (c₀ * ‖w‖))) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = C * (1 + (1 + cv) * c₀) * ‖w‖ := by ring
      _ ≤ C * T * ‖w‖ := by gcongr
  refine dimH_image_inv_lin_le (L := L * T) (C := C * T) (by positivity) (by positivity)
    (fun x hx x' hx' => (hκ x hx x' hx').trans (by
      have h0 := mul_nonneg hL (dist_nonneg (x := x) (y := x'))
      have := mul_le_mul_of_nonneg_left hT1 h0
      linarith))
    (fun x hx x' hx' => (hAx x x').trans ?_) hAb (fun x hx x' hx' => ?_) (fun x hx => ?_)
  · have h1 := hU x hx x' hx'
    have h2 := hM x hx x' hx'
    have h3 := hκ x hx x' hx'
    have hD := dist_nonneg (x := x) (y := x')
    have hc0 : 0 ≤ c₀ := norm_nonneg _
    have hcv0 : 0 ≤ cv := norm_nonneg _
    calc ‖U x - U x'‖ + (‖Mb x - Mb x'‖ + |κ x - κ x'| * cv) * c₀
        ≤ L * dist x x' + (L * dist x x' + L * dist x x' * cv) * c₀ := by gcongr
      _ = L * dist x x' * (1 + (1 + cv) * c₀) := by ring
      _ ≤ L * dist x x' * T := by gcongr
      _ = L * T * dist x x' := by ring
  · simp only [hbdef]
    rw [neg_sub_neg, ← sub_apply]
    refine ((Mb x' - Mb x).le_opNorm _).trans ?_
    rw [norm_sub_rev]
    have hD := dist_nonneg (x := x) (y := x')
    calc ‖Mb x - Mb x'‖ * c₁ ≤ L * dist x x' * T :=
          mul_le_mul (hM x hx x' hx') hTc (norm_nonneg _) (by positivity)
      _ = L * T * dist x x' := by ring
  · simp only [hbdef, norm_neg]
    exact ((Mb x).le_opNorm _).trans (mul_le_mul (hMb x hx) hTc (norm_nonneg _) hC)

/-- **Generic columns.** Let finitely many families be given: parameters `x ∈ P i ⊆ ℝ^{m i}`,
spanning maps `U i x` on `ℝ^{n i}`, frames `Mb i x` with `p'` columns and scalars `κ i x`, all
Lipschitz and bounded, with `m i + n i + p' ≤ dim V`. Then some columns `v` make every column `j`
of `Mb i x + κ i x colMap v` avoid the span of the range of `U i x` and the earlier columns,
wherever `κ i x ≠ 0`. -/
theorem exists_generic_cols [FiniteDimensional ℝ V] {p' K : ℕ} {m n : Fin K → ℕ}
    (hdim : ∀ i, m i + n i + p' ≤ finrank ℝ V)
    {P : ∀ i, Set (Fin (m i) → ℝ)} {U : ∀ i, (Fin (m i) → ℝ) → (Fin (n i) → ℝ) →L[ℝ] V}
    {Mb : ∀ i, (Fin (m i) → ℝ) → (Fin p' → ℝ) →L[ℝ] V} {κ : ∀ i, (Fin (m i) → ℝ) → ℝ}
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hU : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, ‖U i x - U i x'‖ ≤ L * dist x x')
    (hUb : ∀ i, ∀ x ∈ P i, ‖U i x‖ ≤ C)
    (hM : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, ‖Mb i x - Mb i x'‖ ≤ L * dist x x')
    (hMb : ∀ i, ∀ x ∈ P i, ‖Mb i x‖ ≤ C)
    (hκ : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, |κ i x - κ i x'| ≤ L * dist x x')
    (hκb : ∀ i, ∀ x ∈ P i, |κ i x| ≤ C) :
    ∃ v : Fin p' → V, ∀ i, ∀ x ∈ P i, κ i x ≠ 0 → ∀ (j : Fin p') (y : Fin (n i) → ℝ)
      (z : Fin p' → ℝ), (∀ l, j ≤ l → z l = 0) →
      (Mb i x + κ i x • colMap v) (Pi.single j 1) ≠
        U i x y + (Mb i x + κ i x • colMap v) z := by
  have key : ∀ k ≤ p', ∃ v : Fin p' → V, ∀ i, ∀ x ∈ P i, κ i x ≠ 0 → ∀ (j : Fin p'),
      (j : ℕ) < k → ∀ (y : Fin (n i) → ℝ) (z : Fin p' → ℝ), (∀ l, j ≤ l → z l = 0) →
      (Mb i x + κ i x • colMap v) (Pi.single j 1) ≠
        U i x y + (Mb i x + κ i x • colMap v) z := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun i x hx hκx j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv⟩ := ih (by omega)
      set j₀ : Fin p' := ⟨k, by omega⟩ with hj₀
      set B : Fin K → Set V := fun i => {w : V | ∃ x ∈ P i, κ i x ≠ 0 ∧
        ∃ (y : Fin (n i) → ℝ) (z : Fin p' → ℝ), (∀ l, j₀ ≤ l → z l = 0) ∧
          Mb i x (Pi.single j₀ 1) + κ i x • w = U i x y + (Mb i x + κ i x • colMap v) z}
        with hB
      obtain ⟨w, hw⟩ : ∃ w, w ∉ ⋃ i, B i := by
        rcases Nat.eq_zero_or_pos K with hK | hK
        · exact ⟨0, fun h => by
            obtain ⟨i, -⟩ := mem_iUnion.1 h
            exact absurd i.isLt (by omega)⟩
        have hpos : 0 < finrank ℝ V := by have := hdim ⟨0, hK⟩; omega
        have hBd : dimH (⋃ i, B i) < finrank ℝ V := by
          rw [dimH_iUnion]
          have hle : ∀ i, dimH (B i) ≤ ((finrank ℝ V - 1 : ℕ) : ℝ≥0∞) := fun i =>
            (dimH_bad_col_le hL hC (hU i) (hUb i) (hM i) (hMb i) (hκ i) (hκb i) v j₀).trans
              (by
                have := hdim i
                exact_mod_cast (show m i + (n i + k) ≤ finrank ℝ V - 1 by omega))
          refine lt_of_le_of_lt (iSup_le hle) ?_
          exact_mod_cast Nat.sub_lt hpos one_pos
        exact (dense_compl_of_dimH_lt_finrank hBd).nonempty
      have hsame : ∀ (i : Fin K) (x : Fin (m i) → ℝ) (u : Fin p' → ℝ), u j₀ = 0 →
          (Mb i x + κ i x • colMap (Function.update v j₀ w)) u =
            (Mb i x + κ i x • colMap v) u := fun i x u hu => by
        simp only [add_apply, smul_apply,
          colMap_update_of_eq_zero v w hu]
      refine ⟨Function.update v j₀ w, fun i x hx hκx j hj y z hz => ?_⟩
      have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 hj
      have hzj : z j₀ = 0 := hz j₀ (Fin.le_def.2 hjk)
      rcases hjk.lt_or_eq with hjk | hjk
      · have hsj : (Pi.single j (1 : ℝ) : Fin p' → ℝ) j₀ = 0 :=
          Pi.single_eq_of_ne (fun h => by rw [← h] at hjk; exact lt_irrefl _ hjk) _
        rw [hsame i x _ hsj, hsame i x _ hzj]
        exact hv i x hx hκx j hjk y z hz
      · have hjj : j = j₀ := Fin.ext hjk
        intro heq
        apply hw
        refine mem_iUnion.2 ⟨i, x, hx, hκx, y, z, fun l hl => hz l (hjj ▸ hl), ?_⟩
        rw [hsame i x _ hzj, hjj] at heq
        simpa only [add_apply, smul_apply,
          colMap_single, Function.update_self] using heq
  obtain ⟨v, hv⟩ := key p' le_rfl
  exact ⟨v, fun i x hx hκx j => hv i x hx hκx j j.isLt⟩

/-! ### Independence of the two directions -/

/-- The linear map `e ↦ (a e, b e)`. -/
def pairOp (a b : ℝ) : V →L[ℝ] V × V :=
  (a • ContinuousLinearMap.id ℝ V).prod (b • ContinuousLinearMap.id ℝ V)

theorem pairOp_apply (a b : ℝ) (e : V) : pairOp a b e = (a • e, b • e) := rfl

theorem norm_pairOp_le (a b : ℝ) : ‖(pairOp a b : V →L[ℝ] V × V)‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [pairOp_apply, Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_ <;> nlinarith [abs_nonneg a, abs_nonneg b, norm_nonneg e]

theorem pairOp_sub (a b a' b' : ℝ) :
    (pairOp a b : V →L[ℝ] V × V) - pairOp a' b' = pairOp (a - a') (b - b') := by
  ext e <;> simp [pairOp_apply, sub_smul]

theorem abs_mul_sub_mul_le (a a' b b' : ℝ) :
    |a * b - a' * b'| ≤ |a - a'| * |b| + |a'| * |b - b'| := by
  have := norm_smul_sub_smul_le a a' b b'
  simpa only [smul_eq_mul, Real.norm_eq_abs] using this

/-- **Independent directions for generic segment parameters.** Let `λ`, `μ₁`, `μ₂`, `r₁`, `r₂`
be Lipschitz and bounded on `P`, and assume that no combination `x r₁ + y r₂`, `(x, y) ≠ 0`,
vanishes where the coefficients `y μ₁` and `x λ + y μ₂` of `π` vanish. Then outside a set of
parameters `π = (c', e')` of dimension `≤ dim X + 2 + dim V`, the vectors `λ e' + r₁` and
`μ₁ c' + μ₂ e' + r₂` are independent at every point of `P`. -/
theorem exists_bad_indep [FiniteDimensional ℝ V] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {P : Set X} {lam μ₁ μ₂ : X → ℝ} {r₁ r₂ : X → V}
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hlam : ∀ w ∈ P, ∀ w' ∈ P, |lam w - lam w'| ≤ L * dist w w') (hlamb : ∀ w ∈ P, |lam w| ≤ C)
    (hμ₁ : ∀ w ∈ P, ∀ w' ∈ P, |μ₁ w - μ₁ w'| ≤ L * dist w w') (hμ₁b : ∀ w ∈ P, |μ₁ w| ≤ C)
    (hμ₂ : ∀ w ∈ P, ∀ w' ∈ P, |μ₂ w - μ₂ w'| ≤ L * dist w w') (hμ₂b : ∀ w ∈ P, |μ₂ w| ≤ C)
    (hr₁ : ∀ w ∈ P, ∀ w' ∈ P, ‖r₁ w - r₁ w'‖ ≤ L * dist w w') (hr₁b : ∀ w ∈ P, ‖r₁ w‖ ≤ C)
    (hr₂ : ∀ w ∈ P, ∀ w' ∈ P, ‖r₂ w - r₂ w'‖ ≤ L * dist w w') (hr₂b : ∀ w ∈ P, ‖r₂ w‖ ≤ C)
    (hdeg : ∀ w ∈ P, ∀ x y : ℝ, (x, y) ≠ 0 → y * μ₁ w = 0 → x * lam w + y * μ₂ w = 0 →
      x • r₁ w + y • r₂ w ≠ 0) :
    ∃ B : Set (V × V), dimH B ≤ (finrank ℝ X + 2 + finrank ℝ V : ℕ) ∧
      ∀ π ∉ B, ∀ w ∈ P, ∀ x y : ℝ,
        x • (lam w • π.2 + r₁ w) + y • (μ₁ w • π.1 + μ₂ w • π.2 + r₂ w) = 0 → x = 0 ∧ y = 0 := by
  set Q : Set (X × ℝ × ℝ) := P ×ˢ sphere (0 : ℝ × ℝ) 1 with hQ
  set κ₁ : X × ℝ × ℝ → ℝ := fun ξ => ξ.2.2 * μ₁ ξ.1 with hκ₁
  set κ₂ : X × ℝ × ℝ → ℝ := fun ξ => ξ.2.1 * lam ξ.1 + ξ.2.2 * μ₂ ξ.1 with hκ₂
  set s : X × ℝ × ℝ → V := fun ξ => ξ.2.1 • r₁ ξ.1 + ξ.2.2 • r₂ ξ.1 with hs
  set B₁ : Set (V × V) := {π | ∃ ξ ∈ Q, κ₁ ξ ≠ 0 ∧ ∃ e : V,
    π = (κ₁ ξ)⁻¹ • (pairOp (-κ₂ ξ) (κ₁ ξ) e + (-s ξ, 0))} with hB₁
  set B₂ : Set (V × V) := {π | ∃ ξ ∈ Q, κ₂ ξ ≠ 0 ∧ ∃ e : V,
    π = (κ₂ ξ)⁻¹ • (pairOp (κ₂ ξ) 0 e + (0, -s ξ))} with hB₂
  -- bounds on `Q`
  have hcoord : ∀ ξ ∈ Q, |ξ.2.1| ≤ 1 ∧ |ξ.2.2| ≤ 1 := fun ξ hξ => by
    have h1 : ‖ξ.2‖ = 1 := by have := hξ.2; rwa [mem_sphere_zero_iff_norm] at this
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact ⟨h1 ▸ le_max_left _ _, h1 ▸ le_max_right _ _⟩
  have hd : ∀ ξ ξ' : X × ℝ × ℝ, dist ξ.1 ξ'.1 ≤ dist ξ ξ' ∧ |ξ.2.1 - ξ'.2.1| ≤ dist ξ ξ' ∧
      |ξ.2.2 - ξ'.2.2| ≤ dist ξ ξ' := fun ξ ξ' => by
    have h2 := dist_snd_le' ξ ξ'
    refine ⟨dist_fst_le' ξ ξ', ?_, ?_⟩
    · rw [← Real.dist_eq]; exact (dist_fst_le' ξ.2 ξ'.2).trans h2
    · rw [← Real.dist_eq]; exact (dist_snd_le' ξ.2 ξ'.2).trans h2
  -- a product of a coordinate and a function
  have hprodR : ∀ (f : X → ℝ), (∀ w ∈ P, ∀ w' ∈ P, |f w - f w'| ≤ L * dist w w') →
      (∀ w ∈ P, |f w| ≤ C) → ∀ (c : X × ℝ × ℝ → ℝ), (∀ ξ ∈ Q, |c ξ| ≤ 1) →
      (∀ ξ ξ', |c ξ - c ξ'| ≤ dist ξ ξ') → ∀ ξ ∈ Q, ∀ ξ' ∈ Q,
        |c ξ * f ξ.1 - c ξ' * f ξ'.1| ≤ (C + L) * dist ξ ξ' := by
    intro f hf hfb c hc hcL ξ hξ ξ' hξ'
    refine (abs_mul_sub_mul_le _ _ _ _).trans ?_
    have := (hd ξ ξ').1
    calc |c ξ - c ξ'| * |f ξ.1| + |c ξ'| * |f ξ.1 - f ξ'.1|
        ≤ dist ξ ξ' * C + 1 * (L * dist ξ ξ') :=
          add_le_add (mul_le_mul (hcL ξ ξ') (hfb _ hξ.1) (abs_nonneg _) dist_nonneg)
            (mul_le_mul (hc ξ' hξ') ((hf _ hξ.1 _ hξ'.1).trans
              (mul_le_mul_of_nonneg_left this hL)) (abs_nonneg _) zero_le_one)
      _ = (C + L) * dist ξ ξ' := by ring
  have hprodV : ∀ (f : X → V), (∀ w ∈ P, ∀ w' ∈ P, ‖f w - f w'‖ ≤ L * dist w w') →
      (∀ w ∈ P, ‖f w‖ ≤ C) → ∀ (c : X × ℝ × ℝ → ℝ), (∀ ξ ∈ Q, |c ξ| ≤ 1) →
      (∀ ξ ξ', |c ξ - c ξ'| ≤ dist ξ ξ') → ∀ ξ ∈ Q, ∀ ξ' ∈ Q,
        ‖c ξ • f ξ.1 - c ξ' • f ξ'.1‖ ≤ (C + L) * dist ξ ξ' := by
    intro f hf hfb c hc hcL ξ hξ ξ' hξ'
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have := (hd ξ ξ').1
    calc |c ξ - c ξ'| * ‖f ξ.1‖ + |c ξ'| * ‖f ξ.1 - f ξ'.1‖
        ≤ dist ξ ξ' * C + 1 * (L * dist ξ ξ') :=
          add_le_add (mul_le_mul (hcL ξ ξ') (hfb _ hξ.1) (norm_nonneg _) dist_nonneg)
            (mul_le_mul (hc ξ' hξ') ((hf _ hξ.1 _ hξ'.1).trans
              (mul_le_mul_of_nonneg_left this hL)) (norm_nonneg _) zero_le_one)
      _ = (C + L) * dist ξ ξ' := by ring
  have hc1 : ∀ ξ ∈ Q, |ξ.2.1| ≤ 1 := fun ξ hξ => (hcoord ξ hξ).1
  have hc2 : ∀ ξ ∈ Q, |ξ.2.2| ≤ 1 := fun ξ hξ => (hcoord ξ hξ).2
  have hl1 : ∀ ξ ξ' : X × ℝ × ℝ, |ξ.2.1 - ξ'.2.1| ≤ dist ξ ξ' := fun ξ ξ' => (hd ξ ξ').2.1
  have hl2 : ∀ ξ ξ' : X × ℝ × ℝ, |ξ.2.2 - ξ'.2.2| ≤ dist ξ ξ' := fun ξ ξ' => (hd ξ ξ').2.2
  have hκ₁L : ∀ ξ ∈ Q, ∀ ξ' ∈ Q, |κ₁ ξ - κ₁ ξ'| ≤ (C + L) * dist ξ ξ' :=
    hprodR μ₁ hμ₁ hμ₁b _ hc2 hl2
  have hκ₂L : ∀ ξ ∈ Q, ∀ ξ' ∈ Q, |κ₂ ξ - κ₂ ξ'| ≤ 2 * (C + L) * dist ξ ξ' := by
    intro ξ hξ ξ' hξ'
    have e : κ₂ ξ - κ₂ ξ' = (ξ.2.1 * lam ξ.1 - ξ'.2.1 * lam ξ'.1) +
        (ξ.2.2 * μ₂ ξ.1 - ξ'.2.2 * μ₂ ξ'.1) := by simp only [hκ₂]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := hprodR lam hlam hlamb _ hc1 hl1 ξ hξ ξ' hξ'
    have := hprodR μ₂ hμ₂ hμ₂b _ hc2 hl2 ξ hξ ξ' hξ'
    linarith
  have hsL : ∀ ξ ∈ Q, ∀ ξ' ∈ Q, ‖s ξ - s ξ'‖ ≤ 2 * (C + L) * dist ξ ξ' := by
    intro ξ hξ ξ' hξ'
    have e : s ξ - s ξ' = (ξ.2.1 • r₁ ξ.1 - ξ'.2.1 • r₁ ξ'.1) +
        (ξ.2.2 • r₂ ξ.1 - ξ'.2.2 • r₂ ξ'.1) := by simp only [hs]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := hprodV r₁ hr₁ hr₁b _ hc1 hl1 ξ hξ ξ' hξ'
    have := hprodV r₂ hr₂ hr₂b _ hc2 hl2 ξ hξ ξ' hξ'
    linarith
  have hκ₁b : ∀ ξ ∈ Q, |κ₁ ξ| ≤ C := fun ξ hξ => by
    simp only [hκ₁, abs_mul]
    nlinarith [hc2 ξ hξ, hμ₁b _ hξ.1, abs_nonneg ξ.2.2, abs_nonneg (μ₁ ξ.1)]
  have hκ₂b : ∀ ξ ∈ Q, |κ₂ ξ| ≤ 2 * C := fun ξ hξ => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [hc1 ξ hξ, hc2 ξ hξ, hlamb _ hξ.1, hμ₂b _ hξ.1, abs_nonneg ξ.2.1,
      abs_nonneg ξ.2.2, abs_nonneg (lam ξ.1), abs_nonneg (μ₂ ξ.1)]
  have hsb : ∀ ξ ∈ Q, ‖s ξ‖ ≤ 2 * C := fun ξ hξ => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [hc1 ξ hξ, hc2 ξ hξ, hr₁b _ hξ.1, hr₂b _ hξ.1, abs_nonneg ξ.2.1,
      abs_nonneg ξ.2.2, norm_nonneg (r₁ ξ.1), norm_nonneg (r₂ ξ.1)]
  set L' := 4 * (C + L) with hL'
  set C' := 4 * C with hC'
  have hL'0 : 0 ≤ L' := by positivity
  have hD : ∀ ξ ξ' : X × ℝ × ℝ, 0 ≤ dist ξ ξ' := fun _ _ => dist_nonneg
  have hpair_L : ∀ (a b : X × ℝ × ℝ → V), (∀ ξ ∈ Q, ∀ ξ' ∈ Q, ‖a ξ - a ξ'‖ ≤ L' * dist ξ ξ') →
      (∀ ξ ∈ Q, ∀ ξ' ∈ Q, ‖b ξ - b ξ'‖ ≤ L' * dist ξ ξ') →
      ∀ ξ ∈ Q, ∀ ξ' ∈ Q, ‖((a ξ, b ξ) : V × V) - (a ξ', b ξ')‖ ≤ L' * dist ξ ξ' :=
    fun a b ha hb ξ hξ ξ' hξ' => by
      rw [Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (ha ξ hξ ξ' hξ') (hb ξ hξ ξ' hξ')
  have hB₁ : dimH B₁ ≤ (finrank ℝ (X × ℝ × ℝ) + finrank ℝ V : ℕ) := by
    refine dimH_image_inv_lin_le (L := L') (C := C') hL'0 (by positivity)
      (fun ξ hξ ξ' hξ' => (hκ₁L ξ hξ ξ' hξ').trans (by
        have := hD ξ ξ'; nlinarith [hL, hC]))
      (fun ξ hξ ξ' hξ' => ?_) (fun ξ hξ => ?_)
      (hpair_L (fun ξ => -s ξ) (fun _ => 0) (fun ξ hξ ξ' hξ' => ?_)
        (fun ξ hξ ξ' hξ' => by simp only [sub_self, norm_zero]; have := hD ξ ξ'; positivity))
      (fun ξ hξ => ?_)
    · rw [pairOp_sub]
      refine (norm_pairOp_le _ _).trans ?_
      rw [neg_sub_neg, abs_sub_comm]
      have := hκ₁L ξ hξ ξ' hξ'
      have := hκ₂L ξ hξ ξ' hξ'
      have := hD ξ ξ'
      nlinarith
    · refine (norm_pairOp_le _ _).trans ?_
      rw [abs_neg]
      have := hκ₁b ξ hξ
      have := hκ₂b ξ hξ
      linarith
    · rw [neg_sub_neg, norm_sub_rev]
      have := hsL ξ hξ ξ' hξ'
      have := hD ξ ξ'
      nlinarith
    · rw [Prod.norm_def, norm_neg, norm_zero]
      exact max_le ((hsb ξ hξ).trans (by linarith)) (by positivity)
  have hB₂ : dimH B₂ ≤ (finrank ℝ (X × ℝ × ℝ) + finrank ℝ V : ℕ) := by
    refine dimH_image_inv_lin_le (L := L') (C := C') hL'0 (by positivity)
      (fun ξ hξ ξ' hξ' => (hκ₂L ξ hξ ξ' hξ').trans (by
        have := hD ξ ξ'; nlinarith [hL, hC]))
      (fun ξ hξ ξ' hξ' => ?_) (fun ξ hξ => ?_)
      (hpair_L (fun _ => 0) (fun ξ => -s ξ)
        (fun ξ hξ ξ' hξ' => by simp only [sub_self, norm_zero]; have := hD ξ ξ'; positivity)
        (fun ξ hξ ξ' hξ' => ?_))
      (fun ξ hξ => ?_)
    · rw [pairOp_sub, sub_self]
      refine (norm_pairOp_le _ _).trans ?_
      rw [abs_zero, add_zero]
      have := hκ₂L ξ hξ ξ' hξ'
      have := hD ξ ξ'
      nlinarith
    · refine (norm_pairOp_le _ _).trans ?_
      rw [abs_zero, add_zero]
      have := hκ₂b ξ hξ
      linarith
    · rw [neg_sub_neg, norm_sub_rev]
      have := hsL ξ hξ ξ' hξ'
      have := hD ξ ξ'
      nlinarith
    · rw [Prod.norm_def, norm_neg, norm_zero]
      exact max_le (by positivity) ((hsb ξ hξ).trans (by linarith))
  have hfin : finrank ℝ (X × ℝ × ℝ) = finrank ℝ X + 2 := by
    simp [Module.finrank_prod]
  refine ⟨B₁ ∪ B₂, ?_, fun π hπ w hw x y he => ?_⟩
  · rw [dimH_union, ← hfin]
    exact max_le hB₁ hB₂
  by_contra hne
  have hxy : (x, y) ≠ 0 := fun h0 => hne ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  set r := ‖(x, y)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hxy
  set ξ : X × ℝ × ℝ := (w, r⁻¹ • (x, y)) with hξ
  have hξQ : ξ ∈ Q := ⟨hw, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']⟩
  have hξ1 : ξ.2.1 = r⁻¹ * x := rfl
  have hξ2 : ξ.2.2 = r⁻¹ * y := rfl
  -- the scaled relation
  have he' : κ₁ ξ • π.1 + κ₂ ξ • π.2 + s ξ = 0 := by
    have := congrArg (fun u => r⁻¹ • u) he
    simp only [smul_zero] at this
    rw [← this]
    simp only [hκ₁, hκ₂, hs, hξ1, hξ2]
    module
  have hne' : (ξ.2.1, ξ.2.2) ≠ 0 := by
    intro h0
    have h1 : r⁻¹ * x = 0 := congrArg Prod.fst h0
    have h2 : r⁻¹ * y = 0 := congrArg Prod.snd h0
    have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr0.ne'
    exact hne ⟨(mul_eq_zero.1 h1).resolve_left hr', (mul_eq_zero.1 h2).resolve_left hr'⟩
  by_cases h1 : κ₁ ξ = 0
  · by_cases h2 : κ₂ ξ = 0
    · apply hdeg w hw ξ.2.1 ξ.2.2 hne' h1 h2
      have := he'
      rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at this
      exact this
    · apply hπ
      refine Or.inr ⟨ξ, hξQ, h2, π.1, ?_⟩
      rw [h1, zero_smul, zero_add] at he'
      have hs' : s ξ = -(κ₂ ξ • π.2) := eq_neg_of_add_eq_zero_right he'
      refine Prod.ext ?_ ?_
      · simp only [pairOp_apply, Prod.smul_fst, Prod.fst_add, add_zero, smul_smul,
          inv_mul_cancel₀ h2, one_smul]
      · simp only [pairOp_apply, Prod.smul_snd, Prod.snd_add, zero_smul, zero_add, hs', neg_neg,
          smul_smul, inv_mul_cancel₀ h2, one_smul]
  · apply hπ
    refine Or.inl ⟨ξ, hξQ, h1, π.2, ?_⟩
    have hs' : κ₁ ξ • π.1 = -(κ₂ ξ • π.2) - s ξ := by
      calc κ₁ ξ • π.1 = κ₁ ξ • π.1 + κ₂ ξ • π.2 + s ξ - κ₂ ξ • π.2 - s ξ := by abel
        _ = _ := by rw [he']; abel
    refine Prod.ext ?_ ?_
    · simp only [pairOp_apply, Prod.smul_fst, Prod.fst_add, neg_smul]
      rw [← sub_eq_add_neg, ← hs', smul_smul, inv_mul_cancel₀ h1, one_smul]
    · simp only [pairOp_apply, Prod.smul_snd, Prod.snd_add, add_zero, smul_smul,
        inv_mul_cancel₀ h1, one_smul]

end InjMove

end TopComb
