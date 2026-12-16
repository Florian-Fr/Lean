module

public import TopComb.TopObstruction.Bubble
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The local degree of a bubble

For an ordered top face `x` whose facets carry bubbles (`Bubbles`), the obstruction cochain of the
map with bubbles is computed by the regular-value formula `brouwerDegree_eq_sum_sign_det`: its
zeros in the chart are the zero of `linMap y` (where no bubble is active) and one zero per bubble
on a facet of `x`. At the zero of the `k`-th bubble on the facet opposite to `x j`, the derivative
in the chart is the linear part of a simplex with vertices `y (σ (x i)) / r` (`i ≠ j`) and a point
`P` whose barycentric weights in them sum to more than `1`; so the local degree is
`-(-1)ʲ · sign σ · sign det_b (y ∘ x ∘ succAbove j)` (`sign_det_bubble`). Summing,
`obs_map_eq`: the obstruction cochain changes by `-∑ⱼ (-1)ʲ nⱼ sⱼ sign det_b (y ∘ x ∘ succAbove j)`.

* `linPartW b Y`: the linear part of `z ↦ ∑ᵢ bary b z i • Y i`, for `Y` in any vector space;
* `facet x j`: the face of `x` opposite to `x j`;
* `pstar`, `zstar`: the zero of a bubble in the face and in the chart.
-/

noncomputable section

open Finset Metric Set Filter Topology TauCeti

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

/-! ## Affine maps of the standard simplex -/

section LinPart

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The linear part of `z ↦ ∑ᵢ bary b z i • Y i`. -/
def linPartW (Y : Fin (m + 2) → W) : V →ₗ[ℝ] W :=
  ∑ k, (b.coord k).smulRight (Y k.succ - Y 0)

theorem linPart_eq_linPartW (Y : Fin (m + 2) → V) : linPart b Y = linPartW b Y := rfl

theorem linPartW_apply (Y : Fin (m + 2) → W) (z : V) :
    linPartW b Y z = ∑ k, b.repr z k • (Y k.succ - Y 0) := by
  simp [linPartW, LinearMap.sum_apply]

theorem sum_bary_smul_eq' (Y : Fin (m + 2) → W) (z : V) :
    ∑ i, bary b z i • Y i = ∑ i, (1 / ((m : ℝ) + 2)) • Y i + linPartW b Y z := by
  rw [linPartW_apply, Fin.sum_univ_succ,
    Fin.sum_univ_succ (f := fun i => (1 / ((m : ℝ) + 2)) • Y i)]
  simp only [bary_zero_idx, bary_succ, sub_smul, add_smul, Finset.sum_add_distrib, smul_sub,
    Finset.sum_sub_distrib, Finset.sum_smul]
  abel

theorem linPartW_add_apply (Y Y' : Fin (m + 2) → W) (z : V) :
    linPartW b (fun i => Y i + Y' i) z = linPartW b Y z + linPartW b Y' z := by
  simp only [linPartW_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add]
  congr 1
  abel

theorem linPartW_smul_apply (c : ℝ) (Y : Fin (m + 2) → W) (z : V) :
    linPartW b (fun i => c • Y i) z = c • linPartW b Y z := by
  simp only [linPartW_apply, Finset.smul_sum, ← smul_sub]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem linPartW_smul_vec_apply (a : Fin (m + 2) → ℝ) (v : W) (z : V) :
    linPartW b (fun i => a i • v) z = linPartW b a z • v := by
  simp only [linPartW_apply, ← sub_smul, smul_smul, Finset.sum_smul, smul_eq_mul]

end LinPart

theorem hasFDerivAt_sum_bary_smul [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (Y : Fin (m + 2) → W) (z : V) :
    HasFDerivAt (fun z => ∑ i, bary b z i • Y i)
      (LinearMap.toContinuousLinearMap (linPartW b Y)) z := by
  have h : (fun z => ∑ i, bary b z i • Y i) =
      fun z => ∑ i, (1 / ((m : ℝ) + 2)) • Y i + linPartW b Y z :=
    funext (sum_bary_smul_eq' b Y)
  rw [h]
  exact (LinearMap.toContinuousLinearMap (linPartW b Y)).hasFDerivAt.const_add _

theorem hasFDerivAt_bary [FiniteDimensional ℝ V] (j : Fin (m + 2)) (z : V) :
    HasFDerivAt (fun z => bary b z j)
      (LinearMap.toContinuousLinearMap (linPartW b fun i => if i = j then (1 : ℝ) else 0)) z := by
  have h : (fun z => bary b z j) =
      fun z => ∑ i, bary b z i • (if i = j then (1 : ℝ) else 0) := by
    funext z
    simp
  rw [h]
  exact hasFDerivAt_sum_bary_smul b _ z

theorem hdet_add_const (Y : Fin (m + 2) → V) (v : V) :
    hdet b (fun i => Y i + v) = hdet b Y := by
  rw [hdet_eq_det, hdet_eq_det]
  congr 1
  funext i
  abel

/-! ## Charts and facets -/

variable {U : Type*} [DecidableEq U]

theorem chart_eq_sum (x : Fin (m + 2) → U) (z : V) :
    chart b x z = ∑ i, bary b z i • Pi.single (x i) (1 : ℝ) := by
  funext u
  simp only [chart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (x i) u with h | h
  · simp [h]
  · simp [h, Ne.symm h]

theorem linear_chart {W : Type*} [AddCommGroup W] [Module ℝ W] (L : (U → ℝ) →ₗ[ℝ] W)
    (x : Fin (m + 2) → U) (z : V) :
    L (chart b x z) = ∑ i, bary b z i • L (Pi.single (x i) 1) := by
  rw [chart_eq_sum, map_sum]
  simp only [map_smul]

/-- The face of `x` opposite to `x j`. -/
def facet (x : Fin (m + 2) → U) (j : Fin (m + 2)) : Finset U :=
  univ.image fun l => x (j.succAbove l)

theorem mem_facet {x : Fin (m + 2) → U} {j : Fin (m + 2)} {u : U} :
    u ∈ facet x j ↔ ∃ l, x (j.succAbove l) = u := by
  simp [facet]

theorem notMem_facet {x : Fin (m + 2) → U} (hx : Function.Injective x) (j : Fin (m + 2)) :
    x j ∉ facet x j := by
  rw [mem_facet]
  rintro ⟨l, hl⟩
  exact Fin.succAbove_ne j l (hx hl)

theorem mem_facet_of_ne {x : Fin (m + 2) → U} {i j : Fin (m + 2)} (h : i ≠ j) :
    x i ∈ facet x j := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
  exact mem_facet.2 ⟨l, rfl⟩

theorem card_facet {x : Fin (m + 2) → U} (hx : Function.Injective x) (j : Fin (m + 2)) :
    (facet x j).card = m + 1 := by
  rw [facet, Finset.card_image_of_injective (s := univ) (f := fun l => x (j.succAbove l))
    (hx.comp Fin.succAbove_right_injective), card_univ, Fintype.card_fin]

theorem massOn_facet_chart {x : Fin (m + 2) → U} (hx : Function.Injective x)
    (j : Fin (m + 2)) (z : V) : massOn (facet x j) (chart b x z) = 1 - bary b z j := by
  rw [massOn, facet, Finset.sum_image fun l _ l' _ h => Fin.succAbove_right_injective (hx h)]
  simp only [chart_apply_of_injective b hx]
  have := sum_bary b z
  rw [Fin.sum_univ_succAbove _ j] at this
  linarith

theorem exists_eq_facet {x : Fin (m + 2) → U} (hx : Function.Injective x) {τ : Finset U}
    (hτ : τ.card = m + 1) (hsub : ∀ u ∈ τ, ∃ i, x i = u) : ∃ j, τ = facet x j := by
  obtain ⟨j, hj⟩ : ∃ j, x j ∉ τ := by
    by_contra h
    push Not at h
    have : (Finset.univ.image x).card ≤ τ.card := card_le_card fun u hu => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
      exact h i
    rw [Finset.card_image_of_injective _ hx, card_univ, Fintype.card_fin, hτ] at this
    omega
  refine ⟨j, eq_of_subset_of_card_le (fun u hu => ?_) (by rw [card_facet hx, hτ])⟩
  obtain ⟨i, rfl⟩ := hsub u hu
  exact mem_facet_of_ne fun h => hj (h ▸ hu)

variable [Fintype U]

theorem linMap_single (y : U → V) (v : U) : linMap y (Pi.single v 1) = y v := by
  simp [linMap, Pi.single_apply]

/-! ## The zero of a bubble -/

section Zero

variable {B : Bubbles U}

/-- The zero of the `k`-th bubble on the facet opposite to `x j`. -/
def pstar (B : Bubbles U) (x : Fin (m + 2) → U) (j : Fin (m + 2)) (k : ℕ) : U → ℝ :=
  fun u => (1 - B.ε / 2) * B.cen (facet x j) k u + if u = x j then B.ε / 2 else 0

theorem Bubbles.sum_cen {d : Σ _ : Finset U, ℕ} (hB : B.Good m) (hd : d ∈ B.idx) :
    ∑ u, B.cen d.1 d.2 u = 1 := by
  rw [← hB.massOn_cen hd, massOn]
  exact (Finset.sum_subset (subset_univ _) fun u _ hu => Bubbles.cen_of_notMem _ hu).symm

omit [Fintype U] in
theorem Bubbles.cen_nonneg {d : Σ _ : Finset U, ℕ} (hB : B.Good m) (hd : d ∈ B.idx) (u : U) :
    0 ≤ B.cen d.1 d.2 u := by
  by_cases hu : u ∈ d.1
  · exact le_trans (by positivity) (hB.cen_ge hd hu)
  · rw [Bubbles.cen_of_notMem _ hu]

variable {x : Fin (m + 2) → U} {j : Fin (m + 2)} {k : ℕ}

omit [Fintype U] in
theorem pstar_of_forall_ne {u : U} (hu : ∀ i, x i ≠ u) : pstar B x j k u = 0 := by
  have h1 : u ∉ facet x j := fun h => by
    obtain ⟨l, hl⟩ := mem_facet.1 h
    exact hu _ hl
  simp [pstar, Bubbles.cen_of_notMem _ h1, Ne.symm (hu j)]

theorem sum_pstar (hB : B.Good m) (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) :
    ∑ u, pstar B x j k u = 1 := by
  have h := Bubbles.sum_cen hB hd
  simp only at h
  rw [show ∑ u, pstar B x j k u = (1 - B.ε / 2) * ∑ u, B.cen (facet x j) k u + B.ε / 2 by
    simp [pstar, Finset.sum_add_distrib, ← Finset.mul_sum], h]
  ring

omit [Fintype U] in
theorem pstar_nonneg (hB : B.Good m) (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx)
    (u : U) : 0 ≤ pstar B x j k u := by
  have h1 := Bubbles.cen_nonneg hB hd u
  have h2 := hB.ε_le_half
  have h3 := hB.ε_pos
  unfold pstar
  have : 0 ≤ (if u = x j then B.ε / 2 else 0) := by split_ifs <;> linarith
  have : 0 ≤ (1 - B.ε / 2) * B.cen (facet x j) k u := mul_nonneg (by linarith) h1
  linarith

omit [Fintype U] in
theorem pstar_pos (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) (i : Fin (m + 2)) :
    0 < pstar B x j k (x i) := by
  have h2 := hB.ε_le_half
  have h3 := hB.ε_pos
  unfold pstar
  by_cases hij : i = j
  · subst hij
    rw [Bubbles.cen_of_notMem _ (notMem_facet hx i)]
    simp only [↓reduceIte]
    linarith
  · have hc := hB.cen_ge hd (mem_facet_of_ne hij)
    rw [ite_eq_right (fun h => hij (hx h))]
    have : 0 < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    have : 0 < (1 - B.ε / 2) * B.cen (facet x j) k (x i) :=
      mul_pos (by linarith) (by simp only at hc; linarith)
    linarith

omit [Fintype U] in
theorem massOn_pstar (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) :
    massOn (facet x j) (pstar B x j k) = 1 - B.ε / 2 := by
  have h := hB.massOn_cen hd
  simp only at h
  simp only [massOn, pstar, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    ite_eq_right (notMem_facet hx j)] at h ⊢
  rw [h]
  ring

omit [Fintype U] in
theorem dispL_pstar (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) :
    dispL (facet x j) (B.cen (facet x j) k) (pstar B x j k) = 0 := by
  funext u
  rw [dispL_apply, massOn_pstar hB hx hd, Pi.zero_apply]
  by_cases hu : u ∈ facet x j
  · have hne : u ≠ x j := fun h => notMem_facet hx j (h ▸ hu)
    simp only [hu, ↓reduceIte, pstar, hne, add_zero]
    ring
  · simp only [hu, ↓reduceIte, Bubbles.cen_of_notMem _ hu, mul_zero, sub_zero]

theorem active_pstar (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) :
    B.Active ⟨facet x j, k⟩ (pstar B x j k) := by
  have := hB.ε_pos
  refine ⟨?_, ?_⟩
  · simp only
    rw [massOn_pstar hB hx hd]
    linarith
  · simp only
    rw [dispL_pstar hB hx hd]
    simp [l1, hB.r_pos]

theorem map_pstar (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) (y : U → V) :
    B.map y (pstar B x j k) = 0 := by
  rw [hB.map_eq_of_active y hd (pstar_nonneg hB hd) (sum_pstar hB hd) (active_pstar hB hx hd)]
  have hε := hB.ε_pos
  have hw : bwt (facet x j) (B.cen (facet x j) k) B.ε B.r (pstar B x j k) = 1 := by
    unfold bwt
    rw [massOn_pstar hB hx hd, dispL_pstar hB hx hd, sub_sub_cancel]
    have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * l1 (0 : U → ℝ) / B.r - 1) : ℝ) = 0 := by
      rw [Set.projIcc_of_le_left _ (by simp [l1])]
    have h2 : (Set.projIcc (0 : ℝ) 1 zero_le_one (B.ε / 2 / B.ε) : ℝ) = 1 / 2 := by
      rw [show B.ε / 2 / B.ε = 1 / 2 by field_simp]
      rw [Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
    rw [h1, h2]
    norm_num
  simp only [Bubbles.term, bterm]
  rw [hw, dispL_pstar hB hx hd, one_smul]
  simp [linMap]

/-- The zero of the bubble in the chart. -/
def zstar (b : Module.Basis (Fin (m + 1)) ℝ V) (B : Bubbles U) (x : Fin (m + 2) → U)
    (j : Fin (m + 2)) (k : ℕ) : V :=
  unchart b x (pstar B x j k)

theorem chart_zstar (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) :
    chart b x (zstar b B x j k) = pstar B x j k :=
  chart_unchart b hx (fun _ hu => pstar_of_forall_ne hu) (sum_pstar hB hd)

theorem bary_zstar (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) :
    bary b (zstar b B x j k) = fun i => pstar B x j k (x i) :=
  bary_unchart b hx (fun _ hu => pstar_of_forall_ne hu) (sum_pstar hB hd)

theorem zstar_mem [FiniteDimensional ℝ V] (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) :
    zstar b B x j k ∈ simplexInt b := fun i => by
  rw [bary_zstar b hB hx hd]
  exact pstar_pos hB hx hd i

end Zero

/-! ## The derivative at the zero of a bubble -/

section Derivative

variable [FiniteDimensional ℝ V] {B : Bubbles U} {x : Fin (m + 2) → U} {j : Fin (m + 2)} {k : ℕ}

/-- The displacement term of the `k`-th bubble on the facet `j`, as a linear map. -/
def bA (B : Bubbles U) (y : U → V) (x : Fin (m + 2) → U) (j : Fin (m + 2)) (k : ℕ) :
    (U → ℝ) →ₗ[ℝ] V :=
  (linMapL fun u => y (B.perm (facet x j) u)).comp (dispL (facet x j) (B.cen (facet x j) k))

omit [FiniteDimensional ℝ V] in
theorem bA_apply (y : U → V) (p : U → ℝ) :
    bA B y x j k p =
      linMap (fun u => y (B.perm (facet x j) u)) (dispL (facet x j) (B.cen (facet x j) k) p) := by
  simp [bA, linMapL_apply]

omit [Fintype U] in
theorem chart_nonneg (hx : Function.Injective x) {z : V} (hz : z ∈ closure (simplexInt b))
    (u : U) : 0 ≤ chart b x z u := by
  by_cases h : ∃ i, x i = u
  · obtain ⟨i, rfl⟩ := h
    rw [chart_apply_of_injective b hx]
    exact closure_simplexInt_subset b hz i
  · push Not at h
    rw [chart_apply_of_forall_ne b h]

theorem map_chart_eq_local (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) (y : U → V) {z : V}
    (hz : z ∈ simplexInt b) (hzj : bary b z j < B.ε)
    (hzq : l1 (dispL (facet x j) (B.cen (facet x j) k) (chart b x z)) < B.r / 2) :
    B.map y (chart b x z) =
      (2 / B.ε * bary b z j - 1) • linMap y (chart b x z) +
        (2 / B.r - 2 / (B.r * B.ε) * bary b z j) • bA B y x j k (chart b x z) := by
  have hε := hB.ε_pos
  have hr := hB.r_pos
  have hp0 := chart_nonneg b hx (subset_closure hz)
  have hp1 := sum_chart b x z
  have hm := massOn_facet_chart b hx j z
  have ha : B.Active ⟨facet x j, k⟩ (chart b x z) :=
    ⟨by simp only; rw [hm, sub_sub_cancel]; exact hzj, by simp only; linarith⟩
  rw [hB.map_eq_of_active y hd hp0 hp1 ha]
  simp only [Bubbles.term, bterm, bwt]
  rw [hm, sub_sub_cancel,
    Set.projIcc_of_mem _ ⟨div_nonneg (hz j).le hε.le, (div_le_one hε).2 hzj.le⟩,
    Set.projIcc_of_le_left _ (by rw [sub_nonpos, div_le_one hr]; linarith), bA_apply]
  module

theorem hasFDerivAt_map_zstar (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) (y : U → V) :
    HasFDerivAt (fun z => B.map y (chart b x z))
      (LinearMap.toContinuousLinearMap (linPartW b fun i =>
        (2 / B.ε * (if i = j then 1 else 0)) • linMap y (pstar B x j k) +
          (1 / B.r) • bA B y x j k (Pi.single (x i) 1))) (zstar b B x j k) := by
  have hε := hB.ε_pos
  have hr := hB.r_pos
  set z0 := zstar b B x j k with hz0def
  have hbj : bary b z0 j = B.ε / 2 := by
    rw [hz0def, bary_zstar b hB hx hd]
    simp [pstar, Bubbles.cen_of_notMem _ (notMem_facet hx j)]
  have hq0 : dispL (facet x j) (B.cen (facet x j) k) (chart b x z0) = 0 := by
    rw [hz0def, chart_zstar b hB hx hd, dispL_pstar hB hx hd]
  set O := simplexInt b ∩ {z | bary b z j < B.ε} ∩
    {z | l1 (dispL (facet x j) (B.cen (facet x j) k) (chart b x z)) < B.r / 2} with hOdef
  have hO : IsOpen O := by
    refine ((isOpen_simplexInt b).inter (isOpen_lt (continuous_bary b j) continuous_const)).inter
      (isOpen_lt (continuous_l1.comp ((LinearMap.continuous_of_finiteDimensional _).comp
        (continuous_chart b x))) continuous_const)
  have hz0O : z0 ∈ O := by
    refine ⟨⟨zstar_mem b hB hx hd, ?_⟩, ?_⟩
    · show bary b z0 j < B.ε
      rw [hbj]
      linarith
    · show l1 _ < B.r / 2
      rw [hq0]
      simp [l1, hr]
  have heq : (fun z => B.map y (chart b x z)) =ᶠ[𝓝 z0] fun z =>
      (2 / B.ε * bary b z j - 1) • (∑ i, bary b z i • y (x i)) +
        (2 / B.r - 2 / (B.r * B.ε) * bary b z j) •
          ∑ i, bary b z i • bA B y x j k (Pi.single (x i) 1) := by
    filter_upwards [hO.mem_nhds hz0O] with z hz
    rw [map_chart_eq_local b hB hx hd y hz.1.1 hz.1.2 hz.2, linMap_chart, linear_chart]
  have hE := ((((hasFDerivAt_bary b j z0).const_mul (2 / B.ε)).sub_const 1).smul
    (hasFDerivAt_sum_bary_smul b (fun i => y (x i)) z0)).add
    ((((hasFDerivAt_bary b j z0).const_mul (2 / (B.r * B.ε))).const_sub (2 / B.r)).smul
    (hasFDerivAt_sum_bary_smul b (fun i => bA B y x j k (Pi.single (x i) 1)) z0))
  refine (hE.congr_fderiv ?_).congr_of_eventuallyEq heq
  have hG1 : ∑ i, bary b z0 i • y (x i) = linMap y (pstar B x j k) := by
    rw [← linMap_chart, hz0def, chart_zstar b hB hx hd]
  have hG2 : ∑ i, bary b z0 i • bA B y x j k (Pi.single (x i) 1) = 0 := by
    rw [← linear_chart, bA_apply, hq0]
    simp [linMap]
  have hα : 2 / B.ε * (B.ε / 2) - 1 = 0 := by field_simp; ring
  have hβ : 2 / B.r - 2 / (B.r * B.ε) * (B.ε / 2) = 1 / B.r := by field_simp; ring
  refine ContinuousLinearMap.ext fun ξ => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    LinearMap.coe_toContinuousLinearMap']
  rw [hbj, hG1, hG2, hα, hβ, linPartW_add_apply, linPartW_smul_vec_apply, linPartW_smul_apply]
  have h2 : linPartW b (fun i => 2 / B.ε * (if i = j then (1 : ℝ) else 0)) ξ =
      2 / B.ε * linPartW b (fun i => if i = j then (1 : ℝ) else 0) ξ :=
    linPartW_smul_apply b (2 / B.ε) _ ξ
  rw [h2]
  simp only [zero_smul, smul_zero, add_zero, zero_add, smul_eq_mul]

/-- **The local degree of a bubble.** -/
theorem sign_hdet_bubble (hB : B.Good m) (hx : Function.Injective x)
    (hd : (⟨facet x j, k⟩ : Σ _ : Finset U, ℕ) ∈ B.idx) (y : U → V)
    (hli : ∀ z : Fin (m + 1) → U, Function.Injective z → (∀ i, z i ∈ facet x j) →
      LinearIndependent ℝ fun i => y (z i))
    {ℓ : V →ₗ[ℝ] ℝ} (hℓ : ∀ u ∈ facet x j, ℓ (y u) = 1)
    (hℓε : B.ε * (1 + ∑ u, |ℓ (y u)|) < 1) :
    (SignType.sign (hdet b fun i =>
        (2 / B.ε * (if i = j then 1 else 0)) • linMap y (pstar B x j k) +
          (1 / B.r) • bA B y x j k (Pi.single (x i) 1)) : ℤ) =
      -((-1) ^ (j : ℕ) * ((if B.flip (facet x j) then -1 else 1) *
        (SignType.sign (b.det fun l => y (x (j.succAbove l))) : ℤ))) := by
  have hε := hB.ε_pos
  have hr := hB.r_pos
  have hτ := (Bubbles.mem_idx.1 hd).1
  set τ := facet x j with hτdef
  set c := B.cen τ k with hcdef
  set σ := B.perm τ with hσdef
  set Fp := linMap y (pstar B x j k) with hFp
  set Fc := linMap (fun u => y (σ u)) c with hFc
  -- the displacement term at the vertices
  have hA : ∀ i, bA B y x j k (Pi.single (x i) 1) =
      if i = j then 0 else y (σ (x i)) - Fc := by
    intro i
    rw [bA_apply]
    by_cases hij : i = j
    · subst hij
      have hmass : massOn τ (Pi.single (x i) (1 : ℝ)) = 0 := by
        rw [massOn, Finset.sum_pi_single', ite_eq_right (notMem_facet hx i)]
      have h0 : dispL τ c (Pi.single (x i) 1) = 0 := by
        funext u
        rw [dispL_apply, hmass, Pi.zero_apply, zero_mul, sub_zero]
        split_ifs with hu
        · exact Pi.single_eq_of_ne (fun h => notMem_facet hx i (by rw [← h]; exact hu)) _
        · rfl
      rw [h0, ite_eq_left rfl]
      simp [linMap]
    · have hxi : x i ∈ τ := mem_facet_of_ne hij
      have hmass : massOn τ (Pi.single (x i) (1 : ℝ)) = 1 := by
        rw [massOn, Finset.sum_pi_single', ite_eq_left hxi]
      have h1 : dispL τ c (Pi.single (x i) 1) = Pi.single (x i) 1 - c := by
        funext u
        rw [dispL_apply, hmass, one_mul, Pi.sub_apply]
        split_ifs with hu
        · rfl
        · rw [Pi.single_eq_of_ne (fun h => hu (by rw [h]; exact hxi)), hcdef,
            Bubbles.cen_of_notMem _ hu]
      rw [h1, ite_eq_right hij, ← linMapL_apply, map_sub, linMapL_apply, linMapL_apply,
        linMap_single]
  -- the vertex family of `σ` on the facet
  set v : Fin (m + 1) → V := fun l => y (σ (x (j.succAbove l))) with hvdef
  have hvli : LinearIndependent ℝ v := by
    refine hli (fun l => σ (x (j.succAbove l)))
      (σ.injective.comp (hx.comp Fin.succAbove_right_injective)) fun l => ?_
    exact Bubbles.perm_mem hB hτ (mem_facet.2 ⟨l, rfl⟩)
  have hspan := hvli.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin])
  set P : V := (2 / B.ε) • Fp + (1 / B.r) • Fc with hPdef
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top : P ∈ Submodule.span ℝ (Set.range v))
  -- `ℓ` on the pieces
  have hℓv : ∀ l, ℓ (v l) = 1 := fun l =>
    hℓ _ (Bubbles.perm_mem hB hτ (mem_facet.2 ⟨l, rfl⟩))
  have hℓFc : ℓ Fc = 1 := by
    have h := Bubbles.sum_cen hB hd
    simp only at h
    rw [hFc, linMap, map_sum, ← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hu : u ∈ τ
    · rw [hℓ _ (Bubbles.perm_mem hB hτ hu), mul_one]
    · rw [hcdef, Bubbles.cen_of_notMem _ hu, zero_mul]
  have hℓFp : 0 < ℓ Fp :=
    Bubbles.pos_of_one_sub_massOn_le y hℓ hℓε (pstar_nonneg hB hd) (sum_pstar hB hd)
      (by rw [massOn_pstar hB hx hd]; linarith)
  have hμsum : ∑ l, μ l = ℓ P := by
    rw [← hμ, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hℓv, smul_eq_mul, mul_one]
  have hℓP : ℓ P = 2 / B.ε * ℓ Fp + 1 / B.r := by
    rw [hPdef, map_add, map_smul, map_smul, hℓFc, smul_eq_mul, smul_eq_mul, mul_one]
  -- the determinant
  have hW : (fun i => (2 / B.ε * (if i = j then 1 else 0)) • Fp +
      (1 / B.r) • bA B y x j k (Pi.single (x i) 1) + (1 / B.r) • Fc) =
      j.insertNth P fun l => (1 / B.r) • v l := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
    · rw [Fin.insertNth_apply_same, hA, ite_eq_left rfl, ite_eq_left rfl, hPdef]
      simp only [mul_one, smul_zero, add_zero]
    · rw [Fin.insertNth_apply_succAbove, hA, ite_eq_right (Fin.succAbove_ne j l),
        ite_eq_right (Fin.succAbove_ne j l), hvdef]
      simp only [mul_zero, zero_smul, zero_add, smul_sub, sub_add_cancel]
  have hcons : P = ∑ l, (B.r * μ l) • ((1 / B.r) • v l) := by
    rw [← hμ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    field_simp
  have hdetv : b.det v = (if B.flip τ then -1 else 1) *
      b.det fun l => y (x (j.succAbove l)) := by
    rw [hvdef, hσdef, Bubbles.perm]
    split_ifs with hfl
    · obtain ⟨l₁, hl₁⟩ := mem_facet.1 (hB.v₁_mem τ hτ)
      obtain ⟨l₂, hl₂⟩ := mem_facet.1 (hB.v₂_mem τ hτ)
      have hne : l₁ ≠ l₂ := fun h => hB.v_ne τ hτ (by rw [← hl₁, ← hl₂, h])
      have hz : Function.Injective fun l => x (j.succAbove l) :=
        hx.comp Fin.succAbove_right_injective
      have : (fun l => y (Equiv.swap (B.v₁ τ) (B.v₂ τ) (x (j.succAbove l)))) =
          (fun l => y (x (j.succAbove l))) ∘ Equiv.swap l₁ l₂ := by
        funext l
        simp only [Function.comp_apply]
        rw [← hl₁, ← hl₂]
        exact congrArg y (hz.map_swap l₁ l₂ l).symm
      rw [this, AlternatingMap.map_swap _ _ hne]
      ring
    · simp
  have hdetQ : b.det (fun l => (1 / B.r) • v l) = (∏ _l : Fin (m + 1), (1 / B.r)) * b.det v := by
    rw [AlternatingMap.map_smul_univ (b.det) (fun _ => 1 / B.r) v, smul_eq_mul]
  have hval : hdet b (fun i => (2 / B.ε * (if i = j then 1 else 0)) • Fp +
      (1 / B.r) • bA B y x j k (Pi.single (x i) 1)) =
      (-1) ^ (j : ℕ) * (-(2 * B.r / B.ε * ℓ Fp * ∏ _l : Fin (m + 1), (1 / B.r)) *
        ((if B.flip τ then -1 else 1) * b.det fun l => y (x (j.succAbove l)))) := by
    rw [← hdet_add_const b _ ((1 / B.r) • Fc), hW, hdet_insertNth,
      hdet_cons b P _ hcons.symm, hdetQ, hdetv]
    have hsum : ∑ l, B.r * μ l = B.r * (2 / B.ε * ℓ Fp + 1 / B.r) := by
      rw [← Finset.mul_sum, hμsum, hℓP]
    rw [hsum]
    field_simp
    ring
  rw [hval, sign_neg_one_pow_mul]
  have hK : 0 < 2 * B.r / B.ε * ℓ Fp * ∏ _l : Fin (m + 1), (1 / B.r) := by
    have : 0 < ∏ _l : Fin (m + 1), (1 / B.r) := Finset.prod_pos fun _ _ => by positivity
    positivity
  rw [neg_mul, Left.sign_neg, sign_mul, sign_pos hK, one_mul]
  split_ifs
  · simp [Left.sign_neg]
  · simp

end Derivative

/-! ## The obstruction cochain of the map with bubbles -/

section Degree

variable [FiniteDimensional ℝ V] {B : Bubbles U}

/-- **The bubbles change the obstruction cochain** of an ordered top face `x` by
`-∑ⱼ (-1)ʲ nⱼ sⱼ sign det_b (y ∘ x ∘ succAbove j)`, where `nⱼ` is the number of bubbles on the
facet opposite to `x j` and `sⱼ = -1` if they carry the transposition. -/
theorem obs_map_eq (hB : B.Good m) (y : U → V) {x : Fin (m + 2) → U}
    (hx : Function.Injective x) (hfacet : ∀ j, facet x j ∈ B.T)
    (hli : ∀ τ ∈ B.T, ∀ z : Fin (m + 1) → U, Function.Injective z → (∀ i, z i ∈ τ) →
      LinearIndependent ℝ fun i => y (z i))
    (hind : ∀ τ ∈ B.T, ∀ q : U → ℝ, (∀ u, u ∉ τ → q u = 0) → linMap y q = 0 → q = 0)
    (hℓ : ∀ τ ∈ B.T, ∃ ℓ : V →ₗ[ℝ] ℝ, (∀ u ∈ τ, ℓ (y u) = 1) ∧
      B.ε * (1 + ∑ u, |ℓ (y u)|) < 1)
    (hY : hdet b (fun i => y (x i)) ≠ 0)
    (hzero : ∀ z ∈ simplexInt b, linMap y (chart b x z) = 0 → ∀ i, B.ε < bary b z i)
    (hfr : ∀ z ∈ frontier (simplexInt b), linMap y (chart b x z) ≠ 0) :
    obs b (B.map y) x = obs b (linMap y) x -
      ∑ j : Fin (m + 2), (-1) ^ (j : ℕ) * ((B.n (facet x j) : ℤ) *
        ((if B.flip (facet x j) then -1 else 1) *
          (SignType.sign (b.det fun l => y (x (j.succAbove l))) : ℤ))) := by
  classical
  have hε := hB.ε_pos
  set Ω := simplexInt b with hΩ
  set f : V → V := fun z => B.map y (chart b x z) with hf
  set g : V → V := fun z => linMap y (chart b x z) with hg
  have hfc : Continuous f := (B.continuous_map y).comp (continuous_chart b x)
  have hgc : Continuous g := (continuous_linMap y).comp (continuous_chart b x)
  have hp0 : ∀ z ∈ closure Ω, ∀ u, 0 ≤ chart b x z u := fun z hz => chart_nonneg b hx hz
  have hp1 : ∀ z, ∑ u, chart b x z u = 1 := sum_chart b x
  -- active bubbles at points of the face sit on its facets
  have hfac : ∀ z ∈ closure Ω, ∀ d ∈ B.idx, B.Active d (chart b x z) →
      ∃ j', d.1 = facet x j' := by
    intro z _ d hd ha
    refine exists_eq_facet hx (hB.card _ (Bubbles.mem_idx.1 hd).1) fun u hu => ?_
    by_contra h
    push Not at h
    have := hB.lt_of_active hd ha hu
    rw [chart_apply_of_forall_ne b h] at this
    linarith
  -- the derivative of `g`
  set L := LinearMap.toContinuousLinearMap (linPart b fun i => y (x i)) with hL
  have hgd : ∀ z, HasFDerivAt g L z := by
    intro z
    have : g = fun z => ∑ i, bary b z i • y (x i) := funext fun z => linMap_chart b y x z
    rw [this]
    exact hasFDerivAt_sum_bary_smul b _ z
  have hLdet : L.det = hdet b fun i => y (x i) := by
    rw [hL, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, det_linPart]
  -- near a zero of `g` no bubble is active
  have hnear : ∀ z ∈ Ω, g z = 0 → f =ᶠ[𝓝 z] g := by
    intro z hz hgz
    have hb := hzero z hz hgz
    have hO : IsOpen (Ω ∩ {z' | ∀ i, B.ε < bary b z' i}) := by
      refine (isOpen_simplexInt b).inter ?_
      have : {z' : V | ∀ i, B.ε < bary b z' i} = ⋂ i, {z' | B.ε < bary b z' i} := by
        ext
        simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_bary b i)
    filter_upwards [hO.mem_nhds ⟨hz, hb⟩] with z' hz'
    refine hB.map_eq_of_forall y fun d hd ha => ?_
    obtain ⟨j', hj'⟩ := hfac z' (subset_closure hz'.1) d hd ha
    have h1 := ha.1
    rw [hj', massOn_facet_chart b hx, sub_sub_cancel] at h1
    exact absurd (hz'.2 j') (not_lt.2 h1.le)
  -- the bubbles on the facets
  set Dx : Finset (Σ _ : Fin (m + 2), ℕ) := univ.sigma fun j => range (B.n (facet x j))
    with hDxdef
  have hDx : ∀ d ∈ Dx, (⟨facet x d.1, d.2⟩ : Σ _ : Finset U, ℕ) ∈ B.idx := by
    intro d hd
    rw [Finset.mem_sigma] at hd
    exact Bubbles.mem_idx.2 ⟨hfacet d.1, Finset.mem_range.1 hd.2⟩
  set zs : (Σ _ : Fin (m + 2), ℕ) → V := fun d => zstar b B x d.1 d.2 with hzs
  have hzsΩ : ∀ d ∈ Dx, zs d ∈ Ω := fun d hd => zstar_mem b hB hx (hDx d hd)
  have hzs0 : ∀ d ∈ Dx, f (zs d) = 0 := fun d hd => by
    simp only [hf, hzs]
    rw [chart_zstar b hB hx (hDx d hd), map_pstar hB hx (hDx d hd)]
  have hzsj : ∀ d ∈ Dx, bary b (zs d) d.1 = B.ε / 2 := fun d hd => by
    simp only [hzs]
    rw [bary_zstar b hB hx (hDx d hd)]
    simp [pstar, Bubbles.cen_of_notMem _ (notMem_facet hx d.1)]
  -- the derivative at the zero of a bubble
  set Wd : (Σ _ : Fin (m + 2), ℕ) → Fin (m + 2) → V := fun d i =>
    (2 / B.ε * (if i = d.1 then 1 else 0)) • linMap y (pstar B x d.1 d.2) +
      (1 / B.r) • bA B y x d.1 d.2 (Pi.single (x i) 1) with hWd
  have hzsd : ∀ d ∈ Dx, HasFDerivAt f (LinearMap.toContinuousLinearMap (linPartW b (Wd d)))
      (zs d) := fun d hd => hasFDerivAt_map_zstar b hB hx (hDx d hd) y
  have hzsdet : ∀ d ∈ Dx,
      (LinearMap.toContinuousLinearMap (linPartW b (Wd d))).det = hdet b (Wd d) := by
    intro d _
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, ← linPart_eq_linPartW,
      det_linPart]
  have hzssign : ∀ d ∈ Dx, (SignType.sign (hdet b (Wd d)) : ℤ) =
      -((-1) ^ (d.1 : ℕ) * ((if B.flip (facet x d.1) then -1 else 1) *
        (SignType.sign (b.det fun l => y (x (d.1.succAbove l))) : ℤ))) := by
    intro d hd
    obtain ⟨ℓ, hℓ1, hℓε⟩ := hℓ _ (hfacet d.1)
    exact sign_hdet_bubble b hB hx (hDx d hd) y (hli _ (hfacet d.1)) hℓ1 hℓε
  -- classification of the zeros of `f`
  have hclass : ∀ z ∈ Ω, f z = 0 → g z = 0 ∨ ∃ d ∈ Dx, zs d = z := by
    intro z hz hfz
    by_cases hact : ∃ d ∈ B.idx, B.Active d (chart b x z)
    · right
      obtain ⟨d, hd, ha⟩ := hact
      obtain ⟨j', hj'⟩ := hfac z (subset_closure hz) d hd ha
      obtain ⟨τ, k⟩ := d
      simp only at hj'
      subst hj'
      have hτ := (Bubbles.mem_idx.1 hd).1
      obtain ⟨ℓ, hℓ1, hℓε⟩ := hℓ _ hτ
      have hpos := Bubbles.pos_of_one_sub_massOn_le y hℓ1 hℓε (hp0 z (subset_closure hz))
        (hp1 z) ha.1.le
      obtain ⟨hq, ht⟩ := hB.eq_of_map_eq_zero y hd (hp0 z (subset_closure hz)) (hp1 z) ha
        (hind _ hτ) hℓ1 hpos hfz
      simp only at hq ht
      rw [massOn_facet_chart b hx, sub_sub_cancel] at ht
      refine ⟨⟨j', k⟩, Finset.mem_sigma.2 ⟨mem_univ _,
        Finset.mem_range.2 (Bubbles.mem_idx.1 hd).2⟩, ?_⟩
      have hchart : chart b x z = pstar B x j' k := by
        funext u
        by_cases hu : u ∈ facet x j'
        · have h1 := congrFun hq u
          rw [dispL_apply, ite_eq_left hu, massOn_facet_chart b hx, Pi.zero_apply, ht] at h1
          have hne : u ≠ x j' := fun h => notMem_facet hx j' (by rw [← h]; exact hu)
          simp only [pstar, hne, ↓reduceIte, add_zero]
          linarith
        · by_cases hux : u = x j'
          · rw [hux, chart_apply_of_injective b hx, ht]
            simp [pstar, Bubbles.cen_of_notMem _ (notMem_facet hx j')]
          · have hne : ∀ i, x i ≠ u := by
              intro i hi
              by_cases hij : i = j'
              · exact hux (by rw [← hi, hij])
              · exact hu (by rw [← hi]; exact mem_facet_of_ne hij)
            rw [chart_apply_of_forall_ne b hne, pstar_of_forall_ne hne]
      show zstar b B x j' k = z
      apply bary_injective b
      rw [bary_zstar b hB hx hd, ← hchart]
      funext i
      rw [chart_apply_of_injective b hx]
    · left
      push Not at hact
      have h := hB.map_eq_of_forall y hact
      simp only [hf] at hfz
      rw [h] at hfz
      exact hfz
  -- no zeros on the frontier
  have hfrf : ∀ z ∈ frontier Ω, f z ≠ 0 := by
    intro z hz
    obtain ⟨-, i, hi⟩ := frontier_simplexInt_subset b hz
    have hzc : z ∈ closure Ω := frontier_subset_closure hz
    have hsub : supp (chart b x z) ⊆ (Finset.univ.image x).erase (x i) := by
      intro u hu
      rw [mem_supp] at hu
      by_cases h : ∃ i', x i' = u
      · obtain ⟨i', rfl⟩ := h
        refine mem_erase.2 ⟨fun h' => hu ?_, mem_image_of_mem _ (mem_univ _)⟩
        rw [h', chart_apply_of_injective b hx, hi]
      · push Not at h
        exact absurd (chart_apply_of_forall_ne b h z) hu
    have hcard : (supp (chart b x z)).card ≤ m + 1 := by
      have := Finset.card_le_card hsub
      rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)),
        Finset.card_image_of_injective _ hx, card_univ, Fintype.card_fin] at this
      omega
    exact hB.map_ne_zero (hp0 z hzc) (hp1 z) hcard (hfr z hz) hind hℓ
  have hpf : (0 : V) ∉ f '' frontier Ω := by
    rintro ⟨z, hz, hfz⟩
    exact hfrf z hz hfz
  have hpg : (0 : V) ∉ g '' frontier Ω := by
    rintro ⟨z, hz, hgz⟩
    exact hfr z hz hgz
  -- derivatives at the zeros of `f`
  have hderf : ∀ z ∈ Ω, f z = 0 → HasFDerivAt f (fderiv ℝ f z) z := by
    intro z hz hfz
    rcases hclass z hz hfz with hgz | ⟨d, hd, rfl⟩
    · exact ((hgd z).congr_of_eventuallyEq (hnear z hz hgz)).differentiableAt.hasFDerivAt
    · exact (hzsd d hd).differentiableAt.hasFDerivAt
  have hdetf : ∀ z ∈ Ω, f z = 0 → (fderiv ℝ f z).det ≠ 0 := by
    intro z hz hfz
    rcases hclass z hz hfz with hgz | ⟨d, hd, rfl⟩
    · rw [((hgd z).congr_of_eventuallyEq (hnear z hz hgz)).fderiv, hLdet]
      exact hY
    · rw [(hzsd d hd).fderiv, hzsdet d hd]
      intro h0
      have h1 := hzssign d hd
      rw [h0, sign_zero, SignType.coe_zero, zero_eq_neg] at h1
      have hD : b.det (fun l => y (x (d.1.succAbove l))) ≠ 0 :=
        det_ne_zero_of_linearIndependent b (hli _ (hfacet d.1) _
          (hx.comp Fin.succAbove_right_injective) fun l => mem_facet.2 ⟨l, rfl⟩)
      have hs : (SignType.sign (b.det fun l => y (x (d.1.succAbove l))) : ℤ) ≠ 0 := by
        rcases lt_or_gt_of_ne hD with h | h
        · rw [sign_neg h]
          norm_num
        · rw [sign_pos h]
          norm_num
      apply hs
      have hp : ((-1 : ℤ) ^ (d.1 : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hq : (if B.flip (facet x d.1) then (-1 : ℤ) else 1) ≠ 0 := by split_ifs <;> norm_num
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hp
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hq
        · exact h
  unfold obs
  rw [brouwerDegree_eq_sum_sign_det (isOpen_simplexInt b) (isBounded_simplexInt b)
      hfc.continuousOn hpf hderf hdetf,
    brouwerDegree_eq_sum_sign_det (f' := fun _ => L) (isOpen_simplexInt b)
      (isBounded_simplexInt b) hgc.continuousOn hpg (fun z _ _ => hgd z)
      (fun _ _ _ => by rw [hLdet]; exact hY)]
  set Sf := (finite_zeros_of_hasFDerivAt (isOpen_simplexInt b) (isBounded_simplexInt b)
      hfc.continuousOn hpf hderf hdetf).toFinset
  set Sg := (finite_zeros_of_hasFDerivAt (f' := fun _ => L) (isOpen_simplexInt b)
      (isBounded_simplexInt b) hgc.continuousOn hpg (fun z _ _ => hgd z)
      (fun _ _ _ => by rw [hLdet]; exact hY)).toFinset
  have hmemf : ∀ z, z ∈ Sf ↔ z ∈ Ω ∧ f z = 0 := fun z => by simp [Sf, hΩ]
  have hmemg : ∀ z, z ∈ Sg ↔ z ∈ Ω ∧ g z = 0 := fun z => by simp [Sg, hΩ]
  have hSf : Sf = Sg ∪ Dx.image zs := by
    ext z
    rw [hmemf, Finset.mem_union, hmemg, Finset.mem_image]
    constructor
    · rintro ⟨hz, hfz⟩
      rcases hclass z hz hfz with hgz | h
      · exact Or.inl ⟨hz, hgz⟩
      · exact Or.inr h
    · rintro (⟨hz, hgz⟩ | ⟨d, hd, rfl⟩)
      · exact ⟨hz, ((hnear z hz hgz).eq_of_nhds).trans hgz⟩
      · exact ⟨hzsΩ d hd, hzs0 d hd⟩
  have hdisj : Disjoint Sg (Dx.image zs) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨hzΩ, hgz⟩ := (hmemg _).1 hz
    have := hzero _ hzΩ hgz d.1
    rw [hzsj d hd] at this
    linarith
  have hinj : Set.InjOn zs Dx := by
    intro d hd d' hd' h
    have hc : pstar B x d.1 d.2 = pstar B x d'.1 d'.2 := by
      rw [← chart_zstar b hB hx (hDx d hd), ← chart_zstar b hB hx (hDx d' hd')]
      exact congrArg (chart b x) h
    have ha := active_pstar hB hx (hDx d hd)
    have ha' := active_pstar hB hx (hDx d' hd')
    rw [← hc] at ha'
    have := hB.eq_of_active (hDx d hd) (hDx d' hd') (pstar_nonneg hB (hDx d hd))
      (sum_pstar hB (hDx d hd)) ha ha'
    rw [Sigma.mk.inj_iff] at this
    obtain ⟨h1, h2⟩ := this
    have hj : d.1 = d'.1 := by
      by_contra hne
      exact notMem_facet hx d.1 (by rw [h1]; exact mem_facet_of_ne hne)
    obtain ⟨j, k⟩ := d
    obtain ⟨j', k'⟩ := d'
    simp only at hj h2
    subst hj
    rw [eq_of_heq h2]
  rw [hSf, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hSg : ∀ z ∈ Sg, (SignType.sign (fderiv ℝ f z).det : ℤ) = SignType.sign L.det := by
    intro z hz
    obtain ⟨hzΩ, hgz⟩ := (hmemg z).1 hz
    rw [((hgd z).congr_of_eventuallyEq (hnear z hzΩ hgz)).fderiv]
  rw [Finset.sum_congr rfl hSg]
  have hD : ∀ d ∈ Dx, (SignType.sign (fderiv ℝ f (zs d)).det : ℤ) =
      -((-1) ^ (d.1 : ℕ) * ((if B.flip (facet x d.1) then -1 else 1) *
        (SignType.sign (b.det fun l => y (x (d.1.succAbove l))) : ℤ))) := by
    intro d hd
    rw [(hzsd d hd).fderiv, hzsdet d hd, hzssign d hd]
  rw [Finset.sum_congr rfl hD, hDxdef, Finset.sum_sigma, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_card_nsmul (b := -((-1 : ℤ) ^ (j : ℕ) *
      ((if B.flip (facet x j) then -1 else 1) *
        (SignType.sign (b.det fun l => y (x (j.succAbove l))) : ℤ)))) (fun _ _ => rfl),
    Finset.card_range, nsmul_eq_mul]
  ring

end Degree

end TopComb.TopObstruction
