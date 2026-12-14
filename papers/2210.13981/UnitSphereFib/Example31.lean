module

public import UnitSphereFib.Lemma32
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# Example 3.1

Let `J₁, …, J_n` be a Hurwitz–Radon family on `ℝ^{n+1}`. The spheres `S_y`, `‖y‖ < 1`, of
`UnitSphereFib.Construction` are pairwise disjoint (`disjoint_S`, from Lemma 3.2), their union
`E` (`Ex31.E`) is open, and the sphere through `p ∈ E` depends continuously on `p`: the spheres
`S_y` form a unit `n`-sphere fibration of `E` (`example_3_1`). Beyond the statement of the paper,
any two of them are interlaced: `S_z` meets the plane of `S_y` once inside and once outside `S_y`
(`example_3_1_interlaced`).

On the line `ℓ = Q_y ∩ Q_z = ℝ v` (`v = v(y, z)`) write `t v` with the coordinate `t`. Then
`t v ∈ S_y` iff `σ_y(t)² = r_y²` and `t v ∈ S_z` iff `σ_z(t)² = r_z²`, where
`σ_y(t) = (t - ⟪y, y - z⟫ / ‖v‖²) ‖v‖` and `σ_z(t) = (t - ⟪z, y - z⟫ / ‖v‖²) ‖v‖ = σ_y(t) + d`
are the signed positions of `t v` relative to `c_y` and `c_z`. Lemma 3.2 says that the four
points `σ_y = ± r_y`, `σ_z = ± r_z` are distinct and alternate along `ℓ`.

Openness: the map `Φ(y, a) = (y, 0) + A_y a / ‖A_y a‖` (`A_y = graphMap J y`) parametrizes
`S_y` by the directions `a ≠ 0` of `ℝ^{n+1}`. The map `(y, a) ↦ (Φ(y, a), ‖a‖)` from the open
set `{‖y‖ < 1, a ≠ 0}` of `ℝ^{n+1} × ℝ^{n+1}` to `ℝ^{2n+1} × ℝ` is continuous and injective
(disjointness), so by invariance of domain it is an open embedding. Its image is open and meets
`ℝ^{2n+1} × {1}` in `E × {1}`, so `E` is open, and its inverse gives the continuity of the
parameter `y(p)` of the sphere through `p`. The orthogonal projection onto `Q_y` is
`x ↦ x - ∑_m ⟪u_m(y), x⟫ / (‖y‖² + 1) u_m(y)` (`starProjection_Q`), continuous in `y`.
-/

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace UnitSphereFib

/-- Four points `σ_y = ± r_y` and `σ_z = σ_y + d = ± r_z` cannot coincide when `0 < d`,
`d < r_y + r_z`, `r_z < r_y + d` and `r_y < r_z + d`. -/
theorem chord_ends_ne {σ ry rz d : ℝ} (hd : 0 < d)
    (ha : d < ry + rz) (hb : rz < ry + d) (hc : ry < rz + d) (h1 : σ ^ 2 = ry ^ 2)
    (h2 : (σ + d) ^ 2 = rz ^ 2) : False := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h1 | h1 <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h2 | h2 <;> linarith

namespace Ex31

open TauCeti

variable {n : ℕ} {J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1)}

theorem mem_S_left_smul_v_iff (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hyz : y ≠ z)
    (hy : ‖y‖ < 1) (t : ℝ) :
    t • v J y z ∈ (S J y).carrier ↔
      ((t - ⟪y, y - z⟫ / ‖v J y z‖ ^ 2) * ‖v J y z‖) ^ 2 = r J y z ^ 2 := by
  rw [mem_carrier_S_iff hJ, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_smul_v_sub_left hyz, r_sq hyz hy, mul_pow]
  simp only [(Q J y).smul_mem t (v_mem_Q_left hJ y z), true_and]
  constructor <;> intro h <;> linarith

theorem mem_S_right_smul_v_iff (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)}
    (hyz : y ≠ z) (hz : ‖z‖ < 1) (t : ℝ) :
    t • v J y z ∈ (S J z).carrier ↔
      ((t - ⟪z, y - z⟫ / ‖v J y z‖ ^ 2) * ‖v J y z‖) ^ 2 = r J z y ^ 2 := by
  rw [mem_carrier_S_iff hJ, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_smul_v_sub_right hJ hyz, r_sq hyz.symm hz, mul_pow]
  simp only [(Q J z).smul_mem t (v_mem_Q_right hJ y z), true_and]
  constructor <;> intro h <;> linarith

theorem norm_smul_v_sub_left_sq {y z : Euc (n + 1)} (hyz : y ≠ z) (hy : ‖y‖ < 1) (t : ℝ) :
    ‖t • v J y z - pt y 0‖ ^ 2 =
      ((t - ⟪y, y - z⟫ / ‖v J y z‖ ^ 2) * ‖v J y z‖) ^ 2 + (1 - r J y z ^ 2) := by
  rw [norm_smul_v_sub_left hyz, r_sq hyz hy, mul_pow]
  ring

/-- The signed positions relative to `c_y` and `c_z` differ by `d = ‖c_y - c_z‖`. -/
theorem sigma_sub (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hyz : y ≠ z) (t : ℝ) :
    (t - ⟪z, y - z⟫ / ‖v J y z‖ ^ 2) * ‖v J y z‖ =
      (t - ⟪y, y - z⟫ / ‖v J y z‖ ^ 2) * ‖v J y z‖ + dist (c J y z) (c J z y) := by
  have hN := norm_v_pos (J := J) hyz
  rw [dist_c hJ hyz, ← real_inner_self_eq_norm_sq (y - z), inner_sub_left]
  field_simp
  ring

theorem dist_c_pos (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hyz : y ≠ z) :
    0 < dist (c J y z) (c J z y) := by
  rw [dist_c hJ hyz]
  have := norm_v_pos (J := J) hyz
  have : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
  positivity

end Ex31

open Ex31 TauCeti

variable {n : ℕ} {J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1)}

/-- In Example 3.1 of arXiv:2210.13981, the spheres `S_y` and `S_z` are disjoint for distinct
`y, z` in the open unit ball of `ℝ^{n+1}`. -/
theorem disjoint_S (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hy : ‖y‖ < 1)
    (hz : ‖z‖ < 1) (hyz : y ≠ z) : Disjoint (S J y).carrier (S J z).carrier := by
  rw [Set.disjoint_left]
  intro x hxy hxz
  have hQ : x ∈ Q J y ∧ x ∈ Q J z :=
    ⟨((mem_carrier_S_iff hJ).1 hxy).1, ((mem_carrier_S_iff hJ).1 hxz).1⟩
  obtain ⟨t, rfl⟩ := (mem_Q_inter_Q_iff hJ hyz).1 hQ
  have h1 := (mem_S_left_smul_v_iff hJ hyz hy t).1 hxy
  have h2 := (mem_S_right_smul_v_iff hJ hyz hz t).1 hxz
  rw [sigma_sub hJ hyz] at h2
  exact chord_ends_ne (dist_c_pos hJ hyz)
    (lemma_3_2_a hJ hy hz hyz) (lemma_3_2_b hJ hy hz hyz) (lemma_3_2_c hJ hy hz hyz) h1 h2

/-- Beyond the statement of Example 3.1 of arXiv:2210.13981: for distinct `y, z` in the open unit
ball, `S_z` meets the plane of `S_y` exactly once inside and exactly once outside `S_y`. -/
theorem example_3_1_interlaced (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)}
    (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hyz : y ≠ z) : IsInterlaced (S J y) (S J z) := by
  have hN := norm_v_pos (J := J) hyz
  have ha := lemma_3_2_a hJ hy hz hyz
  have hb := lemma_3_2_b hJ hy hz hyz
  have hc := lemma_3_2_c hJ hy hz hyz
  have hd := dist_c_pos hJ hyz
  have hry := r_pos (J := J) hyz hy
  have hrz := r_pos (J := J) hyz.symm hz
  set N := ‖v J y z‖
  set d := dist (c J y z) (c J z y)
  set αy := ⟪y, y - z⟫ / N ^ 2
  set αz := ⟪z, y - z⟫ / N ^ 2
  -- every point of `S_z` in the plane of `S_y` is a point `t v` of `ℓ`
  have hline : ∀ x, x ∈ (S J z).carrier → x ∈ (S J y).affinePlane → ∃ t : ℝ, x = t • v J y z ∧
      (((t - αy) * N) + d) ^ 2 = r J z y ^ 2 := by
    intro x hxz hxy
    obtain ⟨t, rfl⟩ := (mem_Q_inter_Q_iff hJ hyz).1
      ⟨(mem_affinePlane_S_iff hJ).1 hxy, ((mem_carrier_S_iff hJ).1 hxz).1⟩
    refine ⟨t, rfl, ?_⟩
    rw [← sigma_sub hJ hyz]
    exact (mem_S_right_smul_v_iff hJ hyz hz t).1 hxz
  have hmem : ∀ t : ℝ, (((t - αy) * N) + d) ^ 2 = r J z y ^ 2 →
      t • v J y z ∈ (S J z).carrier ∧ t • v J y z ∈ (S J y).affinePlane := by
    intro t ht
    refine ⟨(mem_S_right_smul_v_iff hJ hyz hz t).2 ?_, (mem_affinePlane_S_iff hJ).2
      ((Q J y).smul_mem t (v_mem_Q_left hJ y z))⟩
    rw [sigma_sub hJ hyz]
    exact ht
  have hnorm : ∀ t : ℝ, ‖t • v J y z - pt y 0‖ ^ 2 = ((t - αy) * N) ^ 2 + (1 - r J y z ^ 2) :=
    norm_smul_v_sub_left_sq hyz hy
  -- the coordinates of the two points of `S_z ∩ ℓ`
  have hσ : ∀ σ : ℝ, ((αy + σ / N - αy) * N) = σ := fun σ => by field_simp; ring
  have hlt : ∀ t : ℝ, ‖t • v J y z - pt y 0‖ < 1 ↔ ((t - αy) * N) ^ 2 < r J y z ^ 2 := by
    intro t
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, hnorm]
    constructor <;> intro h <;> linarith
  have hgt : ∀ t : ℝ, 1 < ‖t • v J y z - pt y 0‖ ↔ r J y z ^ 2 < ((t - αy) * N) ^ 2 := by
    intro t
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), hnorm]
    constructor <;> intro h <;> linarith
  -- inside: `σ_z = r_z`, i.e. `σ_y = r_z - d`; outside: `σ_z = -r_z`, i.e. `σ_y = -r_z - d`
  have hin : (r J z y - d) ^ 2 < r J y z ^ 2 := by nlinarith
  have hout : r J y z ^ 2 < (-r J z y - d) ^ 2 := by nlinarith
  have hcases : ∀ t : ℝ, (((t - αy) * N) + d) ^ 2 = r J z y ^ 2 →
      (t - αy) * N = r J z y - d ∨ (t - αy) * N = -r J z y - d := by
    intro t ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h | h
    · left; linarith
    · right; linarith
  have hinj : ∀ t t' : ℝ, (t - αy) * N = (t' - αy) * N → t • v J y z = t' • v J y z := by
    intro t t' h
    have : t = t' := by
      have := mul_right_cancel₀ hN.ne' h
      linarith
    rw [this]
  unfold IsInterlaced
  simp only [S_center]
  refine ⟨⟨(αy + (r J z y - d) / N) • v J y z, ⟨?_, ?_, ?_⟩, ?_⟩,
    ⟨(αy + (-r J z y - d) / N) • v J y z, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · refine (hmem _ ?_).1
    rw [hσ]; ring
  · refine (hmem _ ?_).2
    rw [hσ]; ring
  · rw [hlt, hσ]; exact hin
  · rintro x ⟨hxz, hxy, hx⟩
    obtain ⟨t, rfl, ht⟩ := hline x hxz hxy
    rcases hcases t ht with h | h
    · apply hinj
      rw [h, hσ]
    · rw [hlt, h] at hx
      linarith
  · refine (hmem _ ?_).1
    rw [hσ]; ring
  · refine (hmem _ ?_).2
    rw [hσ]; ring
  · rw [hgt, hσ]; exact hout
  · rintro x ⟨hxz, hxy, hx⟩
    obtain ⟨t, rfl, ht⟩ := hline x hxz hxy
    rcases hcases t ht with h | h
    · rw [hgt, h] at hx
      linarith
    · apply hinj
      rw [h, hσ]

/-! ### The union `E` is open and fibered by the spheres `S_y` -/

namespace Ex31

variable (J) in
/-- The union `E = ⋃_{‖y‖ < 1} S_y` of the spheres of Example 3.1. -/
def E : Set (Euc (2 * n + 1)) := ⋃ y ∈ ball (0 : Euc (n + 1)) 1, (S J y).carrier

theorem mem_E_iff {p : Euc (2 * n + 1)} : p ∈ E J ↔ ∃ y, ‖y‖ < 1 ∧ p ∈ (S J y).carrier := by
  simp [E]

variable (J) in
/-- The parametrization `Φ(y, a) = (y, 0) + A_y a / ‖A_y a‖` of `S_y` by the directions `a ≠ 0`. -/
def Φ (q : Euc (n + 1) × Euc (n + 1)) : Euc (2 * n + 1) :=
  pt q.1 0 + ‖graphMap J q.1 q.2‖⁻¹ • graphMap J q.1 q.2

theorem graphMap_ne_zero {y a : Euc (n + 1)} (ha : a ≠ 0) : graphMap J y a ≠ 0 :=
  fun h => ha (graphMap_injective J y (h.trans (map_zero _).symm))

theorem Φ_mem (hJ : IsHurwitzRadonFamily n J) (y : Euc (n + 1)) {a : Euc (n + 1)} (ha : a ≠ 0) :
    Φ J (y, a) ∈ (S J y).carrier := by
  rw [mem_carrier_S_iff hJ]
  refine ⟨(Q J y).add_mem (center_mem_Q hJ y) ((Q J y).smul_mem _ (graphMap_mem_Q J y a)), ?_⟩
  rw [Φ, add_sub_cancel_left, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (graphMap_ne_zero ha))]

theorem exists_Φ_eq (hJ : IsHurwitzRadonFamily n J) {y : Euc (n + 1)} {p : Euc (2 * n + 1)}
    (hp : p ∈ (S J y).carrier) : ∃ a, ‖a‖ = 1 ∧ Φ J (y, a) = p := by
  obtain ⟨hpQ, hp1⟩ := (mem_carrier_S_iff hJ).1 hp
  have hQ : p - pt y 0 ∈ Q J y := (Q J y).sub_mem hpQ (center_mem_Q hJ y)
  rw [Q_eq_range] at hQ
  obtain ⟨a₀, ha₀⟩ := hQ
  have ha₀' : a₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha₀
    rw [← ha₀, norm_zero] at hp1
    exact zero_ne_one hp1
  have hpos : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀'
  refine ⟨‖a₀‖⁻¹ • a₀, norm_smul_inv_norm ha₀', ?_⟩
  rw [Φ, map_smul, ha₀, norm_smul, hp1, norm_inv, norm_norm, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]

theorem continuous_graphMap :
    Continuous fun q : Euc (n + 1) × Euc (n + 1) => graphMap J q.1 q.2 := by
  have hJc : ∀ m, Continuous (J m) := fun m => (J m).continuous_of_finiteDimensional
  have h : Continuous fun q : Euc (n + 1) × Euc (n + 1) =>
      (WithLp.toLp 2 fun m => -⟪J m q.1, q.2⟫ : Euc n) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun m => (((hJc m).comp continuous_fst).inner continuous_snd).neg)
  have e : (fun q : Euc (n + 1) × Euc (n + 1) => graphMap J q.1 q.2) =
      fun q => pt q.2 (WithLp.toLp 2 fun m => -⟪J m q.1, q.2⟫ : Euc n) :=
    funext fun q => by rw [graphMap_apply]; rfl
  rw [e]
  exact continuous_pt_comp continuous_snd h

theorem continuousOn_Φ :
    ContinuousOn (Φ J) (univ ×ˢ {a : Euc (n + 1) | a ≠ 0}) := by
  have hG := continuous_graphMap (J := J)
  refine ((continuous_pt_comp continuous_fst continuous_const).continuousOn).add
    ((hG.norm.continuousOn.inv₀ fun q hq => ?_).smul hG.continuousOn)
  exact norm_ne_zero_iff.2 (graphMap_ne_zero hq.2)

/-- The open set `{‖y‖ < 1, a ≠ 0}` of `ℝ^{n+1} × ℝ^{n+1}`. -/
def U (n : ℕ) : Set (Euc (n + 1) × Euc (n + 1)) := ball (0 : Euc (n + 1)) 1 ×ˢ {a | a ≠ 0}

theorem isOpen_U : IsOpen (U n) := isOpen_ball.prod isOpen_ne

variable (J) in
/-- The map `(y, a) ↦ (Φ(y, a), ‖a‖)`. -/
def Ψ (q : Euc (n + 1) × Euc (n + 1)) : Euc (2 * n + 1) × ℝ := (Φ J q, ‖q.2‖)

theorem continuousOn_Ψ : ContinuousOn (Ψ J) (U n) :=
  (continuousOn_Φ.mono (prod_mono (subset_univ _) subset_rfl)).prodMk
    continuous_snd.norm.continuousOn

theorem injOn_Ψ (hJ : IsHurwitzRadonFamily n J) : InjOn (Ψ J) (U n) := by
  rintro ⟨y, a⟩ ⟨hy, ha⟩ ⟨z, b⟩ ⟨hz, hb⟩ h
  simp only [Ψ, Prod.mk.injEq] at h
  obtain ⟨hΦ, hab⟩ := h
  simp only [mem_ball_zero_iff] at hy hz
  have hyz : y = z := by
    by_contra hyz
    exact Set.disjoint_left.1 (disjoint_S hJ hy hz hyz) (Φ_mem hJ y ha)
      (hΦ ▸ Φ_mem hJ z hb)
  subst hyz
  simp only [Φ, add_right_inj] at hΦ
  rw [← map_smul, ← map_smul] at hΦ
  have h1 := graphMap_injective J y hΦ
  have h2 := congrArg norm h1
  rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, norm_norm, hab] at h2
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have h3 : ‖graphMap J y a‖⁻¹ = ‖graphMap J y b‖⁻¹ := mul_right_cancel₀ hb' h2
  rw [h3] at h1
  have h4 : ‖graphMap J y b‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.2 (graphMap_ne_zero hb))
  simp only [Prod.mk.injEq, true_and]
  exact smul_right_injective _ h4 h1

theorem finrank_eq :
    Module.finrank ℝ (Euc (n + 1) × Euc (n + 1)) = Module.finrank ℝ (Euc (2 * n + 1) × ℝ) := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin, Module.finrank_self]
  ring

theorem isOpenEmbedding_Ψ (hJ : IsHurwitzRadonFamily n J) :
    Topology.IsOpenEmbedding ((U n).domRestrict (Ψ J)) :=
  isOpen_U.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn continuousOn_Ψ (injOn_Ψ hJ)
    (finrank_eq (n := n))

theorem mem_E_iff_Ψ (hJ : IsHurwitzRadonFamily n J) {p : Euc (2 * n + 1)} :
    p ∈ E J ↔ ∃ q ∈ U n, Ψ J q = (p, 1) := by
  rw [mem_E_iff]
  constructor
  · rintro ⟨y, hy, hp⟩
    obtain ⟨a, ha, rfl⟩ := exists_Φ_eq hJ hp
    refine ⟨(y, a), ⟨mem_ball_zero_iff.2 hy, ?_⟩, by simp [Ψ, ha]⟩
    rintro rfl
    simp at ha
  · rintro ⟨⟨y, a⟩, ⟨hy, ha⟩, h⟩
    simp only [Ψ, Prod.mk.injEq] at h
    exact ⟨y, mem_ball_zero_iff.1 hy, h.1 ▸ Φ_mem hJ y ha⟩

/-- `E` is open. -/
theorem isOpen_E (hJ : IsHurwitzRadonFamily n J) : IsOpen (E J) := by
  have hopen : IsOpen (Ψ J '' U n) :=
    isOpen_U.image_of_continuousOn_of_injOn continuousOn_Ψ (injOn_Ψ hJ) (finrank_eq (n := n))
  have : E J = (fun p => (p, (1 : ℝ))) ⁻¹' (Ψ J '' U n) := by
    ext p
    rw [mem_E_iff_Ψ hJ]
    rfl
  rw [this]
  exact hopen.preimage (continuous_id.prodMk continuous_const)

open scoped Classical in
variable (J) in
/-- The parameter `y(p)` of the sphere `S_y` through `p ∈ E`. -/
def yOf (p : Euc (2 * n + 1)) : Euc (n + 1) :=
  if h : ∃ y, ‖y‖ < 1 ∧ p ∈ (S J y).carrier then h.choose else 0

theorem yOf_spec {p : Euc (2 * n + 1)} (hp : p ∈ E J) :
    ‖yOf J p‖ < 1 ∧ p ∈ (S J (yOf J p)).carrier := by
  have h := mem_E_iff.1 hp
  simp only [yOf, h, ↓reduceDIte]
  exact h.choose_spec

theorem yOf_eq (hJ : IsHurwitzRadonFamily n J) {y : Euc (n + 1)} {p : Euc (2 * n + 1)}
    (hy : ‖y‖ < 1) (hp : p ∈ (S J y).carrier) : yOf J p = y := by
  have hE : p ∈ E J := mem_E_iff.2 ⟨y, hy, hp⟩
  by_contra hne
  exact Set.disjoint_left.1 (disjoint_S hJ (yOf_spec hE).1 hy hne) (yOf_spec hE).2 hp

theorem continuousOn_yOf (hJ : IsHurwitzRadonFamily n J) : ContinuousOn (yOf J) (E J) := by
  have he := (isOpenEmbedding_Ψ hJ).isEmbedding
  set h := he.toHomeomorph
  have hmem : ∀ p : E J, ((p : Euc (2 * n + 1)), (1 : ℝ)) ∈ range ((U n).domRestrict (Ψ J)) := by
    rintro ⟨p, hp⟩
    obtain ⟨q, hq, hΨ⟩ := (mem_E_iff_Ψ hJ).1 hp
    exact ⟨⟨q, hq⟩, hΨ⟩
  have hc : Continuous fun p : E J => ((h.symm ⟨((p : Euc (2 * n + 1)), 1), hmem p⟩ :
      U n) : Euc (n + 1) × Euc (n + 1)).1 :=
    continuous_fst.comp (continuous_subtype_val.comp (h.symm.continuous.comp
      (((continuous_subtype_val.prodMk continuous_const)).subtype_mk _)))
  refine continuousOn_iff_continuous_domRestrict.2 (hc.congr fun p => ?_)
  set q := h.symm ⟨((p : Euc (2 * n + 1)), 1), hmem p⟩
  have hq : (U n).domRestrict (Ψ J) q = ((p : Euc (2 * n + 1)), 1) := by
    exact congrArg Subtype.val (h.apply_symm_apply ⟨((p : Euc (2 * n + 1)), 1), hmem p⟩)
  obtain ⟨⟨y, a⟩, ⟨hy, ha⟩⟩ := q
  simp only [Set.domRestrict_apply, Ψ, Prod.mk.injEq] at hq
  simp only [Set.domRestrict_apply]
  exact (yOf_eq hJ (mem_ball_zero_iff.1 hy) (hq.1 ▸ Φ_mem hJ y ha)).symm

/-- The orthogonal projection onto `Q_y`: `x ↦ x - ∑_m ⟪u_m(y), x⟫ / (‖y‖² + 1) u_m(y)`. -/
theorem starProjection_Q (hJ : IsHurwitzRadonFamily n J) (y : Euc (n + 1))
    (x : Euc (2 * n + 1)) :
    (Q J y).starProjection x = x - ∑ m, (⟪u J y m, x⟫ / (‖y‖ ^ 2 + 1)) • u J y m := by
  have hpos : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [mem_Q_iff]
    intro k
    simp only [inner_sub_right, inner_sum, inner_smul_right, inner_u_u hJ, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [div_mul_cancel₀ _ hpos.ne', sub_self]
  · rw [sub_sub_cancel, sum_inner]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [real_inner_smul_left, (mem_Q_iff J).1 hw m, mul_zero]

theorem continuous_starProjection_Q (hJ : IsHurwitzRadonFamily n J) :
    Continuous fun y : Euc (n + 1) =>
      ((Q J y).starProjection : Euc (2 * n + 1) →L[ℝ] Euc (2 * n + 1)) := by
  rw [continuous_clm_apply]
  intro x
  have he : (fun y : Euc (n + 1) => (Q J y).starProjection x) =
      fun y => x - ∑ m, (⟪u J y m, x⟫ / (‖y‖ ^ 2 + 1)) • u J y m :=
    funext fun y => starProjection_Q hJ y x
  rw [he]
  have hu : ∀ m, Continuous fun y : Euc (n + 1) => u J y m := fun m => by
    unfold u
    exact continuous_pt_comp (J m).continuous_of_finiteDimensional continuous_const
  refine continuous_const.sub (continuous_finsetSum _ fun m _ => ?_)
  exact (((hu m).inner continuous_const).div (continuous_norm.pow 2 |>.add continuous_const)
    fun y => (by positivity : (0 : ℝ) < ‖y‖ ^ 2 + 1).ne').smul (hu m)

/-- The spheres `S_{y(p)}` form a unit `n`-sphere fibration of `E`. -/
theorem isFibration_E (hJ : IsHurwitzRadonFamily n J) :
    IsFibration (E J) n fun p => S J (yOf J p) where
  mem p hp := (yOf_spec hp).2
  subset p hp q hq := mem_E_iff.2 ⟨_, (yOf_spec hp).1, hq⟩
  eq_of_mem p hp q hq := by rw [yOf_eq hJ (yOf_spec hp).1 hq]
  continuousOn_center := by
    simp only [S_center]
    exact continuousOn_pt_comp (continuousOn_yOf hJ) continuousOn_const
  continuousOn_proj := by
    simp only [S_plane]
    exact (continuous_starProjection_Q hJ).comp_continuousOn (continuousOn_yOf hJ)

end Ex31

/-- Example 3.1 of arXiv:2210.13981: for a Hurwitz–Radon family `J₁, …, J_n` on `ℝ^{n+1}`, the
union `E` of the unit `n`-spheres `S_y`, `‖y‖ < 1`, is an open subset of `ℝ^{2n+1}`, the spheres
are pairwise disjoint, and they form a unit `n`-sphere fibration of `E`: the sphere through
`p ∈ E` is one of the `S_y` and depends continuously on `p`. -/
theorem example_3_1 (hJ : IsHurwitzRadonFamily n J) :
    IsOpen (⋃ y ∈ ball (0 : Euc (n + 1)) 1, (S J y).carrier) ∧
      (∀ y z : Euc (n + 1), ‖y‖ < 1 → ‖z‖ < 1 → y ≠ z →
        Disjoint (S J y).carrier (S J z).carrier) ∧
      ∃ F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n,
        IsFibration (⋃ y ∈ ball (0 : Euc (n + 1)) 1, (S J y).carrier) n F ∧
          ∀ p ∈ ⋃ y ∈ ball (0 : Euc (n + 1)) 1, (S J y).carrier,
            ∃ y, ‖y‖ < 1 ∧ F p = S J y :=
  ⟨isOpen_E hJ, fun _ _ hy hz hyz => disjoint_S hJ hy hz hyz, _, isFibration_E hJ,
    fun _ hp => ⟨_, (yOf_spec hp).1, rfl⟩⟩

end UnitSphereFib
