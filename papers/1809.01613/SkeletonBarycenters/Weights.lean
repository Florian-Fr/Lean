module

public import SkeletonBarycenters.Inhomogeneous
public import TopComb.Polytope.Image

@[expose] public section

/-!
# Unbalanced weights: Section 3

* `uniform_mem_lambda`: `(1/n, …, 1/n) ∈ Λ(n, k)`, from Theorem 2.1;
* `theorem_3_1`: Theorem 3.1, an unbalanced coefficient vector in `Λ(n, 1)`, and
  `exists_mem_lambda_one_ne_uniform`: `Λ(n, 1)` has more than one element for `n ≥ 3`;
* `theorem_3_3`: Theorem 3.3, every `λ ∈ Λ(n, k)` has `λᵢ ≤ (k+1)/(nk+1)`. The witness is a
  simplex in `ℝ^{nk}`, the image of `Δ^{nk}` under the affine map that forgets the last
  coordinate and puts the barycenter at `0` (`simplexChart`); its inverse on `Δ^{nk}` is the
  injective affine map `simplexEmbed : ℝ^{nk} → ℝ^{nk+1}`, which preserves skeleta;
* `corollary_3_4`: Corollary 3.4, and `iInter_lambda`: `⋂_k Λ(n, k) = {(1/n, …, 1/n)}`;
* `lambda_two`: `Λ(2, k) = {(1/2, 1/2)}`, with the cube `[−1, 1]^{2k}` as the witness.
-/

noncomputable section

open Finset TopComb TopComb.Polytope

namespace SkeletonBarycenters

/-- `(1/n, …, 1/n) ∈ Λ(n, k)` (arXiv:1809.01613, Section 3), by Theorem 2.1. -/
theorem uniform_mem_lambda {n k : ℕ} (hn : 1 ≤ n) : (fun _ : Fin n => (n : ℝ)⁻¹) ∈ Lambda n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun _ => inv_pos.2 hn', ?_, fun _ _ _ => le_rfl, fun P hP _ h0 => ?_⟩
  · simp [hn'.ne']
  · obtain ⟨x, hx, hsum⟩ := theorem_2_1 hP h0
    exact ⟨x, hx, by rw [← smul_sum, hsum, smul_zero]⟩

/-! ### Theorem 3.1 -/

/-- The coefficient vector of Theorem 3.1 of arXiv:1809.01613: `sk` entries `1/((s+t)k)`, then
`t(k+1)` entries `1/((s+t)(k+1))`. -/
def unbalanced (s t k : ℕ) : Fin (s * k + t * (k + 1)) → ℝ :=
  fun i => if (i : ℕ) < s * k then 1 / (((s : ℝ) + t) * k) else 1 / (((s : ℝ) + t) * (k + 1))

/-- A point of `P^{(m)}` is the barycenter of `m` points of `P^{(1)}` (Dobbins' theorem for a
face of dimension at most `m`). -/
theorem exists_sum_mem_skeleton_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) {m : ℕ} {y : E}
    (hy : y ∈ skeleton P m) :
    ∃ z : Fin m → E, (∀ j, z j ∈ skeleton P 1) ∧ ∑ j, z j = m • y := by
  obtain ⟨G, hG, -, hGdim, hyG⟩ := mem_skeleton.1 hy
  obtain ⟨z, hz, hzs⟩ := exists_sum_mem_skeleton_eq (k := 1) (hP.of_isFace hG)
    (by simpa using hGdim) hyG
  exact ⟨z, fun j => skeleton_subset_of_isFace hP hG (hz j), hzs⟩

/-- **Theorem 3.1** of arXiv:1809.01613: for positive integers `s, t, k` and
`n = sk + t(k+1)`, the vector with `sk` entries `1/((s+t)k)` and `t(k+1)` entries
`1/((s+t)(k+1))` lies in `Λ(n, 1)`. -/
theorem theorem_3_1 {s t k : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    unbalanced s t k ∈ Lambda (s * k + t * (k + 1)) 1 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (0 : ℝ) ≤ t := t.cast_nonneg
  have hst : (0 : ℝ) < s + t := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_, fun P hP hdim h0 => ?_⟩
  · unfold unbalanced
    split_ifs <;> positivity
  · rw [Fin.sum_univ_add]
    simp only [unbalanced, Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Fin.val_natAdd,
      add_lt_iff_neg_left, not_lt_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · have hij' : (i : ℕ) ≤ j := hij
    unfold unbalanced
    split_ifs with hj hi hi
    · exact le_rfl
    · omega
    · exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hst.le)
    · exact le_rfl
  · -- Theorem 2.2 with `s + t` points, `r = t`.
    obtain ⟨x, hx, hbar⟩ := theorem_2_2 (n := s + t) (k := k) (r := t) (by omega) _ P hP
      (by rw [hdim]; apply le_of_eq; ring) 0 h0
    have hsum : ∑ i, x i = 0 :=
      (smul_eq_zero.1 hbar).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))
    have hxs : ∀ i : Fin s, x (Fin.castAdd t i) ∈ skeleton P k := fun i => by
      simpa [inhomTuple, show (i : ℕ) < s + t - t by omega] using hx (Fin.castAdd t i)
    have hxt : ∀ i : Fin t, x (Fin.natAdd s i) ∈ skeleton P (k + 1) := fun i => by
      simpa [inhomTuple, show ¬ (s + (i : ℕ) < s + t - t) by omega] using hx (Fin.natAdd s i)
    -- Each point is the barycenter of `k` (resp. `k + 1`) points of `P^{(1)}`.
    choose ys hys hyss using fun i : Fin s => exists_sum_mem_skeleton_one hP (hxs i)
    choose yt hyt hyts using fun i : Fin t => exists_sum_mem_skeleton_one hP (hxt i)
    refine ⟨Fin.append (fun a => ys (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
      (fun b => yt (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2), fun i => ?_, ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left]
        exact hys _ _
      · rw [Fin.append_right]
        exact hyt _ _
    · rw [Fin.sum_univ_add]
      simp only [unbalanced, Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Fin.val_natAdd,
        add_lt_iff_neg_left, not_lt_zero, Fin.append_left, Fin.append_right]
      rw [← smul_sum, ← smul_sum,
        Equiv.sum_comp finProdFinEquiv.symm (fun q => ys q.1 q.2),
        Equiv.sum_comp finProdFinEquiv.symm (fun q => yt q.1 q.2),
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [hyss, hyts, ← smul_sum]
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
        show 1 / ((s + t : ℝ) * k) * (k : ℕ) = (s + t : ℝ)⁻¹ by field_simp,
        show 1 / ((s + t : ℝ) * (k + 1)) * ((k + 1 : ℕ) : ℝ) = (s + t : ℝ)⁻¹ by
          push_cast
          field_simp,
        ← smul_add, ← Fin.sum_univ_add, hsum, smul_zero]

/-- `Λ(n, 1)` has more than one element for `n ≥ 3` (arXiv:1809.01613, Section 3): Theorem 3.1
with `s = n − 2`, `t = k = 1`. -/
theorem exists_mem_lambda_one_ne_uniform {n : ℕ} (hn : 3 ≤ n) :
    ∃ w ∈ Lambda n 1, w ≠ fun _ => (n : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : ∀ N (_ : m * 1 + 1 * (1 + 1) = N), ∃ w ∈ Lambda N 1, ∀ c : ℝ, w ≠ fun _ => c := by
    intro N h
    subst h
    refine ⟨_, theorem_3_1 (by omega) le_rfl le_rfl, fun c hc => ?_⟩
    have h0 := congrFun hc ⟨0, by omega⟩
    have h1 := congrFun hc ⟨m, by omega⟩
    simp only [unbalanced, mul_one, Nat.cast_one, show 0 < m by omega, ↓reduceIte,
      lt_irrefl] at h0 h1
    have hm : (0 : ℝ) < m + 1 := by positivity
    rw [← h1, div_eq_div_iff hm.ne' (by positivity)] at h0
    linarith
  obtain ⟨w, hw, hne⟩ := key (m + 2) (by ring)
  exact ⟨w, hw, hne _⟩

/-! ### Theorem 3.3 -/

/-- The linear part of `simplexEmbed`: `y ↦ (y, −∑ yⱼ)`. -/
def simplexEmbedLinear (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun y j := if h : (j : ℕ) < d then y ⟨j, h⟩ else -∑ l, y l
  map_add' y z := by
    funext j
    simp only [Pi.add_apply, sum_add_distrib]
    split_ifs <;> ring
  map_smul' c y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    split_ifs <;> ring

/-- The injective affine map `ℝ^d → ℝ^{d+1}`, `y ↦ (y, −∑ yⱼ) + ctr d`, onto the affine
hyperplane of `Δ^d`; it sends `0` to the barycenter of `Δ^d`. -/
def simplexEmbed (d : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) where
  toFun y := simplexEmbedLinear d y + ctr d
  linear := simplexEmbedLinear d
  map_vadd' y v := by
    simp only [vadd_eq_add, map_add]
    abel

/-- The affine map `ℝ^{d+1} → ℝ^d` that forgets the last coordinate and subtracts the barycenter
of `Δ^d`. -/
def simplexChart (d : ℕ) : (Fin (d + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) where
  toFun z j := z (Fin.castSucc j) - ((d : ℝ) + 1)⁻¹
  linear := LinearMap.funLeft ℝ ℝ Fin.castSucc
  map_vadd' z v := by
    funext j
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.funLeft_apply]
    ring

theorem simplexEmbed_injective (d : ℕ) : Function.Injective (simplexEmbed d) := by
  intro y z h
  funext j
  have := congrFun h (Fin.castSucc j)
  simpa [simplexEmbed, simplexEmbedLinear] using this

theorem simplexEmbed_simplexChart {d : ℕ} {z : Fin (d + 1) → ℝ} (hz : z ∈ Simplex d) :
    simplexEmbed d (simplexChart d z) = z := by
  funext j
  simp only [simplexEmbed, simplexChart, simplexEmbedLinear, AffineMap.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply, ctr]
  split_ifs with h
  · simp
  · have hj : j = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
    subst hj
    have hs := hz.2
    rw [Fin.sum_univ_castSucc] at hs
    rw [show z (Fin.last d) = 1 - ∑ l : Fin d, z l.castSucc by linarith]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- **Theorem 3.3** of arXiv:1809.01613: if `λ ∈ Λ(n, k)`, then `λᵢ ≤ (k+1)/(nk+1)` for all
`i`. -/
theorem theorem_3_3 {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {w : Fin n → ℝ} (hw : w ∈ Lambda n k)
    (i : Fin n) : w i ≤ (k + 1 : ℝ) / (n * k + 1) := by
  set d := n * k with hd
  set g := simplexEmbed d
  -- The witness: `Δ^d`, moved into `ℝ^d` with its barycenter at `0`.
  set P := simplexChart d '' Simplex d with hPdef
  have hP : Convex.IsPolytope P := isPolytope_image_affineMap (isPolytope_simplex d) _
  have hgP : g '' P = Simplex d := by
    rw [hPdef, Set.image_image]
    conv_rhs => rw [← Set.image_id (Simplex d)]
    exact Set.image_congr fun z hz => simplexEmbed_simplexChart hz
  have hPdim : Convex.affineDim P = n * k := by
    rw [← affineDim_image_of_injective g (simplexEmbed_injective d), hgP, affineDim_simplex]
  have h0 : (0 : Fin d → ℝ) ∈ P := by
    refine ⟨ctr d, ctr_mem d, ?_⟩
    funext j
    simp [simplexChart, ctr]
  obtain ⟨x, hx, hsum⟩ := hw.2.2.2 P hP hPdim h0
  -- The images `g xᵢ` lie in the `k`-skeleton of `Δ^d` and `∑ λᵢ g xᵢ = ctr d`.
  have hgx : ∀ j, g (x j) ∈ skeleton (Simplex d) k := fun j => by
    rw [← hgP, ← image_skeleton_of_injective hP g (simplexEmbed_injective d)]
    exact Set.mem_image_of_mem g (hx j)
  have hgsum : ∑ j, w j • g (x j) = ctr d := by
    simp only [g, simplexEmbed, AffineMap.coe_mk, smul_add, sum_add_distrib, ← sum_smul,
      hw.2.1, one_smul, ← map_smul, ← map_sum, hsum, map_zero, zero_add]
  have hb := weight_mul_le_card_supp w (fun j => g (x j)) (fun j => (hw.1 j).le)
    (fun j => skeleton_subset _ _ (hgx j)) hgsum i
  have hc : ((supp (g (x i))).card : ℝ) ≤ k + 1 := by
    exact_mod_cast (mem_skeleton_simplex_iff (skeleton_subset _ _ (hgx i))).1 (hgx i)
  have hdc : ((d : ℕ) : ℝ) = n * k := by
    rw [hd]
    push_cast
    ring
  rw [hdc] at hb
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Corollary 3.4** of arXiv:1809.01613: a coefficient vector `λ` with `λᵢ ≥ 0`,
`∑ λᵢ = 1` and `λ ≠ (1/n, …, 1/n)` is not in `Λ(n, k)` for all sufficiently large `k`. -/
theorem corollary_3_4 {n : ℕ} {w : Fin n → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hne : w ≠ fun _ => (n : ℝ)⁻¹) : ∃ K, ∀ k ≥ K, w ∉ Lambda n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hw1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Some coefficient exceeds `1/n`.
  obtain ⟨i, hi⟩ : ∃ i, (n : ℝ)⁻¹ < w i := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ (n : ℝ)⁻¹ := by
      by_contra h'
      push Not at h'
      exact hne (funext h')
    have hlt : ∑ i, w i < ∑ _i : Fin n, (n : ℝ)⁻¹ :=
      sum_lt_sum (fun i _ => h i) ⟨j, mem_univ j, lt_of_le_of_ne (h j) hj⟩
    simp [hn'.ne', hw1] at hlt
  have hpos : 0 < n * w i - 1 := by
    rw [inv_lt_iff_one_lt_mul₀ hn'] at hi
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 - w i) / (n * w i - 1))
  refine ⟨K + 1, fun k hk hmem => ?_⟩
  have hb := theorem_3_3 hn (by omega) hmem i
  have hk' : (K : ℝ) + 1 ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ hpos] at hK
  rw [le_div_iff₀ (by positivity)] at hb
  nlinarith

/-- `⋂_{k ≥ 1} Λ(n, k) = {(1/n, …, 1/n)}` (arXiv:1809.01613, before Corollary 3.4). -/
theorem iInter_lambda {n : ℕ} (hn : 1 ≤ n) :
    ⋂ k ≥ 1, Lambda n k = {fun _ => (n : ℝ)⁻¹} := by
  ext w
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, fun h k _ => h ▸ uniform_mem_lambda hn⟩
  by_contra hne
  have h1 := h 1 le_rfl
  obtain ⟨K, hK⟩ := corollary_3_4 (fun i => (h1.1 i).le) h1.2.1 hne
  exact hK (max K 1) (le_max_left _ _) (h _ (le_max_right _ _))

/-! ### `Λ(2, k)` -/

/-- The cube `[−1, 1]^m`, the closed unit ball of the maximum norm, is a polytope. -/
theorem isPolytope_closedBall_pi (m : ℕ) :
    Convex.IsPolytope (Metric.closedBall (0 : Fin m → ℝ) 1) := by
  have hfin : (Set.univ.pi fun _ : Fin m => ({-1, 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ => Set.toFinite _
  refine ⟨hfin.toFinset, ?_⟩
  rw [hfin.coe_toFinset, convexHull_pi, closedBall_pi _ zero_le_one]
  congr 1
  funext _
  rw [convexHull_pair, segment_eq_Icc (by norm_num), Real.closedBall_eq_Icc]
  norm_num

/-- The points of the `k`-skeleton of the cube `[−1, 1]^{2k}`, `k ≥ 1`, have maximum norm `1`:
an interior point has the whole cube as its minimal face. -/
theorem norm_eq_one_of_mem_skeleton_closedBall {k : ℕ} (hk : 1 ≤ k) {x : Fin (2 * k) → ℝ}
    (hx : x ∈ skeleton (Metric.closedBall (0 : Fin (2 * k) → ℝ) 1) k) : ‖x‖ = 1 := by
  set C := Metric.closedBall (0 : Fin (2 * k) → ℝ) 1
  have hC := isPolytope_closedBall_pi (2 * k)
  have hxC := skeleton_subset _ _ hx
  refine le_antisymm (mem_closedBall_zero_iff.1 hxC) (not_lt.1 fun hlt => ?_)
  have hint : x ∈ interior C :=
    Metric.ball_subset_interior_closedBall (mem_ball_zero_iff.2 hlt)
  have hmf : C = Convex.minimalFace C x :=
    (Convex.eq_minimalFace_iff_mem_intrinsicInterior hC (Convex.isFace_self C) hxC).2
      (interior_subset_intrinsicInterior hint)
  have h := (mem_skeleton_iff hC hxC).1 hx
  rw [← hmf, Convex.affineDim_closedBall_eq_finrank 0 one_pos, Module.finrank_fin_fun] at h
  omega

/-- `Λ(2, k) = {(1/2, 1/2)}` for `k ≥ 1` (arXiv:1809.01613, Section 3). The witness is the cube
`[−1, 1]^{2k}`, whose `k`-skeleton lies on its boundary. -/
theorem lambda_two {k : ℕ} (hk : 1 ≤ k) : Lambda 2 k = {fun _ => 1 / 2} := by
  ext w
  constructor
  · rintro ⟨hpos, hsum, -, hP⟩
    obtain ⟨x, hx, hx0⟩ := hP _ (isPolytope_closedBall_pi (2 * k))
      (by rw [Convex.affineDim_closedBall_eq_finrank 0 one_pos, Module.finrank_fin_fun])
      (Metric.mem_closedBall_self zero_le_one)
    have hnorm := fun i => norm_eq_one_of_mem_skeleton_closedBall hk (hx i)
    rw [Fin.sum_univ_two] at hx0 hsum
    have h := congrArg norm (eq_neg_of_add_eq_zero_left hx0)
    rw [norm_neg, norm_smul, norm_smul, hnorm, hnorm, Real.norm_of_nonneg (hpos 0).le,
      Real.norm_of_nonneg (hpos 1).le] at h
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    convert uniform_mem_lambda (n := 2) (k := k) (by norm_num) using 1
    funext
    norm_num

end SkeletonBarycenters
