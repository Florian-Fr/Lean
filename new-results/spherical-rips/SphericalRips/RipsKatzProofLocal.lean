import SphericalRips.RipsKatzFace
import SphericalRips.RipsKatzProofDet

/-!
# Local lemmas at a held point (proof of Katz's tiling lemma)

Katz, *Diameter-extremal subsets of spheres*, Discrete Comput. Geom. **4** (1989), Remark 3.1
and the "cosector" argument in the proof of Lemma 3.2. Let `S ⊂ S²` be positively stressed at
pair bound `-a`, `0 < a < 1/2`. For `u ∈ S` and a tight neighbour `y` of `u`, the points
`-a y + M u` (`M > 0`) lie in the interior of the cone over `F_y`; a cone that contains none of
them is *`u`-avoiding*. This module proves:

* `lift_mem_avoid`: a cone containing `u` and a point `k` with `-y ∈ k + ℝ u` contains a point
  `-a y + M u`, `M > 0`.
* `IsStressedSet.exists_inner_nonpos` (held, weak form) and `IsStressedSet.exists_inner_neg`
  (**Katz's "held"**, strong form, uses `a < 1/2`): every open half-plane at `u` contains the
  direction of some tight neighbour.
* `key_merge` and `convex_union` (**merging lemma**): two convex cones on the two sides of a
  plane `span {u, v}` that share the cone over `u, v` and avoid `u` and `v` have a convex union.
* `eq_of_mem_coneOf_tightFace`: `-a y + M u` lies in the cone over `F_{y'}` only if `y' = y`.
* `avoids_coneOf_normal`: cones over faces of `conv S` other than the `F_y` avoid every `u`.
* `cosector`: the three determinant inequalities at a vertex of the flower (Katz's cosectors
  are smaller than `π`).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

/-- A convex cone in `ℝ³`. -/
def IsCone3 (K : Set (Eu 3)) : Prop := Convex ℝ K ∧ ∀ k ∈ K, ∀ t : ℝ, 0 ≤ t → t • k ∈ K

theorem IsCone3.add_mem {K : Set (Eu 3)} (hK : IsCone3 K) {x y : Eu 3} (hx : x ∈ K)
    (hy : y ∈ K) : x + y ∈ K := by
  have := hK.1 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h2 := hK.2 _ this 2 (by norm_num)
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    one_smul] at h2

theorem IsCone3.comb_mem {K : Set (Eu 3)} (hK : IsCone3 K) {x y : Eu 3} (hx : x ∈ K)
    (hy : y ∈ K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : s • x + t • y ∈ K :=
  hK.add_mem (hK.2 x hx s hs) (hK.2 y hy t ht)

/-- The cone over a set. -/
def coneOf (X : Set (Eu 3)) : Set (Eu 3) := {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ f ∈ X, z = t • f}

theorem isCone3_coneOf {X : Set (Eu 3)} (hX : Convex ℝ X) : IsCone3 (coneOf X) := by
  refine ⟨fun x hx y hy α β hα hβ hαβ => ?_, fun k hk t ht => ?_⟩
  · obtain ⟨s, hs, f, hf, rfl⟩ := hx
    obtain ⟨s', hs', f', hf', rfl⟩ := hy
    by_cases h0 : α * s + β * s' = 0
    · have h1 : α * s = 0 := by nlinarith [mul_nonneg hα hs, mul_nonneg hβ hs']
      have h2 : β * s' = 0 := by nlinarith [mul_nonneg hα hs, mul_nonneg hβ hs']
      refine ⟨0, le_rfl, f, hf, ?_⟩
      simp [smul_smul, h1, h2]
    · have hpos : 0 < α * s + β * s' :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      refine ⟨α * s + β * s', hpos.le, (α * s / (α * s + β * s')) • f +
        (β * s' / (α * s + β * s')) • f', hX hf hf' (by positivity) (by positivity) ?_, ?_⟩
      · rw [← add_div, div_self h0]
      · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ h0,
          mul_div_cancel₀ _ h0]
  · obtain ⟨s, hs, f, hf, rfl⟩ := hk
    exact ⟨t * s, mul_nonneg ht hs, f, hf, by rw [smul_smul]⟩

theorem subset_coneOf (X : Set (Eu 3)) : X ⊆ coneOf X := fun x hx => ⟨1, zero_le_one, x, hx,
  (one_smul _ _).symm⟩

/-- A cone *avoids* `u` if it contains no point `-a y + M u` with `y` tight to `u`, `M > 0`. -/
def Avoids (S : Finset (Eu 3)) (a : ℝ) (u : Eu 3) (K : Set (Eu 3)) : Prop :=
  ∀ y ∈ tightNbrs S a u, ∀ M : ℝ, 0 < M → (-a) • y + M • u ∉ K

theorem Avoids.mono {u : Eu 3} {K K' : Set (Eu 3)} (h : Avoids S a u K') (hK : K ⊆ K') :
    Avoids S a u K := fun y hy M hM hmem => h y hy M hM (hK hmem)

theorem avoids_union {u : Eu 3} {K K' : Set (Eu 3)} (h : Avoids S a u K)
    (h' : Avoids S a u K') : Avoids S a u (K ∪ K') := fun y hy M hM hmem =>
  hmem.elim (h y hy M hM) (h' y hy M hM)

/-- If `-y = κ u + k` with `k` in a cone `K ∋ u`, then `K` contains some `-a y + M u`, `M > 0`. -/
theorem lift_mem_avoid {K : Set (Eu 3)} (hK : IsCone3 K) {u k y : Eu 3} (hu : u ∈ K) (hk : k ∈ K)
    (ha : 0 < a) {κ : ℝ} (e : -y = κ • u + k) :
    ∃ M : ℝ, 0 < M ∧ (-a) • y + M • u ∈ K := by
  refine ⟨|a * κ| + 1, by positivity, ?_⟩
  have : (-a) • y + (|a * κ| + 1) • u = a • k + (a * κ + (|a * κ| + 1)) • u := by
    have e' : (-a) • y = a • (κ • u + k) := by rw [← e, smul_neg, neg_smul]
    rw [e']
    module
  rw [this]
  exact hK.comb_mem hk hu ha.le (by linarith [neg_abs_le (a * κ)])

/-! ## Held points -/

/-- **Held, weak form**: for every `n ⊥ u`, some tight neighbour `y` of `u` has `⟪n, y⟫ ≤ 0`. -/
theorem IsStressedSet.exists_inner_nonpos (hS : IsStressedSet S a) {u : Eu 3} (hu : u ∈ S)
    {n : Eu 3} (hn : ⟪n, u⟫ = 0) : ∃ y ∈ tightNbrs S a u, ⟪n, y⟫ ≤ 0 := by
  obtain ⟨-, -, -, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  by_contra hc
  push Not at hc
  have h1 : ∑ y ∈ S, W u y * ⟪n, y⟫ = 0 := by
    have := congrArg (fun z => ⟪n, z⟫) (hWeq u hu)
    simp only [inner_sum, inner_smul_right, hn, mul_zero] at this
    exact this
  have h2 : ∀ y ∈ S, W u y * ⟪n, y⟫ ≥ W u y * 0 := by
    intro y hy
    by_cases hw : W u y = 0
    · simp [hw]
    · obtain ⟨-, hne, ht⟩ := hWt u y hw
      exact mul_le_mul_of_nonneg_left (hc y (mem_tightNbrs.2 ⟨hy, Ne.symm hne, ht⟩)).le (hW0 u y)
  obtain ⟨y, hy, hwy⟩ : ∃ y ∈ S, W u y ≠ 0 := by
    by_contra h
    push Not at h
    have := hWdeg u hu
    rw [sum_eq_zero h] at this
    exact lt_irrefl _ this
  have h3 : W u y * 0 < W u y * ⟪n, y⟫ := by
    obtain ⟨-, hne, ht⟩ := hWt u y hwy
    exact mul_lt_mul_of_pos_left (hc y (mem_tightNbrs.2 ⟨hy, Ne.symm hne, ht⟩))
      (lt_of_le_of_ne (hW0 u y) (Ne.symm hwy))
  have := sum_lt_sum (fun y hy => h2 y hy) ⟨y, hy, h3⟩
  simp only [mul_zero, sum_const_zero] at this
  linarith

/-- A vector orthogonal to `u` and `n` is a multiple of `e` (for `u, n, e` pairwise orthogonal
and nonzero). -/
theorem eq_smul_of_orthogonal {u n e v : Eu 3} (hu : u ≠ 0) (hn : n ≠ 0) (he : e ≠ 0)
    (hun : ⟪u, n⟫ = 0) (hue : ⟪u, e⟫ = 0) (hne : ⟪n, e⟫ = 0) (hvu : ⟪v, u⟫ = 0)
    (hvn : ⟪v, n⟫ = 0) : v = (⟪v, e⟫ / ⟪e, e⟫) • e := by
  have hee : ⟪e, e⟫ ≠ 0 := (real_inner_self_pos.2 he).ne'
  have hd := det3_ne_zero_of_orthogonal hu hn he hun hue hne
  have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm]; exact hue
  have hen : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact hne
  have := eq_zero_of_orthogonal3 (w := v - (⟪v, e⟫ / ⟪e, e⟫) • e) hd
    (by rw [inner_sub_left, inner_smul_left, hvu, heu]; simp)
    (by rw [inner_sub_left, inner_smul_left, hvn, hen]; simp)
    (by rw [inner_sub_left, inner_smul_left]; simp only [RCLike.conj_to_real]; field_simp; ring)
  exact sub_eq_zero.1 this

/-- **Katz's "held"** (Katz 1989, Remark 3.1(1) (*held*); uses `a < 1/2`): for every nonzero
`n ⊥ u`, some tight neighbour `y` of `u` has `⟪n, y⟫ < 0`. Otherwise all stressed neighbours
lie on the great circle `n^⊥` and the stress forces two of them to be antipodal on the tight
circle of `u`, at inner product `2a² - 1 < -a`. -/
theorem IsStressedSet.exists_inner_neg (hS : IsStressedSet S a) (ha : a < 1 / 2) {u : Eu 3}
    (hu : u ∈ S) {n : Eu 3} (hn0 : n ≠ 0) (hn : ⟪n, u⟫ = 0) :
    ∃ y ∈ tightNbrs S a u, ⟪n, y⟫ < 0 := by
  have ha0 := hS.alpha_pos
  obtain ⟨-, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  by_contra hc
  push Not at hc
  have huu : ⟪u, u⟫ = 1 := inner_self_eq_one_of_mem hunit hu
  have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_left] at huu; exact zero_ne_one huu
  have htight {y : Eu 3} (hw : W u y ≠ 0) : y ∈ tightNbrs S a u := by
    obtain ⟨hy, hne, ht⟩ := hWt u y hw
    exact mem_tightNbrs.2 ⟨hy, Ne.symm hne, ht⟩
  -- all stressed neighbours lie on `n^⊥`
  have hzero {y : Eu 3} (hy : y ∈ S) (hw : W u y ≠ 0) : ⟪n, y⟫ = 0 := by
    have h1 : ∑ y ∈ S, W u y * ⟪n, y⟫ = 0 := by
      have := congrArg (fun z => ⟪n, z⟫) (hWeq u hu)
      simp only [inner_sum, inner_smul_right, hn, mul_zero] at this
      exact this
    have hnn : ∀ y ∈ S, 0 ≤ W u y * ⟪n, y⟫ := fun y hy => by
      by_cases hw : W u y = 0
      · rw [hw, zero_mul]
      · exact mul_nonneg (hW0 u y) (hc y (htight hw))
    have := (sum_eq_zero_iff_of_nonneg hnn).1 h1 y hy
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hw
    · exact h
  obtain ⟨y₁, hy₁, hw₁⟩ : ∃ y ∈ S, W u y ≠ 0 := by
    by_contra h
    push Not at h
    have := hWdeg u hu
    rw [sum_eq_zero h] at this
    exact lt_irrefl _ this
  have ht₁ := mem_tightNbrs.1 (htight hw₁)
  set e := y₁ + a • u with he_def
  have huy₁ : ⟪u, y₁⟫ = -a := ht₁.2.2
  have hy₁u : ⟪y₁, u⟫ = -a := by rw [real_inner_comm]; exact huy₁
  have hy₁y₁ : ⟪y₁, y₁⟫ = 1 := inner_self_eq_one_of_mem hunit hy₁
  have hee : ⟪e, e⟫ = 1 - a ^ 2 := by
    simp only [e, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hy₁y₁,
      hy₁u, huy₁, huu, RCLike.conj_to_real]; ring
  have hpos : 0 < 1 - a ^ 2 := by nlinarith
  have he0 : e ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hee; linarith
  have hue : ⟪u, e⟫ = 0 := by
    simp only [e, inner_add_right, inner_smul_right, huu, huy₁]; ring
  have hne : ⟪n, e⟫ = 0 := by
    simp only [e, inner_add_right, inner_smul_right, hn, hzero hy₁ hw₁]; ring
  have hnu : ⟪u, n⟫ = 0 := by rw [real_inner_comm]; exact hn
  -- each stressed `y` has `y + a u = λ e` with `λ = ± 1`
  have hpar {y : Eu 3} (hy : y ∈ S) (hw : W u y ≠ 0) :
      y + a • u = (⟪y + a • u, e⟫ / ⟪e, e⟫) • e := by
    have hyu : ⟪y, u⟫ = -a := by rw [real_inner_comm]; exact (hWt u y hw).2.2
    refine eq_smul_of_orthogonal hu0 hn0 he0 hnu hue hne ?_ ?_
    · rw [inner_add_left, inner_smul_left, hyu, huu]; simp
    · rw [inner_add_left, inner_smul_left, real_inner_comm, hzero hy hw, real_inner_comm, hn]
      simp
  have hsq {y : Eu 3} (hy : y ∈ S) (hw : W u y ≠ 0) :
      (⟪y + a • u, e⟫ / ⟪e, e⟫) = 1 ∨ (⟪y + a • u, e⟫ / ⟪e, e⟫) = -1 := by
    have huy : ⟪u, y⟫ = -a := (hWt u y hw).2.2
    have hyu : ⟪y, u⟫ = -a := by rw [real_inner_comm]; exact huy
    have hyy : ⟪y, y⟫ = 1 := inner_self_eq_one_of_mem hunit hy
    have h1 : ⟪y + a • u, y + a • u⟫ = 1 - a ^ 2 := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hyy, hyu,
        huy, huu, RCLike.conj_to_real]; ring
    set l := ⟪y + a • u, e⟫ / ⟪e, e⟫
    have h2 : y + a • u = l • e := hpar hy hw
    rw [h2, inner_smul_left, inner_smul_right, hee] at h1
    simp only [RCLike.conj_to_real] at h1
    have h3 : (l - 1) * (l + 1) = 0 := by
      have : (l * l - 1) * (1 - a ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rcases mul_eq_zero.1 h3 with h | h
    · left; linarith
    · right; linarith
  -- the stress: `∑ W (y + a u) = 0`
  have hsum : ∑ y ∈ S, W u y • (y + a • u) = 0 := by
    have : ∑ y ∈ S, W u y • (y + a • u) =
        ∑ y ∈ S, W u y • y + (∑ y ∈ S, W u y) • (a • u) := by
      rw [sum_smul, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => smul_add _ _ _
    rw [this, hWeq u hu]
    module
  have hsum2 : (∑ y ∈ S, W u y * (⟪y + a • u, e⟫ / ⟪e, e⟫)) • e = 0 := by
    rw [sum_smul, ← hsum]
    refine sum_congr rfl fun y hy => ?_
    by_cases hw : W u y = 0
    · rw [hw, zero_mul, zero_smul, zero_smul]
    · rw [mul_smul, ← hpar hy hw]
  have hsum3 : ∑ y ∈ S, W u y * (⟪y + a • u, e⟫ / ⟪e, e⟫) = 0 := by
    rcases smul_eq_zero.1 hsum2 with h | h
    · exact h
    · exact absurd h he0
  -- some stressed `y` has `y + a u = -e`
  obtain ⟨y, hy, hw, hm⟩ : ∃ y ∈ S, W u y ≠ 0 ∧ (⟪y + a • u, e⟫ / ⟪e, e⟫) = -1 := by
    by_contra h
    push Not at h
    have : ∀ y ∈ S, W u y * (⟪y + a • u, e⟫ / ⟪e, e⟫) = W u y := by
      intro y hy
      by_cases hw : W u y = 0
      · rw [hw, zero_mul]
      · rcases hsq hy hw with h' | h'
        · rw [h', mul_one]
        · exact absurd h' (h y hy hw)
    rw [sum_congr rfl this] at hsum3
    linarith [hWdeg u hu]
  have hye : y + a • u = -e := by rw [hpar hy hw, hm, neg_one_smul]
  have hyy₁ : y ≠ y₁ := by
    intro h
    rw [h] at hye
    have h2 : e + e = 0 := by
      nth_rewrite 1 [he_def]
      rw [hye, neg_add_cancel]
    have : (2 : ℝ) • e = 0 := by rw [two_smul]; exact h2
    rcases smul_eq_zero.1 this with h | h
    · norm_num at h
    · exact he0 h
  have hb := hpair y hy y₁ hy₁ hyy₁
  have hval : ⟪y, y₁⟫ = 2 * a ^ 2 - 1 := by
    have hy' : y = -y₁ - (2 * a) • u := by
      have : y = -e - a • u := by rw [← hye]; abel
      rw [this, he_def]; module
    rw [hy']
    simp only [inner_sub_left, inner_neg_left, inner_smul_left, hy₁y₁, huy₁, RCLike.conj_to_real]
    ring
  rw [hval] at hb
  nlinarith

/-! ## Merging two cones along a plane -/

/-- The key local step of the merging lemma at `u`. -/
theorem key_merge (hS : IsStressedSet S a) (ha : a < 1 / 2) {A B : Set (Eu 3)}
    (hA : IsCone3 A) (hB : IsCone3 B) {u v a₀ b₀ : Eu 3} (hu : u ∈ S) (huA : u ∈ A)
    (hvA : v ∈ A) (huB : u ∈ B) (hvB : v ∈ B) (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (h1 : 0 < det3 u v a₀) {α β : ℝ} (hβ : β < 0) (e : a₀ + b₀ = α • u + β • v)
    (hAv : Avoids S a u A) (hBv : Avoids S a u B) : False := by
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  set D := det3 u a₀ b₀
  have hD : 0 < D := by
    have hb : b₀ = α • u + β • v - a₀ := by rw [← e]; abel
    have : D = -β * det3 u v a₀ := by
      simp only [D, hb, det3_sub3, det3_add3, det3_smul3, det3_self13, det3_self23]
      rw [det3_swap23 u a₀ v]; ring
    rw [this]; nlinarith
  set n := cross3 u (a₀ - b₀)
  have hnu : ⟪n, u⟫ = 0 := cross3_inner_left _ _
  obtain ⟨y, hy, hny⟩ := hS.exists_inner_nonpos hu (n := -n) (by rw [inner_neg_left, hnu, neg_zero])
  rw [inner_neg_left, neg_nonpos] at hny
  -- coordinates of `-y` in the basis `u, a₀, b₀`
  have ey := eq_cramer hD.ne' (-y)
  set κ := det3 (-y) a₀ b₀ / D
  set l := det3 u (-y) b₀ / D
  set m := det3 u a₀ (-y) / D
  have hlm : l + m ≤ 0 := by
    have : ⟪n, -y⟫ = l * D + m * D := by
      simp only [n, l, m, inner_cross3, det3_sub2, div_mul_cancel₀ _ hD.ne']
      rw [det3_swap23 u b₀ (-y)]; ring
    rw [inner_neg_right] at this
    have : (l + m) * D ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_left this hD |>.trans (le_refl _) |> fun h => by
      nlinarith
  have hyS := (mem_tightNbrs.1 hy).1
  have hnot : ¬(l = 0 ∧ m = 0) := by
    rintro ⟨hl, hm⟩
    rw [hl, hm, zero_smul, zero_smul, add_zero, add_zero] at ey
    have hyu : ⟪u, y⟫ = -a := (mem_tightNbrs.1 hy).2.2
    have huu := inner_self_eq_one_of_mem hunit hu
    have hyy := inner_self_eq_one_of_mem hunit hyS
    have h2 : ⟪-y, -y⟫ = κ ^ 2 := by rw [ey, inner_smul_left, inner_smul_right, huu]; simp; ring
    have h3 : ⟪u, -y⟫ = κ := by rw [ey, inner_smul_right, huu, mul_one]
    rw [inner_neg_neg, hyy] at h2
    rw [inner_neg_right, hyu, neg_neg] at h3
    nlinarith
  have hb0 : b₀ = α • u + β • v - a₀ := by rw [← e]; abel
  have ha0' : a₀ = α • u + β • v - b₀ := by rw [← e]; abel
  rcases le_or_gt m l with hml | hml
  · -- `m < 0`: `-y ∈ ℝ u + cone (v, a₀)`
    have hm : m < 0 := by
      by_contra h
      push Not at h
      exact hnot ⟨by linarith, by linarith⟩
    have e2 : -y = (κ + m * α) • u + ((l - m) • a₀ + (m * β) • v) := by
      rw [ey, hb0]; simp only [smul_sub, smul_add, smul_smul, sub_smul, add_smul]; abel
    obtain ⟨M, hM, hmem⟩ := lift_mem_avoid hA huA (hA.comb_mem ha₀ hvA (by linarith) (by nlinarith))
      ha0 e2
    exact hAv y hy M hM hmem
  · -- `l < 0`: `-y ∈ ℝ u + cone (v, b₀)`
    have hl : l < 0 := by
      by_contra h
      push Not at h
      exact hnot ⟨by linarith, by linarith⟩
    have e2 : -y = (κ + l * α) • u + ((m - l) • b₀ + (l * β) • v) := by
      rw [ey, ha0']; simp only [smul_sub, smul_add, smul_smul, sub_smul, add_smul]; abel
    obtain ⟨M, hM, hmem⟩ := lift_mem_avoid hB huB (hB.comb_mem hb₀ hvB (by linarith) (by nlinarith))
      ha0 e2
    exact hBv y hy M hM hmem

/-- **Merging two convex cones along a plane**: two convex cones on the two sides of the plane
`span {u, v}`, both containing `u` and `v`, with points strictly on their sides, have a convex
union provided no point of `A + B` lies on that plane beyond `u` (`hU`) or beyond `v` (`hV`). -/
theorem convex_union_gen {A B : Set (Eu 3)}
    (hA : IsCone3 A) (hB : IsCone3 B) {u v : Eu 3}
    (huv : cross3 u v ≠ 0) (huA : u ∈ A) (hvA : v ∈ A) (huB : u ∈ B) (hvB : v ∈ B)
    (hAs : ∀ x ∈ A, 0 ≤ det3 u v x) (hBs : ∀ x ∈ B, det3 u v x ≤ 0) {kA kB : Eu 3}
    (hkA : kA ∈ A) (hkB : kB ∈ B) (hkA' : 0 < det3 u v kA) (hkB' : det3 u v kB < 0)
    (hU : ∀ a₀ ∈ A, ∀ b₀ ∈ B, ∀ α β : ℝ, 0 < det3 u v a₀ → β < 0 →
      a₀ + b₀ = α • u + β • v → False)
    (hV : ∀ b₀ ∈ B, ∀ a₀ ∈ A, ∀ α β : ℝ, 0 < det3 v u b₀ → β < 0 →
      b₀ + a₀ = α • v + β • u → False) : Convex ℝ (A ∪ B) := by
  have hc : 0 < det3 u v (cross3 u v) := det3_cross3_pos huv
  obtain ⟨pA, hpA_def⟩ : ∃ r, r = det3 u v kA := ⟨_, rfl⟩
  obtain ⟨pB, hpB_def⟩ : ∃ r, r = -det3 u v kB := ⟨_, rfl⟩
  have hpA : 0 < pA := by rw [hpA_def]; exact hkA'
  have hpB : 0 < pB := by rw [hpB_def]; linarith
  obtain ⟨k, hk_def⟩ : ∃ k : Eu 3, k = pA⁻¹ • kA + pB⁻¹ • kB := ⟨_, rfl⟩
  have hk : det3 u v k = 0 := by
    rw [hk_def, det3_add3, det3_smul3, det3_smul3, ← hpA_def,
      show det3 u v kB = -pB by rw [hpB_def, neg_neg], inv_mul_cancel₀ hpA.ne', mul_neg,
      inv_mul_cancel₀ hpB.ne']
    ring
  obtain ⟨αk, βk, ek⟩ : ∃ αk βk : ℝ, k = αk • u + βk • v :=
    ⟨_, _, eq_of_det3_eq_zero hc.ne' hk⟩
  -- the crossing point of a segment from `A` to `B` lies in `cone (u, v)`
  have cross_mem : ∀ x ∈ A, ∀ y ∈ B, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      det3 u v ((1 - s) • x + s • y) = 0 → (1 - s) • x + s • y ∈ A ∩ B := by
    intro x hx y hy s hs0 hs1 hz
    obtain ⟨α, β, ez⟩ : ∃ α β : ℝ, (1 - s) • x + s • y = α • u + β • v :=
      ⟨_, _, eq_of_det3_eq_zero hc.ne' hz⟩
    have hxA : (1 - s) • x ∈ A := hA.2 x hx _ (by linarith)
    have hyB : s • y ∈ B := hB.2 y hy _ hs0
    have hdx : 0 ≤ det3 u v ((1 - s) • x) := hAs _ hxA
    have hdy : det3 u v (s • y) ≤ 0 := hBs _ hyB
    have pert : ∀ ε : ℝ, (1 - s) • x + (ε * pA⁻¹) • kA + (s • y + (ε * pB⁻¹) • kB) =
          (α + ε * αk) • u + (β + ε * βk) • v := by
      intro ε
      have : (1 - s) • x + (ε * pA⁻¹) • kA + (s • y + (ε * pB⁻¹) • kB) =
          ((1 - s) • x + s • y) + ε • k := by
        rw [hk_def]; module
      rw [this, ez, ek]
      module
    have haP : ∀ ε : ℝ, 0 < ε → (1 - s) • x + (ε * pA⁻¹) • kA ∈ A := fun ε hε =>
      hA.add_mem hxA (hA.2 kA hkA _ (mul_nonneg hε.le (inv_nonneg.2 hpA.le)))
    have hbP : ∀ ε : ℝ, 0 < ε → s • y + (ε * pB⁻¹) • kB ∈ B := fun ε hε =>
      hB.add_mem hyB (hB.2 kB hkB _ (mul_nonneg hε.le (inv_nonneg.2 hpB.le)))
    have hdA : ∀ ε : ℝ, 0 < ε → 0 < det3 u v ((1 - s) • x + (ε * pA⁻¹) • kA) := by
      intro ε hε
      rw [det3_add3, det3_smul3, det3_smul3, ← hpA_def, mul_assoc, inv_mul_cancel₀ hpA.ne',
        mul_one]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) (hAs x hx)]
    have hdB : ∀ ε : ℝ, 0 < ε → 0 < det3 v u (s • y + (ε * pB⁻¹) • kB) := by
      intro ε hε
      rw [det3_swap12, det3_add3, det3_smul3, det3_smul3,
        show det3 u v kB = -pB by rw [hpB_def, neg_neg],
        mul_neg, mul_assoc, inv_mul_cancel₀ hpB.ne', mul_one]
      nlinarith [mul_nonneg hs0 (neg_nonneg.2 (hBs y hy))]
    have small : ∀ γ κ : ℝ, γ < 0 → ∃ ε : ℝ, 0 < ε ∧ γ + ε * κ < 0 := by
      intro γ κ hγ
      have hpos : 0 < -γ / (2 * (|κ| + 1)) := div_pos (by linarith) (by positivity)
      refine ⟨-γ / (2 * (|κ| + 1)), hpos, ?_⟩
      have h1 : -γ / (2 * (|κ| + 1)) * κ ≤ -γ / (2 * (|κ| + 1)) * |κ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le
      have h2 : -γ / (2 * (|κ| + 1)) * |κ| ≤ -γ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg κ]
      linarith
    have hβ : 0 ≤ β := by
      by_contra hβ
      push Not at hβ
      obtain ⟨ε, hε, hεβ⟩ := small β βk hβ
      exact hU _ (haP ε hε) _ (hbP ε hε) _ _ (hdA ε hε) hεβ (pert ε)
    have hα : 0 ≤ α := by
      by_contra hα
      push Not at hα
      obtain ⟨ε, hε, hεα⟩ := small α αk hα
      have e2 : s • y + (ε * pB⁻¹) • kB + ((1 - s) • x + (ε * pA⁻¹) • kA) =
          (β + ε * βk) • v + (α + ε * αk) • u := by rw [add_comm, pert ε, add_comm]
      exact hV _ (hbP ε hε) _ (haP ε hε) _ _ (hdB ε hε) hεα e2
    rw [ez]
    exact ⟨hA.comb_mem huA hvA hα hβ, hB.comb_mem huB hvB hα hβ⟩
  -- convexity of the union
  have seg : ∀ x ∈ A, ∀ y ∈ B, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → p • x + q • y ∈ A ∪ B := by
    intro x hx y hy p q hp hq hpq
    have hfx : 0 ≤ det3 u v x := hAs x hx
    have hfy : det3 u v y ≤ 0 := hBs y hy
    obtain ⟨s₀, h0, h1, hz⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ 1 ∧
        det3 u v ((1 - s₀) • x + s₀ • y) = 0 := by
      by_cases h : det3 u v x - det3 u v y = 0
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [sub_zero, one_smul, zero_smul, add_zero]; linarith
      · have hpos : 0 < det3 u v x - det3 u v y := lt_of_le_of_ne (by linarith) (Ne.symm h)
        refine ⟨det3 u v x / (det3 u v x - det3 u v y), div_nonneg hfx hpos.le,
          (div_le_one hpos).2 (by linarith), ?_⟩
        rw [det3_add3, det3_smul3, det3_smul3]
        field_simp; ring
    obtain ⟨hzA, hzB⟩ := cross_mem x hx y hy s₀ h0 h1 hz
    rcases le_or_gt q s₀ with hqs | hqs
    · left
      by_cases hq0 : q = 0
      · rw [hq0, show p = 1 by linarith, one_smul, zero_smul, add_zero]; exact hx
      have hs0 : 0 < s₀ := lt_of_lt_of_le (lt_of_le_of_ne hq (Ne.symm hq0)) hqs
      have : p • x + q • y = (1 - q / s₀) • x + (q / s₀) • ((1 - s₀) • x + s₀ • y) := by
        rw [show p = 1 - q by linarith]
        match_scalars <;> field_simp; ring
      rw [this]
      exact hA.1 hx hzA (by rw [sub_nonneg, div_le_one hs0]; exact hqs) (by positivity)
        (by ring)
    · right
      have hs1 : s₀ < 1 := lt_of_lt_of_le hqs (by linarith)
      have hs1' : (1 - s₀) ≠ 0 := by linarith
      have : p • x + q • y = ((1 - q) / (1 - s₀)) • ((1 - s₀) • x + s₀ • y) +
          ((q - s₀) / (1 - s₀)) • y := by
        rw [show p = 1 - q by linarith]
        match_scalars <;> field_simp; ring
      rw [this]
      exact hB.1 hzB hy (div_nonneg (by linarith) (by linarith))
        (div_nonneg (by linarith) (by linarith)) (by field_simp; ring)
  intro x hx y hy p q hp hq hpq
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (hA.1 hx hy hp hq hpq)
  · exact seg x hx y hy p q hp hq hpq
  · rw [add_comm]; exact seg y hy x hx q p hq hp (by linarith)
  · exact Or.inr (hB.1 hx hy hp hq hpq)

/-- **The merging lemma** (Katz's local convexity, in the form of a finite union): two convex cones
on the two sides of the plane `span {u, v}`, both containing `u` and `v`, with points strictly on
their sides, and avoiding `u` and `v`, have a convex union. -/
theorem convex_union (hS : IsStressedSet S a) (ha : a < 1 / 2) {A B : Set (Eu 3)}
    (hA : IsCone3 A) (hB : IsCone3 B) {u v : Eu 3} (hu : u ∈ S) (hv : v ∈ S)
    (huv : cross3 u v ≠ 0) (huA : u ∈ A) (hvA : v ∈ A) (huB : u ∈ B) (hvB : v ∈ B)
    (hAs : ∀ x ∈ A, 0 ≤ det3 u v x) (hBs : ∀ x ∈ B, det3 u v x ≤ 0) {kA kB : Eu 3}
    (hkA : kA ∈ A) (hkB : kB ∈ B) (hkA' : 0 < det3 u v kA) (hkB' : det3 u v kB < 0)
    (hAu : Avoids S a u A) (hBu : Avoids S a u B) (hAv : Avoids S a v A)
    (hBv : Avoids S a v B) : Convex ℝ (A ∪ B) :=
  convex_union_gen hA hB huv huA hvA huB hvB hAs hBs hkA hkB hkA' hkB'
    (fun _ ha₀ _ hb₀ _ _ h1 hβ e => key_merge hS ha hA hB hu huA hvA huB hvB ha₀ hb₀ h1 hβ e
      hAu hBu)
    (fun _ hb₀ _ ha₀ _ _ h1 hβ e => key_merge hS ha hB hA hv hvB huB hvA huA hb₀ ha₀ h1 hβ e
      hBv hAv)

/-! ## Faces of `conv S` and the points `-a y + M u` -/

/-- `-a y + M u` (`y` tight to `u`, `M > 0`) lies in the cone over `F_{y'}` only for `y' = y`. -/
theorem eq_of_mem_coneOf_tightFace (hS : IsStressedSet S a) {u y y' : Eu 3} (hu : u ∈ S)
    (hy : y ∈ tightNbrs S a u) (hy' : y' ∈ S) {M : ℝ} (hM : 0 < M)
    (h : (-a) • y + M • u ∈ coneOf (tightFace S a y')) : y' = y := by
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  obtain ⟨hyS, hyu, huy⟩ := mem_tightNbrs.1 hy
  obtain ⟨t, ht, f, hf, hz⟩ := h
  have hpol := convexHull_subset_polarBody hunit hpair (by linarith)
    (tightFace_subset_convexHull hf)
  have hyf : -a ≤ ⟪y, f⟫ := hpol y hyS
  have hy'f : ⟪y', f⟫ = -a := inner_eq_of_mem_tightFace hf
  have hyy := inner_self_eq_one_of_mem hunit hyS
  have huy' : ⟪y, u⟫ = -a := by rw [real_inner_comm]; exact huy
  have e1 : ⟪y, (-a) • y + M • u⟫ = -a - M * a := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hyy, huy']; ring
  have e2 : ⟪y', (-a) • y + M • u⟫ = -a * t := by
    rw [hz, inner_smul_right, hy'f]; ring
  rw [hz, inner_smul_right] at e1
  have ht1 : 1 + M ≤ t := by nlinarith
  have hy'y : ⟪y', y⟫ ≤ 1 := by
    have := real_inner_le_norm y' y
    rw [hunit y' hy', hunit y hyS] at this; linarith
  have hy'u : -a ≤ ⟪y', u⟫ := by
    by_cases h : y' = u
    · rw [h, inner_self_eq_one_of_mem hunit hu]; linarith
    · exact hpair y' hy' u hu h
  rw [inner_add_right, inner_smul_right, inner_smul_right] at e2
  have h1 : ⟪y', y⟫ = 1 := by nlinarith
  have h1' : ⟪y, y'⟫ = 1 := by rw [real_inner_comm]; exact h1
  have hy'y' := inner_self_eq_one_of_mem hunit hy'
  have : ‖y' - y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, hy'y', hyy, h1, h1']; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- `-a y` lies in the convex hull of at least three tight neighbours of `y` (`a < 1/2`). -/
theorem three_le_card_of_mem_convexHull (hS : IsStressedSet S a) (ha : a < 1 / 2) {x : Eu 3}
    (hx : x ∈ S) {T : Finset (Eu 3)} (hT : T ⊆ tightNbrs S a x)
    (hmem : (-a) • x ∈ convexHull ℝ (T : Set (Eu 3))) : 3 ≤ T.card := by
  classical
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  have hxx : ⟪x, x⟫ = 1 := inner_self_eq_one_of_mem hunit hx
  have hnorm : ⟪(-a) • x, (-a) • x⟫ = a ^ 2 := by
    rw [inner_smul_left, inner_smul_right, hxx]; simp; ring
  by_contra hlt
  have hlt := not_le.1 hlt
  interval_cases h : T.card
  · rw [Finset.card_eq_zero.1 h, coe_empty, convexHull_empty] at hmem
    exact hmem
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
    rw [hy, coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem
    have hyS : y ∈ S := (mem_tightNbrs.1 (hT (hy ▸ mem_singleton_self y))).1
    have := inner_self_eq_one_of_mem hunit hyS
    rw [← hmem, hnorm] at this
    nlinarith
  · obtain ⟨y, z, hyz, hT2⟩ := Finset.card_eq_two.1 h
    rw [hT2, coe_insert, coe_singleton, convexHull_pair] at hmem
    obtain ⟨p, q, hp, hq, hpq, hpqx⟩ := hmem
    have hyS := mem_tightNbrs.1 (hT (hT2 ▸ (mem_insert_self y {z})))
    have hzS := mem_tightNbrs.1 (hT (hT2 ▸ (mem_insert_of_mem (mem_singleton_self z))))
    have hyy := inner_self_eq_one_of_mem hunit hyS.1
    have hzz := inner_self_eq_one_of_mem hunit hzS.1
    have hyz' := hpair y hyS.1 z hzS.1 hyz
    have e : ⟪p • y + q • z, p • y + q • z⟫ = p ^ 2 + q ^ 2 + 2 * p * q * ⟪y, z⟫ := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hyy, hzz, real_inner_comm z y]
      ring
    rw [hpqx, hnorm] at e
    have hq' : q = 1 - p := by linarith
    subst hq'
    nlinarith [mul_nonneg (mul_nonneg hp hq) (show 0 ≤ ⟪y, z⟫ + a by linarith),
      sq_nonneg (2 * p - 1), mul_nonneg (show (0 : ℝ) ≤ 1 + a by linarith) (sq_nonneg (2 * p - 1))]

/-- Three distinct unit vectors on the planes `⟪m, ·⟫ = 1` and `⟪y, ·⟫ = -a` force
`m = (-a)⁻¹ • y`. -/
theorem eq_of_three_on_planes {m y x₁ x₂ x₃ : Eu 3} (ha : a ≠ 0) (hy : y ≠ 0)
    (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1) (h₃ : ‖x₃‖ = 1) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h23 : x₂ ≠ x₃) (hm₁ : ⟪m, x₁⟫ = 1) (hm₂ : ⟪m, x₂⟫ = 1) (hm₃ : ⟪m, x₃⟫ = 1)
    (hy₁ : ⟪y, x₁⟫ = -a) (hy₂ : ⟪y, x₂⟫ = -a) (hy₃ : ⟪y, x₃⟫ = -a) : m = (-a)⁻¹ • y := by
  by_cases hc : cross3 y m = 0
  · obtain ⟨t, rfl⟩ := (cross3_eq_zero_iff_parallel hy).1 hc
    rw [inner_smul_left, hy₁] at hm₁
    simp only [RCLike.conj_to_real] at hm₁
    congr 1
    field_simp
    linarith
  · exfalso
    set c := cross3 y m
    have hdet : det3 y m c ≠ 0 := (det3_cross3_pos hc).ne'
    have hpar : ∀ w : Eu 3, ⟪w, y⟫ = 0 → ⟪w, m⟫ = 0 → w = (⟪w, c⟫ / ⟪c, c⟫) • c := by
      intro w hwy hwm
      have hcc : ⟪c, c⟫ ≠ 0 := (real_inner_self_pos.2 hc).ne'
      have hcy : ⟪c, y⟫ = 0 := cross3_inner_left y m
      have hcm : ⟪c, m⟫ = 0 := cross3_inner_right y m
      have := eq_zero_of_orthogonal3 (w := w - (⟪w, c⟫ / ⟪c, c⟫) • c) hdet
        (by rw [inner_sub_left, inner_smul_left, hwy, hcy]; simp)
        (by rw [inner_sub_left, inner_smul_left, hwm, hcm]; simp)
        (by rw [inner_sub_left, inner_smul_left]; simp only [RCLike.conj_to_real]; field_simp
            ring)
      exact sub_eq_zero.1 this
    have d2 := hpar (x₂ - x₁) (by rw [inner_sub_left, real_inner_comm, hy₂, real_inner_comm,
      hy₁, sub_self]) (by rw [inner_sub_left, real_inner_comm, hm₂, real_inner_comm, hm₁,
      sub_self])
    have d3 := hpar (x₃ - x₁) (by rw [inner_sub_left, real_inner_comm, hy₃, real_inner_comm,
      hy₁, sub_self]) (by rw [inner_sub_left, real_inner_comm, hm₃, real_inner_comm, hm₁,
      sub_self])
    set l₂ := ⟪x₂ - x₁, c⟫ / ⟪c, c⟫
    set l₃ := ⟪x₃ - x₁, c⟫ / ⟪c, c⟫
    have hl₂ : l₂ ≠ 0 := by
      intro h
      rw [h, zero_smul] at d2
      exact h12 (sub_eq_zero.1 d2).symm
    have : x₃ - x₁ = (l₃ / l₂) • (x₂ - x₁) := by
      rw [d3, d2, smul_smul, div_mul_cancel₀ _ hl₂]
    rcases eq_or_eq_of_sub_eq_smul h₁ h₂ h₃ h12 this with h | h
    · exact h13 h.symm
    · exact h23 h.symm

/-- **Gap faces avoid every vertex**: the cone over a face `{w ∈ conv S | ⟪m, w⟫ = 1}` of
`conv S` (`⟪m, ·⟫ ≤ 1` on `S`) that is not one of the `F_y` contains no `-a y + M u`. -/
theorem avoids_coneOf_normal (hS : IsStressedSet S a) (ha : a < 1 / 2) {m : Eu 3}
    (hm : ∀ x ∈ S, ⟪m, x⟫ ≤ 1) (hgap : ∀ y ∈ S, m ≠ (-a)⁻¹ • y) {u : Eu 3} (hu : u ∈ S) :
    Avoids S a u (coneOf {w | w ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪m, w⟫ = 1}) := by
  classical
  intro y hy M hM hmem
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  obtain ⟨hyS, hyu, huy⟩ := mem_tightNbrs.1 hy
  obtain ⟨t, ht, g, ⟨hgS, hmg⟩, hz⟩ := hmem
  have hyg : -a ≤ ⟪y, g⟫ := convexHull_subset_polarBody hunit hpair (by linarith) hgS y hyS
  have hyy := inner_self_eq_one_of_mem hunit hyS
  have huy' : ⟪y, u⟫ = -a := by rw [real_inner_comm]; exact huy
  have e1 : ⟪y, (-a) • y + M • u⟫ = -a - M * a := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hyy, huy']; ring
  rw [hz, inner_smul_right] at e1
  have ht1 : 1 + M ≤ t := by nlinarith
  have hcy : (-a) • y ∈ tightFace S a y := hS.neg_smul_mem_tightFace hyS
  have hmc : ⟪m, (-a) • y⟫ ≤ 1 :=
    inner_le_of_mem_convexHull hm (tightFace_subset_convexHull hcy)
  have e2 : ⟪m, (-a) • y + M • u⟫ = t := by rw [hz, inner_smul_right, hmg, mul_one]
  rw [inner_add_right, inner_smul_right (x := m) (r := M)] at e2
  have hmu := hm u hu
  have hmc1 : ⟪m, (-a) • y⟫ = 1 := by nlinarith
  -- `-a y` lies in the hull of the tight neighbours of `y` on the plane `⟪m, ·⟫ = 1`
  have hset := convexHull_inter_plane (T := tightNbrs S a y) (n := -m) (c := -1) fun x hx => by
    rw [inner_neg_left]; linarith [hm x (mem_tightNbrs.1 hx).1]
  have hin : (-a) • y ∈ convexHull ℝ (((tightNbrs S a y).filter fun x => ⟪-m, x⟫ = -1 :
      Finset (Eu 3)) : Set (Eu 3)) := by
    rw [← hset]; exact ⟨hcy, by rw [inner_neg_left, hmc1]⟩
  have h3 := three_le_card_of_mem_convexHull hS ha hyS (filter_subset _ _) hin
  obtain ⟨x₁, x₂, x₃, h1, h2, h3', h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h3
  have hx (x : Eu 3) (hx : x ∈ (tightNbrs S a y).filter fun x => ⟪-m, x⟫ = -1) :
      ‖x‖ = 1 ∧ ⟪m, x⟫ = 1 ∧ ⟪y, x⟫ = -a := by
    obtain ⟨hxt, hxm⟩ := mem_filter.1 hx
    obtain ⟨hxS, -, hyx⟩ := mem_tightNbrs.1 hxt
    rw [inner_neg_left, neg_inj] at hxm
    exact ⟨hunit x hxS, hxm, hyx⟩
  obtain ⟨n1, m1, y1⟩ := hx x₁ h1
  obtain ⟨n2, m2, y2⟩ := hx x₂ h2
  obtain ⟨n3, m3, y3⟩ := hx x₃ h3'
  have hy0 : y ≠ 0 := fun h => by rw [h, inner_zero_left] at hyy; exact zero_ne_one hyy
  exact hgap y hyS (eq_of_three_on_planes ha0.ne' hy0 n1 n2 n3 h12 h13 h23 m1 m2 m3 y1 y2 y3)

/-! ## Cosectors -/

theorem split_aux {p x y' w s : Eu 3} {κs α β κw γ δ : ℝ} (es : s = κs • p + α • x + β • y')
    (ew : w = κw • p + γ • x + δ • y') (hγ : γ ≠ 0) :
    s = (κs - α * κw / γ) • p + (β - α * δ / γ) • y' + (α / γ) • w := by
  rw [es, ew]
  match_scalars <;> field_simp <;> ring

/-- Splitting a cone at `p` when the middle generator is not inside the outer angle. -/
theorem cone_split_of_nonpos {p x y' w s : Eu 3} (h1 : 0 < det3 p x y') (h2 : 0 < det3 p y' w)
    (h3 : det3 p x w ≤ 0) (hs : 0 < det3 p x s) :
    (∃ κ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ s = κ • p + l • x + m • y') ∨
      (∃ κ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ s = κ • p + l • y' + m • w) := by
  have es := eq_cramer h1.ne' s
  have ew := eq_cramer h1.ne' w
  have hβ : 0 < det3 p x s / det3 p x y' := div_pos hs h1
  rcases le_or_gt 0 (det3 p s y' / det3 p x y') with hα | hα
  · exact Or.inl ⟨_, _, _, hα, hβ.le, es⟩
  · right
    have hγ : det3 p w y' / det3 p x y' < 0 := by
      rw [det3_swap23]; exact div_neg_of_neg_of_pos (by linarith) h1
    have hδ : det3 p x w / det3 p x y' ≤ 0 := div_nonpos_of_nonpos_of_nonneg h3 h1.le
    refine ⟨_, _, _, ?_, (div_pos_of_neg_of_neg hα hγ).le, split_aux es ew hγ.ne⟩
    have : det3 p s y' / det3 p x y' * (det3 p x w / det3 p x y') /
        (det3 p w y' / det3 p x y') ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by nlinarith) hγ.le
    linarith

/-- Splitting a cone at `p` along a generator inside the outer angle. -/
theorem cone_split_of_pos {p x y' w s : Eu 3} (h1 : 0 < det3 p x y') (h2 : 0 < det3 p y' w)
    (h3 : 0 < det3 p x w) {κ l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hs : s = κ • p + l • x + m • w) :
    (∃ κ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ s = κ • p + l • x + m • y') ∨
      (∃ κ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ s = κ • p + l • y' + m • w) := by
  have ew := eq_cramer h1.ne' w
  obtain ⟨κw, hκw⟩ : ∃ r, r = det3 w x y' / det3 p x y' := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ r, r = det3 p w y' / det3 p x y' := ⟨_, rfl⟩
  obtain ⟨δ, hδ_def⟩ : ∃ r, r = det3 p x w / det3 p x y' := ⟨_, rfl⟩
  rw [← hκw, ← hγ_def, ← hδ_def] at ew
  have hγ : γ < 0 := by
    rw [hγ_def, det3_swap23]; exact div_neg_of_neg_of_pos (by linarith) h1
  have hδ : 0 < δ := by rw [hδ_def]; exact div_pos h3 h1
  have hγ0 : γ ≠ 0 := hγ.ne
  rcases le_or_gt 0 (l + m * γ) with hc | hc
  · left
    refine ⟨κ + m * κw, l + m * γ, m * δ, hc, by positivity, ?_⟩
    rw [hs, ew]
    module
  · right
    refine ⟨κ - l * κw / γ, -(l * δ) / γ, l / γ + m, ?_, ?_, ?_⟩
    · exact div_nonneg_of_nonpos (by nlinarith) hγ.le
    · have : l / γ + m = (l + m * γ) / γ := by field_simp
      rw [this]; exact (div_pos_of_neg_of_neg hc hγ).le
    · rw [hs, ew]
      match_scalars <;> field_simp <;> ring

/-- **Cosectors are smaller than `π`** (Katz, proof of Lemma 3.2). At a vertex `p`, with the
directions `c₊ = -a y₊`, `q₊`, `q₋`, `c₋ = -a y₋` in counterclockwise order (`h1`–`h3`), if no
tight neighbour of `p` other than `y₊` (resp. `y₋`) points into the cone `ℝ p + cone (c₊, q₊)`
(resp. `ℝ p + cone (q₋, c₋)`) and none points into `ℝ p + cone (q₊, q₋)`, then the whole chain
`c₊, q₊, q₋, c₋` spans an angle smaller than `π`. -/
theorem cosector (hS : IsStressedSet S a) (ha : a < 1 / 2) {p yp ym qp qm : Eu 3} (hp : p ∈ S)
    (h1 : 0 < det3 p ((-a) • yp) qp) (h2 : 0 < det3 p qp qm) (h3 : 0 < det3 p qm ((-a) • ym))
    (n1 : ∀ y ∈ tightNbrs S a p, ∀ κ l m : ℝ, 0 ≤ l → 0 ≤ m →
      -y = κ • p + l • ((-a) • yp) + m • qp → y = yp)
    (n2 : ∀ y ∈ tightNbrs S a p, ∀ κ l m : ℝ, 0 ≤ l → 0 ≤ m →
      -y = κ • p + l • qp + m • qm → False)
    (n3 : ∀ y ∈ tightNbrs S a p, ∀ κ l m : ℝ, 0 ≤ l → 0 ≤ m →
      -y = κ • p + l • qm + m • ((-a) • ym) → y = ym) :
    0 < det3 p ((-a) • yp) qm ∧ 0 < det3 p qp ((-a) • ym) ∧
      0 < det3 p ((-a) • yp) ((-a) • ym) := by
  have ha0 := hS.alpha_pos
  set cp := (-a) • yp
  set cm := (-a) • ym
  have hunit := hS.2.1
  have hpp := inner_self_eq_one_of_mem hunit hp
  -- a tight neighbour in the open half-plane `det3 p cp · > 0`
  have hyp : ∃ y ∈ tightNbrs S a p, 0 < det3 p cp (-y) := by
    set n := cross3 p cp
    have hn0 : n ≠ 0 := by
      intro h
      have : det3 p cp qp = ⟪n, qp⟫ := (inner_cross3 _ _ _).symm
      rw [h, inner_zero_left] at this; linarith
    obtain ⟨y, hy, hny⟩ := hS.exists_inner_neg ha hp hn0 (cross3_inner_left _ _)
    refine ⟨y, hy, ?_⟩
    rw [det3_neg3, ← inner_cross3]; linarith
  have hcp_neg : ∀ y, y = yp → det3 p cp (-y) = 0 := by
    intro y hy
    rw [hy, show -yp = a⁻¹ • cp by simp only [cp, smul_smul]; field_simp; simp, det3_smul3,
      det3_self23, mul_zero]
  have C1 : 0 < det3 p cp qm := by
    by_contra hC
    push Not at hC
    obtain ⟨y, hy, hdy⟩ := hyp
    rcases cone_split_of_nonpos h1 h2 hC hdy with ⟨κ, l, m, hl, hm, e⟩ | ⟨κ, l, m, hl, hm, e⟩
    · rw [hcp_neg y (n1 y hy κ l m hl hm e)] at hdy; exact lt_irrefl _ hdy
    · exact n2 y hy κ l m hl hm e
  have C2 : 0 < det3 p qp cm := by
    by_contra hC
    push Not at hC
    set n := -cross3 p cm
    have hn0 : n ≠ 0 := by
      intro h
      have : det3 p cm qm = ⟪cross3 p cm, qm⟫ := (inner_cross3 _ _ _).symm
      rw [neg_eq_zero.1 h, inner_zero_left, det3_swap23] at this; linarith
    obtain ⟨y, hy, hny⟩ := hS.exists_inner_neg ha hp hn0
      (by rw [inner_neg_left, cross3_inner_left, neg_zero])
    have hdy : 0 < det3 (-p) cm (-y) := by
      simp only [n, inner_neg_left, inner_cross3] at hny
      have : det3 (-p) cm (-y) = det3 p cm y := by simp [det3]; ring
      linarith
    have e1 : 0 < det3 (-p) cm qm := by
      have : det3 (-p) cm qm = det3 p qm cm := by simp [det3]; ring
      linarith
    have e2 : 0 < det3 (-p) qm qp := by
      have : det3 (-p) qm qp = det3 p qp qm := by simp [det3]; ring
      linarith
    have e3 : det3 (-p) cm qp ≤ 0 := by
      have : det3 (-p) cm qp = det3 p qp cm := by simp [det3]; ring
      linarith
    rcases cone_split_of_nonpos e1 e2 e3 hdy with ⟨κ, l, m, hl, hm, e⟩ | ⟨κ, l, m, hl, hm, e⟩
    · have hy' := n3 y hy (-κ) m l hm hl (by rw [e]; module)
      have : det3 (-p) cm (-y) = 0 := by
        rw [hy', show -ym = a⁻¹ • cm by simp only [cm, smul_smul]; field_simp; simp,
          det3_smul3, det3_self23, mul_zero]
      linarith
    · exact n2 y hy (-κ) m l hm hl (by rw [e]; module)
  refine ⟨C1, C2, ?_⟩
  by_contra hC
  push Not at hC
  obtain ⟨y, hy, hdy⟩ := hyp
  rcases cone_split_of_nonpos C1 h3 hC hdy with ⟨κ, l, m, hl, hm, e⟩ | ⟨κ, l, m, hl, hm, e⟩
  · rcases cone_split_of_pos h1 h2 C1 hl hm e with ⟨κ', l', m', hl', hm', e'⟩ |
      ⟨κ', l', m', hl', hm', e'⟩
    · rw [hcp_neg y (n1 y hy κ' l' m' hl' hm' e')] at hdy; exact lt_irrefl _ hdy
    · exact n2 y hy κ' l' m' hl' hm' e'
  · have hy' := n3 y hy κ l m hl hm e
    rw [hy', show -ym = a⁻¹ • cm by simp only [cm, smul_smul]; field_simp; simp,
      det3_smul3] at hdy
    have : 0 < a⁻¹ := inv_pos.2 ha0
    nlinarith

/-! ## Further cone lemmas -/

theorem IsCone3.zero_mem {K : Set (Eu 3)} (hK : IsCone3 K) {x : Eu 3} (hx : x ∈ K) : 0 ∈ K := by
  have := hK.2 x hx 0 le_rfl; rwa [zero_smul] at this

theorem IsCone3.sum_mem {K : Set (Eu 3)} (hK : IsCone3 K) (h0 : (0 : Eu 3) ∈ K) {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) (x : ι → Eu 3) (h : ∀ i ∈ s, 0 ≤ f i ∧ x i ∈ K) :
    ∑ i ∈ s, f i • x i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert j s hj ih =>
    rw [sum_insert hj]
    have hj' := h j (mem_insert_self j s)
    exact hK.add_mem (hK.2 _ hj'.2 _ hj'.1) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- **No line in the sector at a vertex** (Katz, Remark 3.1): a convex cone `K ∋ u` that avoids
`u` contains no `k₁, k₂` with `k₁ + k₂ ∈ ℝ u` unless `K ⊆ span {u, k₁}`. -/
theorem no_line (hS : IsStressedSet S a) {K : Set (Eu 3)} (hK : IsCone3 K) {u k₁ k₂ k₃ : Eu 3}
    (hu : u ∈ S) (huK : u ∈ K) (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (hk₃ : k₃ ∈ K) {κ : ℝ}
    (e : k₁ + k₂ = κ • u) (h3 : det3 u k₁ k₃ ≠ 0) (hAv : Avoids S a u K) : False := by
  have ha0 := hS.alpha_pos
  -- orient so that `det3 u k₁ k₃ > 0`
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ 0 < σ * det3 u k₁ k₃ := by
    rcases lt_or_gt_of_ne h3 with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, one_ne_zero, by linarith⟩
  set n := σ • cross3 u k₁
  have hnu : ⟪n, u⟫ = 0 := by rw [inner_smul_left, cross3_inner_left]; simp
  obtain ⟨y, hy, hny⟩ := hS.exists_inner_nonpos hu hnu
  have ey := eq_cramer h3 (-y)
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = det3 (-y) k₁ k₃ / det3 u k₁ k₃ := ⟨_, rfl⟩
  rw [← hc₀] at ey
  set μ := det3 u k₁ (-y) / det3 u k₁ k₃
  have hμ : 0 ≤ μ := by
    have : σ * det3 u k₁ (-y) ≥ 0 := by
      have e1 : ⟪n, -y⟫ = σ * det3 u k₁ (-y) := by rw [inner_smul_left, inner_cross3]; simp
      rw [inner_neg_right] at e1; linarith
    have : μ = (σ * det3 u k₁ (-y)) / (σ * det3 u k₁ k₃) := by
      simp only [μ]; field_simp
    rw [this]; exact div_nonneg (by linarith) hσ'.le
  set l := det3 u (-y) k₃ / det3 u k₁ k₃
  rcases le_or_gt 0 l with hl | hl
  · obtain ⟨M, hM, hmem⟩ := lift_mem_avoid hK huK (hK.comb_mem hk₁ hk₃ hl hμ) ha0
      (by rw [ey, add_assoc])
    exact hAv y hy M hM hmem
  · have e2 : -y = (c₀ + l * κ) • u + ((-l) • k₂ + μ • k₃) := by
      have h0 : l • (k₁ + k₂ - κ • u) = 0 := by rw [e, sub_self, smul_zero]
      rw [ey, ← sub_eq_zero, ← h0]; module
    obtain ⟨M, hM, hmem⟩ := lift_mem_avoid hK huK (hK.comb_mem hk₂ hk₃ (by linarith) hμ) ha0 e2
    exact hAv y hy M hM hmem

/-- For finitely many conditions each holding for all small `ε > 0`, some `ε > 0` satisfies all
of them. -/
theorem exists_pos_forall_finset {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → P i ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ i ∈ s, P i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨ε₂, hε₂, h₂⟩ := h j (mem_insert_self j s)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hlt i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact h₂ ε hε (lt_of_lt_of_le hlt (min_le_right _ _))
    · exact h₁ ε hε (lt_of_lt_of_le hlt (min_le_left _ _)) i hi

/-- **Local-to-global support**: a convex cone `K ∋ p` covered by finitely many sets `X i` lies in
the half-space `det3 p w · ≥ 0` if every `X i` containing `p` does, and every `X i` not
containing `p` stays away from `p` along every ray. -/
theorem subset_of_local {K : Set (Eu 3)} (hK : IsCone3 K) {p w : Eu 3} (hp : p ∈ K)
    {ι : Type*} (s : Finset ι) (X : ι → Set (Eu 3)) (hcov : K ⊆ ⋃ i ∈ s, X i)
    (hloc : ∀ i ∈ s, p ∈ X i → ∀ x ∈ X i, 0 ≤ det3 p w x)
    (hfar : ∀ i ∈ s, p ∉ X i → ∀ z, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → p + ε • z ∉ X i)
    {z : Eu 3} (hz : z ∈ K) : 0 ≤ det3 p w z := by
  classical
  obtain ⟨ε₀, hε₀, hε⟩ := exists_pos_forall_finset (s.filter fun i => p ∉ X i)
    (fun i ε => p + ε • z ∉ X i) fun i hi => hfar i (mem_filter.1 hi).1 (mem_filter.1 hi).2 z
  have hmem : p + (ε₀ / 2) • z ∈ K := hK.add_mem hp (hK.2 z hz _ (by positivity))
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hcov hmem)
  by_cases hpi : p ∈ X i
  · have := hloc i hi hpi _ hx
    rw [det3_add3, det3_self13, det3_smul3, zero_add] at this
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos (half_pos hε₀) (neg_pos.2 hneg)]
  · exact absurd hx (hε _ (by positivity) (by linarith) i (mem_filter.2 ⟨hi, hpi⟩))

/-- The simplicial cone spanned by three vectors. -/
def simp3 (x y w : Eu 3) : Set (Eu 3) :=
  {z | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ z = α • x + β • y + γ • w}

theorem isCone3_simp3 (x y w : Eu 3) : IsCone3 (simp3 x y w) := by
  refine ⟨fun z₁ h₁ z₂ h₂ s t hs ht _ => ?_, fun z hz t ht => ?_⟩
  · obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := h₁
    obtain ⟨α', β', γ', hα', hβ', hγ', rfl⟩ := h₂
    exact ⟨s * α + t * α', s * β + t * β', s * γ + t * γ', by positivity, by positivity,
      by positivity, by module⟩
  · obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := hz
    exact ⟨t * α, t * β, t * γ, by positivity, by positivity, by positivity, by module⟩

theorem mem_simp3_iff {x y w : Eu 3} (h : 0 < det3 x y w) (z : Eu 3) :
    z ∈ simp3 x y w ↔ 0 ≤ det3 z y w ∧ 0 ≤ det3 x z w ∧ 0 ≤ det3 x y z := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, rfl⟩
    simp only [det3_add1, det3_add2, det3_add3, det3_smul1, det3_smul2, det3_smul3,
      det3_self12, det3_self13, det3_self23]
    have hD := det3_swap12 x y w
    refine ⟨by nlinarith [hD], by nlinarith [hD], by nlinarith [hD]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, _, _, div_nonneg h1 h.le, div_nonneg h2 h.le, div_nonneg h3 h.le, eq_cramer h.ne' z⟩

/-- A point outside a simplicial cone stays outside along every ray, for small steps. -/
theorem simp3_far {x y w p : Eu 3} (h : 0 < det3 x y w) (hp : p ∉ simp3 x y w) (z : Eu 3) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → p + ε • z ∉ simp3 x y w := by
  rw [mem_simp3_iff h] at hp
  have key : ∀ f : Eu 3 → ℝ, (∀ u v : Eu 3, ∀ r : ℝ, f (u + r • v) = f u + r * f v) →
      f p < 0 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → f (p + ε • z) < 0 := by
    intro f hf hfp
    refine ⟨-f p / (|f z| + 1), div_pos (by linarith) (by positivity), fun ε hε hlt => ?_⟩
    rw [hf]
    have : ε * (|f z| + 1) < -f p := by rwa [lt_div_iff₀ (by positivity)] at hlt
    nlinarith [le_abs_self (f z), abs_nonneg (f z)]
  by_cases h1 : 0 ≤ det3 p y w
  · by_cases h2 : 0 ≤ det3 x p w
    · have h3 : det3 x y p < 0 := by
        by_contra h3; exact hp ⟨h1, h2, not_lt.1 h3⟩
      obtain ⟨ε₀, hε₀, hε⟩ := key (fun z => det3 x y z) (fun u v r => by
        rw [det3_add3, det3_smul3]) h3
      exact ⟨ε₀, hε₀, fun ε h1 h2 hmem => absurd ((mem_simp3_iff h _).1 hmem).2.2
        (not_le.2 (hε ε h1 h2))⟩
    · obtain ⟨ε₀, hε₀, hε⟩ := key (fun z => det3 x z w) (fun u v r => by
        rw [det3_add2, det3_smul2]) (not_le.1 h2)
      exact ⟨ε₀, hε₀, fun ε h1 h2 hmem => absurd ((mem_simp3_iff h _).1 hmem).2.1
        (not_le.2 (hε ε h1 h2))⟩
  · obtain ⟨ε₀, hε₀, hε⟩ := key (fun z => det3 z y w) (fun u v r => by
      rw [det3_add1, det3_smul1]) (not_le.1 h1)
    exact ⟨ε₀, hε₀, fun ε h1 h2 hmem => absurd ((mem_simp3_iff h _).1 hmem).1
      (not_le.2 (hε ε h1 h2))⟩

/-- `-a y` lies in the cone over `F_{y'}` only for `y' = y`. -/
theorem eq_of_neg_smul_mem_coneOf (hS : IsStressedSet S a) {y y' : Eu 3} (hy : y ∈ S)
    (hy' : y' ∈ S) (h : (-a) • y ∈ coneOf (tightFace S a y')) : y' = y := by
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  obtain ⟨t, ht, f, hf, hz⟩ := h
  have hyf : -a ≤ ⟪y, f⟫ := convexHull_subset_polarBody hunit hpair (by linarith)
    (tightFace_subset_convexHull hf) y hy
  have hy'f : ⟪y', f⟫ = -a := inner_eq_of_mem_tightFace hf
  have hyy := inner_self_eq_one_of_mem hunit hy
  have e1 : ⟪y, (-a) • y⟫ = -a := by rw [inner_smul_right, hyy, mul_one]
  have e2 : ⟪y', (-a) • y⟫ = -a * t := by rw [hz, inner_smul_right, hy'f]; ring
  rw [hz, inner_smul_right] at e1
  have ht1 : 1 ≤ t := by nlinarith
  rw [inner_smul_right] at e2
  have hy'y : ⟪y', y⟫ ≤ 1 := by
    have := real_inner_le_norm y' y
    rw [hunit y' hy', hunit y hy] at this; linarith
  have h1 : ⟪y', y⟫ = 1 := by nlinarith
  have h1' : ⟪y, y'⟫ = 1 := by rw [real_inner_comm]; exact h1
  have hy'y' := inner_self_eq_one_of_mem hunit hy'
  have : ‖y' - y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, hy'y', hyy, h1, h1']; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

end SphericalRips
