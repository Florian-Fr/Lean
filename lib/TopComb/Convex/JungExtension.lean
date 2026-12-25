module

public import TopComb.Convex.JungGram
public import TopComb.Riemannian.Jung.Euclidean
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Dekster's extension of Jung's theorem

Let `S` be a compact set in a Euclidean space of dimension `n` with circumradius one and diameter
`D`. Jung's theorem states `D ≥ dₙ = √((2n + 2)/n)`, with equality for the regular simplex. For
`D < dₙ₋₁` the set `S` still contains the vertices of an `n`-simplex that is inscribed in the unit
sphere around the circumcenter and has the circumcenter in its interior, and its edge lengths are at
least `λₙ(D)`, a function with `λₙ(dₙ) = dₙ` (B. V. Dekster, *An extension of Jung's theorem*,
Israel J. Math. 50 (1985), 169–180, Theorem 1.2, for compact sets, in the form of Theorem 1 of *The
Jung theorem for spherical and hyperbolic spaces*, Acta Math. Hungar. 67 (1995), 315–331).

The function `λₙ` is `TopComb.Jung.shortEdge`. The condition `D < dₙ₋₁ = √(2n/(n - 1))` is written
`(n - 1) D² < 2n`, which includes `n = 1`, where it holds for every `D`.

## Main results

* `TopComb.Jung.exists_simplex_of_diam_lt`: the simplex, for a set of arbitrary circumradius.
* `TopComb.Jung.exists_simplex_edge_eq_shortEdge`: the bounds `λₙ(D)` and `D` for the edges are
  attained: some `n`-simplex of circumradius one and diameter `D` has one edge of length `λₙ(D)`
  and all others of length `D`.
* `TopComb.Jung.shortEdge_of_mul_sq_eq`: `λₙ(dₙ) = dₙ`.
-/

@[expose] public section

open Bornology Metric Set Finset Module
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb.Jung

/-- `λₙ(dₙ) = dₙ` for the edge length `dₙ = √((2n + 2)/n)` of the regular simplex. -/
theorem shortEdge_of_mul_sq_eq {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : n * D ^ 2 = 2 * n + 2) :
    shortEdge n D = D := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (4 * n - 2 * D ^ 2 * (n - 1)) / (2 - (n - 2) * (D ^ 2 - 2)) = 1 := by
    have h1 : D ^ 2 = (2 * n + 2) / n := by rw [eq_div_iff (by linarith)]; linarith
    rw [div_eq_one_iff_eq]
    · rw [h1]; field_simp; ring
    · have hn0 : (n : ℝ) ≠ 0 := by linarith
      have h2 : 2 - ((n : ℝ) - 2) * (D ^ 2 - 2) = 4 / n := by rw [h1]; field_simp; ring
      rw [h2]
      positivity
  rw [shortEdge, h, Real.sqrt_one, mul_one]

section Euclidean

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `0` is a combination with positive coefficients of unit vectors `z i`, then every closed
ball that contains all of them has radius at least one. -/
theorem exists_one_le_dist_of_sum_eq_zero {ι : Type*} [Fintype ι] {z : ι → E} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∑ i, w i • z i = 0) (hunit : ∀ i, ‖z i‖ = 1)
    (c : E) : ∃ i, 1 ≤ dist (z i) c := by
  by_contra! h
  have h1 : ∑ i, w i * ‖z i - c‖ ^ 2 = 1 + ‖c‖ ^ 2 := by
    have h2 (i) : w i * ‖z i - c‖ ^ 2 = w i * (1 + ‖c‖ ^ 2) - 2 * ⟪w i • z i, c⟫ := by
      rw [norm_sub_sq_real, hunit, real_inner_smul_left]; ring
    simp only [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, ← Finset.mul_sum, ← sum_inner,
      hz, inner_zero_left]
    ring
  have h2 : ∑ i, w i * ‖z i - c‖ ^ 2 < ∑ i, w i := by
    have hne : ∃ i, 0 < w i := by
      by_contra! h3
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h3 i) (hw i)
      linarith
    obtain ⟨i, hi⟩ := hne
    have hlt (j) : ‖z j - c‖ ^ 2 < 1 := by
      have := h j
      rw [dist_eq_norm] at this
      nlinarith [norm_nonneg (z j - c)]
    exact Finset.sum_lt_sum (fun j _ ↦ mul_le_of_le_one_right (hw j) (hlt j).le)
      ⟨i, mem_univ i, by nlinarith [hlt i]⟩
  rw [h1, hw1] at h2
  nlinarith [sq_nonneg ‖c‖]

variable [FiniteDimensional ℝ E]

/-- The circumcenter of a compact set lies in the convex hull of the farthest points. -/
theorem mem_convexHull_of_isCircumcenter {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) {c : E}
    (hc : IsCircumcenter S c) :
    c ∈ convexHull ℝ {x ∈ S | dist x c = circumradius S} := by
  have h := zero_mem_convexHull_sub_of_isCircumcenter hS hne hc
  rw [hc] at h
  have h1 : (fun x : E ↦ x - c) = (AffineEquiv.vaddConst ℝ c).symm.toAffineMap := by
    ext x; simp
  rw [h1, ← AffineMap.image_convexHull] at h
  obtain ⟨x, hx, hx0⟩ := h
  have : x = c := by simpa [sub_eq_zero] using hx0
  rwa [this] at hx

/-- **Dekster's extension of Jung's theorem.** Let `S` be a nonempty compact set of diameter `D` in
a Euclidean space of dimension `n`, with circumradius `R > 0` and circumcenter `c`. If
`(n - 1) D² < 2n R²`, then `S` contains the vertices `z i` of an `n`-simplex with `‖z i - c‖ = R`
that has `c` in its interior, and all its edge lengths `ℓ` satisfy `R λₙ(D/R) ≤ ℓ ≤ D`
(B. V. Dekster, *An extension of Jung's theorem* (1985), Theorem 1.2, for compact sets). -/
theorem exists_simplex_of_diam_lt {n : ℕ} (hn : 1 ≤ n) (hE : finrank ℝ E = n) {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) {c : E} (hc : IsCircumcenter S c)
    (hR : 0 < circumradius S) (hD : (n - 1) * diam S ^ 2 < 2 * n * circumradius S ^ 2) :
    ∃ z : Fin (n + 1) → E, (∀ i, z i ∈ S) ∧ (∀ i, dist (z i) c = circumradius S) ∧
      AffineIndependent ℝ z ∧ c ∈ interior (convexHull ℝ (range z)) ∧
      ∀ i j, i ≠ j → circumradius S * shortEdge n (diam S / circumradius S) ≤ dist (z i) (z j) ∧
        dist (z i) (z j) ≤ diam S := by
  set R := circumradius S
  set D := diam S
  set T := {x ∈ S | dist x c = R}
  have hT : ∀ x ∈ T, ‖x - c‖ = R := fun x hx ↦ by rw [← dist_eq_norm]; exact hx.2
  let β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (R ^ 2)⁻¹ • (innerₗ E)
  have hβ (x y : E) : β x y = (R ^ 2)⁻¹ * ⟪x, y⟫ := rfl
  have hR2 : 0 < R ^ 2 := by positivity
  -- the distance of two points of the sphere of radius `R` in terms of `β`
  have hdist : ∀ x ∈ T, ∀ y ∈ T, (dist x y / R) ^ 2 = 2 - 2 * β (x - c) (y - c) := by
    intro x hx y hy
    rw [hβ, dist_eq_norm, show x - y = (x - c) - (y - c) by abel, div_pow, norm_sub_sq_real,
      hT x hx, hT y hy]
    field_simp
    ring
  have hle : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D := fun x hx y hy ↦
    dist_le_diam_of_mem hS.isBounded hx.1 hy.1
  have hD0 : 0 < D := hR.trans_le (circumradius_le_diam hS.isBounded hne)
  have hDR : (D / R) ^ 2 * R ^ 2 = D ^ 2 := by field_simp
  have hD' : (n - 1) * (D / R) ^ 2 < 2 * n := by
    rw [← hDR, ← mul_assoc] at hD
    exact lt_of_mul_lt_mul_right hD hR2.le
  obtain ⟨z, w, hzT, hai, hw, hw1, hsum, hedge⟩ := exists_simplex_of_neg_le_bilin (n := n) (β := β)
    (T := T) (p := c) (a := (D / R) ^ 2 / 2 - 1) (fun x y ↦ by rw [hβ, hβ, real_inner_comm])
    (fun ι _ z _ hai ↦ hai.card_le_finrank_succ.trans (by
      have := Submodule.finrank_le (vectorSpan ℝ (range z)); omega))
    (fun x hx ↦ by
      rw [hβ, real_inner_self_eq_norm_sq, hT x hx, inv_mul_cancel₀ hR2.ne'])
    (mem_convexHull_of_isCircumcenter hS hne hc)
    (fun x hx y hy ↦ by
      have h1 := hdist x hx y hy
      have h2 : (dist x y / R) ^ 2 ≤ (D / R) ^ 2 := by
        have := hle x hx y hy
        gcongr
      linarith)
    (by linarith)
  refine ⟨z, fun i ↦ (hzT i).1, fun i ↦ (hzT i).2, hai, ?_, fun i j hij ↦
    ⟨?_, hle _ (hzT i) _ (hzT j)⟩⟩
  · let b : AffineBasis (Fin (n + 1)) ℝ E :=
      ⟨z, hai, (hai.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by simp [hE])⟩
    change c ∈ interior (convexHull ℝ (range b))
    rw [b.interior_convexHull]
    intro i
    have h1 : c = Finset.univ.affineCombination ℝ b w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      exact hsum.symm
    rw [h1, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw1]
    exact hw i
  · rw [← le_div_iff₀' hR]
    refine shortEdge_le (by positivity) (by positivity)
      (sub_two_mul_lt_two hn (div_pos hD0 hR) hD') (hdist _ (hzT i) _ (hzT j)) ?_
    exact hedge i j hij

/-! ### Simplices with one short edge -/

/-- Vectors `z i`, `i : ι`, with a nontrivial linear relation can be mapped isometrically into any
Euclidean space of dimension `|ι| - 1`. -/
theorem exists_inner_eq_of_sum_eq_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι : Type*} [Fintype ι] {z : ι → W} {w : ι → ℝ} (hz : ∑ i, w i • z i = 0) (hw : ∃ i, w i ≠ 0)
    (hι : Fintype.card ι ≤ finrank ℝ E + 1) :
    ∃ z' : ι → E, (∀ i j, ⟪z' i, z' j⟫ = ⟪z i, z j⟫) ∧ ∑ i, w i • z' i = 0 := by
  let F := Submodule.span ℝ (range z)
  have : FiniteDimensional ℝ F := .span_of_finite ℝ (finite_range z)
  have hF : finrank ℝ F ≤ finrank ℝ E := by
    have h1 : ¬ LinearIndependent ℝ z := by
      rw [Fintype.not_linearIndependent_iff]
      exact ⟨w, hz, hw⟩
    rw [linearIndependent_iff_card_eq_finrank_span] at h1
    have h2 := finrank_range_le_card (R := ℝ) z
    have h3 : Set.finrank ℝ (range z) = finrank ℝ F := rfl
    omega
  let b := stdOrthonormalBasis ℝ F
  let b' := stdOrthonormalBasis ℝ E
  let f : F →ₗ[ℝ] E := b.toBasis.constr ℝ (b' ∘ Fin.castLE hF)
  have hf : ⇑f ∘ ⇑b.toBasis = b' ∘ Fin.castLE hF := by
    ext i
    simp [f]
  let g : F →ₗᵢ[ℝ] E := f.isometryOfOrthonormal (v := b.toBasis) (by simp)
    (by rw [hf]; exact b'.orthonormal.comp _ (Fin.castLE_injective hF))
  refine ⟨fun i ↦ g ⟨z i, Submodule.subset_span ⟨i, rfl⟩⟩, fun i j ↦ ?_, ?_⟩
  · rw [g.inner_map_map]; rfl
  · simp only [← map_smul, ← map_sum]
    rw [show ∑ i, w i • (⟨z i, Submodule.subset_span ⟨i, rfl⟩⟩ : F) = 0 from
      Subtype.ext (by simpa using hz), map_zero]

/-- **Short edges are attained** (B. V. Dekster, *An extension of Jung's theorem* (1985), Theorem
1.2: the estimates for the edges are unimprovable). For `n ≥ 2` and `D` with
`(2n + 2)/n ≤ D² < 2n/(n - 1)` a Euclidean space of dimension `n` contains `n + 1` unit vectors with
`0` in the relative interior of their convex hull, two of which have distance `λₙ(D) ≤ D`, while all
other distances are `D`. Every ball that contains them has radius at least one. -/
theorem exists_simplex_edge_eq_shortEdge {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n) {D : ℝ}
    (hD0 : 0 < D) (hD1 : 2 * n + 2 ≤ n * D ^ 2) (hD2 : (n - 1) * D ^ 2 < 2 * n) :
    ∃ (z : Fin (n + 1) → E) (w : Fin (n + 1) → ℝ), (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • z i = 0 ∧ (∀ i, ‖z i‖ = 1) ∧ shortEdge n D ≤ D ∧
      ∃ i₀ i₁, i₀ ≠ i₁ ∧ dist (z i₀) (z i₁) = shortEdge n D ∧
        ∀ i j, i ≠ j → s(i, j) ≠ s(i₀, i₁) → dist (z i) (z j) = D := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = D ^ 2 / 2 - 1 := ⟨_, rfl⟩
  have hDa : D ^ 2 = 2 + 2 * a := by rw [ha]; ring
  push_cast [hDa] at hD1 hD2
  have ha0 : 0 < a := by nlinarith
  have hma : m * a < 1 := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - (m - 1) * a := ⟨_, rfl⟩
  have hq0 : 0 < q := by linarith
  -- the coefficients of the vectors of the simplex
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ^ 2 = q / m :=
    ⟨√(q / m), by positivity, Real.sq_sqrt (by positivity)⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ ^ 2 = 1 + a := ⟨√(1 + a), Real.sq_sqrt (by linarith)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ * γ = a := ⟨a / γ, by field_simp⟩
  have hδ0 : 0 < δ := by
    by_contra h
    nlinarith
  have hδ2 : δ ^ 2 = a ^ 2 * m / q := by
    rw [eq_div_iff hq0.ne', ← hδ, mul_pow, hγ]; field_simp
  have hsE : shortEdge (m + 1) D ^ 2 = 4 * ((1 + a) * (1 - m * a) / q) := by
    have h1 : (4 * ((m + 1 : ℕ) : ℝ) - 2 * D ^ 2 * ((m + 1 : ℕ) - 1)) /
        (2 - ((m + 1 : ℕ) - 2) * (D ^ 2 - 2)) = 2 * ((1 - m * a) / q) := by
      rw [hDa, div_eq_iff]
      · have h2 : (2 : ℝ) - ((m + 1 : ℕ) - 2) * (2 + 2 * a - 2) = 2 * q := by
          rw [hq]; push_cast; ring
        rw [h2]
        push_cast
        field_simp
        ring
      · push_cast; rw [hq] at hq0; nlinarith
    rw [shortEdge, h1, mul_pow, Real.sq_sqrt
      (mul_nonneg zero_le_two (div_nonneg (by linarith) hq0.le)), hDa]
    ring
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = shortEdge (m + 1) D / 2 := ⟨_, rfl⟩
  have hα2 : α ^ 2 = (1 + a) * (1 - m * a) / q := by rw [hα, div_pow, hsE]; ring
  have hαδ : α ^ 2 + δ ^ 2 = 1 := by
    rw [hα2, hδ2, ← add_div, div_eq_one_iff_eq hq0.ne', hq]; ring
  have hsE0 : 0 ≤ shortEdge (m + 1) D := mul_nonneg hD0.le (Real.sqrt_nonneg _)
  -- the vectors in the coordinate space
  let e : Fin 2 ⊕ Fin m → EuclideanSpace ℝ (Fin 2 ⊕ Fin m) := fun i ↦ EuclideanSpace.single i 1
  have he (i j) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
    simp [e, EuclideanSpace.inner_single_left]
  let u := (m : ℝ)⁻¹ • ∑ k : Fin m, e (.inr k)
  have heu (i : Fin 2) : ⟪e (.inl i), u⟫ = 0 := by
    simp [u, real_inner_smul_right, inner_sum, he]
  have heu' (k : Fin m) : ⟪e (.inr k), u⟫ = (m : ℝ)⁻¹ := by
    simp [u, real_inner_smul_right, inner_sum, he]
  have huu : ⟪u, u⟫ = (m : ℝ)⁻¹ := by
    conv_lhs => rw [show u = (m : ℝ)⁻¹ • ∑ k : Fin m, e (.inr k) from rfl]
    rw [real_inner_smul_left, sum_inner]
    change (m : ℝ)⁻¹ * ∑ k : Fin m, ⟪e (.inr k), u⟫ = _
    simp only [heu', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  let v : Fin 2 ⊕ Fin m → EuclideanSpace ℝ (Fin 2 ⊕ Fin m) := Sum.elim
    (fun i ↦ (if i = 0 then α else -α) • e (.inl 0) + δ • e (.inl 1))
    (fun k ↦ ρ • (e (.inr k) - u) - γ • e (.inl 1))
  have h01 : (⟪e (.inl 0), e (.inl 1)⟫ : ℝ) = 0 := by simp [he]
  have h10 : (⟪e (.inl 1), e (.inl 0)⟫ : ℝ) = 0 := by simp [he]
  have hs (i : Fin 2) (k : Fin m) : ⟪e (.inl i), e (.inr k) - u⟫ = 0 := by
    rw [inner_sub_right, heu, he]; simp
  have hvll (i j : Fin 2) : ⟪v (.inl i), v (.inl j)⟫ =
      (if i = 0 then α else -α) * (if j = 0 then α else -α) + δ ^ 2 := by
    simp only [v, Sum.elim_inl, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h01, h10]
    simp only [he, ite_true]
    ring
  have hvlr (i : Fin 2) (k : Fin m) : ⟪v (.inl i), v (.inr k)⟫ = -a := by
    simp only [v, Sum.elim_inl, Sum.elim_inr, inner_add_left, inner_sub_right (𝕜 := ℝ) _ (ρ • _),
      real_inner_smul_left, real_inner_smul_right, h01, hs]
    simp only [he, ite_true, ← hδ]
    ring
  have hvrr (k l : Fin m) : ⟪v (.inr k), v (.inr l)⟫ = if k = l then 1 else -a := by
    have h1 : ⟪e (.inr k) - u, e (.inr l) - u⟫ = (if k = l then 1 else 0) - (m : ℝ)⁻¹ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, heu', huu, he, real_inner_comm, heu']
      simp
    simp only [v, Sum.elim_inr, inner_sub_left (𝕜 := ℝ) (ρ • _), inner_sub_right (𝕜 := ℝ) _ (ρ • _),
      real_inner_smul_left, real_inner_smul_right, h1, hs, real_inner_comm (e (.inl 1)) (_ - u)]
    simp only [he, ite_true]
    have h2 : ρ * ρ = 1 + a := by rw [← hρ]; ring
    have h3 : γ * γ = q / m := by rw [← hγ]; ring
    have h4 : q / m = (1 + a) * (m : ℝ)⁻¹ - a := by rw [hq]; field_simp; ring
    split_ifs
    · linear_combination (1 - (m : ℝ)⁻¹) * h2 + h3 + h4
    · linear_combination (-(m : ℝ)⁻¹) * h2 + h3 + h4
  have hvv (i) : ⟪v i, v i⟫ = 1 := by
    rcases i with i | k
    · rw [hvll]; split_ifs <;> nlinarith
    · rw [hvrr, ite_eq_left rfl]
  -- the coefficients of `0`
  let w : Fin 2 ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ γ / (2 * (γ + δ))) (fun _ ↦ δ / (m * (γ + δ)))
  have hw (i) : 0 < w i := by rcases i with i | k <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;>
    positivity
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hwv : ∑ i, w i • v i = 0 := by
    have h1 : ∑ k : Fin m, (e (.inr k) - u) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, sub_eq_zero,
        ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [u, smul_smul, mul_inv_cancel₀ hm0, one_smul]
    simp only [w, v, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.smul_sum,
      Finset.sum_sub_distrib, h1, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_zero, smul_smul]
    simp only [ite_true, Fin.isValue, one_ne_zero, ite_false]
    have h2 : γ / (2 * (γ + δ)) * 2 * δ - δ / (m * (γ + δ)) * (m * γ) = 0 := by field_simp; ring
    rw [show (γ / (2 * (γ + δ))) • (α • e (.inl 0) + δ • e (.inl 1) + (-α • e (.inl 0) +
        δ • e (.inl 1))) + (δ / (m * (γ + δ))) • (0 - (γ * m) • e (.inl 1)) =
        (γ / (2 * (γ + δ)) * 2 * δ - δ / (m * (γ + δ)) * (m * γ)) • e (.inl 1) by
          module, h2,
      zero_smul]
  obtain ⟨z, hz, hzw⟩ := exists_inner_eq_of_sum_eq_zero (E := E) hwv ⟨.inl 0, (hw _).ne'⟩
    (by simp [hE]; omega)
  have hzn (i) : ‖z i‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hz, hvv, one_pow]
  have hzd (i j) : dist (z i) (z j) ^ 2 = 2 - 2 * ⟪v i, v j⟫ := by
    rw [dist_eq_norm, norm_sub_sq_real, hzn, hzn, hz]; ring
  have hdist {i j} (h : ⟪v i, v j⟫ = -a) : dist (z i) (z j) = D := by
    rw [← sq_eq_sq₀ dist_nonneg hD0.le, hzd, h, hDa]; ring
  have hdist' {i j : Fin 2} (h : i ≠ j) : dist (z (.inl i)) (z (.inl j)) = shortEdge (m + 1) D := by
    rw [← sq_eq_sq₀ dist_nonneg hsE0, hzd, hvll, hsE, ← hα2]
    have : (if i = 0 then α else -α) * (if j = 0 then α else -α) = -α ^ 2 := by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
      · exact absurd rfl h
      · simp [sq]
      · simp [sq]
      · exact absurd rfl h
    rw [this]; linarith
  let ε : Fin (m + 1 + 1) ≃ Fin 2 ⊕ Fin m := (finCongr (by omega)).trans finSumFinEquiv.symm
  refine ⟨z ∘ ε, w ∘ ε, fun i ↦ hw _, (Equiv.sum_comp ε w).trans hw1,
    (Equiv.sum_comp ε fun i ↦ w i • z i).trans hzw, fun i ↦ hzn _, ?_, ε.symm (.inl 0),
    ε.symm (.inl 1), by simp, by simpa using hdist' (by decide), fun i j hij hne ↦ ?_⟩
  · rw [← sq_le_sq₀ hsE0 hD0.le, hsE, hDa, ← mul_div_assoc, div_le_iff₀ hq0, hq]
    nlinarith
  · have hij' : ε i ≠ ε j := ε.injective.ne hij
    change dist (z (ε i)) (z (ε j)) = D
    rcases hi : ε i with i' | k <;> rcases hj : ε j with j' | l
    · refine absurd ?_ hne
      rw [← ε.symm_apply_apply i, ← ε.symm_apply_apply j, hi, hj]
      rw [hi, hj] at hij'
      rcases Fin.exists_fin_two.1 ⟨i', rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨j', rfl⟩ with rfl | rfl
      · exact absurd rfl hij'
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hij'
    · exact hdist (hvlr _ _)
    · rw [dist_comm]; exact hdist (hvlr _ _)
    · refine hdist ?_
      rw [hvrr, ite_eq_right]
      rintro rfl
      exact hij' (hi.trans hj.symm)

/-- **Dekster's bounds are sharp** (B. V. Dekster, *An extension of Jung's theorem* (1985), Theorem
1.2). For `n ≥ 2` and `D` with `(2n + 2)/n ≤ D² < 2n/(n - 1)` a Euclidean space of dimension `n`
contains `n + 1` points on the unit sphere of circumradius one and diameter `D`, two of which have
distance `λₙ(D)`. -/
theorem exists_circumradius_eq_one_diam_eq {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n) {D : ℝ}
    (hD0 : 0 < D) (hD1 : 2 * n + 2 ≤ n * D ^ 2) (hD2 : (n - 1) * D ^ 2 < 2 * n) :
    ∃ z : Fin (n + 1) → E, (∀ i, ‖z i‖ = 1) ∧ circumradius (range z) = 1 ∧ diam (range z) = D ∧
      ∃ i₀ i₁, i₀ ≠ i₁ ∧ dist (z i₀) (z i₁) = shortEdge n D := by
  obtain ⟨z, w, hw, hw1, hsum, hunit, hle, i₀, i₁, h01, hd, hother⟩ :=
    exists_simplex_edge_eq_shortEdge hn hE hD0 hD1 hD2
  have hfin : (range z).Finite := finite_range z
  refine ⟨z, hunit, le_antisymm ?_ ?_, le_antisymm ?_ ?_, i₀, i₁, h01, hd⟩
  · refine (circumradius_le_radiusAt _ 0).trans (radiusAt_le zero_le_one ?_)
    rintro _ ⟨i, rfl⟩
    rw [dist_zero_right, hunit]
  · refine le_ciInf fun c ↦ ?_
    obtain ⟨i, hi⟩ := exists_one_le_dist_of_sum_eq_zero (fun i ↦ (hw i).le) hw1 hsum hunit c
    exact hi.trans (dist_le_radiusAt hfin.isBounded ⟨i, rfl⟩ c)
  · refine diam_le_of_forall_dist_le hD0.le ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · rw [hij, dist_self]; exact hD0.le
    by_cases hs : s(i, j) = s(i₀, i₁)
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd.trans_le hle
      · exact (dist_comm _ _).trans_le (hd.trans_le hle)
    · exact (hother i j hij hs).le
  · obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k ∉ ({i₀, i₁} : Finset (Fin (n + 1))) := by
      by_contra! h
      have h1 := Finset.card_le_card fun k (_ : k ∈ Finset.univ) ↦ h k
      have h2 := Finset.card_le_two (a := i₀) (b := i₁)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [← hother k i₀ hk.1 fun h ↦ ?_]
    · exact dist_le_diam_of_mem hfin.isBounded ⟨k, rfl⟩ ⟨i₀, rfl⟩
    · rcases Sym2.eq_iff.1 h with h | h
      · exact hk.1 h.1
      · exact hk.2 h.1

end Euclidean

end TopComb.Jung
