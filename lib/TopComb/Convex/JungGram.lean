module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Balanced points on a sphere: Gram matrices, short edges and a compactness lemma

Let `S` be a compact set in Euclidean, spherical or hyperbolic space of dimension `n` and `B` a
smallest ball that contains `S`. The directions from the center of `B` to the points of `S` on the
boundary of `B` have the origin in their convex hull. This file contains the parts of the proofs of
Jung's theorem and its extension by B. V. Dekster (*An extension of Jung's theorem*, Israel J. Math.
50 (1985), and *The Jung theorem for spherical and hyperbolic spaces*, Acta Math. Hungar. 67 (1995))
that are the same in the three geometries. They concern a symmetric bilinear form `β`, a set `T`
with `β(x - p, x - p) = 1` for `x ∈ T`, and a point `p` of the convex hull of `T`, where affinely
independent subsets of `T` have at most `n + 1` points.

## Main results

* `TopComb.Jung.exists_bilin_le_neg_one_div`: two points of `T` satisfy
  `β(x - p, y - p) ≤ -1/n`.
* `TopComb.Jung.exists_simplex_of_neg_le_bilin`: if `β(x - p, y - p) ≥ -a` on `T` with
  `(n - 1) a < 1`, then `p` is a combination with positive coefficients of `n + 1` affinely
  independent points `z i` of `T`, and
  `(1 + β(z i - p, z j - p)) (1 - (n - 2) a) ≤ 2 (n - 1) a²` for `i ≠ j`.
* `TopComb.Jung.shortEdge`: Dekster's function `λₙ(D)`, the bound for the shortest edge that the
  last inequality gives (`TopComb.Jung.shortEdge_le`).
* `TopComb.Jung.exists_pos_forall_lt_add_mul`: if a continuous function `f ≥ h` on a compact set
  has positive derivative `g` in some direction where `f = h`, then a small step in this direction
  increases `f` above `h`, up to a term of second order.
-/

@[expose] public section

open Set Finset Filter Module
open scoped Topology

universe u

namespace TopComb.Jung

/-! ### Gram matrices of balanced families -/

section Gram

variable {ι : Type*} [Fintype ι] {G : ι → ι → ℝ} {w : ι → ℝ} {a : ℝ}

/-- If `∑ wⱼ G i j = 0` with weights of sum one, `G i i = 1` and `G i j ≥ -a`, then
`(1 + a) wᵢ ≤ a`. -/
theorem one_add_mul_weight_le (hdiag : ∀ i, G i i = 1) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hG : ∀ i, ∑ j, w j * G i j = 0) (ha : ∀ i j, -a ≤ G i j) (i : ι) : (1 + a) * w i ≤ a := by
  classical
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ univ.erase i) ↦
    mul_le_mul_of_nonneg_left (ha i j) (hw j).le
  rw [← Finset.sum_mul] at h1
  have h2 := Finset.add_sum_erase univ (fun j ↦ w j * G i j) (mem_univ i)
  have h3 := Finset.add_sum_erase univ w (mem_univ i)
  simp only [hG, hdiag, hw1] at h2 h3
  rw [show ∑ j ∈ univ.erase i, w j = 1 - w i by linarith] at h1
  linarith

/-- If `∑ wⱼ G i j = 0` with weights of sum one, `G i i = 1` and `G i j ≥ -a`, then
`1 ≤ a (|ι| - 1)`. -/
theorem one_le_mul_card_sub_one (hdiag : ∀ i, G i i = 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hG : ∀ i, ∑ j, w j * G i j = 0) (ha : ∀ i j, -a ≤ G i j) :
    1 ≤ a * (Fintype.card ι - 1) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    one_add_mul_weight_le hdiag hw hw1 hG ha i
  rw [← Finset.mul_sum, hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- For a balanced family of `n + 1` vectors with `G i i = 1`, `G i j ≥ -a` and `(n - 2) a ≤ 1`
every entry satisfies `(1 + G i j) (1 - (n - 2) a) ≤ 2 (n - 1) a²`, `i ≠ j`. -/
theorem one_add_mul_le_of_neg_le {n : ℕ} (hcard : Fintype.card ι = n + 1)
    (hdiag : ∀ i, G i i = 1) (hsymm : ∀ i j, G i j = G j i) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hG : ∀ i, ∑ j, w j * G i j = 0) (ha : ∀ i j, -a ≤ G i j) (ha0 : 0 < a)
    {i j : ι} (hij : i ≠ j) :
    (1 + G i j) * (1 - (n - 2) * a) ≤ 2 * (n - 1) * a ^ 2 := by
  classical
  have hji : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have hij' : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ i⟩
  set r := ∑ k ∈ (univ.erase i).erase j, w k with hr
  have hr' : ∑ k ∈ (univ.erase j).erase i, w k = r := by rw [Finset.erase_right_comm]
  have hs : w i + (w j + r) = 1 := by
    rw [← hw1, ← Finset.add_sum_erase univ w (mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) w hji]
  have hi : w i + w j * G i j ≤ a * r := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ (univ.erase i).erase j) ↦
      mul_le_mul_of_nonneg_left (ha i k) (hw k).le
    rw [← Finset.sum_mul, ← hr] at h1
    have h2 := hG i
    rw [← Finset.add_sum_erase univ _ (mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _ hji, hdiag] at h2
    linarith
  have hj : w j + w i * G i j ≤ a * r := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ (univ.erase j).erase i) ↦
      mul_le_mul_of_nonneg_left (ha j k) (hw k).le
    rw [← Finset.sum_mul, hr'] at h1
    have h2 := hG j
    rw [← Finset.add_sum_erase univ _ (mem_univ j),
      ← Finset.add_sum_erase (univ.erase j) _ hij', hdiag, hsymm j i] at h2
    linarith
  have hrle : (1 + a) * r ≤ (n - 1) * a := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ (univ.erase i).erase j) ↦
      one_add_mul_weight_le hdiag hw hw1 hG ha k
    rw [← Finset.mul_sum, ← hr, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (((univ.erase i).erase j).card : ℝ) = n - 1 := by
      have h3 : ((univ.erase i).erase j).card + 1 = n := by
        rw [Finset.card_erase_add_one hji, Finset.card_erase_of_mem (mem_univ i), card_univ, hcard,
          Nat.add_sub_cancel]
      rw [← h3]; push_cast; ring
    rwa [h2] at h1
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun k _ ↦ (hw k).le
  have hn1 : 0 ≤ (n - 1 : ℝ) * a := (mul_nonneg (by linarith) hr0).trans hrle
  rcases le_or_gt (1 + G i j) 0 with h | h
  · rcases le_or_gt 0 (1 - (n - 2) * a) with hq | hq
    · nlinarith [mul_nonneg hn1 ha0.le]
    · -- here `(1 + a) (wᵢ + wⱼ) ≥ 1 - (n - 2) a` and `1 + G i j ≥ 1 - a`
      nlinarith [ha i j, mul_nonneg hn1 ha0.le]
  · have h1 : 1 - (n - 2) * a ≤ (1 + a) * (w i + w j) := by nlinarith
    have h2 : (1 + G i j) * (w i + w j) ≤ 2 * a * r := by nlinarith
    calc (1 + G i j) * (1 - (n - 2) * a) ≤ (1 + G i j) * ((1 + a) * (w i + w j)) :=
          mul_le_mul_of_nonneg_left h1 h.le
      _ = (1 + a) * ((1 + G i j) * (w i + w j)) := by ring
      _ ≤ (1 + a) * (2 * a * r) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 2 * a * ((1 + a) * r) := by ring
      _ ≤ 2 * a * ((n - 1) * a) := mul_le_mul_of_nonneg_left hrle (by linarith)
      _ = _ := by ring

end Gram

/-! ### Balanced sets of points -/

section Bilinear

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {T : Set V} {p : V}
  {n : ℕ}

/-- If `p = ∑ wⱼ zⱼ` with weights of sum one, then `∑ wⱼ β(x, zⱼ - p) = 0`. -/
theorem sum_mul_bilin_sub_eq_zero {ι : Type*} [Fintype ι] {z : ι → V} {w : ι → ℝ}
    (hw1 : ∑ i, w i = 1) (hp : ∑ i, w i • z i = p) (x : V) :
    ∑ j, w j * β x (z j - p) = 0 := by
  have h : ∑ j, w j • (z j - p) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hp, ← Finset.sum_smul, hw1, one_smul, sub_self]
  simpa [map_sum] using congrArg (β x) h

/-- Let `T` be a set with `β(x - p, x - p) = 1` on `T` whose affinely independent subsets have at
most `n + 1` points, `n ≥ 1`. If `p` lies in the convex hull of `T`, then two points of `T` satisfy
`β(x - p, y - p) ≤ -1/n`. -/
theorem exists_bilin_le_neg_one_div (hn : 1 ≤ n)
    (hdim : ∀ (ι : Type u) [Fintype ι] (z : ι → V), (∀ i, z i ∈ T) → AffineIndependent ℝ z →
      Fintype.card ι ≤ n + 1)
    (hunit : ∀ x ∈ T, β (x - p) (x - p) = 1) (hp : p ∈ convexHull ℝ T) :
    ∃ x ∈ T, ∃ y ∈ T, β (x - p) (y - p) ≤ -1 / n := by
  obtain ⟨ι, _, z, w, hzT, hai, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hz (i : ι) : z i ∈ T := hzT (mem_range_self i)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  have hcard : Fintype.card ι ≤ n + 1 := hdim ι z hz hai
  obtain ⟨⟨i, j⟩, hmin⟩ := Finite.exists_min fun q : ι × ι ↦ β (z q.1 - p) (z q.2 - p)
  refine ⟨z i, hz i, z j, hz j, ?_⟩
  have h := one_le_mul_card_sub_one (G := fun i j ↦ β (z i - p) (z j - p))
    (a := -β (z i - p) (z j - p)) (fun i ↦ hunit _ (hz i)) hw hw1
    (fun i ↦ sum_mul_bilin_sub_eq_zero hw1 hsum _) (fun k l ↦ by simpa using hmin (k, l))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (Fintype.card ι : ℝ) ≤ n + 1 := by exact_mod_cast hcard
  have hc1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [le_div_iff₀ (by linarith)]
  have hb : 0 < -β (z i - p) (z j - p) := by
    by_contra h0
    nlinarith
  nlinarith

/-- Let `T` be a set with `β(x - p, x - p) = 1` and `β(x - p, y - p) ≥ -a` on `T` whose affinely
independent subsets have at most `n + 1` points, where `(n - 1) a < 1`. If `p` lies in the convex
hull of `T`, then `p` is a combination with positive coefficients of `n + 1` affinely independent
points of `T`, and any two of them satisfy
`(1 + β(z i - p, z j - p)) (1 - (n - 2) a) ≤ 2 (n - 1) a²`. -/
theorem exists_simplex_of_neg_le_bilin (hsymm : ∀ x y, β x y = β y x)
    (hdim : ∀ (ι : Type u) [Fintype ι] (z : ι → V), (∀ i, z i ∈ T) → AffineIndependent ℝ z →
      Fintype.card ι ≤ n + 1)
    (hunit : ∀ x ∈ T, β (x - p) (x - p) = 1) (hp : p ∈ convexHull ℝ T) {a : ℝ}
    (ha : ∀ x ∈ T, ∀ y ∈ T, -a ≤ β (x - p) (y - p)) (hna : (n - 1) * a < 1) :
    ∃ (z : Fin (n + 1) → V) (w : Fin (n + 1) → ℝ), (∀ i, z i ∈ T) ∧ AffineIndependent ℝ z ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = p ∧
      ∀ i j, i ≠ j →
        (1 + β (z i - p) (z j - p)) * (1 - (n - 2) * a) ≤ 2 * (n - 1) * a ^ 2 := by
  obtain ⟨ι, _, z, w, hzT, hai, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hz (i : ι) : z i ∈ T := hzT (mem_range_self i)
  have hcard : Fintype.card ι ≤ n + 1 := hdim ι z hz hai
  have h1 := one_le_mul_card_sub_one (G := fun i j ↦ β (z i - p) (z j - p))
    (fun i ↦ hunit _ (hz i)) hw hw1 (fun i ↦ sum_mul_bilin_sub_eq_zero hw1 hsum _)
    fun k l ↦ ha _ (hz k) _ (hz l)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  have hc1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have ha0 : 0 < a := by
    by_contra h
    nlinarith
  have hcard' : Fintype.card ι = n + 1 := by
    refine hcard.antisymm (Nat.succ_le_of_lt ?_)
    by_contra h
    have h2 : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast not_lt.1 h
    nlinarith
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard').symm
  refine ⟨z ∘ e, w ∘ e, fun i ↦ hz _, hai.comp_embedding e.toEmbedding, fun i ↦ hw _, ?_, ?_,
    fun i j hij ↦ ?_⟩
  · rw [← hw1]; exact Equiv.sum_comp e w
  · rw [← hsum]; exact Equiv.sum_comp e fun i ↦ w i • z i
  · exact one_add_mul_le_of_neg_le (G := fun i j ↦ β (z i - p) (z j - p)) hcard'
      (fun i ↦ hunit _ (hz i)) (fun i j ↦ hsymm _ _) hw hw1
      (fun i ↦ sum_mul_bilin_sub_eq_zero hw1 hsum _) (fun k l ↦ ha _ (hz k) _ (hz l)) ha0
      (e.injective.ne hij)

variable [FiniteDimensional ℝ V]

/-- Affinely independent points in a hyperplane of a space of dimension `n + 1` are at most `n + 1`
points. -/
theorem card_le_of_affineIndependent_of_apply_eq (hV : finrank ℝ V = n + 1) {φ : V →ₗ[ℝ] ℝ}
    (hφ : φ ≠ 0) {h : ℝ} {ι : Type*} [Fintype ι] {z : ι → V} (hz : ∀ i, φ (z i) = h)
    (hai : AffineIndependent ℝ z) : Fintype.card ι ≤ n + 1 := by
  have hle : vectorSpan ℝ (range z) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩
    simp [hz]
  have h1 := Submodule.finrank_mono hle
  have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ℝ) (f := φ) hφ
  have h3 := hai.card_le_finrank_succ
  omega

/-- Let `z` be `n + 1` affinely independent points in a hyperplane `φ = h` of a space of dimension
`n + 1` and `p` a combination of them with positive coefficients. If a linear functional `ψ` is
nowhere larger on the `z i` than at `p`, then `ψ` vanishes on the kernel of `φ`. -/
theorem apply_eq_zero_of_forall_apply_le (hV : finrank ℝ V = n + 1) {φ ψ : V →ₗ[ℝ] ℝ}
    (hφ : φ ≠ 0) {h : ℝ} {z : Fin (n + 1) → V} {w : Fin (n + 1) → ℝ} (hz : ∀ i, φ (z i) = h)
    (hai : AffineIndependent ℝ z) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hp : ∑ i, w i • z i = p) (hψ : ∀ i, ψ (z i) ≤ ψ p) {u : V} (hu : φ u = 0) : ψ u = 0 := by
  have hψ' (i) : ψ (z i) = ψ p := by
    have h0 : ∑ i, w i * (ψ p - ψ (z i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      rw [← hp, map_sum]
      simp
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw i).le (sub_nonneg.2 (hψ i))).1 h0 i (mem_univ i)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (hw i).ne'
    · linarith
  have hle : vectorSpan ℝ (range z) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
    simp [hz]
  have hle' : vectorSpan ℝ (range z) ≤ LinearMap.ker ψ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
    simp [hψ']
  have h1 := hai.finrank_vectorSpan (n := n) (by simp)
  have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ℝ) (f := φ) hφ
  have h3 := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  exact hle' (h3 ▸ (LinearMap.mem_ker.2 hu : u ∈ LinearMap.ker φ))

end Bilinear

/-! ### Dekster's function `λₙ` -/

/-- **Dekster's function** `λₙ(D) = D √((4n - 2D²(n - 1)) / (2 - (n - 2)(D² - 2)))`
(B. V. Dekster, *An extension of Jung's theorem* (1985), Theorem 1.2; formula (1.2) of *The Jung
theorem for spherical and hyperbolic spaces* (1995)). For `D` from the edge length
`√((2n + 2)/n)` of the regular `n`-simplex in the unit sphere to `√(2n/(n - 1))` it is the least
possible edge length of an `n`-simplex in the unit sphere of edge lengths at most `D` that contains
the center. -/
noncomputable def shortEdge (n : ℕ) (D : ℝ) : ℝ :=
  D * √((4 * n - 2 * D ^ 2 * (n - 1)) / (2 - (n - 2) * (D ^ 2 - 2)))

/-- The bound for the entries of the Gram matrix in terms of edge lengths: `D² = 2 + 2a` and
`ℓ² = 2 - 2t`. -/
theorem shortEdge_le {n : ℕ} {D ℓ t : ℝ} (hD : 0 ≤ D) (hℓ : 0 ≤ ℓ)
    (hq : (n - 2) * (D ^ 2 - 2) < 2) (hℓt : ℓ ^ 2 = 2 - 2 * t)
    (h : (1 + t) * (1 - (n - 2) * (D ^ 2 / 2 - 1)) ≤ 2 * (n - 1) * (D ^ 2 / 2 - 1) ^ 2) :
    shortEdge n D ≤ ℓ := by
  rw [shortEdge, ← Real.sqrt_sq hD, ← Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD,
    Real.sqrt_le_left hℓ, mul_div_assoc', div_le_iff₀ (by linarith), hℓt]
  nlinarith

/-- The first condition of `TopComb.Jung.shortEdge_le` holds for `D² < 2n/(n - 1)`. -/
theorem sub_two_mul_lt_two {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 0 < D) (h : (n - 1) * D ^ 2 < 2 * n) :
    (n - 2) * (D ^ 2 - 2) < 2 := by
  rcases le_or_gt 2 (D ^ 2) with h2 | h2
  · nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_pos_of_pos hD]

/-! ### A step that moves a center -/

/-- Let `f` and `g` be continuous on the compact set `S` with `f ≥ h`, and `g > 0` at the points
with `f = h`. Then for every `C` there is a `t ∈ (0, 1)` with `h + C t² < f + t g` on `S`. -/
theorem exists_pos_forall_lt_add_mul {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {f g : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) {h : ℝ}
    (hfh : ∀ x ∈ S, h ≤ f x) (hgh : ∀ x ∈ S, f x = h → 0 < g x) (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ x ∈ S, h + C * t ^ 2 < f x + t * g x := by
  suffices H : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S, h + C * t ^ 2 < f x + t * g x by
    obtain ⟨t, h1, h2, h3⟩ := (H.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨t, h2, h3, h1⟩
  suffices H : ∀ s ⊆ S, IsCompact s →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ s, h + C * t ^ 2 < f x + t * g x from H S subset_rfl hS
  intro s hsS hs
  refine hs.induction_on (p := fun s ↦ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ s, h + C * t ^ 2 < f x + t * g x)
    (by simp) (fun s t hst ht ↦ ht.mono fun _ h x hx ↦ h x (hst hx))
    (fun s t hs ht ↦ (hs.and ht).mono fun _ h x hx ↦ hx.elim (h.1 x) (h.2 x)) fun x hx ↦ ?_
  have hxS := hsS hx
  rcases (hfh x hxS).eq_or_lt with hfx | hfx
  · -- near a point with `f = h` the function `g` is bounded below by a positive number
    have hgx := hgh x hxS hfx.symm
    refine ⟨{y ∈ s | g x / 2 < g y}, ?_, ?_⟩
    · exact inter_mem self_mem_nhdsWithin
        (((hg x hxS).mono hsS).eventually (lt_mem_nhds (half_lt_self hgx)))
    · have h1 : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun t : ℝ ↦ C * t) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
        rw [mul_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      filter_upwards [h1.eventually (gt_mem_nhds (half_pos hgx)), self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t) y hy
      nlinarith [hfh y (hsS hy.1), hy.2]
  · -- near a point with `f > h` the inequality holds for small `t`
    have hc : Tendsto (fun q : ℝ × X ↦ f q.2 + q.1 * g q.2 - C * q.1 ^ 2) (𝓝 0 ×ˢ 𝓝[s] x)
        (𝓝 (f x + 0 * g x - C * 0 ^ 2)) :=
      ((Tendsto.comp ((hf x hxS).mono hsS) tendsto_snd).add
        (tendsto_fst.mul (Tendsto.comp ((hg x hxS).mono hsS) tendsto_snd))).sub
          ((tendsto_fst.pow 2).const_mul C)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
      (hc.eventually (lt_mem_nhds (show h < f x + 0 * g x - C * 0 ^ 2 by simpa using hfx)))
    refine ⟨{y | Q y}, hQ, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hP] with t ht y hy
    linarith [hPQ ht hy]

end TopComb.Jung
