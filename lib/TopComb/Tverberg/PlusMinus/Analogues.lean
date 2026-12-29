module

public import TopComb.ColoredTverberg.Bertrand
public import TopComb.Prescribable.BalancedPrimePower
public import TopComb.Tverberg.Constraints.AffineBarycentric
public import TopComb.Tverberg.Constraints.Colored
public import TopComb.Tverberg.PlusMinus.Main
public import TopComb.Tverberg.VanKampenFlores

@[expose] public section

/-!
# Plus minus analogues of further Tverberg-type theorems

The transfer theorem of `TopComb.Tverberg.PlusMinus.Transfer` is applied to the other affine
Tverberg-type theorems listed in the introduction of P. V. M. Blagojević, G. M. Ziegler, *Plus minus
analogues for affine Tverberg type results*, arXiv:1905.07715. Let `p v` be the vertex images of an
affine map `Δ_N → ℝ^d`, and let `μ` be a face of dimension at most `r - 2` whose image is disjoint
from the image of the complementary face. In each case there is a plus minus partition
(`IsPlusMinusPartition`) into `r` faces with an additional property.

* `van_kampen_flores_plus_minus`: the generalized van Kampen–Flores theorem. For `r` a prime power,
  `N = (r - 1)(d + 2)` and `(r - 1) d ≤ r k`, the faces have dimension at most `k`.
* `balanced_plus_minus`: the balanced admissible-prescribable theorem. For `r` a prime power,
  `N = (r - 1)(d + 2)` and a balanced tuple with `d₁ + ⋯ + d_r ≥ (r - 1) d`, the faces have
  dimensions at most `d₁, …, d_r`.
* `weak_colored_tverberg_plus_minus`: the weak colored Tverberg theorem. For `r` a prime power, `m`
  color classes of at most `2r - 1` vertices and `N ≥ (r - 1)(d + 1 + m)`, the faces have at most
  one vertex of each color.
* `colored_tverberg_two_mul_plus_minus`: the same for every `r ≥ 2` and `d + 1` color classes of at
  least `2r - 2` vertices.
* `equal_barycentric_plus_minus`: Soberón's theorem on equal barycentric coordinates.

In the last result, the projective transformation multiplies the coefficient of a vertex `v` by a
positive multiple of `1 / h (p v)`, where `h` is an affine function that is negative on the image of
`μ` and positive on the image of the complementary face. Equal are therefore the products
`h (p v) * c v` for vertices `v` of the same color.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N : ℕ}

/-- **The plus minus version of the generalized van Kampen–Flores theorem** (arXiv:1905.07715).
Let `r` be a prime power, `N = (r - 1)(d + 2)` and `k ≥ (r - 1) d / r`. Let `p v` be the vertex
images of an affine map `Δ_N → ℝ^d`, and let `μ` be a face of dimension at most `r - 2` whose image
is disjoint from the image of the complementary face. Then there is a plus minus partition into `r`
faces of dimension at most `k`. -/
theorem van_kampen_flores_plus_minus {k : ℕ} (hr : IsPrimePow r) (hN : N = (r - 1) * (d + 2))
    (hk : (r - 1) * d ≤ r * k) (p : Fin (N + 1) → Fin d → ℝ) (μ : Finset (Fin (N + 1)))
    (hμ : #μ ≤ r - 1) (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ),
      IsPlusMinusPartition p μ σ b c ∧ ∀ i, #(σ i) ≤ k + 1 := by
  subst hN
  obtain ⟨σ, b, c, hA, h⟩ := exists_isPlusMinusPartition_of_imagesMeet hr.two_le p μ hμ hsep
    (fun σ => ∀ i, #(σ i) ≤ k + 1) fun q => by
      obtain ⟨σ, hσ, hm⟩ := van_kampen_flores_general hr hk (affMap q)
        (continuous_affMap q).continuousOn
      exact ⟨σ, fun i => (hσ.1 i).2, hσ.2, hm⟩
  exact ⟨σ, b, c, h, hA⟩

/-- **The plus minus version of the balanced admissible-prescribable theorem** (arXiv:1905.07715).
Let `r` be a prime power and `N = (r - 1)(d + 2)`, and let `d₁, …, d_r` be integers that differ
pairwise by at most one, with `d₁ + ⋯ + d_r ≥ (r - 1) d`. Let `p v` be the vertex images of an
affine map `Δ_N → ℝ^d`, and let `μ` be a face of dimension at most `r - 2` whose image is disjoint
from the image of the complementary face. Then there is a plus minus partition into `r` faces of
dimensions at most `d₁, …, d_r`. -/
theorem balanced_plus_minus {dd : Fin r → ℕ} (hr : IsPrimePow r) (hN : N = (r - 1) * (d + 2))
    (hbal : Balanced dd) (hsum : (r - 1) * d ≤ ∑ i, dd i) (p : Fin (N + 1) → Fin d → ℝ)
    (μ : Finset (Fin (N + 1))) (hμ : #μ ≤ r - 1)
    (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ),
      IsPlusMinusPartition p μ σ b c ∧ ∀ i, #(σ i) ≤ dd i + 1 := by
  subst hN
  obtain ⟨σ, b, c, hA, h⟩ := exists_isPlusMinusPartition_of_imagesMeet hr.two_le p μ hμ hsep
    (fun σ => ∀ i, #(σ i) ≤ dd i + 1) fun q => by
      obtain ⟨σ, hσ, hm⟩ := topPrescribableAt_of_balanced hr hbal hsum (affMap q)
        (continuous_affMap q).continuousOn
      exact ⟨σ, fun i => (hσ.1 i).2, hσ.2, hm⟩
  exact ⟨σ, b, c, h, hA⟩

/-- **The plus minus version of the weak colored Tverberg theorem** (arXiv:1905.07715). Let `r` be
a prime power, let the vertices of `Δ_N` be colored with `m` colors such that every color class has
at most `2r - 1` elements, and let `N ≥ (r - 1)(d + 1 + m)`. Let `p v` be the vertex images of an
affine map `Δ_N → ℝ^d`, and let `μ` be a face of dimension at most `r - 2` whose image is disjoint
from the image of the complementary face. Then there is a plus minus partition into `r` faces with
at most one vertex of each color. For `m = d + 1` classes of `2r - 1` elements the condition on `N`
holds. -/
theorem weak_colored_tverberg_plus_minus {m : ℕ} (hr : IsPrimePow r)
    (hN : (r - 1) * (d + 1 + m) ≤ N) (p : Fin (N + 1) → Fin d → ℝ) (μ : Finset (Fin (N + 1)))
    (hμ : #μ ≤ r - 1) (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ))
    (col : Fin (N + 1) → Fin m) (hcol : ∀ k, #{v | col v = k} ≤ 2 * r - 1) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ),
      IsPlusMinusPartition p μ σ b c ∧ ∀ i k, #{v ∈ σ i | col v = k} ≤ 1 := by
  obtain ⟨σ, b, c, hA, h⟩ := exists_isPlusMinusPartition_of_imagesMeet hr.two_le p μ hμ hsep
    (fun σ => ∀ i k, #{v ∈ σ i | col v = k} ≤ 1) fun q => by
      obtain ⟨σ, hσ, hinj⟩ := exists_rainbow_tvPartition hr hN col
        (fun k => (hcol k).trans_lt (by have := hr.two_le; omega)) (affMap q)
        (continuous_affMap q).continuousOn
      refine ⟨σ, fun i k => card_le_one.2 fun v hv w hw => ?_, hσ.2.1, hσ.2.2⟩
      rw [mem_filter] at hv hw
      exact hinj i hv.1 hw.1 (hv.2.trans hw.2.symm)
  exact ⟨σ, b, c, h, hA⟩

/-- **The plus minus version of the colored Tverberg theorem for `d + 1` color classes of at least
`2r - 2` vertices** (arXiv:1905.07715), for every `r ≥ 2`. Let `p v` be the vertex images of an
affine map `Δ_N → ℝ^d`, and let `μ` be a face of dimension at most `r - 2` whose image is disjoint
from the image of the complementary face. Then there is a plus minus partition into `r` faces with
at most one vertex of each color. -/
theorem colored_tverberg_two_mul_plus_minus (hr : 2 ≤ r) (p : Fin (N + 1) → Fin d → ℝ)
    (μ : Finset (Fin (N + 1))) (hμ : #μ ≤ r - 1)
    (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ)) (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ k, 2 * r - 2 ≤ #{v | col v = k}) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ),
      IsPlusMinusPartition p μ σ b c ∧ ∀ i k, #{v ∈ σ i | col v = k} ≤ 1 := by
  obtain ⟨σ, b, c, hA, h⟩ := exists_isPlusMinusPartition_of_imagesMeet hr p μ hμ hsep
    (fun σ => ∀ i k, #{v ∈ σ i | col v = k} ≤ 1) fun q => by
      obtain ⟨σ, hσ, hdisj, hm⟩ := colored_tverberg_two_mul hr col hcol (affMap q)
        (continuous_affMap q).continuousOn
      refine ⟨σ, fun i k => card_le_one.2 fun v hv w hw => ?_, hdisj, hm⟩
      rw [mem_filter] at hv hw
      exact (hσ i).2 hv.1 hw.1 (hv.2.trans hw.2.symm)
  exact ⟨σ, b, c, h, hA⟩

/-- **The plus minus version of Soberón's theorem on equal barycentric coordinates**
(arXiv:1905.07715; P. Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*,
arXiv:1204.1202). Let the vertices of `Δ_N` be colored with `m + 1` colors such that every color
class has at most `r` elements, and let `N ≥ (r - 1)(d + 1 + m)`. For `m = (r - 1) d` and
`N + 1 = r (m + 1)`, the numbers in Soberón's theorem, this condition holds
(`barycentric_dimension_bound`). Let `p v` be the vertex images of an affine map `Δ_N → ℝ^d`, let
`μ` be a face of dimension at most `r - 2`, and let `h` be an affine function that is negative on
the image of `μ` and positive on the image of the complementary face (`exists_affineMap_neg_pos`).
Then there is a plus minus partition into `r` faces with at most one vertex of each color, such that
the numbers `h (p v) * c v` depend only on the color of the vertex `v`: they are fixed positive
multiples of the coefficients `α k` of a convex combination of the colors, and `α k = 0` if one of
the faces has no vertex of the color `k`. -/
theorem equal_barycentric_plus_minus {m : ℕ} (hr : 2 ≤ r) (hN : (r - 1) * (d + 1 + m) ≤ N)
    (p : Fin (N + 1) → Fin d → ℝ) (μ : Finset (Fin (N + 1))) (hμ : #μ ≤ r - 1)
    (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hneg : ∀ v ∈ μ, h (p v) < 0) (hpos : ∀ v ∉ μ, 0 < h (p v))
    (col : Fin (N + 1) → Fin (m + 1)) (hcol : ∀ k, #{v | col v = k} ≤ r) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ)
      (α : Fin (m + 1) → ℝ), IsPlusMinusPartition p μ σ b c ∧
      (∀ i k, #{v ∈ σ i | col v = k} ≤ 1) ∧ (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧
      (∀ i k, (∀ v ∈ σ i, col v ≠ k) → α k = 0) ∧
      ∃ t > 0, ∀ i, ∀ v ∈ σ i, h (p v) * c v = t * α (col v) := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨σ, x, b, c, ⟨hinj, hmass⟩, hx, hx1, hx0, hσ, t, ht, htx⟩ :=
    exists_isPlusMinusPartition_of_weights (κ := Fin r) (F := Fin d → ℝ) rfl p μ
      (by rw [Fintype.card_fin]; omega) h hneg hpos
      (fun σ x => (∀ i, Set.InjOn col (σ i : Set (Fin (N + 1)))) ∧
        ∀ i j k, colorMass col (x i) k = colorMass col (x j) k) fun q => by
        obtain ⟨σ, x, -, hdisj, hinj, hx, heq, hmass⟩ :=
          exists_affine_equal_barycentric (by omega) hN col hcol q
        exact ⟨σ, x, ⟨hinj, hmass⟩, hdisj, fun i => (hx i).1.1, fun i => (hx i).1.2,
          fun i v hv => notMem_supp.1 fun hv' => hv ((hx i).2 hv'), heq⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  refine ⟨σ, b, c, colorMass col (x i₀), hσ, fun i k => card_le_one.2 fun v hv w hw => ?_,
    fun k => colorMass_nonneg col (hx i₀) k, (colorMass_sum col (x i₀)).trans (hx1 i₀),
    fun i k hk => ?_, t, ht, fun i v hv => ?_⟩
  · rw [mem_filter] at hv hw
    exact hinj i hv.1 hw.1 (hv.2.trans hw.2.symm)
  · rw [hmass i₀ i k]
    exact sum_eq_zero fun v hv => hx0 i v fun hv' => hk v hv' (mem_filter.1 hv).2
  · rw [htx i v hv, hmass i₀ i]
    refine congrArg (t * ·) ?_
    change x i v = ∑ w with col w = col v, x i w
    refine (sum_eq_single v (fun w hw hwv => ?_) fun hv' => ?_).symm
    · exact hx0 i w fun hw' => hwv (hinj i hw' hv (mem_filter.1 hw).2)
    · exact absurd (by simp) hv'

end TopComb
