module

public import TopComb.ColoredTverberg.Main
public import TopComb.Prescribable.Exact
public import TopComb.Tverberg.Constraints.Affine
public import TopComb.Tverberg.PlusMinus.Transfer

@[expose] public section

/-!
# The Tverberg plus minus theorem and its optimal colored version

Let `a : Δ_N → ℝ^d`, `N = (r - 1)(d + 1)`, be the affine map with vertex images `p v`, and let `μ`
be a face of `Δ_N` of dimension at most `r - 2` whose image is disjoint from the image of the
complementary face. The Tverberg plus minus theorem of I. Bárány and P. Soberón gives `r` pairwise
disjoint proper faces and a point `b` that is an affine combination of the vertices of each of
these faces, with coefficients that are nonpositive on `μ` and nonnegative on the complementary face
(`IsPlusMinusPartition`). This file proves results of P. V. M. Blagojević, G. M. Ziegler, *Plus
minus analogues for affine Tverberg type results*, arXiv:1905.07715. No general position is assumed.

* `exists_isPlusMinusPartition_of_imagesMeet`: the transfer theorem for affine maps of simplices.
* `tverberg_plus_minus`: Theorem 1.1, the Tverberg plus minus theorem.
* `optimal_colored_tverberg_plus_minus`: Theorem 1.2. For `r` prime and color classes of at most
  `r - 1` vertices, the `r` faces have at most one vertex of each color.
* `tverberg_plus_minus_card_inter_le_one`: Corollary 1.3. For `r` prime, each of the faces has at
  most one vertex in `μ`, and at most one vertex with nonpositive coefficient.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N : ℕ}

/-- **The transfer theorem for affine maps of simplices** (Section 2 of arXiv:1905.07715). Let `A`
be a property of `r`-tuples of vertex sets of `Δ_N` such that every affine map `Δ_N → ℝ^d` maps some
`r` pairwise disjoint faces with the property `A` to sets with a common point. Let `p v` be the
vertex images of an affine map, and let `μ` be a face of dimension at most `r - 2` whose image is
disjoint from the image of the complementary face. Then there are `r` pairwise disjoint proper faces
with the property `A` that form a plus minus partition. -/
theorem exists_isPlusMinusPartition_of_imagesMeet (hr : 2 ≤ r) (p : Fin (N + 1) → Fin d → ℝ)
    (μ : Finset (Fin (N + 1))) (hμ : #μ ≤ r - 1)
    (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ))
    (A : (Fin r → Finset (Fin (N + 1))) → Prop)
    (tv : ∀ q : Fin (N + 1) → Fin d → ℝ, ∃ σ : Fin r → Finset (Fin (N + 1)), A σ ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet (affMap q) σ) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ), A σ ∧
      IsPlusMinusPartition p μ σ b c := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  rw [affMap_image_face, affMap_image_face] at hsep
  refine exists_isPlusMinusPartition rfl p μ (by rw [Fintype.card_fin]; omega) hsep A fun q => ?_
  obtain ⟨σ, hA, hdisj, y, hy⟩ := tv q
  exact ⟨σ, hA, hdisj, y, Set.mem_iInter.2 fun i => affMap_image_face q (σ i) ▸ hy i⟩

/-- **The Tverberg plus minus theorem** (Theorem 1.1 of arXiv:1905.07715; I. Bárány and
P. Soberón, *Tverberg plus minus*, for points in general position). Let `r ≥ 2` and
`N = (r - 1)(d + 1)`, let `p v` be the vertex images of an affine map `Δ_N → ℝ^d`, and let `μ` be a
face of dimension at most `r - 2` whose image is disjoint from the image of the complementary face.
Then there are `r` pairwise disjoint proper faces `σ i` and a point `b` in the affine hulls of
their images such that `b = ∑ v ∈ σ i, c v • p v` with `∑ v ∈ σ i, c v = 1` for all `i`, where
`c v ≤ 0` for `v ∈ μ` and `c v ≥ 0` for `v ∉ μ`. -/
theorem tverberg_plus_minus (hr : 2 ≤ r) (hN : N = (r - 1) * (d + 1))
    (p : Fin (N + 1) → Fin d → ℝ) (μ : Finset (Fin (N + 1))) (hμ : #μ ≤ r - 1)
    (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ),
      IsPlusMinusPartition p μ σ b c := by
  obtain ⟨σ, b, c, -, h⟩ := exists_isPlusMinusPartition_of_imagesMeet hr p μ hμ hsep
    (fun _ => True) fun q => by
      obtain ⟨σ, -, hdisj, hm⟩ := affine_tverberg (by omega) hN.ge q
      exact ⟨σ, trivial, hdisj, hm⟩
  exact ⟨σ, b, c, h⟩

/-- **The plus minus optimal colored Tverberg theorem** (Theorem 1.2 of arXiv:1905.07715). Let `r`
be a prime and `N = (r - 1)(d + 1)`, let `p v` be the vertex images of an affine map `Δ_N → ℝ^d`,
and let `μ` be a face of dimension at most `r - 2` whose image is disjoint from the image of the
complementary face. Let the vertices be colored such that every color class has at most `r - 1`
elements. Then there is a plus minus partition into `r` faces with at most one vertex of each
color. -/
theorem optimal_colored_tverberg_plus_minus (hr : r.Prime) (hN : N = (r - 1) * (d + 1))
    (p : Fin (N + 1) → Fin d → ℝ) (μ : Finset (Fin (N + 1))) (hμ : #μ ≤ r - 1)
    (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ)) {ι : Type*} [DecidableEq ι]
    (col : Fin (N + 1) → ι) (hcol : ∀ k, #{v | col v = k} ≤ r - 1) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ),
      IsPlusMinusPartition p μ σ b c ∧ ∀ i k, #{v ∈ σ i | col v = k} ≤ 1 := by
  obtain ⟨σ, b, c, hA, h⟩ := exists_isPlusMinusPartition_of_imagesMeet hr.two_le p μ hμ hsep
    (fun σ => ∀ i k, #{v ∈ σ i | col v = k} ≤ 1) fun q => by
      obtain ⟨σ, hσ, hdisj, hm⟩ := optimal_colored_tverberg_simplex hr hN.ge col hcol (affMap q)
        (continuous_affMap q).continuousOn
      refine ⟨σ, fun i k => card_le_one.2 fun v hv w hw => ?_, hdisj, hm⟩
      rw [mem_filter] at hv hw
      exact (hσ i).2 hv.1 hw.1 (hv.2.trans hw.2.symm)
  exact ⟨σ, b, c, h, hA⟩

/-- **The Tverberg plus minus theorem for primes** (Corollary 1.3 of arXiv:1905.07715). For `r`
prime, the plus minus partition of `tverberg_plus_minus` can be chosen such that every face has at
most one vertex in `μ`, and at most one vertex with nonpositive coefficient. All coefficients of the
faces are nonzero. -/
theorem tverberg_plus_minus_card_inter_le_one (hr : r.Prime) (hN : N = (r - 1) * (d + 1))
    (p : Fin (N + 1) → Fin d → ℝ) (μ : Finset (Fin (N + 1))) (hμ : #μ ≤ r - 1)
    (hsep : Disjoint (affMap p '' face μ) (affMap p '' face μᶜ)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (b : Fin d → ℝ) (c : Fin (N + 1) → ℝ),
      IsPlusMinusPartition p μ σ b c ∧ (∀ i, #(μ ∩ σ i) ≤ 1) ∧ (∀ i, #{v ∈ σ i | c v ≤ 0} ≤ 1) ∧
        ∀ i, ∀ v ∈ σ i, c v ≠ 0 := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr.two_le
  let col : Fin (N + 1) → Option (Fin (N + 1)) := fun v => if v ∈ μ then none else some v
  obtain ⟨σ, b, c, h, hc⟩ := optimal_colored_tverberg_plus_minus hr hN p μ hμ hsep col fun k => by
    rcases k with - | w
    · refine (card_le_card fun v hv => ?_).trans hμ
      by_contra hv'
      simp [col, hv'] at hv
    · refine (card_le_card (t := {w}) fun v hv => ?_).trans
        (by have := hr.two_le; rw [card_singleton]; omega)
      simp only [col, mem_filter, mem_univ, true_and] at hv
      split_ifs at hv
      simpa using hv
  have hone : ∀ i, #(μ ∩ (σ i).filter fun v => c v ≠ 0) ≤ 1 := fun i =>
    (card_le_card fun v hv => by
      simp only [mem_inter, mem_filter] at hv ⊢
      exact ⟨hv.2.1, by simp [col, hv.1]⟩).trans (hc i none)
  refine ⟨_, b, c, h.filter_ne_zero, hone, fun i => (card_le_card fun v hv => ?_).trans (hone i),
    fun i v hv => (mem_filter.1 hv).2⟩
  rw [mem_filter, mem_filter] at hv
  refine mem_inter.2 ⟨?_, mem_filter.2 hv.1⟩
  by_contra hvμ
  exact hv.1.2 (hv.2.antisymm (h.nonneg v hvμ))

end TopComb
