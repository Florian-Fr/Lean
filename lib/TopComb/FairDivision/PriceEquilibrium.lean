module

public import TopComb.FairDivision.KKM

/-!
# Price equilibria for indivisible goods and money

An exchange economy has as many traders as indivisible goods, and money. A trader wants at most one
good. The demand of trader `i` is given by the sets `P i j` of the price vectors `p` at which the
good `j` is a best choice for `i`; at a price vector outside every `P i j` the trader only wants
money.

* `exists_price_equilibrium`: if the demand sets are closed, no good is demanded at a price of at
  least `M`, and a trader demands some good whenever the prices lie in `[0, M]` and some good is
  free, then there are prices and an assignment of the goods to the traders in which every trader
  receives a demanded good. This is D. Gale's theorem.

The proof is Gale's. The map `galePrice M` sends the simplex to the price vectors in `[0, M]` with a
free good, and a good whose barycentric coordinate is `0` gets the price `M`. Hence the preimages of
the demand sets of a trader form a KKM cover of the simplex, and the colorful KKM theorem
(`colorful_kkm`) applies.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace TopComb.FairDivision

variable {ι : Type*} [Fintype ι]

/-- Gale's parametrization of the price vectors with a free good by the points of the simplex:
the price of the good `j` is `M (1 - ∑ l, min (x l) (x j))`. -/
def galePrice (M : ℝ) (x : ι → ℝ) (j : ι) : ℝ :=
  M * (1 - ∑ l, min (x l) (x j))

theorem continuous_galePrice (M : ℝ) : Continuous (galePrice (ι := ι) M) := by
  unfold galePrice
  fun_prop

theorem galePrice_nonneg {M : ℝ} (hM : 0 ≤ M) {x : ι → ℝ} (hx : x ∈ simplex ι) (j : ι) :
    0 ≤ galePrice M x j := by
  refine mul_nonneg hM (sub_nonneg.2 ?_)
  rw [← hx.2]
  exact Finset.sum_le_sum fun l _ => min_le_left _ _

theorem galePrice_le {M : ℝ} (hM : 0 ≤ M) {x : ι → ℝ} (hx : x ∈ simplex ι) (j : ι) :
    galePrice M x j ≤ M := by
  have h : 0 ≤ ∑ l, min (x l) (x j) := Finset.sum_nonneg fun l _ => le_min (hx.1 l) (hx.1 j)
  unfold galePrice
  nlinarith

/-- A good with the largest barycentric coordinate is free. -/
theorem exists_galePrice_eq_zero (M : ℝ) {x : ι → ℝ} (hx : x ∈ simplex ι) :
    ∃ j, galePrice M x j = 0 := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hx.2
  obtain ⟨j, hj⟩ := Finite.exists_max x
  refine ⟨j, ?_⟩
  simp [galePrice, min_eq_left (hj _), hx.2]

/-- A good with the barycentric coordinate `0` has the largest price. -/
theorem galePrice_eq_of_eq_zero (M : ℝ) {x : ι → ℝ} (hx : x ∈ simplex ι) {j : ι} (hj : x j = 0) :
    galePrice M x j = M := by
  simp [galePrice, hj, min_eq_right (hx.1 _)]

/-- **Gale's theorem on price equilibria** (D. Gale, *Equilibrium in a discrete exchange economy
with money* (1984)), for `d + 1` traders and `d + 1` indivisible goods. Let `P i j` be the set of
the price vectors at which trader `i` demands the good `j`. Suppose that these sets are closed, that
no trader demands a good whose price is at least `M`, and that every trader demands some good at
each price vector in `[0, M]^{d+1}` with a free good. Then there are such a price vector `p` and an
assignment `τ` of the goods to the traders such that every trader `i` demands the good `τ i` at the
prices `p`. -/
theorem exists_price_equilibrium {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (P : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hclosed : ∀ i j, IsClosed (P i j))
    (hbound : ∀ i j, ∀ p ∈ P i j, p j < M)
    (hcover : ∀ i, ∀ p : Fin (d + 1) → ℝ, (∀ j, p j ∈ Icc 0 M) → (∃ j, p j = 0) →
      ∃ j, p ∈ P i j) :
    ∃ p : Fin (d + 1) → ℝ, (∀ j, p j ∈ Ico 0 M) ∧ (∃ j, p j = 0) ∧
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, p ∈ P i (τ i) := by
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm (fun i j => galePrice M ⁻¹' P i j) fun i =>
    (isKKMCover_iff _).2 ⟨fun j => (hclosed i j).preimage (continuous_galePrice M), fun x hx => by
      obtain ⟨j, hj⟩ := hcover i (galePrice M x)
        (fun j => ⟨galePrice_nonneg hM hx j, galePrice_le hM hx j⟩) (exists_galePrice_eq_zero M hx)
      refine ⟨j, hj, lt_of_le_of_ne (hx.1 j) fun h => ?_⟩
      exact (hbound i j _ hj).ne (galePrice_eq_of_eq_zero M hx h.symm)⟩
  refine ⟨galePrice M x, fun j => ⟨galePrice_nonneg hM hx j, ?_⟩, exists_galePrice_eq_zero M hx,
    τ, hτ⟩
  simpa using hbound (τ.symm j) j _ (by simpa using hτ (τ.symm j))

end TopComb.FairDivision
