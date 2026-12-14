module

public import TopComb.MassPartition.MomentCurve.GrayCount

@[expose] public section

/-!
# arXiv:1509.02959, Theorem 1.3 and Lemmas 4.1, 4.2: equipartitions of intervals

Let `γ` be a polynomial curve `t ↦ (b₁(t), …, b_d(t))` in `ℝ^d` with `1, b₁, …, b_d` a basis of
the polynomials of degree at most `d` (`TopComb.MassPartition.PolyCurve d`; the moment curve is
`PolyCurve.moment d`). The `j` ordered disjoint parameter intervals `[a_l, b_l]` carry the
normalized Lebesgue measure pushed forward along `γ` (`PolyCurve.intervalMass`), and
`q₁, …, q_ℓ` are distinct parameters left of the intervals. An arrangement of `k` oriented affine
hyperplanes is a point of `(S^d)^k`. `intervalEquiparts γ a b q` is the set of arrangements that
equipart all intervals and of which one hyperplane passes through the points `γ(q_m)`; the group
`W_k = (ℤ/2)^k ⋊ 𝔖_k` acts on arrangements by renumbering and reorienting the hyperplanes. The
sign matrix `curveSignMatrix γ a b x` records the sides of the hyperplanes at the midpoints of the
`2^k` equal pieces of each interval; `ℓ`-equiparting matrices and `numEquiparting` are those of
Definition 1.1 (`TopComb.GrayCode`).

* `lemma_4_1`: every `ℓ`-equiparting matrix is the sign matrix of such an equipartition;
* `lemma_4_2`: the sign matrix of such an equipartition is an `ℓ`-equiparting matrix, and every
  point `a_l + c (b_l − a_l)/2^k`, `0 < c < 2^k`, lies on one of the hyperplanes;
* `theorem_1_3`: the number of such equipartitions up to renumbering and orientation change (the
  number of `W_k`-orbits) is the number of non-equivalent `ℓ`-equiparting matrices.
-/

namespace HyperplaneEOT

open TopComb.MassPartition TopComb.GrayCode

variable {j k d ℓ : ℕ}

/-- Lemma 4.1 of arXiv:1509.02959: an `ℓ`-equiparting matrix `A` determines an arrangement of `k`
hyperplanes that equiparts the intervals, one hyperplane passing through the points `γ(q_m)`; its
sign matrix is `A`. -/
theorem lemma_4_1 (γ : PolyCurve d) {a b : Fin j → ℝ} (hI : Intervals a b) {q : Fin ℓ → ℝ}
    (hq : Function.Injective q) (hqa : ∀ m l, q m ≤ a l) (hℓ : ℓ ≤ d)
    {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} (hA : IsEquipartingMatrix d ℓ A) :
    ∃ x ∈ intervalEquiparts γ a b q, curveSignMatrix γ a b x = A :=
  exists_mem_intervalEquiparts hI hq hqa hℓ hA

/-- Lemma 4.2 of arXiv:1509.02959: an arrangement of `k` hyperplanes that equiparts the intervals,
one hyperplane passing through the points `γ(q_m)`, induces an `ℓ`-equiparting matrix, its sign
matrix; the hyperplanes pass through the points `a_l + c (b_l − a_l)/2^k`, `0 < c < 2^k`, of the
intervals. -/
theorem lemma_4_2 (γ : PolyCurve d) {a b : Fin j → ℝ} (hI : Intervals a b) {q : Fin ℓ → ℝ}
    (hq : Function.Injective q) (hqa : ∀ m l, q m ≤ a l) (hd : d * k = (2 ^ k - 1) * j + ℓ)
    {x : Fin k → TopComb.Examples.Sphere d} (hx : x ∈ intervalEquiparts γ a b q) :
    IsEquipartingMatrix d ℓ (curveSignMatrix γ a b x) ∧
      ∀ l c, 0 < c → c < 2 ^ k → ∃ i, hypValue (x i : EuclideanSpace ℝ (Fin (d + 1)))
        (γ.point (dyadicPt (a l) (b l) k c)) = 0 := by
  rw [mul_comm] at hd
  refine ⟨isEquipartingMatrix_curveSignMatrix hI hq hqa hd hx, fun l c hc0 hc => ?_⟩
  obtain ⟨r, hG, -⟩ := grayZeros_of_mem_intervalEquiparts hI hq hqa hd hx
  obtain ⟨i, hi⟩ := hG.dyadic_root l c hc0 hc
  exact ⟨i, by rw [γ.hypValue_point]; exact hi⟩

/-- Theorem 1.3 of arXiv:1509.02959: the number of non-equivalent `ℓ`-equiparting matrices is the
number of arrangements of `k` affine hyperplanes that equipart `j` given disjoint intervals on a
polynomial curve `γ` in `ℝ^d` such as the moment curve, one of the hyperplanes passing through `ℓ`
prescribed points of `γ` to the left of the intervals, up to renumbering and orientation change
of the hyperplanes. -/
theorem theorem_1_3 (γ : PolyCurve d) {a b : Fin j → ℝ} (hI : Intervals a b) {q : Fin ℓ → ℝ}
    (hq : Function.Injective q) (hqa : ∀ m l, q m ≤ a l) (hd : d * k = (2 ^ k - 1) * j + ℓ)
    (hℓ : ℓ ≤ d) (hj : 1 ≤ j) :
    numEquiparting j k d ℓ =
      Nat.card (MulAction.orbitRel.Quotient (Wk k) (intervalEquiparts (k := k) γ a b q)) :=
  (card_orbits_intervalEquiparts γ a b q hI hq hqa (by rw [mul_comm]; exact hd) hℓ hj).symm

end HyperplaneEOT
