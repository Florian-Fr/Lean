module

public import TopComb.Index.PrincipalGenusBound
public import TopComb.Connectivity.DifferentiableImageComplement

/-!
# The genus of the free part of a sphere

Let a nontrivial compact Lie group `G` of dimension `m` act continuously on the unit sphere of a
normed space `V` of dimension `n + 1`, and let `A` be a closed invariant subset such that `G` acts
freely outside `A`. If `A` is covered by countably many differentiable images of dimension `k`
(`TopComb.IsDiffImage`), for example if `A` is a smooth image of a compact `k`-dimensional manifold,
then

`n - k ≤ (m + 1) · genus (Sⁿ ∖ A)`, and `n - k ≤ (m + 1) · cat ((Sⁿ ∖ A) / G)`,

where the genus is the one of A. S. Schwarz (`TopComb.PrincipalGenus.genus`) and the
Lusternik–Schnirelmann category counts open sets. For `A = ∅` the bounds hold with `k = -1`. This is
Theorem 5.2 and Corollary 5.1 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps* (1996), pp. 93–94.

The proof uses general position instead of degree theory: `Sⁿ ∖ A` is `(n - k - 2)`-connected
(`TopComb.IsDiffImage.isConnBelow_sphere_compl`), and the genus of a highly connected space is large
(`TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow_lie`). The hypothesis on `A` enters through
the dimension `d` of the cone over `A`, which is `k + 1`, and `0` for `A = ∅`.

* `TopComb.PrincipalGenus.GenusLE.finrank_le_of_sphere`,
  `TopComb.PrincipalGenus.finrank_le_genus_of_sphere`: the bound for the genus;
* `TopComb.PrincipalGenus.finrank_le_lsCategoryCount_of_sphere`: the bound for the category.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module Metric TopologicalSpace
open scoped Manifold ContDiff

namespace TopComb.PrincipalGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace H G] [LieGroup J ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MulAction G (sphere (0 : V) 1)] [ContinuousSMul G (sphere (0 : V) 1)]
  {A : Set (sphere (0 : V) 1)} {C : SubMulAction G (sphere (0 : V) 1)}
include J

/-- **The genus of the free part of a sphere.** Let a nontrivial compact Lie group `G` act on the
unit sphere of `V`, freely outside the closed invariant subset `A`, whose cone is a differentiable
image of dimension `d`. If the genus of the complement `C` of `A` is at most `r`, then
`dim V ≤ r (dim G + 1) + d`. -/
theorem GenusLE.finrank_le_of_sphere [Nontrivial G] {r : ℕ} (h : GenusLE G C r)
    (hC : (C : Set (sphere (0 : V) 1)) = Aᶜ) (hfree : IsFreeAction G C) (hA : IsClosed A) {d : ℕ}
    (hd : IsDiffImage d (linearCone A)) : finrank ℝ V ≤ r * (finrank ℝ E + 1) + d := by
  by_contra hlt
  have hX : IsConnBelow (r * (finrank ℝ E + 1)) C := by
    have h1 := hd.isConnBelow_sphere_compl hA (n := r * (finrank ℝ E + 1)) (by omega)
    rw [← hC] at h1
    exact h1
  exact (h.lt_mul_of_isConnBelow_lie J hfree hX).false

/-- The bound `GenusLE.finrank_le_of_sphere` for the genus as an element of `ℕ∞`. -/
theorem finrank_le_genus_of_sphere [Nontrivial G] (hC : (C : Set (sphere (0 : V) 1)) = Aᶜ)
    (hfree : IsFreeAction G C) (hA : IsClosed A) {d : ℕ} (hd : IsDiffImage d (linearCone A)) :
    (finrank ℝ V : ℕ∞) ≤ genus G C * (finrank ℝ E + 1 : ℕ) + d := by
  by_cases ht : genus G C = ⊤
  · rw [ht, ENat.top_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), top_add]
    exact le_top
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ht
    rw [← hr]
    exact_mod_cast (genus_le_iff.1 hr.ge).finrank_le_of_sphere J hC hfree hA hd

/-- For a free action of a compact Lie group on a metrizable space, the genus is at most the
Lusternik–Schnirelmann category of the orbit space, counting open sets. -/
theorem genus_le_lsCategoryCount_of_lieGroup {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] (hfree : IsFreeAction G X) :
    genus G X ≤ TauCeti.lsCategoryCount (orbitRel.Quotient G X) univ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  exact genus_le_lsCategoryCount (hasEquivariantCharts_of_lieGroup J fun _ _ h => hfree h)

/-- **The Lusternik–Schnirelmann category of the free part of a sphere.** In the situation of
`GenusLE.finrank_le_of_sphere`, `dim V ≤ cat (C / G) (dim G + 1) + d`, where the category counts
open sets. -/
theorem finrank_le_lsCategoryCount_of_sphere [Nontrivial G]
    (hC : (C : Set (sphere (0 : V) 1)) = Aᶜ) (hfree : IsFreeAction G C) (hA : IsClosed A) {d : ℕ}
    (hd : IsDiffImage d (linearCone A)) : (finrank ℝ V : ℕ∞) ≤
      TauCeti.lsCategoryCount (orbitRel.Quotient G C) univ * (finrank ℝ E + 1 : ℕ) + d :=
  (finrank_le_genus_of_sphere J hC hfree hA hd).trans
    (by gcongr; exact genus_le_lsCategoryCount_of_lieGroup J hfree)

end TopComb.PrincipalGenus
