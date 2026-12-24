module

public import TopComb.CechBorel.DualityLemma
public import TopComb.CechBorel.DualityInvolution
public import TopComb.CechBorel.DualityCellular
public import TopComb.CechBorel.DualitySpheres

/-!
# Chapter VII, Sections 1, 6 and 8: the Leray–Hirsch theorem, Poincaré duality spaces and
involutions on `Sⁿ × Sᵐ`

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.1.4 (p. 372), Theorem VII.6.1,
Lemmas VII.6.2 (p. 401) and VII.6.3 (p. 402) for groups of prime order, and Theorem VII.8.1
(p. 410).

In Theorem VII.1.4 `RelCohomology Λ X A n` is `Ȟⁿ(X, A; Λ)`, the total groups are direct sums, and
`CohomologyRing Λ B` is `Ȟ^*(B; Λ)`:

* `IsFiberBundlePair p Y' A`: `(Y, Y')` is a fibre bundle pair with projection `p` and fibre
  `(X, A)`, that is, `Y` has local trivializations with fibre `X` that carry `Y'` to `U × A`;
* `IsCohomologyExtension p θ`: `θ` is a cohomology extension of the fibre;
* `absLhMap hp θ` is the map `β ⊗ α ↦ p^*β ∪ θ(α)`, and `relAction Y'` the action of `Ȟ^*(Y; Λ)` on
  `Ȟ^*(Y, Y'; Λ)` by the cup product;
* a finite CW complex is a Hausdorff space `B` with a finite CW structure on `univ : Set B`
  (`Topology.CWComplex`).

In Sections 6 and 8 the group `G` has prime order `p` (`Nat.card G = p`) and acts by homeomorphisms
on a paracompact Hausdorff space `X`; "finitistic" is `TopComb.Cech.Finitistic X`, and `F` is
`MulAction.fixedPoints G X`.

* `PairGroup (ZMod p) X A n` is `Ȟⁿ(X, A; ℤ_p)`, and `HG p G A n` is `Ȟⁿ_G(X, A; ℤ_p)`, the book's
  `Ȟⁿ(X_G, A_G; ℤ_p)`; `toCech` is the restriction to the fibre.
* `(X, A)` is a Poincaré duality pair over the field `k` of formal dimension `n` (p. 400),
  `IsPoincareDualityPair k X A n`, if `A` is closed, `Ȟ^*(X; k)` is finitely generated,
  `Ȟⁱ(X, A; k) = 0` for `i > n`, `Ȟⁿ(X, A; k) ≅ k` and the products
  `Ȟⁱ(X; k) ⊗ Ȟⁿ⁻ⁱ(X, A; k) → Ȟⁿ(X, A; k)` are nonsingular.
* `X` is totally nonhomologous to zero in `X_G`: `TotallyNonhomologous p (∅ : Set X)`.
* `X ∼₂ Y` (p. 378) says that the mod 2 Čech cohomology rings are isomorphic as graded rings. For
  the spaces in Theorem VII.8.1 it is expressed by generators and bases of the ring:
  `IsCohomologySphereProduct` for `Sⁿ × Sᵐ`, `IsCohomologyProjectiveSum` for `P²(q) # −P²(q)`,
  `IsCohomologyProjectiveSpace` for `Pʰ(q)` and `IsModCohomologySphere` for `S^q`; a disjoint union
  is a decomposition into two open and closed subsets.

The results:

* Theorem VII.1.4: `theorem_VII_1_4`.
* Theorem VII.6.1: `theorem_VII_6_1`.
* Lemma VII.6.2: `lemma_VII_6_2`.
* Lemma VII.6.3: `lemma_VII_6_3`, and `lemma_VII_6_3_two` for `p = 2`.
* Theorem VII.8.1: `theorem_VII_8_1`; `sphere_prod_sphere` states that `Sⁿ × Sᵐ` has the property
  used for `X ∼₂ Sⁿ × Sᵐ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.CechBorel
open scoped Pointwise TensorProduct DirectSum

namespace CompactTransformationGroups

universe u v

/-- **Theorem VII.1.4 (Leray–Hirsch)** (p. 372). Let `(Y, Y')` be a fibre bundle pair over a finite
CW complex `B` with projection `p` and fibre `(X, A)`, `X` paracompact and `A` closed. Let `θ` be a
cohomology extension of the fibre with respect to the principal ideal domain `Λ`, and suppose that
`Ȟ^*(X, A; Λ)` is a torsion free `Λ`-module. Then the map
`Ȟ^*(B; Λ) ⊗ Ȟ^*(X, A; Λ) → Ȟ^*(Y, Y'; Λ)`, `β ⊗ α ↦ p^*(β) ∪ θ(α)`, is an isomorphism of
`Ȟ^*(B; Λ)`-modules, where `β ∈ Ȟ^*(B; Λ)` acts on `Ȟ^*(Y, Y'; Λ)` by the cup product with
`p^*(β)`. -/
theorem theorem_VII_1_4 {Λ : Type v} [CommRing Λ] [IsDomain Λ] [IsPrincipalIdealRing Λ]
    {Y B X : Type u} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace X] [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] [Topology.CWComplex.Finite (Set.univ : Set B)]
    [ParacompactSpace X] [T2Space X] {p : Y → B} {Y' : Set Y} {A : Set X} (hA : IsClosed A)
    (hp : IsFiberBundlePair p Y' A) {θ : ∀ j, RelCohomology Λ X A j →ₗ[Λ] RelCohomology Λ Y Y' j}
    (hθ : IsCohomologyExtension p θ)
    (ht : Submodule.torsion Λ (⨁ j, RelCohomology Λ X A j) = ⊥) :
    Function.Bijective (absLhMap hp.continuous θ) ∧
      (∀ (β : CohomologyRing Λ B) (α : ⨁ j, RelCohomology Λ X A j),
        absLhMap hp.continuous θ (β ⊗ₜ α) =
          relAction Y' (cohomologyRingMap hp.continuous β) (DirectSum.lmap θ α)) ∧
      ∀ (β : CohomologyRing Λ B) (x : CohomologyRing Λ B ⊗[Λ] (⨁ j, RelCohomology Λ X A j)),
        absLhMap hp.continuous θ (β • x) =
          relAction Y' (cohomologyRingMap hp.continuous β) (absLhMap hp.continuous θ x) :=
  ⟨bijective_absLhMap_of_cwComplex hA hp hθ ht, absLhMap_tmul _ θ, absLhMap_smul _ θ⟩

section Duality

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X} {n : ℕ}
  (hP : IsPoincareDualityPair (ZMod p) X A n) (hA : ∀ g : G, g • A ⊆ A)
  (hT : TotallyNonhomologous (G := G) p (∅ : Set X))

include hG hP hA hT

/-- **Theorem VII.6.1** (p. 401). Let `G` of prime order `p` act on the finitistic space `X`, let
`(X, A)`, `A` invariant, be a Poincaré duality pair over `ℤ_p` of formal dimension `n`, and suppose
that `X` is totally nonhomologous to zero in `X_G`. Let `F₀` be the component of a point `x` of `F`.
Then `F₀` is open in `F`, and `(F₀, F₀ ∩ A)` is a Poincaré duality pair over `ℤ_p` of a formal
dimension `r ≤ n`. If `p ≠ 2`, then `n − r` is even. If `r = n`, then `F` is connected, and the
restrictions `Ȟ^*(X; ℤ_p) → Ȟ^*(F; ℤ_p)` and `Ȟ^*(X, A; ℤ_p) → Ȟ^*(F, F ∩ A; ℤ_p)` are
isomorphisms.

The book states this also for the circle group with rational coefficients; see
`theorem_VII_6_1_circle`. -/
theorem theorem_VII_6_1 [ParacompactSpace X] (hX : Finitistic X) (x : fixedPoints G X) :
    IsClopen (connectedComponent x) ∧ ∃ r ≤ n,
      IsPoincareDualityPair (ZMod p) (connectedComponent x)
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) r ∧ (p ≠ 2 → Even (n - r)) ∧
      (r = n → ConnectedSpace (fixedPoints G X) ∧ ∀ i,
        Function.Bijective (relMap (k := ZMod p) (X := fixedPoints G X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' (∅ : Set X))) i) ∧
        Function.Bijective (relMap (k := ZMod p) (X := fixedPoints G X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' A)) i)) :=
  isPoincareDualityPair_fixedPoints hG hX hP hA hT x

/-- **Lemma VII.6.2** (p. 401). Let `G` of prime order `p` act on `X`, and let `(X, A)`, `A`
invariant, be a Poincaré duality pair over `ℤ_p`. If `X` is totally nonhomologous to zero in `X_G`,
then `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`. The space `X` need not be
finitistic.

The book states this also for the circle group with rational coefficients; see
`lemma_VII_6_2_circle`. -/
theorem lemma_VII_6_2 : TotallyNonhomologous (G := G) p A :=
  totallyNonhomologous_pair hG hP hA hT

variable (φ : ∀ i, PairGroup (ZMod p) X A i →ₗ[ZMod p] HG p G A i)
  (hφ : ∀ i a, (toCech (G := G) A (Fp.{u} p) i).hom (φ i a) = a)

include hφ

/-- **Lemma VII.6.3** (p. 402). In the situation of Theorem VII.6.1 let
`φ : Ȟ^*(X, A; ℤ_p) → Ȟ_G^*(X, A; ℤ_p)` be a cohomology extension of the fibre, that is, a linear
section of the restriction to the fibre, let `x ∈ F`, and let `s ∑ tⁱ φ(aᵢ)` be a homogeneous
element with `a₀ ≠ 0` and `d = deg a₀ < n`, so that `deg aᵢ = d − 2i`. Then there is an element
`α ∈ Ȟ_G^*(X, {x}; ℤ_p)` of positive degree with `0 ≠ i^*(α) ∈ Ȟ^*(X, {x}; ℤ_p)` such that
`0 ≠ s α ∑ tⁱ φ(aᵢ)`. The product has the degree `n + 1`.

Here `g` is a generator of `G`, and `s = sOne p hG g hg`, `t = tTwo p hG g hg` are the generators of
`H¹(BG; ℤ_p)` and `H²(BG; ℤ_p)`; `tSum hG φ g hg d a` is the sum `∑ tⁱ φ(aᵢ)`. This form holds for
all primes; the form for `p = 2` with the generator `t` of degree one is `lemma_VII_6_3_two`. The
space `X` need not be finitistic. The book states the lemma also for the circle group with rational
coefficients; see `lemma_VII_6_3_circle`. -/
theorem lemma_VII_6_3 (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (x : fixedPoints G X)
    {d : ℕ} (hd : d < n) (a : ∀ i, PairGroup (ZMod p) X A (d - 2 * i)) (ha : a 0 ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + d = n) (α : HG p G ({x.1} : Set X) j),
      (toCech (G := G) ({x.1} : Set X) (Fp.{u} p) j).hom α ≠ 0 ∧
      act Set.univ A (trivialCoeff G (Fp.{u} p)) (rfl : 1 + n = 1 + n) (sOne p hG g hg)
        (pointedCup x.1 h α (tSum hG φ g hg d a)) ≠ 0 := by
  obtain ⟨j, hj, h, α, h₁, -, h₂⟩ :=
    exists_class_vanishing_at_point_sum hG hP hA hT φ hφ g hg x hd a ha
  exact ⟨j, hj, h, α, h₁, h₂⟩

end Duality

/-- **Lemma VII.6.3 for `p = 2`** (p. 402): the statement of `lemma_VII_6_3` without the factor `s`
and with the generator `t` of `H¹(BG; ℤ₂)`. Let `∑ tⁱ φ(aᵢ)` be homogeneous with `a₀ ≠ 0` and
`d = deg a₀ < n`, so that `deg aᵢ = d − i`. Then there is an element `α ∈ Ȟ_G^*(X, {x}; ℤ₂)` of
positive degree with `0 ≠ i^*(α) ∈ Ȟ^*(X, {x}; ℤ₂)` such that `0 ≠ α ∑ tⁱ φ(aᵢ)`. Here `W.w i` is
the class `tⁱ ∈ Hⁱ(BG; ℤ₂)`, and `wSum φ W d a` is the sum `∑ tⁱ φ(aᵢ)`. -/
theorem lemma_VII_6_3_two {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u}
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X} {n : ℕ}
    (hP : IsPoincareDualityPair (ZMod 2) X A n) (hA : ∀ g : G, g • A ⊆ A)
    (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X))
    (φ : ∀ i, PairGroup (ZMod 2) X A i →ₗ[ZMod 2] HG 2 G A i)
    (hφ : ∀ i a, (toCech (G := G) A (Fp.{u} 2) i).hom (φ i a) = a)
    (W : ClassifyingGenerators.{u} 2 G) (x : fixedPoints G X) {d : ℕ} (hd : d < n)
    (a : ∀ i, PairGroup (ZMod 2) X A (d - i)) (ha : a 0 ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + d = n) (α : HG 2 G ({x.1} : Set X) j),
      (toCech (G := G) ({x.1} : Set X) (Fp.{u} 2) j).hom α ≠ 0 ∧
      pointedCup x.1 h α (wSum φ W d a) ≠ 0 :=
  exists_class_vanishing_at_point_wSum hG hP hA hT φ hφ W x hd a ha

/-- **The unit spheres** (Section VII.8, p. 410): the product `Sⁿ × Sᵐ`, `n, m ≥ 0`, has the
property `IsCohomologySphereProduct (ZMod 2) _ n m` that stands for `X ∼₂ Sⁿ × Sᵐ` in
Theorem VII.8.1. -/
theorem sphere_prod_sphere (n m : ℕ) :
    IsCohomologySphereProduct (ZMod 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) n m :=
  isCohomologySphereProduct_spheres 2 n m

/-- **Theorem VII.8.1** (p. 410). Let `G = ℤ₂` act on the finitistic space `X ∼₂ Sⁿ × Sᵐ`, `n ≤ m`,
with `F ≠ ∅`. Then one of the following possibilities holds:

1. `F ∼₂ S^q × S^r`, `0 ≤ q ≤ n`, `0 ≤ r ≤ m`;
2. `F ∼₂ P²(q) # −P²(q)`, `n ≥ q ≥ 1`, that is, the ring is generated by `u`, `v` of degree `q` with
   `u v = 0` and `u² = −v² ≠ 0`;
3. `F ∼₂ P³(q)`, `n > q ≥ 1`;
4. `F ∼₂ point + P²(q)`, `n > q ≥ 1`;
5. `F ∼₂ S^q + S^r`, `0 ≤ q ≤ m`, `0 ≤ r ≤ m`;
6. `F ∼₂ S^q`.

In case 2 the book gives the values `q = 1, 2, 4, 8`. That `q` is one of these numbers, here and for
the spaces `P²(q)` and `P³(q)`, is the theorem of Adams on maps of Hopf invariant one; it is
part of `theorem_VII_8_1_degrees` in `ChapterVII/ProductInvolutions.lean`. In the cases 4 and 5
the summands are open and closed subsets of `F`. -/
theorem theorem_VII_8_1 {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : Finitistic X) {n m : ℕ} (hnm : n ≤ m) (h : IsCohomologySphereProduct (ZMod 2) X n m)
    (hF : (fixedPoints G X).Nonempty) :
    (∃ q ≤ n, ∃ r ≤ m, IsCohomologySphereProduct (ZMod 2) (fixedPoints G X) q r) ∨
    (∃ q, 1 ≤ q ∧ q ≤ n ∧ IsCohomologyProjectiveSum (ZMod 2) (fixedPoints G X) q) ∨
    (∃ q, 1 ≤ q ∧ q < n ∧ IsCohomologyProjectiveSpace (ZMod 2) (fixedPoints G X) 3 q) ∨
    (∃ q, 1 ≤ q ∧ q < n ∧ ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologyDisk 2 ↥Dᶜ ∅ 0 ∧ IsCohomologyProjectiveSpace (ZMod 2) D 2 q) ∨
    (∃ q ≤ m, ∃ r ≤ m, ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologySphere 2 D q ∧ IsModCohomologySphere 2 ↥Dᶜ r) ∨
    ∃ q, IsModCohomologySphere 2 (fixedPoints G X) q :=
  have : Nonempty (fixedPoints G X) := hF.to_subtype
  involution_sphereProduct hG hX hnm h

end CompactTransformationGroups
