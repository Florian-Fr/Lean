module

public import TopComb.AdditiveInvariant.GComplex.Free
public import TopComb.AdditiveInvariant.GComplex.OrbitProduct

/-!
# Chapter IV, Section 1: the universal additive invariant of finite `G`-complexes

T. tom Dieck, *Transformation Groups*, IV (1.1)–(1.9), pp. 227–229.

* A finite `G`-complex is `TopComb.FiniteGComplex G`: a `G`-space `X.space` with the structure
  `X.complex` of a `G`-CW complex with finitely many cells. A pointed finite `G`-complex is
  `TopComb.PointedFiniteGComplex G`: a pointed `G`-space with the structure of a relative
  `G`-complex `(X, pt)` with finitely many cells; the base point is a `0`-cell of type `G/G`.
  `X.plus` is `X⁺`, and `FiniteGComplex.orbit H hH` is `G/H` for a closed subgroup `H`.
* The additive invariants of (1.1) are `TopComb.FiniteAdditiveInvariant G M`, those of (1.5) are
  `TopComb.PointedAdditiveInvariant G M`, and `U(G)` is `TopComb.UniversalAdditiveGroup G`: the free
  abelian group on the pointed `G`-homotopy types of pointed finite `G`-complexes modulo the
  elements `[A] - [X] + [X/A]`, with `u(X) = UniversalAdditiveGroup.of G X`.
* The group. In (1.1)–(1.5) `G` is a locally compact topological group. In (1.6)–(1.9) it is a
  compact Hausdorff group such that `NH` has finitely many orbits on `(G/K)^H` for all closed
  subgroups `H`, `K` (`TopComb.FiniteFixedOrbits G`); this holds for finite groups (by an instance)
  and for compact Lie groups (`finiteFixedOrbits_IV_1_6`, from I(5.10)).
* Conjugacy classes of closed subgroups are `TopComb.ClosedOrbitType G`, and `.mk H hH` is `(H)`.
* (1.3) and (1.4) are stated for all structures of finite `G`-complexes on the spaces `G/H × Sⁿ` and
  `G/H × Dⁿ`; such structures exist (`display_IV_1_4_exists`). The sphere is written as the unit
  sphere `S^{n-1}` of `ℝⁿ`, so that `n ≥ 0` corresponds to `n ≥ -1` in the book.
-/

@[expose] public section

open Set Topology CategoryTheory Metric TopComb
open scoped ContDiff Manifold

namespace TomDieck

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **IV(1.1)** (p. 227), the axioms of an additive invariant of finite `G`-complexes. -/
theorem definition_IV_1_1 {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariant G M) :
    (∀ X Y : FiniteGComplex G, (∃ f : X.space ⟶ Y.space, GSpaceCat.IsGHomotopyEquiv f) →
      b X = b Y) ∧
    (∀ (Z : FiniteGComplex G) (X Y : Set Z.space) (hX : Z.complex.IsSubcomplex X ∅)
      (hY : Z.complex.IsSubcomplex Y ∅),
        b (.sub hX) + b (.sub hY) = b (.sub (hX.inter hY)) + b (.sub (hX.union hY))) ∧
    ∀ X : FiniteGComplex G, IsEmpty X.space → b X = 0 :=
  ⟨fun _ _ h ↦ b.congr h, fun _ _ _ hX hY ↦ b.union' hX hY, b.empty'⟩

section LocallyCompact

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- **IV(1.2), Proposition** (pp. 227–228): `b(X) = ∑ n(X, H) b(G/H)` with
`n(X, H) = ∑ (-1)ⁱ n(X, H, i)`, where `n(X, H, i)` is the number of `i`-cells of type `(H)`. The
sum is over the conjugacy classes of closed subgroups. -/
theorem proposition_IV_1_2 {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariant G M)
    (X : FiniteGComplex G) :
    b X = ∑ᶠ o : ClosedOrbitType G,
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Nat.card {p : X.complex.Cells // p.dim = i ∧ p.type = o.1}) •
        b (FiniteGComplex.orbit o.1.out o.2) :=
  b.eq_finsum_cellNumber X

/-- **IV(1.3)** (p. 228): if `Z` is obtained from the subcomplex `X` by attaching one `n`-cell `p`
of type `(H)`, then `b(Z) = b(X) + b(G/H × Dⁿ) - b(G/H × S^{n-1})`. -/
theorem display_IV_1_3 {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariant G M)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {Z : FiniteGComplex G} {X : Set Z.space}
    (hX : Z.complex.IsSubcomplex X ∅) (p : Z.complex.Cells)
    (hp : ∀ q : Z.complex.Cells, q.openCell ⊆ Xᶜ ↔ q = p) (htype : p.type = OrbitType.mk H)
    {D S : FiniteGComplex G}
    (d : D.space ≃ₜ (G ⧸ H) × closedBall (0 : EuclideanSpace ℝ (Fin p.dim)) 1)
    (hd : ∀ (g : G) y, d (g • y) = (g • (d y).1, (d y).2))
    (s : S.space ≃ₜ (G ⧸ H) × sphere (0 : EuclideanSpace ℝ (Fin p.dim)) 1)
    (hs : ∀ (g : G) y, s (g • y) = (g • (s y).1, (s y).2)) :
    b Z = b (.sub hX) + b D - b S :=
  b.apply_attach_eq hH hX p hp htype d hd s hs

/-- **IV(1.3)**, the consequence used for (1.2) (p. 228): in the situation of `display_IV_1_3`,
`b(Z) = b(X) + (-1)ⁿ b(G/H)`. -/
theorem display_IV_1_3_cell {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariant G M)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {Z : FiniteGComplex G} {X : Set Z.space}
    (hX : Z.complex.IsSubcomplex X ∅) (p : Z.complex.Cells)
    (hp : ∀ q : Z.complex.Cells, q.openCell ⊆ Xᶜ ↔ q = p) (htype : p.type = OrbitType.mk H) :
    b Z = b (.sub hX) + (-1 : ℤ) ^ p.dim • b (FiniteGComplex.orbit H hH) :=
  b.apply_attach hH hX p hp htype

/-- **IV(1.4)** (p. 228), with `n - 1` for `n`:
`b(G/H × S^{n-1}) = (1 + (-1)^{n-1}) b(G/H)` for `n ≥ 0`. The factor is written `1 - (-1)ⁿ`. -/
theorem display_IV_1_4 {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariant G M)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ} {Y : FiniteGComplex G}
    (e : Y.space ≃ₜ (G ⧸ H) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (he : ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2)) :
    b Y = (1 - (-1 : ℤ) ^ n) • b (FiniteGComplex.orbit H hH) :=
  b.apply_orbitProd_sphere hH e he

/-- The spaces `G/H × S^{n-1}` and `G/H × Dⁿ` in (1.3) and (1.4) are finite `G`-complexes. -/
theorem display_IV_1_4_exists {H : Subgroup G} (hH : IsClosed (H : Set G)) (n : ℕ) :
    (∃ (Y : FiniteGComplex G)
      (e : Y.space ≃ₜ (G ⧸ H) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2)) ∧
    ∃ (Y : FiniteGComplex G)
      (e : Y.space ≃ₜ (G ⧸ H) × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2) :=
  ⟨exists_orbitProd_sphere hH n, exists_orbitProd_disk hH n⟩

end LocallyCompact

/-- **IV(1.5)** (p. 228), the axioms of an additive invariant of pointed finite `G`-complexes. -/
theorem definition_IV_1_5 [LocallyCompactSpace G] {M : Type v} [AddCommGroup M]
    (b : PointedAdditiveInvariant G M) :
    (∀ X Y : PointedFiniteGComplex G, X.HomotopyEquivalent Y → b X = b Y) ∧
    ∀ (X : PointedFiniteGComplex G) (A : Set X.space) (hA : X.complex.IsSubcomplex A {X.pt}),
      b (.sub hA) - b X + b (.quot hA) = 0 :=
  ⟨fun _ _ h ↦ b.congr h, fun _ _ hA ↦ b.additive' hA⟩

/-- **IV(1.5), the universal additive invariant** (pp. 228–229): every additive invariant `b` is
`φ ∘ u` for a unique homomorphism `φ : U(G) → M`. -/
theorem universal_IV_1_5 [LocallyCompactSpace G] {M : Type v} [AddCommGroup M]
    (b : PointedAdditiveInvariant G M) :
    ∃! φ : UniversalAdditiveGroup G →+ M, ∀ X, b X = φ (UniversalAdditiveGroup.of G X) :=
  UniversalAdditiveGroup.existsUnique_lift b

/-- Compact Lie groups satisfy the hypothesis `FiniteFixedOrbits` of (1.6)–(1.9), by I(5.10). -/
theorem finiteFixedOrbits_IV_1_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    [ChartedSpace M G] [LieGroup I ∞ G] [CompactSpace G] : FiniteFixedOrbits G :=
  .of_lieGroup I

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]

/-- **IV(1.6)** (p. 229): `χ_H(X) = χ(X^H/NH) - 1` is an additive invariant of pointed finite
`G`-complexes, for every closed subgroup `H`. Here `X^H/NH` is a finite CW complex, and `χ` is its
Euler characteristic. -/
theorem display_IV_1_6 {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ b : PointedAdditiveInvariant G ℤ, ∀ X : PointedFiniteGComplex G,
      ∃ _ : TauCeti.FiniteCWType (FixedOrbitSpace H X.space),
        b X = TauCeti.eulerChar (FixedOrbitSpace H X.space) - 1 :=
  ⟨orbitEulerInvariant hH, fun X ↦ ⟨X.forget.finiteCWType_fixedOrbitSpace hH, rfl⟩⟩

/-- **IV(1.7)** (p. 229): the homomorphism `χ_H : U(G) → ℤ` (`TopComb.orbitEulerHom`), with
`χ_H(u(X)) = χ(X^H/NH) - 1`. -/
theorem display_IV_1_7 {H : Subgroup G} (hH : IsClosed (H : Set G)) (X : PointedFiniteGComplex G)
    [TauCeti.FiniteCWType (FixedOrbitSpace H X.space)] :
    orbitEulerHom hH (UniversalAdditiveGroup.of G X) =
      TauCeti.eulerChar (FixedOrbitSpace H X.space) - 1 :=
  (orbitEulerHom_of hH X).trans (X.orbitEuler_eq hH)

variable (G) in
/-- **IV(1.8), Proposition** (p. 229): `U(G)` is the free abelian group on the elements `u(G/H⁺)`,
where `H` runs through the conjugacy classes of closed subgroups. -/
theorem proposition_IV_1_8 :
    ∃ B : Module.Basis (ClosedOrbitType G) ℤ (UniversalAdditiveGroup G),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)),
        B (.mk H hH) = UniversalAdditiveGroup.of G (FiniteGComplex.orbit H hH).plus :=
  ⟨UniversalAdditiveGroup.basis G, fun _ hH ↦ UniversalAdditiveGroup.basis_mk hH⟩

/-- **IV(1.8)** for a compact Lie group. -/
theorem proposition_IV_1_8_lie {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ChartedSpace M G] [LieGroup I ∞ G] :
    ∃ B : Module.Basis (ClosedOrbitType G) ℤ (UniversalAdditiveGroup G),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)),
        B (.mk H hH) = UniversalAdditiveGroup.of G (FiniteGComplex.orbit H hH).plus :=
  have : FiniteFixedOrbits G := .of_lieGroup I
  proposition_IV_1_8 G

variable (G) in
/-- **IV(1.9), Corollary** (p. 229): the family `(χ_H)` is an injective homomorphism
`U(G) → ∏ ℤ`, the product over the conjugacy classes of closed subgroups. -/
theorem corollary_IV_1_9 :
    Function.Injective (AddMonoidHom.pi fun o : ClosedOrbitType G ↦ orbitEulerHom o.2 :
      UniversalAdditiveGroup G →+ ClosedOrbitType G → ℤ) :=
  UniversalAdditiveGroup.orbitEulerPi_injective G

end TomDieck
