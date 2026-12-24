module

public import TopComb.AdditiveInvariant.GComplex.Objects
public import TopComb.GCW.ClassicalCW
public import TopComb.GCW.FixedPoints
public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.BurnsideRing.GSet
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# The Euler characteristic of `X^H/NH`

Let `X` be a finite `G`-complex, `G` a compact group, and `H` a closed subgroup with normalizer
`NH`. A cell `G/K × Dⁿ` of `X` contributes to the orbit space `X^H/NH` one `n`-cell for each orbit
of `NH` on `(G/K)^H`. If these numbers are finite, `X^H/NH` is a finite CW complex, and

  `χ(X^H/NH) = ∑ (-1)ⁿ |NH \ (G/K)^H|`,

the sum over the cells `G/K × Dⁿ` of `X` (`TopComb.eulerChar_fixedOrbitSpace`).

* `TopComb.FiniteFixedOrbits G`: for all closed subgroups `H`, `K` of `G`, the normalizer `NH` has
  finitely many orbits on `(G/K)^H`. This holds for finite groups and for compact Lie groups
  (T. tom Dieck, *Transformation Groups*, I(5.10); `FiniteFixedOrbits.of_lieGroup`).
* `TopComb.fixedOrbitNumber H o`: the number `|NH \ (G/K)^H|` for a type `o = (K)`.
* `TopComb.FixedOrbitSpace H X = X^H/NH`.
* `TopComb.RelGCWComplex.exists_orbitCW`: the orbit space of a `G`-complex is a CW complex with one
  `n`-cell for each `n`-cell of the `G`-complex (II(1.17), Exercise 2), in every universe.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped Pointwise ContDiff

namespace TopComb

universe u v w

/-! ### Orbit spaces -/

section Orbit

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- **The orbit space of a `G`-complex is a CW complex** with one `n`-cell for each `n`-cell of the
`G`-complex, for every presentation of the `n`-cells (tom Dieck II(1.17), Exercise 2). -/
theorem RelGCWComplex.exists_orbitCW (K : GCWComplex.{u, u} G (univ : Set X))
    [T2Space (orbitRel.Quotient G X)] :
    ∃ _ : CWComplex (univ : Set (orbitRel.Quotient G X)),
      ∀ n (c : GCellAttachment.{u, u, w} G (K.skeletonLT n) (K.skeletonLT (n + 1)) n),
        Nonempty (RelCWComplex.cell (univ : Set (orbitRel.Quotient G X)) n ≃ c.ι) := by
  have : ContinuousSMul PUnit.{u + 1} (orbitRel.Quotient G X) := ⟨continuous_snd⟩
  let L : GCWComplex PUnit.{u + 1} (univ : Set (orbitRel.Quotient G X)) :=
    K.toOrbitSpace.copy (by rw [image_univ]; exact (Quotient.mk_surjective.range_eq).symm)
      (image_empty _).symm
  let : RelCWComplex (univ : Set (orbitRel.Quotient G X)) ∅ := L.toRelCWComplex
  refine ⟨RelCWComplex.toCWComplex _, fun n c ↦ ?_⟩
  obtain ⟨e, -⟩ := c.toOrbitSpace.exists_equiv (L.cells n)
    (isClosed_image_toOrbit (fun g _ h ↦ K.smul_mem_skeletonLT g h) (K.isClosed_skeletonLT n))
    (L.isClosed_skeletonLT n) (f := id) (r := id) continuousOn_id continuousOn_id
    (fun _ _ _ ↦ rfl) (image_id _) (fun _ _ ↦ rfl) Subset.rfl
    (fun j _ x hx ↦ ⟨c.toOrbitSpace.openCell_subset j hx,
      disjoint_left.1 (c.toOrbitSpace.openCell_disjoint_base j) hx⟩)
  have hU : ∀ j, Nonempty (Unique (PUnit.{u + 1} ⧸ (L.cells n).isotropy j)) := fun j ↦
    ⟨⟨⟨((1 : PUnit.{u + 1}) : PUnit.{u + 1} ⧸ _)⟩, fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rfl⟩⟩
  have : ∀ j, Unique (PUnit.{u + 1} ⧸ (L.cells n).isotropy j) := fun j ↦ (hU j).some
  have h1 : (L.cells n).OrdCell ≃ (L.cells n).ι := Equiv.sigmaUnique _ _
  exact ⟨h1.trans (e.trans (Equiv.subtypeUnivEquiv fun j x hx ↦
    ⟨c.toOrbitSpace.openCell_subset j hx,
      disjoint_left.1 (c.toOrbitSpace.openCell_disjoint_base j) hx⟩))⟩

end Orbit

/-! ### The number of orbits of `NH` on `(G/K)^H` -/

section Number

variable {G : Type u} [Group G] (H : Subgroup G)

/-- Conjugate subgroups `K` have the same number of orbits of `NH` on `(G/K)^H`. -/
theorem nonempty_fixedOrbits_equiv {K L : Subgroup G} (h : K.IsConjugate L) : Nonempty
    (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K) ≃
      orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H L)) := by
  let e := quotientEquivOfIsConjugate h
  have he : ∀ (g : G) (q : G ⧸ K), e (g • q) = g • e q := e.map_smul'
  let e' : fixedPointsNormalizer H K ≃ fixedPointsNormalizer H L :=
    e.toEquiv.subtypeEquiv fun q ↦ forall₂_congr fun k _ ↦ by
      change k • q = q ↔ k • e q = e q
      rw [← he]
      exact e.toEquiv.injective.eq_iff.symm
  have he' : ∀ (n : Subgroup.normalizer (H : Set G)) q, e' (n • q) = n • e' q := fun n q ↦
    Subtype.ext (he n q)
  refine ⟨Quotient.congr e' fun p q ↦ ?_⟩
  change p ∈ orbit _ q ↔ e' p ∈ orbit _ (e' q)
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, (he' n q).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, e'.injective ((he' n q).trans hn)⟩

/-- The number `|NH \ (G/K)^H|` of orbits of the normalizer `NH` on the fixed points `(G/K)^H`, for
a conjugacy class `o = (K)`; it is `0` if there are infinitely many. -/
def fixedOrbitNumber (o : OrbitType G) : ℕ :=
  Nat.card (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H o.out))

theorem fixedOrbitNumber_mk (K : Subgroup G) : fixedOrbitNumber H (OrbitType.mk K) =
    Nat.card (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K)) := by
  obtain ⟨e⟩ := nonempty_fixedOrbits_equiv H (OrbitType.mk_eq_mk_iff.1
    (Quotient.out_eq (OrbitType.mk K)))
  exact Nat.card_congr e

/-- `NH` has one orbit on `(G/H)^H`, if `H` is not conjugate to a proper subgroup of itself. -/
theorem fixedOrbitNumber_self (h : ∀ g : G, (∀ k ∈ H, g⁻¹ * k * g ∈ H) →
    g ∈ Subgroup.normalizer (H : Set G)) : fixedOrbitNumber H (OrbitType.mk H) = 1 := by
  rw [fixedOrbitNumber_mk, Nat.card_eq_one_iff_unique]
  let q₀ : fixedPointsNormalizer H H :=
    ⟨((1 : G) : G ⧸ H), (mem_fixedPointsNormalizer_mk_iff _).2 fun k hk ↦ by simpa using hk⟩
  have hq : ∀ q : fixedPointsNormalizer H H, ∃ n : Subgroup.normalizer (H : Set G),
      n • q₀ = q := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨⟨g, h g ((mem_fixedPointsNormalizer_mk_iff g).1 hq)⟩, Subtype.ext ?_⟩
    change g • ((1 : G) : G ⧸ H) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨Quotient.mk _ q₀⟩⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      obtain ⟨n, rfl⟩ := hq a
      obtain ⟨m, rfl⟩ := hq b
      exact Quotient.sound (s := orbitRel _ _) ⟨n * m⁻¹, by simp [mul_smul]⟩

/-- `(G/K)^H` is empty unless `H` is subconjugate to `K`. -/
theorem fixedOrbitNumber_eq_zero {K : Subgroup G} (h : ¬ H.IsSubconjugate K) :
    fixedOrbitNumber H (OrbitType.mk K) = 0 := by
  rw [fixedOrbitNumber_mk]
  have : IsEmpty (fixedPointsNormalizer H K) := ⟨fun ⟨q, hq⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine h ⟨g⁻¹, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    simpa [MulAut.smul_def] using (mem_fixedPointsNormalizer_mk_iff g).1 hq k hk⟩
  have : IsEmpty (orbitRel.Quotient (Subgroup.normalizer (H : Set G))
      (fixedPointsNormalizer H K)) := Quotient.instIsEmpty
  exact Nat.card_of_isEmpty

end Number

/-! ### The Euler characteristic -/

/-- For all closed subgroups `H` and `K` of `G`, the normalizer `NH` has finitely many orbits on the
fixed point set `(G/K)^H`. This holds for finite groups and compact Lie groups. -/
class FiniteFixedOrbits (G : Type u) [Group G] [TopologicalSpace G] : Prop where
  finite : ∀ H K : Subgroup G, IsClosed (H : Set G) → IsClosed (K : Set G) →
    Finite (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K))

instance (G : Type u) [Group G] [TopologicalSpace G] [Finite G] : FiniteFixedOrbits G :=
  ⟨fun _ _ _ _ ↦ Quotient.finite _⟩

/-- Compact Lie groups have the finiteness property `FiniteFixedOrbits` (tom Dieck I(5.10)). -/
theorem FiniteFixedOrbits.of_lieGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    {G : Type u} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] : FiniteFixedOrbits G :=
  ⟨fun _ _ hH hK ↦ finite_orbitRel_fixedPointsNormalizer_of_lieGroup I hH hK⟩

/-- The space `X^H/NH`: the orbit space of the normalizer `NH` on the fixed point set `X^H`. (The
subgroup `H` acts trivially on `X^H`, so that this is also the orbit space of `NH/H`.) -/
abbrev FixedOrbitSpace {G : Type u} [Group G] (H : Subgroup G) (X : Type u) [MulAction G X] :
    Type u :=
  orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X)

/-- An alternating sum over the elements of a graded finite set. -/
theorem finsum_neg_one_pow_mul_card {ι : ℕ → Type*} [Finite (Σ n, ι n)] {F : ∀ n, ι n → Type*}
    [∀ n j, Finite (F n j)] :
    ∑ᶠ n, (-1 : ℤ) ^ n * Nat.card (Σ j, F n j) =
      ∑ᶠ p : Σ n, ι n, (-1 : ℤ) ^ p.1 * Nat.card (F p.1 p.2) := by
  classical
  have : ∀ n, Finite (ι n) := fun n ↦ Finite.of_injective (Sigma.mk n) sigma_mk_injective
  have : ∀ n, Fintype (ι n) := fun n ↦ Fintype.ofFinite _
  have : Fintype (Σ n, ι n) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ : ∃ N, ∀ p : Σ n, ι n, p.1 < N := by
    obtain ⟨N, hN⟩ := (finite_range fun p : Σ n, ι n ↦ p.1).bddAbove
    exact ⟨N + 1, fun p ↦ Nat.lt_succ_of_le (hN ⟨p, rfl⟩)⟩
  have h1 : (Finset.univ : Finset (Σ n, ι n)) =
      (Finset.range N).sigma fun n ↦ (Finset.univ : Finset (ι n)) := by
    ext p
    simp [hN p]
  rw [finsum_eq_sum_of_fintype (α := Σ n, ι n), h1, Finset.sum_sigma,
    finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Nat.card_sigma, Nat.cast_sum, Finset.mul_sum]
  · intro n hn
    by_contra h
    have : IsEmpty (ι n) := ⟨fun j ↦ h (Finset.coe_range N ▸ hN ⟨n, j⟩)⟩
    simp at hn

namespace FiniteGComplex

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The space of a `G`-complex is a Hausdorff space. -/
theorem t2Space (X : FiniteGComplex G) : T2Space X.space := by
  have : T2Space (univ : Set X.space) := X.complex.t2Space
  exact (Homeomorph.Set.univ X.space).symm.isEmbedding.t2Space

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]

open Topology in
/-- **The CW structure of `X^H/NH`**: a cell `G/K × Dⁿ` of `X` contributes one `n`-cell for each
orbit of `NH` on `(G/K)^H`. -/
theorem exists_fixedOrbitCW (X : FiniteGComplex G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    T2Space (FixedOrbitSpace H X.space) ∧
      ∃ _ : CWComplex (univ : Set (FixedOrbitSpace H X.space)),
        ∀ n, Nonempty (RelCWComplex.cell (univ : Set (FixedOrbitSpace H X.space)) n ≃
          Σ j : X.complex.cell n, (X.complex.cells n).FixedOrbit H j) := by
  have := X.t2Space
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_normalizer hH).isCompact
  have : T2Space (FixedOrbitSpace H X.space) := t2Space_orbitRel_quotient
  refine ⟨this, ?_⟩
  let S := fixedSubMulAction H X.space
  have hS : (S : Set X.space) = univ ∩ MulAction.fixedPoints H X.space := by
    ext x
    exact ⟨fun h ↦ ⟨trivial, fun k ↦ h k.1 k.2⟩, fun h k hk ↦ h.2 ⟨k, hk⟩⟩
  have hfin := fun L hL ↦ FiniteFixedOrbits.finite (G := G) H L hH hL
  let K₁ : RelGCWComplex (Subgroup.normalizer (H : Set G)) (S : Set X.space) ∅ :=
    (X.complex.fixedPoints H hH hfin).copy hS (empty_inter _).symm
  let K₂ : GCWComplex (Subgroup.normalizer (H : Set G)) (univ : Set S) :=
    (RelGCWComplex.toSubtype K₁).copy rfl preimage_empty.symm
  obtain ⟨C, hC⟩ := K₂.exists_orbitCW
  refine ⟨C, fun n ↦ ?_⟩
  let c := ((X.complex.cells n).fixedPoints H hH fun j ↦
    hfin _ ((X.complex.cells n).isClosed_isotropy j)).toSubtype S
      (inter_subset_inter_left _ (subset_univ _) |>.trans hS.symm.subset) (by
        rw [hS, univ_inter]
        exact isClosed_fixedPoints_of_subgroup H)
  exact hC n c

variable (X : FiniteGComplex G) {H : Subgroup G} (hH : IsClosed (H : Set G))
include hH

/-- The CW complex `X^H/NH` is finite, with alternating number of cells the sum of
`(-1)ⁿ |NH \ (G/K)^H|`. -/
theorem exists_finite_fixedOrbitCW : TauCeti.FiniteCWType (FixedOrbitSpace H X.space) ∧
    ∀ [TauCeti.FiniteCWType (FixedOrbitSpace H X.space)],
      TauCeti.eulerChar (FixedOrbitSpace H X.space) =
        X.cellSum fun o ↦ (fixedOrbitNumber H o : ℤ) := by
  obtain ⟨hT, C, hC⟩ := X.exists_fixedOrbitCW hH
  have hF : ∀ n (j : X.complex.cell n), Finite ((X.complex.cells n).FixedOrbit H j) := fun n j ↦
    FiniteFixedOrbits.finite _ _ hH ((X.complex.cells n).isClosed_isotropy j)
  have hX : Finite (Σ n, X.complex.cell n) := X.finite
  have hfin : Finite (Σ n, RelCWComplex.cell (univ : Set (FixedOrbitSpace H X.space)) n) :=
    Finite.of_equiv (Σ p : Σ n, X.complex.cell n, (X.complex.cells p.1).FixedOrbit H p.2)
      ((Equiv.sigmaAssoc fun n j ↦ (X.complex.cells n).FixedOrbit H j).trans
        (Equiv.sigmaCongrRight fun n ↦ (hC n).some.symm))
  have := RelCWComplex.finite_of_finite_cells hfin
  refine ⟨⟨_, _, hT, univ, C, this, ⟨(Homeomorph.Set.univ _).symm.toHomotopyEquiv⟩⟩, ?_⟩
  intro _
  rw [TauCeti.eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv,
    TauCeti.cwEulerChar_def, cellSum, RelGCWComplex.cellSum]
  have h1 : ∀ n, Nat.card (RelCWComplex.cell (univ : Set (FixedOrbitSpace H X.space)) n) =
      Nat.card (Σ j : X.complex.cell n, (X.complex.cells n).FixedOrbit H j) := fun n ↦
    Nat.card_congr (hC n).some
  simp_rw [h1]
  refine (finsum_neg_one_pow_mul_card (ι := X.complex.cell)
    (F := fun n j ↦ (X.complex.cells n).FixedOrbit H j)).trans (finsum_congr fun p ↦ ?_)
  rw [smul_eq_mul, RelGCWComplex.Cells.type, fixedOrbitNumber_mk]

/-- `X^H/NH` has the homotopy type of a finite CW complex (it is one). -/
theorem finiteCWType_fixedOrbitSpace : TauCeti.FiniteCWType (FixedOrbitSpace H X.space) :=
  (X.exists_finite_fixedOrbitCW hH).1

/-- **The Euler characteristic of `X^H/NH`** is the sum of `(-1)ⁿ |NH \ (G/K)^H|` over the cells
`G/K × Dⁿ` of `X`. -/
theorem eulerChar_fixedOrbitSpace [TauCeti.FiniteCWType (FixedOrbitSpace H X.space)] :
    TauCeti.eulerChar (FixedOrbitSpace H X.space) =
      X.cellSum fun o ↦ (fixedOrbitNumber H o : ℤ) :=
  (X.exists_finite_fixedOrbitCW hH).2

end FiniteGComplex

end TopComb
