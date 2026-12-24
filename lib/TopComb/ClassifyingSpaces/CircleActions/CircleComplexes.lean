module

public import TopComb.ClassifyingSpaces.CircleActions.JoinBorel
public import TopComb.ClassifyingSpaces.CircleActions.OrbitCovers
public import TopComb.ClassifyingSpaces.Circle.CircleSpecialization
public import TopComb.GCW.BorelFixedCells
public import TopComb.GCW.Topology
import TopComb.Cech.CircleIsotropy

/-!
# Localization for circle actions on complexes

Let `X` be an `S¹`-complex of bounded dimension in which finitely many isotropy groups occur. Then
`X^{S¹}` is a subcomplex, hence a taut subset for Borel cohomology, and `X ∖ X^{S¹}` is covered by
finitely many open invariant sets with equivariant maps to orbits with finite isotropy group. So the
localization theorem for the powers of `t ∈ H²(BS¹; K)` holds without further hypotheses. See
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(3.8) and (4.15).

* `TopComb.CircleBorel.isCircleTaut_of_isGCofibration`: equivariant cofibrations are taut;
* `TopComb.CircleBorel.isCircleLocalIso_of_relGCWComplex`: localization for relative complexes whose
  cells have finite isotropy groups;
* `TopComb.CircleBorel.isCircleTaut_fixedSet_of_complex`,
  `TopComb.CircleBorel.isFiniteSubgroupType_compl_of_complex`,
  `TopComb.CircleBorel.isCircleLocalIso_of_complex`: the fixed point set of an `S¹`-complex.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti

namespace TopComb.CircleBorel

/-- A closed subgroup of the circle other than the whole circle is finite. -/
theorem finite_of_isClosed_circle {H : Subgroup Circle} (hH : IsClosed (H : Set Circle))
    (hne : H ≠ ⊤) : Finite H := by
  obtain ⟨k, hk, hHk⟩ := Cech.exists_pow_eq_one_of_isClosed_circle hH hne
  have hle : H ≤ Cech.circleRoots k := fun z hz ↦ Cech.mem_circleRoots.2 (hHk z hz)
  have := Cech.finite_circleRoots hk
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- An invariant subset whose inclusion is an equivariant cofibration is taut for Borel cohomology,
with coefficients in any commutative ring. -/
theorem isCircleTaut_of_isGCofibration (K : Type) [CommRing K] (A : SubMulAction Circle X)
    (h : IsGCofibration Circle (A : Set X)) : IsCircleTaut K A :=
  JoinBorel.isTaut_of_cofibration K A h

section Relative

variable {A : SubMulAction Circle X} (L : RelGCWComplex Circle univ (A : Set X))

/-- The complement of the base of a relative `S¹`-complex of bounded dimension whose cells have
finitely many isotropy groups, all of them finite, has finite subgroup type. -/
theorem isFiniteSubgroupType_compl_of_relGCWComplex {d : ℕ} (hd : L.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : L.cell n, L.isotropy n j = H}.Finite)
    (hiso : ∀ n (j : L.cell n), Finite (L.isotropy n j)) :
    IsFiniteSubgroupType (subMulActionCompl A) := by
  obtain ⟨r, U, H, ho, hcov, hH, hf⟩ := JoinBorel.exists_orbitCover L hd hfin
  refine ⟨r, U, H, ho, hcov, fun i ↦ ?_, hf⟩
  obtain ⟨n, j, hj⟩ := hH i
  exact hj ▸ hiso n j

/-- **Localization for relative `S¹`-complexes.** If `(X, A)` is a relative `S¹`-complex of bounded
dimension whose cells have finitely many isotropy groups, all of them finite, then the restriction
`H^*(X_G; K) → H^*(A_G; K)` is an isomorphism after inverting `t`, for every field `K` of
characteristic zero. -/
theorem isCircleLocalIso_of_relGCWComplex (K : Type) [Field K] [CharZero K] {d : ℕ}
    (hd : L.skeletonLT d = univ) (hfin : {H | ∃ n, ∃ j : L.cell n, L.isotropy n j = H}.Finite)
    (hiso : ∀ n (j : L.cell n), Finite (L.isotropy n j)) : IsCircleLocalIso K A :=
  circleLocalization L.isClosed_base (isCircleTaut_of_isGCofibration K A L.isGCofibration)
    (isFiniteSubgroupType_compl_of_relGCWComplex L hd hfin hiso)

end Relative

section Complex

variable (L : GCWComplex Circle (univ : Set X))

omit [ContinuousSMul Circle X] in
/-- The fixed point set of a `G`-complex is a subcomplex. -/
theorem isSubcomplex_fixedSet :
    L.IsSubcomplex (fixedSetSubMulAction Circle X : Set X) ∅ := by
  have h := ElementaryLocalization.fixed_subcomplex L ⊤
  convert h using 1
  ext x
  exact ⟨fun hx ↦ (ElementaryLocalization.mem_fixed _ x).2 fun g _ ↦ hx g,
    fun hx g ↦ (ElementaryLocalization.mem_fixed _ x).1 hx (Subgroup.mem_top g)⟩

/-- An `S¹`-complex as a relative complex over its fixed point set. -/
def relFixedSet : RelGCWComplex Circle univ (fixedSetSubMulAction Circle X : Set X) :=
  (isSubcomplex_fixedSet L).rel

include L in
/-- An `S¹`-complex is a Hausdorff space. -/
theorem t2Space_of_complex : T2Space X := by
  have := L.t2Space
  exact (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

include L in
/-- **The fixed point set of an `S¹`-complex is taut** for Borel cohomology, with coefficients in
any commutative ring. -/
theorem isCircleTaut_fixedSet_of_complex (K : Type) [CommRing K] :
    IsCircleTaut K (fixedSetSubMulAction Circle X) :=
  isCircleTaut_of_isGCofibration K _ (relFixedSet L).isGCofibration

/-- **The complement of the fixed point set has finite subgroup type**, for an `S¹`-complex of
bounded dimension with finitely many isotropy groups. -/
theorem isFiniteSubgroupType_compl_of_complex {d : ℕ} (hd : L.skeletonLT d = univ)
    (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite) :
    IsFiniteSubgroupType (subMulActionCompl (fixedSetSubMulAction Circle X)) := by
  have := t2Space_of_complex L
  refine isFiniteSubgroupType_compl_of_relGCWComplex (relFixedSet L) (d := d) ?_ ?_ fun n j ↦ ?_
  · change (fixedSetSubMulAction Circle X : Set X) ∪ L.skeletonLT d = univ
    rw [hd, union_univ]
  · refine hfin.subset ?_
    rintro H ⟨n, j, rfl⟩
    obtain ⟨x, -, hx⟩ := JoinBorel.exists_stabilizer_eq_isotropy (relFixedSet L) n j
    exact ⟨x, hx⟩
  · obtain ⟨x, hx, he⟩ := JoinBorel.exists_stabilizer_eq_isotropy (relFixedSet L) n j
    rw [← he]
    refine finite_of_isClosed_circle (isClosed_stabilizer
      (continuous_id.smul continuous_const)) fun h ↦ hx fun g ↦ ?_
    exact h.symm.le (Subgroup.mem_top g)

/-- **The localization theorem for `S¹`-complexes** (T. tom Dieck, *Transformation Groups*,
III.(3.8)). If `X` is an `S¹`-complex of bounded dimension with finitely many isotropy groups, then
the restriction `H^*(X_G; K) → H^*((X^G)_G; K)`, `G = S¹`, is an isomorphism after inverting `t`,
for every field `K` of characteristic zero. -/
theorem isCircleLocalIso_of_complex (K : Type) [Field K] [CharZero K] {d : ℕ}
    (hd : L.skeletonLT d = univ)
    (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite) :
    IsCircleLocalIso K (fixedSetSubMulAction Circle X) :=
  circleLocalization (relFixedSet L).isClosed_base (isCircleTaut_fixedSet_of_complex L K)
    (isFiniteSubgroupType_compl_of_complex L hd hfin)

end Complex

end TopComb.CircleBorel
