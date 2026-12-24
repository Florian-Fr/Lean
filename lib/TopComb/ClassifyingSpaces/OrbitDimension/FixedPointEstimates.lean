module

public import TopComb.AdditiveInvariant.GComplex.Cells
public import TopComb.ClassifyingSpaces.CircleActions.CircleComplexes
public import TopComb.ClassifyingSpaces.OrbitDimension.RelativeComparison
public import TopComb.ClassifyingSpaces.OrbitDimension.TrivialAction
public import TopComb.EquivariantHomotopy.RelativeHomotopySets.CofibrationDeformation
public import TopComb.Mackey.OrdinaryTheory.CircleQuotients

/-!
# The estimates for the orbits of `S^q × X`

Let `X` be an `S¹`-complex with a subcomplex `A`, let `K` be a field and `S^q = S(ℂᵈ)`,
`q = 2 d - 1`. Let `F = X^H` be the fixed point set of a subgroup `H` of `S¹`. We assume that the
multiplication by `t` on `H^*_{S¹}(F, F ∩ A; K)` is injective, and that the spaces `ES¹/S¹_x`, `x`
outside `F ∪ A`, have the homology of a point with coefficients in `K`. Then, for `m` large,

* `dim Hᵐ(S^q ×_{S¹} (X, A)) = dim Hᵐ(S^q ×_{S¹} (F, F ∩ A)) + dim Hᵐ(S^q ×_{S¹} (X, F ∪ A))`,
* `dim H^{m - q}(X/S¹, (F ∪ A)/S¹) ≤ dim Hᵐ(S^q ×_{S¹} (X, F ∪ A))`.

For `H = S¹` and a field `K` of characteristic zero both assumptions hold for all complexes. This is
the case `p = 0` of (6.2) and (6.5) in T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.6, p. 219.

* `TopComb.OrbitDimension.hasCollar_of_isSubcomplex`: the condition on the deformation holds;
* `TopComb.OrbitDimension.bijective_borelProj`:
  `Hⁿ(X/S¹, B/S¹; K) ≅ Hⁿ_{S¹}(X, B; K)` for subcomplexes `B ⊇ F`;
* `TopComb.OrbitDimension.rankENat_split_of_complex`: (6.2);
* `TopComb.OrbitDimension.le_rankENat_of_complex`: (6.5);
* `TopComb.OrbitDimension.hasPointHomology_stabilizer`: the assumption for `H = S¹`.
-/

public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module
open TopComb.PairLocalization (H R pull rel)
open scoped unitInterval

namespace TopComb.OrbitDimension

open RelativeDouble OrbitPairs
open ElementaryLocalization (fixed fixed_subcomplex)

section Collar

variable {G X : Type} [CommGroup G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {A : SubMulAction G X}

/-- **Cofibrations** satisfy the condition on the deformation, for the fixed point sets of the
subgroups. -/
theorem hasCollar_of_isGCofibration (h : IsGCofibration G (A : Set X)) (N : Subgroup G) :
    HasCollar A (fixed N X) := by
  obtain ⟨Φ, φ, hΦ, hφ, h0, hA, hφA, h1⟩ := h.exists_invariant_deformation
  refine ⟨Φ, ⟨{x | φ x < 1}, fun g x hx ↦ (hφ g x).trans_lt hx⟩, hΦ, h0,
    fun t x hx ↦ (hA t x hx).symm ▸ hx, fun t x hx g ↦ ?_, isOpen_lt φ.continuous continuous_const,
    fun x hx ↦ ((hφA x).2 hx).trans_lt zero_lt_one, fun x hx ↦ h1 1 x le_top hx⟩
  exact (hΦ (g : G) t x).symm.trans (congrArg (fun y ↦ Φ (t, y)) (hx g))

/-- Subcomplexes satisfy the condition on the deformation. -/
theorem hasCollar_of_isSubcomplex {L : GCWComplex G (univ : Set X)}
    (hA : L.IsSubcomplex (A : Set X) ∅) (N : Subgroup G) : HasCollar A (fixed N X) :=
  hasCollar_of_isGCofibration hA.rel.isGCofibration N

/-- The union with a fixed point set is a subcomplex. -/
theorem isSubcomplex_unionSub {L : GCWComplex G (univ : Set X)}
    (hA : L.IsSubcomplex (A : Set X) ∅) (N : Subgroup G) :
    L.IsSubcomplex (unionSub (fixed N X) A : Set X) ∅ :=
  (fixed_subcomplex L N).union hA

end Collar

variable {K : Type} [Field K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {A : SubMulAction Circle X} {L : GCWComplex Circle (univ : Set X)}
  {e : ℕ}

/-! ### The comparison -/

/-- **The Borel cohomology of a pair with nearly free action**: if the spaces `ES¹/S¹_x`, `x ∉ B`,
have the homology of a point, then `Hⁿ(X/S¹, B/S¹; K) ≅ Hⁿ_{S¹}(X, B; K)` for a subcomplex `B` of a
finite dimensional complex. -/
theorem bijective_borelProj {B : SubMulAction Circle X} (hB : L.IsSubcomplex (B : Set X) ∅)
    (he : L.skeletonLT e = univ)
    (h : ∀ x ∉ B, HasPointHomology K (orbitRel.Quotient (stabilizer Circle x) (MilnorJoin Circle)))
    (n : ℕ) :
    Function.Bijective (rel (ModuleCat.of K K) (orbitProj (MilnorJoin Circle) B) n) := by
  refine bijective_orbitProj (ModuleCat.of K K) _ hB.rel (d := e) ?_ (fun n _ j ↦ ?_) n
  · rw [RelGCWComplex.IsSubcomplex.rel_skeletonLT, he, union_univ]
  · obtain ⟨x, hx, hs⟩ := JoinBorel.exists_stabilizer_eq_isotropy hB.rel n j
    exact hs ▸ h x hx

/-- The Borel cohomology of such a pair vanishes above the dimension. -/
theorem subsingleton_borelPair {B : SubMulAction Circle X} (hB : L.IsSubcomplex (B : Set X) ∅)
    (he : L.skeletonLT e = univ)
    (h : ∀ x ∉ B, HasPointHomology K (orbitRel.Quotient (stabilizer Circle x) (MilnorJoin Circle)))
    {n : ℕ} (hn : e ≤ n) :
    Subsingleton (R (ModuleCat.of K K) (CirclePeriodicity.borelPair B) n) := by
  have := CircleBorel.t2Space_of_complex L
  have := subsingleton_cohomology_orbitSet (ModuleCat.of K K) hB.rel (d := e)
    (by rw [RelGCWComplex.IsSubcomplex.rel_skeletonLT, he, union_univ]) hn
  exact (bijective_borelProj (K := K) hB he h n).2.subsingleton

/-! ### The estimates -/

variable (K) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {d : ℕ}

/-- **The additivity** (T. tom Dieck, *Transformation Groups*, III.(6.2)) for the fixed point set
`F` of a subgroup of the circle. -/
theorem rankENat_split_of_complex (hd : finrank ℂ V = d) (h0 : 0 < d) {m : ℕ} (hm : 0 < m)
    (he : L.skeletonLT e = univ) (hem : e ≤ m) (hA : L.IsSubcomplex (A : Set X) ∅)
    (N : Subgroup Circle) (hT : Function.Injective (borelOperator K (restr (fixed N X) A)))
    (h : ∀ x ∉ unionSub (fixed N X) A,
      HasPointHomology K (orbitRel.Quotient (stabilizer Circle x) (MilnorJoin Circle))) :
    rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) A) m) =
      rankENat K (R (ModuleCat.of K K)
          (balanced (Metric.sphere (0 : V) 1) (restr (fixed N X) A)) m) +
        rankENat K (R (ModuleCat.of K K)
          (balanced (Metric.sphere (0 : V) 1) (unionSub (fixed N X) A)) m) :=
  rankENat_balanced_split K V hd h0 hm hA.isClosed (hasCollar_of_isSubcomplex hA N) hT
    fun _ hi ↦ subsingleton_borelPair (isSubcomplex_unionSub hA N) he h (hem.trans hi)

/-- **The lower bound** (T. tom Dieck, *Transformation Groups*, III.(6.5)): the dimension of
`Hⁱ(X/S¹, B/S¹; K)`, `i = m - q ≥ 0`, is at most that of `Hᵐ(S^q ×_{S¹} (X, B); K)`. -/
theorem le_rankENat_of_complex (hd : finrank ℂ V = d) (h0 : 0 < d) {m i : ℕ}
    (hi : i + 2 * d = m + 1) (he : L.skeletonLT e = univ) (hem : e ≤ m + 1)
    {B : SubMulAction Circle X}
    (hB : L.IsSubcomplex (B : Set X) ∅) (h : ∀ x ∉ B,
      HasPointHomology K (orbitRel.Quotient (stabilizer Circle x) (MilnorJoin Circle))) :
    rankENat K (R (ModuleCat.of K K) (pair (orbitSet B)) i) ≤
      rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) B) m) :=
  (rankENat_congr (LinearEquiv.ofBijective _ (bijective_borelProj (K := K) hB he h _))).trans_le
    (le_rankENat_balanced K V B hd h0 hi (subsingleton_borelPair hB he h hem))

/-! ### Fixed points of the circle -/

omit [TopologicalSpace X] [ContinuousSMul Circle X] in
/-- The action on the fixed point set of the circle is trivial. -/
theorem smul_fixed_top (g : Circle) (x : fixed (⊤ : Subgroup Circle) X) : g • x = x :=
  Subtype.ext (x.2 ⟨g, Subgroup.mem_top g⟩)

/-- **The isotropy groups outside the fixed point set**: for a field of characteristic zero the
spaces `ES¹/S¹_x` have the homology of a point if `x` is not fixed by `S¹`. -/
theorem hasPointHomology_stabilizer [CharZero K] [T2Space X] {x : X}
    (hx : x ∉ fixed (⊤ : Subgroup Circle) X) :
    HasPointHomology K (orbitRel.Quotient (stabilizer Circle x) (MilnorJoin Circle)) := by
  obtain ⟨m, hm, h⟩ := eq_circleRoots_of_isClosed (H := stabilizer Circle x)
    (isClosed_stabilizer (continuous_id.smul continuous_const))
    fun h ↦ hx fun g ↦ h.symm.le (Subgroup.mem_top _)
  have h' : stabilizer Circle x = circleRoots m := h
  rw [h']
  exact hasPointHomology_roots (Nat.cast_ne_zero.2 hm.ne')

/-- **The equality** (T. tom Dieck, *Transformation Groups*, III.(6.3)) for the fixed point set
`X^G` of `G = S¹` and all fields `K`: for `m > q`,
`dim Hᵐ(S^q ×_G (X^G, A^G); K) = ∑_{0 ≤ j < d} dim H^{m - 2 j}(X^G, A^G; K)`. -/
theorem rankENat_fixed_eq_sum (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ) :
    rankENat K (R (ModuleCat.of K K)
        (balanced (Metric.sphere (0 : V) 1) (restr (fixed (⊤ : Subgroup Circle) X) A)) m) =
      ∑ j ∈ Finset.range d with 2 * j ≤ m, rankENat K (R (ModuleCat.of K K)
        (pair (restr (fixed (⊤ : Subgroup Circle) X) A : Set (fixed (⊤ : Subgroup Circle) X)))
          (m - 2 * j)) :=
  rankENat_balanced_eq_sum K V hd h0 m
    (injective_borelOperator_of_trivial _ smul_fixed_top)

end TopComb.OrbitDimension
