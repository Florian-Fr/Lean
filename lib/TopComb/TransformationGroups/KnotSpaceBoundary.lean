module

public import TopComb.TransformationGroups.KnotSpacePoints
public import TopComb.Cech.DoubleCoverBoundary
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological

/-!
# Orthogonal group spaces over manifolds with boundary

A compact Hausdorff manifold with boundary `X` has a collar of its boundary
(`TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryCollar`), its boundary and its interior are
manifolds (`TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_boundary` and
`TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_interior`). The results on `O(n)`-spaces
over a collared pair apply to `X` and `∂X`. The invariants and amenability of an `O(n)`-space over
`X` are defined without a collar (`TopComb.degreeAlong`, `TopComb.IsAmenableOverManifold`), and
agree with those of every collar whose bottom map is the inclusion of `∂X`
(`TopComb.BoundaryCollar.isAmenable_iff_isAmenableAlong`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Sections V.10 and V.11, pp. 283–288.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace TauCeti Module Matrix MulAction
open scoped Manifold

namespace TopComb

open AlexanderDuality Cech

/-! ### The collar and the charts -/

section Bridge

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- **The boundary of a compact manifold has a closed collar**: for a compact Hausdorff manifold
with boundary `X` there is a collar `∂X × [0, 2] → X` whose restriction to `∂X × 0` is the
inclusion. -/
theorem IsManifoldWithBoundaryOfDim.exists_boundaryCollar [T2Space X] [CompactSpace X]
    (hX : IsManifoldWithBoundaryOfDim X k) :
    ∃ c : BoundaryCollar (manifoldBoundary X k) X, ∀ b, c.bottom b = b := by
  let := hX.chartedSpace
  have hB : CompactSpace (manifoldBoundary X k) :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨C, hC⟩ := isCollared_iff.1 <|
      show IsCollared (Subtype.val : manifoldBoundary X k → X) by
    rw [manifoldBoundary_eq_boundary]
    exact isCollared_subtypeVal_boundary_of_compactSpace
  let q : Icc (0 : ℝ) 2 → Ico (0 : ℝ) 1 := fun t =>
    ⟨(t : ℝ) / 4, div_nonneg t.2.1 (by norm_num), by linarith [t.2.2]⟩
  have hq : Continuous q := (continuous_subtype_val.div_const 4).subtype_mk _
  have hqi : Injective q := fun t t' h => Subtype.ext (by
    have : (t : ℝ) / 4 = (t' : ℝ) / 4 := congrArg Subtype.val h
    linarith)
  have hc : Continuous fun p : manifoldBoundary X k × Icc (0 : ℝ) 2 => C (p.1, q p.2) :=
    hC.isOpenEmbedding.continuous.comp (continuous_fst.prodMk (hq.comp continuous_snd))
  refine ⟨⟨⟨_, hc⟩, hc.isClosedEmbedding fun p p' h => ?_, ?_⟩, fun b => ?_⟩
  · have := hC.isOpenEmbedding.injective h
    exact Prod.ext (Prod.ext_iff.1 this).1 (hqi (Prod.ext_iff.1 this).2)
  · have : (fun p : manifoldBoundary X k × Icc (0 : ℝ) 2 => C (p.1, q p.2)) ''
        {p | (p.2 : ℝ) < 2} = C '' {p | (p.2 : ℝ) < 1 / 2} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨_, ?_, rfl⟩
        change (p.2 : ℝ) / 4 < 1 / 2
        have : (p.2 : ℝ) < 2 := hp
        linarith
      · rintro ⟨p, hp, rfl⟩
        have hp' : (p.2 : ℝ) < 1 / 2 := hp
        have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
        refine ⟨(p.1, ⟨4 * p.2, by linarith, by linarith⟩), ?_, ?_⟩
        · change 4 * (p.2 : ℝ) < 2
          linarith
        · refine congrArg C (Prod.ext rfl (Subtype.ext ?_))
          change 4 * (p.2 : ℝ) / 4 = p.2
          ring
    change IsOpen ((fun p : manifoldBoundary X k × Icc (0 : ℝ) 2 => C (p.1, q p.2)) '' _)
    rw [this]
    exact hC.isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  · change C (b, q ⟨0, _⟩) = b
    rw [← hC.apply_zero b]
    exact congrArg C (Prod.ext rfl (Subtype.ext (by simp [q])))

/-- **The boundary of a manifold of dimension `k + 1` is a manifold of dimension `k`.** -/
theorem IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_boundary
    (hX : IsManifoldWithBoundaryOfDim X k) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin k)) (manifoldBoundary X k)) := by
  let := hX.chartedSpace
  rw [manifoldBoundary_eq_boundary]
  exact ⟨inferInstance⟩

/-- A locally Euclidean space has charts. -/
theorem nonempty_chartedSpace_of_isLocallyEuclidean {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (hY : IsLocallyEuclidean n Y) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) Y) := by
  have h (y : Y) : ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)), y ∈ e.source := by
    obtain ⟨U, ⟨hU, ⟨e⟩⟩, hy⟩ := hY y
    obtain ⟨c, hc, -, -⟩ := OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph hU
      isOpen_univ (e.trans (Homeomorph.Set.univ _).symm) ⟨y, hy⟩
    exact ⟨c, hc ▸ hy⟩
  choose e he using h
  exact ⟨{  atlas := range e
            chartAt := e
            mem_chart_source := he
            chart_mem_atlas := mem_range_self }⟩

/-- **The interior of a manifold of dimension `k + 1`** is a manifold of dimension `k + 1`. -/
theorem IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_interior
    (hX : IsManifoldWithBoundaryOfDim X k) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) ↥(manifoldBoundary X k)ᶜ) :=
  nonempty_chartedSpace_of_isLocallyEuclidean (isLocallyEuclidean_compl_manifoldBoundary hX)

end Bridge

/-! ### Invariants without a collar -/

section Invariants

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {A : Set B} (hA : IsClosed A)
  {P Q : Set X} {S : C(X, gramCone)}

/-- **The angle along an injective map** `i : B → X` of a family `S` of Gram matrices for the
images `P = i(B)`, `Q = i(A)`: the map `B - A → S¹`, `b ↦ (w/r)(i(b))` for `S = (r, w)`. -/
def angleAlong (h : IsGramFamily P Q S) (i : C(B, X)) (hi : ∀ b, b ∉ A → i b ∈ P \ Q) :
    C(complOpens hA, Circle) :=
  (gramAngle h).comp ⟨fun b => ⟨i b, hi b b.2⟩, by fun_prop⟩

variable [T2Space B] [SecondCountableTopology B] {k : ℕ}
  [CompactSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)


/-- **The invariant along an injective map** `i : B → X`: the value of the angle on the meridian
of `A` at `a`. -/
def degreeAlong (h : IsGramFamily P Q S) (i : C(B, X)) (hi : ∀ b, b ∉ A → i b ∈ P \ Q) (a : A) :
    ℤ :=
  circlePairing (angleAlong hA h i hi) (BoundaryCollar.knotMeridian oB hA oA a)

/-- **Amenability along an injective map** `i : B → X`: the `O(n)`-space over `X` is equivalent
over `X` to the space of a family of Gram matrices with all invariants along `i` equal to `±1`. -/
def IsAmenableAlong {n : ℕ} (hn : 2 ≤ n) (i : C(B, X)) (hi : ∀ b, b ∉ A → i b ∈ P \ Q)
    {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n P Q) W) : Prop :=
  ∃ (S : C(X, gramCone)) (h : IsGramFamily P Q S),
    s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n))) ∧
      ∀ a, IsUnit (degreeAlong hA oB oA h i hi a)

end Invariants

/-! ### Manifolds with boundary -/

section Along

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {A : Set B} (hA : IsClosed A) {i : C(B, X)} (hc : c.bottom = i) {P Q : Set X}
  (hP : range i = P) (hQ : i '' A = Q) (hi : ∀ b, b ∉ A → i b ∈ P \ Q)
  [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)

namespace BoundaryCollar

section Space

variable {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  (s : SpaceOver (knotStructure n P Q) W)

include hc hP hQ in
/-- **Local smoothness**, for the images `P = i(B)` and `Q = i(A)` under the bottom map `i` of a
collar (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.2 (p. 285)). -/
theorem isLocallySmooth_iff_along [T2Space W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W ↔
      (∀ a : A, IsLocallyFlatAt k A (a : B)) ∧ IsAmenableAlong hA oB oA hn i hi s := by
  subst hc hP hQ
  exact c.isLocallySmooth_iff oB hA oA hn s

include hc hP hQ in
/-- **The points with linear slices**, for the images `P = i(B)` and `Q = i(A)` under the bottom
map `i` of a collar (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.2
(p. 285)). -/
theorem exists_isLinearSlice_iff_along [T2Space W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (hs : IsAmenableAlong hA oB oA hn i hi s) (w : W) :
    (∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) ↔
      ∀ a : A, s.proj w = i a → IsLocallyFlatAt k A (a : B) := by
  subst hc hP hQ
  exact c.exists_isLinearSlice_iff oB hA oA hn s hs w

include hc hP hQ in
/-- **Knot spaces are simply connected off the wild points**, for the images `P = i(B)` and
`Q = i(A)` under the bottom map `i` of a collar (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.11.1 (p. 287)). -/
theorem simplyConnectedSpace_compl_wildPoints_along [T2Space W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (hs : IsAmenableAlong hA oB oA hn i hi s) (hw : wildPoints k A ≠ A) :
    SimplyConnectedSpace {m : W | s.proj m ∉ i '' wildPoints k A} := by
  subst hc hP hQ
  exact c.simplyConnectedSpace_compl_wildPoints oB hA oA hn s hs hw

end Space

include hc hP hQ in
/-- **The classes of amenable actions**, for the images `P = i(B)` and `Q = i(A)` under the bottom
map `i` of a collar (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.2
(p. 285)). -/
theorem exists_amenable_classes_along (hk : k ≠ 0) [Nonempty A] :
    Finite (ConnectedComponents A) ∧
    ∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
      (h : ∀ j, IsGramFamily P Q (S j)),
      (∀ j, IsAmenableAlong hA oB oA hn i hi
        (gramSpaceOver hn (S j) ((h j).knotStructure_eq (n := n)))) ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] (s : SpaceOver (knotStructure n P Q) W),
        IsAmenableAlong hA oB oA hn i hi s →
          ∃! j, s.Equivalent (gramSpaceOver hn (S j) ((h j).knotStructure_eq (n := n))) := by
  subst hc hP hQ
  exact c.exists_amenable_classes hA oB oA hn hk

include c hc hP hQ hA oB oA in
/-- **The classes of locally smooth actions**, for the images `P = i(B)` and `Q = i(A)` under the
bottom map `i` of a collar (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.2
(p. 285)). -/
theorem exists_locallySmooth_classes_along (hk : k ≠ 0) [Nonempty A]
    (hf : ∀ a : A, IsLocallyFlatAt k A (a : B)) :
    ∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
      (h : ∀ j, IsGramFamily P Q (S j)),
      (∀ j, IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S j))) ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] (s : SpaceOver (knotStructure n P Q) W),
        IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W →
          ∃! j, s.Equivalent (gramSpaceOver hn (S j) ((h j).knotStructure_eq (n := n))) := by
  subst hc hP hQ
  exact (c.exists_locallySmooth_classes oB hA oA hn hk hf).2

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ] in
/-- **Amenability for a collar** is amenability along its bottom map. -/
theorem isAmenable_iff_isAmenableAlong {W : Type} [TopologicalSpace W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W) :
    c.IsAmenable hA oB oA hn s ↔ IsAmenableAlong hA oB oA hn c.bottom
      (fun b hb => show c.bottom b ∈ range c.bottom \ c.bottom '' A from ⟨mem_range_self _,
        fun ⟨_, ha, h⟩ => hb (c.isClosedEmbedding_bottom.injective h ▸ ha)⟩) s :=
  Iff.rfl

end BoundaryCollar

end Along

/-- **The classes of locally smooth actions over a contractible 3-manifold**, for the images
`P = i(B)` and `Q = i(A)` of the boundary and of a finite set `A` under the bottom map `i` of a
collar (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.3 (p. 285)). -/
theorem BoundaryCollar.exists_locallySmooth_classes_points_along {B X : Type}
    [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X) {A : Set B}
    (hA : IsClosed A) {i : C(B, X)} (hc : c.bottom = i) {P Q : Set X} (hP : range i = P)
    (hQ : i '' A = Q) [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ContractibleSpace X] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 3))) ↥(range c.bottom)ᶜ]
    [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 2))) B]
    (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 0)) 0) {n : ℕ} (hn : 2 ≤ n)
    [Fintype A] [Nonempty A] :
    (Even (Fintype.card A) →
      ∃ (S : Fin ((Fintype.card A - 1).choose (Fintype.card A / 2)) → C(X, gramCone))
        (h : ∀ j, IsGramFamily P Q (S j)),
        (∀ j, IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S j))) ∧
        ∀ (W : Type) [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
          [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] (s : SpaceOver (knotStructure n P Q) W),
          IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W →
            ∃! j, s.Equivalent (gramSpaceOver hn (S j) ((h j).knotStructure_eq (n := n)))) ∧
    (Odd (Fintype.card A) →
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W], SpaceOver (knotStructure n P Q) W →
          ¬ IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W) := by
  subst hc hP hQ
  exact c.exists_locallySmooth_classes_points oB hA oA hn


/-- **The data of a compact contractible manifold with boundary**: a collar whose bottom map is the
inclusion of the boundary, and charts of the interior. -/
theorem IsManifoldWithBoundaryOfDim.exists_collar_and_charts {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {k : ℕ} (hX : IsManifoldWithBoundaryOfDim X k) :
    ∃ c : BoundaryCollar (manifoldBoundary X k) X,
      c.bottom = ⟨Subtype.val, continuous_subtype_val⟩ ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) ↥(range c.bottom)ᶜ) := by
  obtain ⟨c, hc⟩ := hX.exists_boundaryCollar
  have hr : range c.bottom = manifoldBoundary X k := by
    rw [show ⇑c.bottom = Subtype.val from funext hc, Subtype.range_coe]
  refine ⟨c, ContinuousMap.ext hc, ?_⟩
  rw [hr]
  exact hX.nonempty_chartedSpace_interior

/-- Points of the boundary outside `A` lie in `∂X - A`. -/
theorem coe_mem_boundary_diff {X : Type*} [TopologicalSpace X] {k : ℕ}
    {A : Set (manifoldBoundary X k)} (b : manifoldBoundary X k) (hb : b ∉ A) :
    (b : X) ∈ manifoldBoundary X k \ Subtype.val '' A :=
  ⟨b.2, fun ⟨_, ha, h⟩ => hb (Subtype.ext h ▸ ha)⟩

/-- **Amenable `O(n)`-spaces over a manifold with boundary** `X`, with the orbit types
`O(n)/O(n)` on `A ⊆ ∂X`, `O(n)/O(n - 1)` on `∂X - A` and `O(n)/O(n - 2)` on `X - ∂X`: the space is
equivalent over `X` to the space of a family of Gram matrices `S = (r, w)` for which the map
`w/r : ∂X - A → S¹` has the value `±1` on the meridian of `A` at each point of `A`. -/
def IsAmenableOverManifold {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] {k : ℕ} (hX : IsManifoldWithBoundaryOfDim X (k + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) (manifoldBoundary X (k + 2))]
    {A : Set (manifoldBoundary X (k + 2))} (hA : IsClosed A)
    (oB : HomologicalOrientation (manifoldBoundary X (k + 2)) (EuclideanSpace ℝ (Fin (k + 2)))
      (k + 2)) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (manifoldBoundary X (k + 2)) (Subtype.val '' A)) W) : Prop :=
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  IsAmenableAlong hA oB oA hn ⟨Subtype.val, continuous_subtype_val⟩ coe_mem_boundary_diff s

end TopComb
