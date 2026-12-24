module

public import TopComb.Cech.DoubleCoverBoundary
public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.Cech.FixedSetOrientation
public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.KnotSpaceBoundary
public import TopComb.TransformationGroups.LinearOrbitSpace

/-!
# Spaces that look like a cylinder over a sphere: the manifold structure

Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338), the statement that
the fixed set is a manifold with boundary of one dimension. A compact space that is locally
Euclidean or a half-space at each point may have components of several dimensions. The cohomology
excludes this:

* `Cech.isLocallyEuclidean_of_isModCohomologySphere`: a compact Hausdorff, second countable space
  that is locally Euclidean of some dimension at each point and a mod `2` cohomology `k`-sphere is
  locally Euclidean of dimension `k`;
* `isClopen_closure_isLocallyEuclideanAt`: in a space covered by manifolds with boundary of various
  dimensions, the part of dimension `m` is open and closed;
* `Cech.eq_univ_of_isClopen_of_subsingleton`: if `Ȟ⁰(X, A; ℤ_p) = 0`, every open and closed set that
  contains `A` is `X`;
* `Cech.isManifoldWithBoundaryOfDim_of_sphere`: if `A`, `B ⊆ X` are disjoint closed sets,
  `Ȟ⁰(X, A; ℤ₂) = 0`, `A` is a mod `2` cohomology `k`-sphere, and `X` has local charts in
  half-spaces in which `A ∪ B` is the boundary hyperplane, then `X` is a manifold with boundary
  `A ∪ B` of dimension `k + 1`.
-/

@[expose] public section

noncomputable section

open Set Topology Function

universe u

namespace TopComb

section Closure

variable {X : Type*} [TopologicalSpace X]

/-- The points of a manifold with boundary are limits of interior points: for an open subspace `O`
that is a manifold with boundary of dimension `m + 1`, `O` lies in the closure of the set of points
at which `X` is locally Euclidean of dimension `m + 1`. -/
theorem IsManifoldWithBoundaryOfDim.subset_closure_isLocallyEuclideanAt {O : Set X} (hO : IsOpen O)
    {m : ℕ} (h : IsManifoldWithBoundaryOfDim O m) :
    O ⊆ closure {z | IsLocallyEuclideanAt z (m + 1)} := fun x hx => by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨V, S, j, -, -, hVN, -, -, ⟨s, hs⟩, -, hjV⟩ :=
    Cech.exists_isOpenEmbedding_compl_manifoldBoundary h ⟨x, hx⟩ (N := Subtype.val ⁻¹' N)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
  have hz : j ⟨s, hs⟩ ∈ V ∩ (manifoldBoundary O m)ᶜ := hjV ▸ mem_range_self _
  have h1 := Cech.isLocallyEuclidean_iff.1 (Cech.isLocallyEuclidean_compl_manifoldBoundary h)
    ⟨_, hz.2⟩
  exact ⟨(j ⟨s, hs⟩ : O), hVN hz.1, (h1.map
    (isClosed_manifoldBoundary h).isOpen_compl.isOpenEmbedding_subtypeVal).map
      hO.isOpenEmbedding_subtypeVal⟩

/-- **The part of a given dimension is open and closed**: suppose every point of `X` has an open
neighbourhood in the closure of the set of points of some local dimension `m`. Then this closure is
open for each `m`, by invariance of dimension. -/
theorem isClopen_closure_isLocallyEuclideanAt
    (h : ∀ x : X, ∃ (m : ℕ) (O : Set X), IsOpen O ∧ x ∈ O ∧
      O ⊆ closure {z | IsLocallyEuclideanAt z m}) (m : ℕ) :
    IsClopen (closure {z : X | IsLocallyEuclideanAt z m}) := by
  refine ⟨isClosed_closure, isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
  obtain ⟨m', O, hO, hxO, hOm⟩ := h x
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx O hO hxO
  obtain ⟨z, ⟨-, hz⟩, hz'⟩ := mem_closure_iff.1 (hOm hyO) _
    (hO.inter (isOpen_setOf_isLocallyEuclideanAt m)) ⟨hyO, hy⟩
  exact ⟨O, IsLocallyEuclideanAt.eq hz hz' ▸ hOm, hO, hxO⟩

end Closure

namespace Cech

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The rank of the cohomology of `X = Z ∪ Zᶜ`, `Z` open and closed. -/
theorem rankENat_cohomology_eq_add_compl [ParacompactSpace X] {K : Type} [Field K]
    (M : ModuleCat.{u} K) {A Z : Set X} (hA : IsClosed A) (hZ : IsClopen Z) (i : ℕ) :
    rankENat K (cohomology PUnit.{1} X A M i) =
      rankENat K (cohomology PUnit.{1} Z (Subtype.val ⁻¹' A) M i) +
        rankENat K (cohomology PUnit.{1} ↥Zᶜ (Subtype.val ⁻¹' A) M i) := by
  have h := rankENat_cohomology_eq_sum (K := K) (Finset.univ : Finset Bool) M
    (fun b => bif b then Z else Zᶜ) hA (by
      rintro (_ | _) -
      · exact hZ.compl.isClosed
      · exact hZ.isClosed) (by
      rintro (_ | _) - (_ | _) - h
      · exact absurd rfl h
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact absurd rfl h) (by ext w; simp [em']) i
  simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] using h

/-- **Vanishing in degree `0` relative to `A`**: if `Ȟ⁰(X, A; ℤ_p) = 0`, every open and closed set
that contains `A` is the whole space. -/
theorem eq_univ_of_isClopen_of_subsingleton [ParacompactSpace X] {p : ℕ} [Fact p.Prime]
    {A Z : Set X} (hA : IsClosed A) (hZ : IsClopen Z) (hAZ : A ⊆ Z)
    (h : Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) 0)) :
    Z = univ := by
  by_contra hne
  have : Nonempty ↥Zᶜ := (nonempty_compl.2 hne).to_subtype
  have h1 := rankENat_cohomology_eq_add_compl (Smith.fieldCoeff.{0, u} (ZMod p)) hA hZ 0
  have hA0 : (Subtype.val ⁻¹' A : Set ↥Zᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun x hx => x.2 (hAZ hx)
  have h2 := one_le_rankENat_cohomology_zero p (X := ↥Zᶜ)
  rw [rankENat_eq_zero, hA0] at h1
  rw [(add_eq_zero.1 h1.symm).2] at h2
  exact absurd h2 (by simp)

/-- **The dimension of a manifold that is a cohomology sphere**: let `X` be a compact Hausdorff,
second countable space, locally Euclidean of some dimension at each point, and a mod `2` cohomology
`k`-sphere. Then `X` is locally Euclidean of dimension `k`. A component of dimension `m` has
`Ȟᵐ ≠ 0`, so `m ∈ {0, k}`; if `k > 0`, then `X` is connected and not a point. -/
theorem isLocallyEuclidean_of_isModCohomologySphere [CompactSpace X] [SecondCountableTopology X]
    (h : ∀ x : X, ∃ m, IsLocallyEuclideanAt x m) {k : ℕ} (hS : IsModCohomologySphere 2 X k) :
    IsLocallyEuclidean k X := by
  refine isLocallyEuclidean_iff.2 fun x => ?_
  have hcells : ∀ z : X, ∃ m V, IsOpenCell m V ∧ z ∈ V := fun z => by
    obtain ⟨m, φ, hφ, hz⟩ := h z
    exact ⟨m, range φ, isOpenCell_range hφ, hz⟩
  obtain ⟨m, hm⟩ := h x
  obtain ⟨φ, hφ, hxφ⟩ := id hm
  obtain ⟨hCo, hC⟩ := isLocallyEuclidean_connectedComponent hcells (isOpenCell_range hφ) hxφ
  have hCc : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, hCo⟩
  have : CompactSpace (connectedComponent x) := isCompact_iff_compactSpace.1 hCc.1.isCompact
  have : PreconnectedSpace (connectedComponent x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  -- the component has cohomology in degree `m`
  obtain ⟨e⟩ := (isOrientable_zmod_two hC).nonempty_linearEquiv_of_compactSpace hC
  have h1 : rankENat (ZMod 2)
      (cohomology PUnit.{1} (connectedComponent x) ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) m) = 1 := by
    rw [rankENat_congr (e.trans ULift.moduleEquiv.symm)]
    simp [rankENat]
  have h2 := rankENat_cohomology_eq_add_compl (Smith.fieldCoeff.{0, u} (ZMod 2)) isClosed_empty
    hCc m
  rw [preimage_empty, preimage_empty, h1, hS m] at h2
  rcases eq_or_ne m k with rfl | hmk
  · exact hm
  have hm0 : m = 0 := by
    by_contra hm0
    simp only [hm0, hmk, ite_false, add_zero, Nat.cast_zero] at h2
    exact one_ne_zero (add_eq_zero.1 h2.symm).1
  subst hm0
  -- `X` is connected, and `{x}` is open and closed
  have : PreconnectedSpace X := by
    by_contra hcon
    have h3 := two_le_rankENat_cohomology_zero_of_not_preconnected 2 hcon
    rw [hS 0] at h3
    simp [hmk] at h3
  have hx1 : ({x} : Set X) = univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, hm.isOpen_singleton⟩ (singleton_nonempty x)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Ne.symm hmk)
  have := subsingleton_cohomology_of_homeomorph (B := (∅ : Set X))
    ((Homeomorph.setCongr hx1).trans (Homeomorph.Set.univ X)) preimage_empty
    (subsingleton_cohomology_singleton (Smith.fieldCoeff.{0, u} (ZMod 2)) x j)
  have h4 := hS (j + 1)
  rw [rankENat_eq_zero] at h4
  simp at h4

/-- **The manifold structure of a space that looks like a cylinder over a sphere** (Bredon,
*Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338)). Let `A`, `B` be disjoint
closed sets of a compact Hausdorff, second countable space `X` such that each point of `A ∪ B` has
an open neighbourhood with an open embedding `j` into a half-space `EuclideanHalfSpace (m + 1)`
under which `A ∪ B` corresponds to the boundary hyperplane, and `X` is locally Euclidean at the
other points; the dimensions may depend on the point. If `Ȟ⁰(X, A; ℤ₂) = 0` and `A` is a mod `2`
cohomology `k`-sphere, then `X` is a manifold with boundary `A ∪ B` of dimension `k + 1`. -/
theorem isManifoldWithBoundaryOfDim_of_sphere [CompactSpace X] [SecondCountableTopology X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hb : ∀ x ∈ A ∪ B, ∃ (m : ℕ) (O : Set X), IsOpen O ∧ x ∈ O ∧
      ∃ j : O → EuclideanHalfSpace (m + 1), IsOpenEmbedding j ∧
        ∀ y : O, (y : X) ∈ A ∪ B ↔ (j y).1 0 = 0)
    (hi : ∀ x ∉ A ∪ B, ∃ m, IsLocallyEuclideanAt x m)
    (h : Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod 2)) 0)) {k : ℕ}
    (hS : IsModCohomologySphere 2 A k) :
    IsManifoldWithBoundaryOfDim X k ∧ manifoldBoundary X k = A ∪ B := by
  have hb' : ∀ x ∈ A ∪ B, ∃ (m : ℕ) (O : Set X), IsOpen O ∧ x ∈ O ∧
      IsManifoldWithBoundaryOfDim O m ∧ manifoldBoundary O m = Subtype.val ⁻¹' (A ∪ B) := by
    intro x hx
    obtain ⟨m, O, hO, hxO, j, hj, hjb⟩ := hb x hx
    refine ⟨m, O, hO, hxO, isManifoldWithBoundaryOfDim_euclideanHalfSpace.of_isOpenEmbedding hj, ?_⟩
    ext y
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hj, mem_manifoldBoundary_euclideanHalfSpace]
    exact (hjb y).symm
  -- the dimension of `A` at its points
  have hAdim : ∀ (m : ℕ) (O : Set X) (_ : IsOpen O) (_ : IsManifoldWithBoundaryOfDim O m)
      (_ : manifoldBoundary O m = Subtype.val ⁻¹' (A ∪ B)) (x : A) (_ : (x : X) ∈ O),
      IsLocallyEuclideanAt x m := by
    intro m O hO hOm hOb x hxO
    obtain ⟨_⟩ := hOm.nonempty_chartedSpace_boundary
    let W : Set (manifoldBoundary O m) := {y | ((y : O) : X) ∈ Bᶜ}
    have hW : IsOpen W := hB.isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
    have hWA (y : W) : ((y : manifoldBoundary O m) : O).1 ∈ A :=
      Or.resolve_right (hOb.le (y : manifoldBoundary O m).2) y.2
    let g : W → A := fun y => ⟨_, hWA y⟩
    have hg : IsOpenEmbedding g := by
      have he : IsEmbedding fun y : W => (((y : manifoldBoundary O m) : O) : X) :=
        IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp .subtypeVal)
      refine ⟨.of_comp (he.continuous.subtype_mk _) continuous_subtype_val he, ?_⟩
      have : range g = Subtype.val ⁻¹' O := by
        ext a
        refine ⟨fun ⟨y, hy⟩ => hy ▸ ((y : manifoldBoundary O m) : O).2, fun ha => ?_⟩
        exact ⟨⟨⟨⟨a, ha⟩, hOb.ge (Or.inl a.2)⟩, disjoint_left.1 hAB a.2⟩, rfl⟩
      rw [this]
      exact hO.preimage continuous_subtype_val
    let y : W := ⟨⟨⟨x, hxO⟩, hOb.ge (Or.inl x.2)⟩, disjoint_left.1 hAB x.2⟩
    have hy : IsLocallyEuclideanAt (y : manifoldBoundary O m) m := by
      simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin m))
        (y : manifoldBoundary O m)
    exact (hy.of_map hW.isOpenEmbedding_subtypeVal).map hg
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have hAk : IsLocallyEuclidean k A := isLocallyEuclidean_of_isModCohomologySphere (fun x => by
    obtain ⟨m, O, hO, hxO, hOm, hOb⟩ := hb' x (Or.inl x.2)
    exact ⟨m, hAdim m O hO hOm hOb x hxO⟩) hS
  -- the part of dimension `k + 1` is open and closed and contains `A`
  have hZ : closure {z : X | IsLocallyEuclideanAt z (k + 1)} = univ := by
    refine eq_univ_of_isClopen_of_subsingleton hA (isClopen_closure_isLocallyEuclideanAt
      (fun x => ?_) (k + 1)) (fun x hx => ?_) h
    · by_cases hx : x ∈ A ∪ B
      · obtain ⟨m, O, hO, hxO, hOm, -⟩ := hb' x hx
        exact ⟨m + 1, O, hO, hxO, hOm.subset_closure_isLocallyEuclideanAt hO⟩
      · obtain ⟨m, hm⟩ := hi x hx
        exact ⟨m, _, isOpen_setOf_isLocallyEuclideanAt m, hm, subset_closure⟩
    · obtain ⟨m, O, hO, hxO, hOm, hOb⟩ := hb' x (Or.inl hx)
      have := (hAdim m O hO hOm hOb ⟨x, hx⟩ hxO).eq (isLocallyEuclidean_iff.1 hAk ⟨x, hx⟩)
      exact this ▸ hOm.subset_closure_isLocallyEuclideanAt hO hxO
  have hdim : ∀ {m : ℕ} {O : Set X}, IsOpen O → O.Nonempty →
      O ⊆ closure {z | IsLocallyEuclideanAt z m} → m = k + 1 := by
    rintro m O hO ⟨x, hx⟩ hOm
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 (hZ.ge (mem_univ x)) O hO hx
    obtain ⟨z, ⟨-, hz⟩, hz'⟩ := mem_closure_iff.1 (hOm hyO) _
      (hO.inter (isOpen_setOf_isLocallyEuclideanAt (k + 1))) ⟨hyO, hy⟩
    exact hz'.eq hz
  have hb'' : ∀ x ∈ A ∪ B, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      IsManifoldWithBoundaryOfDim O k ∧ manifoldBoundary O k = Subtype.val ⁻¹' (A ∪ B) := by
    intro x hx
    obtain ⟨m, O, hO, hxO, hOm, hOb⟩ := hb' x hx
    obtain rfl : m = k := Nat.succ_injective
      (hdim hO ⟨x, hxO⟩ (hOm.subset_closure_isLocallyEuclideanAt hO))
    exact ⟨O, hO, hxO, hOm, hOb⟩
  have hi' : ∀ x ∉ A ∪ B, IsLocallyEuclideanAt x (k + 1) := fun x hx => by
    obtain ⟨m, hm⟩ := hi x hx
    exact hdim (isOpen_setOf_isLocallyEuclideanAt m) ⟨x, hm⟩ subset_closure ▸ hm
  refine ⟨isManifoldWithBoundaryOfDim_of_forall_exists_isOpen fun x => ?_, ?_⟩
  · by_cases hx : x ∈ A ∪ B
    · obtain ⟨O, hO, hxO, hOm, -⟩ := hb'' x hx
      exact ⟨O, hO, hxO, hOm⟩
    · obtain ⟨φ, hφ, hxφ⟩ := hi' x hx
      exact ⟨range φ, hφ.isOpen_range, hxφ, (isManifoldWithBoundaryOfDim_congr
        hφ.isEmbedding.toHomeomorph).1 isManifoldWithBoundaryOfDim_euclideanSpace⟩
  · ext x
    by_cases hx : x ∈ A ∪ B
    · obtain ⟨O, hO, hxO, -, hOb⟩ := hb'' x hx
      refine iff_of_true ?_ hx
      exact (mem_manifoldBoundary_iff_of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal
        (w := ⟨x, hxO⟩)).2 (hOb.ge hx)
    · exact iff_of_false (hi' x hx).notMem_manifoldBoundary hx

end Cech

end TopComb
