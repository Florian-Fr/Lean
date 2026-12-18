module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.BoundaryFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
# The degree on the boundary is the local degree at the zeros

Let `X` be a compact Hausdorff space containing an oriented `(n + 1)`-manifold `M` as an open
subset `ι(M)` whose complement `∂X` is collared (a compact manifold with boundary), and let
`φ : X → V` be a continuous map to a real inner product space of dimension `n + 1` without zeros on
`∂X`. If `∂X` is a closed connected oriented `n`-manifold, then the degree of the normalized
restriction `φ/|φ| : ∂X → S(V)` is, up to a sign depending only on the orientations, the local
degree of `φ ∘ ι` at `0`, that is the sum of the local indices of `φ` at its zeros
(`TopComb.BoundaryDegree.degree_boundary_eq`).

With the boundary orientation there is no sign, and `∂X` need not be connected. The connecting
morphism carries `[X, ∂X]` to the boundary orientation class `∂[X, ∂X]` (`boundaryClass`), a
fundamental class of `∂X` that defines an orientation of `∂X` when `∂X` is a manifold
(`exists_orientation_of_isFundamentalClass`, `exists_boundaryOrientation`). The radial image of
the local orientation of `V` at `0` (`sphereClass`) orients `S(V)` as the boundary of the unit
ball. Then `φ/|φ|` carries `∂[X, ∂X]` to the local degree of `φ ∘ ι` at `0` times `sphereClass`
(`map_boundaryClass_eq`), and for finitely many zeros the degree of `φ/|φ|` with these
orientations is the sum of the local indices of `φ ∘ ι` at its zeros
(`degree_boundary_eq_sum_localIndex`). This is Lemma 2.1 of arXiv:1902.00935 (Proposition 4.5 of
Outerelo–Ruiz, *Mapping degree theory*).

The proof is Hatcher's: the connecting morphism of `(X, ∂X)` carries the relative fundamental
class `[X, ∂X]` to a fundamental class of `∂X`
(`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`), which
is `±[∂X]` (`eq_zsmul_fundamentalClass_of_isFundamentalClass`); naturality of the connecting
morphism for the map of pairs `φ : (X, ∂X) → (V, V ∖ {0})`, and radial projection
`V ∖ {0} → S(V)`, carry it to `±deg (φ/|φ|) • [S(V)]`; on the other side `φ_*[X, ∂X]` is the
image of the fundamental class of `M` along the zeros, the local degree times the local orientation
of `V` at `0`, which radial projection after the connecting morphism carries to `±[S(V)]`
(`radialδ_localOrientation`).
-/

noncomputable section

open CategoryTheory Module Set Topology TauCeti Metric

namespace TopComb.BoundaryDegree

/-- The coefficients `ℤ` of the integral fundamental classes. -/
abbrev Rℤ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-! ### Fundamental classes of a closed connected oriented manifold -/

section Fundamental

variable {B G : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G B] {n : ℕ}
  (oB : HomologicalOrientation B G n) (hB : finrank ℝ G = n)

/-- **A fundamental class of a closed connected oriented manifold is `±[B]`.** -/
theorem eq_zsmul_fundamentalClass_of_isFundamentalClass
    {μ : ((TopCat.toSSet.obj (TopCat.of B)).homology Rℤ n : ModuleCat.{0} ℤ)}
    (hμ : IsFundamentalClass μ) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ μ = u • oB.fundamentalClass hB := by
  have : Nonempty B := ConnectedSpace.toNonempty
  obtain ⟨e, he⟩ := (oB.isFundamentalClass_fundamentalClass hB).exists_linearEquiv_isUnit hB
    (k := ℤ) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  rcases Int.isUnit_iff.1 he with h1 | h1
  · -- `e [B] = 1`: every class is `e μ • [B]`.
    have hμe : μ = e μ • oB.fundamentalClass hB := by
      apply e.injective
      rw [map_zsmul, h1, smul_eq_mul, mul_one]
    refine ⟨e μ, ?_, hμe⟩
    have := (oB.isFundamentalClass_zsmul_fundamentalClass_iff hB (e μ)).1 (hμe ▸ hμ)
    exact Int.isUnit_iff.1 this
  · have hμe : μ = (-e μ) • oB.fundamentalClass hB := by
      apply e.injective
      rw [map_zsmul, h1, smul_eq_mul, mul_neg, mul_one, neg_neg]
    refine ⟨-e μ, ?_, hμe⟩
    have := (oB.isFundamentalClass_zsmul_fundamentalClass_iff hB (-e μ)).1 (hμe ▸ hμ)
    exact Int.isUnit_iff.1 this

end Fundamental

/-! ### Orientations from fundamental classes -/

section OfFundamental

open AlgebraicTopology

variable {B G : Type} [TopologicalSpace B] [T2Space B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G B] {n : ℕ}

/-- **A fundamental class determines an orientation**: the images of an integral fundamental class
in the local homology groups are local orientations, and they are parallel. -/
theorem exists_orientation_of_isFundamentalClass
    {μ : ((TopCat.toSSet.obj (TopCat.of B)).homology Rℤ n : ModuleCat.{0} ℤ)}
    (hμ : IsFundamentalClass μ) :
    ∃ oB : HomologicalOrientation B G n,
      ∀ x, (oB x).val = singularHomologyToLocalHomology Rℤ x n μ := by
  have hloc := (isFundamentalClass_iff_forall_isLocalOrientation μ).1 hμ
  let oB : HomologicalOrientation B G n :=
    { toFun := fun x => ⟨singularHomologyToLocalHomology Rℤ x n μ, hloc x⟩
      localOrientationTransport_toFun' := fun {x y} f => by
        apply Subtype.ext
        rw [coe_localOrientationTransport]
        simp only [singularHomologyToLocalHomology_apply]
        rw [← ConcreteCategory.comp_apply,
          localHomologyRestriction_univ_comp_localHomologyTransport] }
  exact ⟨oB, fun x => rfl⟩

/-- **Every integral fundamental class of a compact manifold is the fundamental class of an
orientation.** -/
theorem exists_orientation_fundamentalClass_eq [CompactSpace B] (hG : finrank ℝ G = n)
    {μ : ((TopCat.toSSet.obj (TopCat.of B)).homology Rℤ n : ModuleCat.{0} ℤ)}
    (hμ : IsFundamentalClass μ) :
    ∃ oB : HomologicalOrientation B G n, oB.fundamentalClass hG = μ := by
  obtain ⟨oB, hoB⟩ := exists_orientation_of_isFundamentalClass (G := G) hμ
  exact ⟨oB, (oB.eq_fundamentalClass hG fun x => (hoB x).symm).symm⟩

end OfFundamental

/-! ### The local orientation of `V` at `0` and the fundamental class of `S(V)` -/

section Radial

open AlgebraicTopology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]

/-- The pair `(V, V ∖ {0})`. -/
abbrev puncturedPair (V : Type) [NormedAddCommGroup V] : TopPair :=
  TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))

/-- Radial projection `V ∖ {0} → S(V)`, `z ↦ z / |z|`. -/
def radial (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    C(({0}ᶜ : Set V), sphere (0 : V) 1) :=
  (complSingletonHomotopyEquivSphere (0 : V)).toFun

omit [FiniteDimensional ℝ V] in
theorem coe_radial_apply (z : ({0}ᶜ : Set V)) :
    (radial V z : V) = ‖(z : V)‖⁻¹ • (z : V) := by
  simp [radial]

/-- The connecting morphism `H_{m+2}(V, V ∖ {0}) → H_{m+1}(V ∖ {0})` followed by radial
projection to `H_{m+1}(S(V))`. -/
def radialδ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) :
    (puncturedPair V).singularHomology Rℤ (m + 1 + 1) ⟶
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).obj
        (TopCat.of (sphere (0 : V) 1)) :=
  (puncturedPair V).singularHomologyδ Rℤ (m + 1 + 1) (m + 1) rfl ≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map (TopCat.ofHom (radial V))

instance isIso_radialδ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) :
    IsIso (radialδ V m) := by
  have : ContractibleSpace (puncturedPair V).fst := inferInstanceAs (ContractibleSpace V)
  have h1 : IsIso ((puncturedPair V).singularHomologyδ Rℤ (m + 1 + 1) (m + 1) rfl) := by
    rw [← TopPair.reducedSingularHomologyδ_comp_ι]
    have := TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace (puncturedPair V) Rℤ (m + 1)
    have hι : IsIso ((reducedSingularHomologyι Rℤ (m + 1)).app (puncturedPair V).snd) := by
      rw [← reducedSingularHomologySuccIso_hom, ← Iso.app_hom]
      infer_instance
    exact IsIso.comp_isIso' this hι
  have h2 : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
      (TopCat.ofHom (radial V))) := by
    rw [radial, ← ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
    infer_instance
  unfold radialδ
  exact IsIso.comp_isIso' h1 h2

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = m + 1 + 1)] in
theorem int_unit_mul_self {a : ℤ} (ha : IsUnit a) : a * a = 1 := by
  rcases Int.isUnit_iff.1 ha with rfl | rfl <;> rfl

include m in
theorem connectedSpace_sphere : ConnectedSpace (sphere (0 : V) 1) := by
  have h : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, Fact.out (p := finrank ℝ V = m + 1 + 1)]
    exact_mod_cast (by omega : 1 < m + 1 + 1)
  have : PathConnectedSpace (sphere (0 : V) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 zero_le_one)
  infer_instance

/-- **The connecting morphism and radial projection carry the local orientation of `V` at `0` to
`±[S(V)]`**: `radialδ` is an isomorphism, and the local homology of `V` at `0` is generated by the
local orientation. -/
theorem radialδ_localOrientation (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    ∃ w : ℤ, (w = 1 ∨ w = -1) ∧
      radialδ V m (oV 0).val = w • oS.fundamentalClass (by simp) := by
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (m := m)
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
  set σ := oS.fundamentalClass hS
  set τ : ((TopCat.toSSet.obj (TopCat.of (sphere (0 : V) 1))).homology Rℤ (m + 1) :
    ModuleCat.{0} ℤ) := radialδ V m (oV 0).val
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (radialδ V m)).2 σ
  obtain ⟨c, hc⟩ := (isLocalOrientation_iff _ _ _).1 (oV 0).property a
  have hσ : σ = c • τ := by
    rw [← ha, ← hc, map_zsmul]
    rfl
  obtain ⟨e, he⟩ := (oS.isFundamentalClass_fundamentalClass hS).exists_linearEquiv_isUnit hS
    (k := ℤ) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  have heσ : e σ = c * e τ := by rw [hσ, map_zsmul, smul_eq_mul]
  have hτ : IsUnit (e τ) := isUnit_of_mul_isUnit_right (heσ ▸ he)
  refine ⟨e τ * e σ, Int.isUnit_iff.1 (hτ.mul he), e.injective ?_⟩
  rw [map_zsmul, smul_eq_mul, mul_assoc, int_unit_mul_self he, mul_one]

end Radial

/-! ### The boundary degree -/

section Boundary

open AlgebraicTopology

variable {X M E G V : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  [Fact (finrank ℝ V = m + 1 + 1)] {ι : M → X}

/-- The normalized restriction `φ/|φ| : ∂X → S(V)` of a map `φ : X → V` without zeros on the
boundary `∂X = X ∖ ι(M)`. -/
def boundaryMap (ι : M → X) (φ : C(X, V)) (hφ : ∀ z ∈ (range ι)ᶜ, φ z ≠ 0) :
    C(((range ι)ᶜ : Set X), sphere (0 : V) 1) :=
  (radial V).comp
    ⟨fun z => ⟨φ z, hφ z z.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [T2Space X] [CompactSpace X] [TopologicalSpace M] [T2Space M] [FiniteDimensional ℝ V] in
theorem coe_boundaryMap_apply (φ : C(X, V)) (hφ : ∀ z ∈ (range ι)ᶜ, φ z ≠ 0)
    (z : ((range ι)ᶜ : Set X)) :
    (boundaryMap ι φ hφ z : V) = ‖φ z‖⁻¹ • φ z :=
  coe_radial_apply _

/-! ### The boundary orientation class and the degree -/

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace M] [T2Space M] in
theorem range_eq_compl_range_subtypeVal (ι : M → X) :
    range ι = (range (Subtype.val : ((range ι)ᶜ : Set X) → X))ᶜ := by
  rw [Subtype.range_coe, compl_compl]

/-- **The boundary orientation class** `∂[X, ∂X] ∈ H_{m+1}(∂X; ℤ)`: the image of the relative
fundamental class `[X, ∂X]` under the connecting morphism of the pair `(X, ∂X)`. It is a
fundamental class of `∂X` (`isFundamentalClass_boundaryClass`). -/
def boundaryClass (o : HomologicalOrientation M E (m + 1 + 1)) (hE : finrank ℝ E = m + 1 + 1)
    (hι : IsOpenEmbedding ι) (hf : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X)) :
    ((TopCat.toSSet.obj (TopCat.of ((range ι)ᶜ : Set X))).homology Rℤ (m + 1) :
      ModuleCat.{0} ℤ) :=
  (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyδ Rℤ (m + 1 + 1) (m + 1)
    rfl (o.fundamentalClassRel hE hι (range_eq_compl_range_subtypeVal ι) hf)

theorem isFundamentalClass_boundaryClass (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hf : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X)) :
    IsFundamentalClass (boundaryClass o hE hι hf) :=
  o.isFundamentalClass_singularHomologyδ_fundamentalClassRel hE hι _ hf

/-- **The standard orientation class of `S(V)`**: the image of the local orientation of `V` at `0`
under the connecting morphism of `(V, V ∖ {0})` followed by radial projection. It orients `S(V)` as
the boundary of the unit ball. -/
def sphereClass (oV : HomologicalOrientation V V (m + 1 + 1)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).obj
        (TopCat.of (sphere (0 : V) 1)) :=
  radialδ V m (oV 0).val

omit [Fact (finrank ℝ V = m + 1 + 1)] in
/-- **The boundary orientation class goes to the local degree times the sphere class.** For a map
`φ : X → V` without zeros on `∂X`, the normalized restriction `φ/|φ| : ∂X → S(V)` carries the
boundary orientation class `∂[X, ∂X]` to the local degree of `φ ∘ ι` at `0` times the standard
orientation class of `S(V)`. No sign and no connectedness of `∂X` are involved. -/
theorem map_boundaryClass_eq (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hf : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X))
    (oV : HomologicalOrientation V V (m + 1 + 1)) (φ : C(X, V))
    (hφ : ∀ z ∈ (range ι)ᶜ, φ z ≠ 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
        (TopCat.ofHom (boundaryMap ι φ hφ)) (boundaryClass o hE hι hf) =
      o.localDegree oV hE (φ.comp ⟨ι, hι.continuous⟩) 0 • sphereClass oV := by
  have hιf := range_eq_compl_range_subtypeVal ι
  set γ := o.fundamentalClassRel hE hι hιf hf
  set ι' : C(M, X) := ⟨ι, hι.continuous⟩
  set L := o.localDegree oV hE (φ.comp ι') 0
  have h0 : φ ⁻¹' {0} ⊆ range ι := fun z hz => by
    by_contra h
    exact hφ z h hz
  have hA : localHomologyMap Rℤ φ h0 (m + 1 + 1) γ = L • (oV 0).val := by
    set K := (φ.comp ι') ⁻¹' {0}
    have hK : IsCompact K := hι.isInducing.isCompact_preimage'
      (isClosed_singleton.preimage φ.continuous).isCompact h0
    have hKimg : ι '' K = φ ⁻¹' {0} := by
      simp only [K, ContinuousMap.coe_comp, preimage_comp]
      exact image_preimage_eq_of_subset h0
    have h1 : φ ⁻¹' {0} ⊆ ι '' K := hKimg.symm.subset
    rw [← localHomologyRestriction_comp_localHomologyMap Rℤ φ (image_subset_range ι K) h1,
      ConcreteCategory.comp_apply,
      o.localHomologyRestriction_fundamentalClassRel_image hE hι hιf hf hK,
      ← ConcreteCategory.comp_apply, localHomologyMap_comp]
    exact o.localHomologyMap_fundamentalClassOn_preimage_singleton oV hE (φ.comp ι') hK
  have hmaps : MapsTo φ ((range ι)ᶜ : Set X) ({0}ᶜ : Set V) := fun z hz => hφ z hz
  let g : TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X)) ⟶ puncturedPair V :=
    TopPair.ofSubsetMap (TopCat.ofHom φ) hmaps
  have hg : TopPair.singularHomologyMap g Rℤ (m + 1 + 1) = localHomologyMap Rℤ φ h0 (m + 1 + 1) :=
    (localHomologyMap_def Rℤ φ h0 (m + 1 + 1)).symm
  have hsnd : TopCat.ofHom (boundaryMap ι φ hφ) = TopPair.Hom.snd g ≫ TopCat.ofHom (radial V) := by
    ext z
    change (boundaryMap ι φ hφ z : V) = (radial V (TopPair.Hom.snd g z) : V)
    rw [coe_boundaryMap_apply]
    erw [coe_radial_apply, TopPair.ofSubsetMap_snd_apply]
    rfl
  have hcomp : TopPair.singularHomologyMap g Rℤ (m + 1 + 1) ≫ radialδ V m =
      (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyδ Rℤ (m + 1 + 1) (m + 1)
        rfl ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
          (TopCat.ofHom (boundaryMap ι φ hφ)) := by
    refine (TopPair.singularHomologyδ_naturality_assoc Rℤ g (m + 1 + 1) (m + 1) rfl
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
        (TopCat.ofHom (radial V)))).symm.trans ?_
    rw [hsnd]
    exact (Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ) (TopPair.Hom.snd g)
        (TopCat.ofHom (radial V))).symm)
  have := congrArg (fun f => ModuleCat.Hom.hom f γ) hcomp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [sphereClass, ← map_zsmul, ← hA, ← hg]
  exact this.symm

/-- **The boundary orientation class goes to the sum of the local indices times the sphere
class**, for a map with finitely many zeros. -/
theorem map_boundaryClass_eq_sum_localIndex (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hf : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X))
    (oV : HomologicalOrientation V V (m + 1 + 1)) (φ : C(X, V))
    (hφ : ∀ z ∈ (range ι)ᶜ, φ z ≠ 0)
    (hfin : ((φ.comp ⟨ι, hι.continuous⟩) ⁻¹' {0}).Finite) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
        (TopCat.ofHom (boundaryMap ι φ hφ)) (boundaryClass o hE hι hf) =
      (∑ x ∈ hfin.toFinset, o.localIndex oV (φ.comp ⟨ι, hι.continuous⟩) x) • sphereClass oV := by
  rw [map_boundaryClass_eq,
    o.localDegree_eq_sum_localIndex oV hE (Fact.out : finrank ℝ V = m + 1 + 1) _ hfin]

/-- The standard orientation class of `S(V)` is a fundamental class when `S(V)` is orientable. -/
theorem exists_orientation_fundamentalClass_eq_sphereClass
    (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    ∃ oS' : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1),
      oS'.fundamentalClass (by simp) = sphereClass oV := by
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (m := m)
  have : Nonempty (sphere (0 : V) 1) := ConnectedSpace.toNonempty
  obtain ⟨w, hw, hτ⟩ := radialδ_localOrientation (m := m) oV oS
  have hμ : IsFundamentalClass (sphereClass oV) := by
    rw [sphereClass, hτ, oS.isFundamentalClass_zsmul_fundamentalClass_iff]
    rcases hw with rfl | rfl <;> simp
  exact exists_orientation_fundamentalClass_eq (by simp) hμ

/-- **The boundary orientation.** If the boundary `∂X` is a manifold of dimension `m + 1`, it has
an orientation induced by the boundary orientation class: its local orientation at each point is
the image of `∂[X, ∂X]`. -/
theorem exists_boundaryOrientation (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hf : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X))
    [ChartedSpace G ((range ι)ᶜ : Set X)] :
    ∃ oB : HomologicalOrientation ((range ι)ᶜ : Set X) G (m + 1), ∀ z,
      (oB z).val = singularHomologyToLocalHomology Rℤ z (m + 1) (boundaryClass o hE hι hf) :=
  exists_orientation_of_isFundamentalClass (isFundamentalClass_boundaryClass o hE hι hf)

/-- **The degree on the boundary is the sum of the local indices at the zeros** (Lemma 2.1 of
arXiv:1902.00935, Proposition 4.5 of Outerelo–Ruiz). Let `X` be a compact Hausdorff space
containing an oriented `(m + 2)`-manifold `M` as an open subset `ι(M)` whose complement `∂X` is
collared and a manifold of dimension `m + 1`, oriented as the boundary (its local orientations are
the images of `∂[X, ∂X]`), and let `S(V)` carry its orientation as the boundary of the unit
ball (its fundamental class is `sphereClass`). For every continuous `φ : X → V` without zeros on
`∂X` and with finitely many zeros, the degree of `φ/|φ| : ∂X → S(V)` is the sum of the local
indices of `φ ∘ ι` at its zeros. -/
theorem degree_boundary_eq_sum_localIndex (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hf : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X))
    [ChartedSpace G ((range ι)ᶜ : Set X)]
    (oB : HomologicalOrientation ((range ι)ᶜ : Set X) G (m + 1)) (hG : finrank ℝ G = m + 1)
    (hB : ∀ z, (oB z).val =
      singularHomologyToLocalHomology Rℤ z (m + 1) (boundaryClass o hE hι hf))
    (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hS : oS.fundamentalClass (by simp) = sphereClass oV) (φ : C(X, V))
    (hφ : ∀ z ∈ (range ι)ᶜ, φ z ≠ 0)
    (hfin : ((φ.comp ⟨ι, hι.continuous⟩) ⁻¹' {0}).Finite) :
    oB.degree oS hG (boundaryMap ι φ hφ) =
      ∑ x ∈ hfin.toFinset, o.localIndex oV (φ.comp ⟨ι, hι.continuous⟩) x := by
  have : CompactSpace ((range ι)ᶜ : Set X) :=
    isCompact_iff_compactSpace.1 hι.isOpen_range.isClosed_compl.isCompact
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (m := m)
  have : Nonempty (sphere (0 : V) 1) := ConnectedSpace.toNonempty
  have hS' : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
  have hdeg := oB.mapFundamentalClass_eq_degree_smul oS hG hS' (boundaryMap ι φ hφ)
  rw [oB.mapFundamentalClass_def,
    ← oB.eq_fundamentalClass hG fun z => (hB z).symm] at hdeg
  have hsum := map_boundaryClass_eq_sum_localIndex o hE hι hf oV φ hφ hfin
  obtain ⟨e, he⟩ := (oS.isFundamentalClass_fundamentalClass hS').exists_linearEquiv_isUnit hS'
    (k := ℤ) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  have h2 : oB.degree oS hG (boundaryMap ι φ hφ) • oS.fundamentalClass hS' =
      (∑ x ∈ hfin.toFinset, o.localIndex oV (φ.comp ⟨ι, hι.continuous⟩) x) •
        oS.fundamentalClass hS' := by
    rw [← hdeg, hS]
    exact hsum
  have h3 := congrArg e h2
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h3
  exact mul_right_cancel₀ he.ne_zero h3

/-- **The degree on the boundary is the local degree at the zeros.** Let `X` be a compact
Hausdorff space containing an oriented `(m + 2)`-manifold `M` as an open subset `ι(M)` whose
complement `∂X` is collared, a closed connected oriented `(m + 1)`-manifold. There is a sign
`ε = ±1`, depending only on the orientations, such that for every continuous `φ : X → V` without
zeros on `∂X`, the degree of `φ/|φ| : ∂X → S(V)` is `ε` times the local degree of `φ ∘ ι` at `0`. -/
theorem degree_boundary_eq (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    [ChartedSpace G ((range ι)ᶜ : Set X)] [ConnectedSpace ((range ι)ᶜ : Set X)]
    (hf : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X))
    (oB : HomologicalOrientation ((range ι)ᶜ : Set X) G (m + 1)) (hG : finrank ℝ G = m + 1)
    (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (φ : C(X, V)) (hφ : ∀ z ∈ (range ι)ᶜ, φ z ≠ 0),
      oB.degree oS hG (boundaryMap ι φ hφ) =
        ε * o.localDegree oV hE (φ.comp ⟨ι, hι.continuous⟩) 0 := by
  have : CompactSpace ((range ι)ᶜ : Set X) :=
    isCompact_iff_compactSpace.1 hι.isOpen_range.isClosed_compl.isCompact
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (m := m)
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
  -- The boundary orientation class is `u • [∂X]`.
  obtain ⟨u, hu, hμu⟩ := eq_zsmul_fundamentalClass_of_isFundamentalClass oB hG
    (isFundamentalClass_boundaryClass o hE hι hf)
  -- The standard orientation class of `S(V)` is `w • [S(V)]`.
  obtain ⟨w, hw, hτ⟩ := radialδ_localOrientation (m := m) oV oS
  refine ⟨u * w, ?_, fun φ hφ => ?_⟩
  · rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp
  set L := o.localDegree oV hE (φ.comp ⟨ι, hι.continuous⟩) 0
  have hdeg := oB.mapFundamentalClass_eq_degree_smul oS hG hS (boundaryMap ι φ hφ)
  set d := oB.degree oS hG (boundaryMap ι φ hφ)
  have hmap := map_boundaryClass_eq o hE hι hf oV φ hφ
  have hu_map : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
      (TopCat.ofHom (boundaryMap ι φ hφ)) (boundaryClass o hE hι hf) =
        (u * d) • oS.fundamentalClass hS := by
    rw [mul_smul, ← hdeg, oB.mapFundamentalClass_def, hμu]
    erw [map_zsmul]
    rfl
  have hmap' : (u * d) • oS.fundamentalClass hS = (L * w) • oS.fundamentalClass hS := by
    rw [mul_smul L, ← hτ]
    exact hu_map.symm.trans hmap
  have : Nonempty (sphere (0 : V) 1) := ConnectedSpace.toNonempty
  obtain ⟨e, he⟩ := (oS.isFundamentalClass_fundamentalClass hS).exists_linearEquiv_isUnit hS
    (k := ℤ) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  have h2 := congrArg e hmap'
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h2
  have h3 : u * d = L * w := mul_right_cancel₀ he.ne_zero h2
  have hu' : u * u = 1 := by rcases hu with rfl | rfl <;> rfl
  calc d = u * u * d := by rw [hu', one_mul]
    _ = u * w * L := by rw [mul_assoc, h3]; ring

end Boundary

end TopComb.BoundaryDegree
