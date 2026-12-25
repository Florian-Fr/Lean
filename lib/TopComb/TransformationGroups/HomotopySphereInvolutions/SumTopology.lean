module

public import DifferentialGeometry.Topology.HighDimensional.PoincareHighDim
public import TopComb.Connectivity.Glue
public import TopComb.Homotopy.Freudenthal.ProductOnto
public import TopComb.TransformationGroups.HomotopySpheres.Recognition
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumExistence

/-!
# Connected sums of homotopy spheres

* `TopComb.contractibleSpace_compl_of_homotopySphere`: the complement of a point in a homotopy
  sphere of dimension at least five is contractible;
* `TopComb.nonempty_homotopyEquiv_sphere_of_cover`: a closed `n`-manifold that is the union of two
  contractible open sets whose intersection is homotopy equivalent to `Sⁿ⁻¹` is a homotopy sphere;
* `TopComb.HomotopySphereInvolution.exists_isSumAlong`: connected sums of involutions of homotopy
  spheres along given charts are involutions of homotopy spheres.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module CategoryTheory

open scoped Manifold ContDiff ContinuousMap

namespace TopComb

open SphereInvolution

section Homology

/-- **The homology of a union of two contractible open sets.** -/
theorem nonempty_integralHomology_iso_of_cover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) [ContractibleSpace U]
    [ContractibleSpace V] {n : ℕ} (e : ↥(U ∩ V) ≃ₕ sphere (0 : Euc (n + 1)) 1) (k : ℕ) :
    Nonempty (((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology (k + 1) ≅
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj
        (TopCat.of (sphere (0 : Euc (n + 1)) 1))) :=
  ⟨(asIso (TopCat.reducedMayerVietorisδ (X := TopCat.of X) (ModuleCat.of ℤ ℤ) hU hV hUV k)).trans
    (e.reducedSingularHomologyIso (ModuleCat.of ℤ ℤ) k)⟩

/-- **Homotopy spheres as unions of two contractible open sets.** A closed `n`-manifold, `n ≥ 3`,
that is the union of two contractible open sets whose intersection is homotopy equivalent to `Sⁿ⁻¹`
is homotopy equivalent to `Sⁿ`. -/
theorem nonempty_homotopyEquiv_sphere_of_cover {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (Euc (n + 1)) X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) [ContractibleSpace U] [ContractibleSpace V]
    (e : ↥(U ∩ V) ≃ₕ sphere (0 : Euc (n + 1)) 1) : Nonempty (X ≃ₕ USph (n + 1)) := by
  have hE : finrank ℝ (Euc (n + 1)) = n + 1 := finrank_euclideanSpace_fin
  have h1 : SimplyConnectedSpace (sphere (0 : Euc (n + 1)) 1) :=
    TauCeti.simplyConnectedSpace_sphere (by rw [← finrank_eq_rank, hE]; exact_mod_cast by lia) 0
      zero_le_one
  have h2 : SimplyConnectedSpace ↥(U ∩ V) := e.simplyConnectedSpace
  have := (isConnBelow_two_of_isOpen_cover hU hV hUV isConnBelow_two_of_simplyConnectedSpace
    isConnBelow_two_of_simplyConnectedSpace
    (isConnBelow_two_of_simplyConnectedSpace.mono (by lia))).simplyConnectedSpace
  refine nonempty_homotopyEquiv_sphere_of_manifold (by lia) (fun q hq0 hqn => ?_) ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    obtain ⟨i⟩ := nonempty_integralHomology_iso_of_cover hU hV hUV e k
    exact ModuleCat.subsingleton_of_isZero
      ((TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ) hE
        (by lia : k ≠ n)).of_iso i)
  · obtain ⟨i⟩ := nonempty_integralHomology_iso_of_cover hU hV hUV e n
    exact ⟨(i.trans (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ))).toLinearEquiv.toAddEquiv⟩

/-- **Homotopy spheres without a point.** The complement of a point in a closed manifold of
dimension `n ≥ 5` that is homotopy equivalent to `Sⁿ` is contractible. -/
theorem contractibleSpace_compl_of_homotopySphere {n : ℕ} (hn : 5 ≤ n) {X : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Euc n) X]
    (h : Nonempty (X ≃ₕ USph n)) (p : X) : ContractibleSpace ({p}ᶜ : Set X) := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := DifferentialGeometry.Topology.poincare_high_dim_topological hn e
  have := TauCeti.contractibleSpace_sphere_compl_singleton (f p)
  have h1 : f ⁻¹' {f p}ᶜ = {p}ᶜ := by
    ext x
    simp
  exact ((Homeomorph.setCongr h1.symm).trans
    (f.sets (s := f ⁻¹' {f p}ᶜ) (t := {f p}ᶜ) rfl)).contractibleSpace

end Homology

namespace SmoothInvolution

variable {n k : ℕ} {M N P : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {C : SmoothInvolution n k P}
  {φ₁ : Euc n → M} {φ₂ : Euc n → N} {j₁ : M → P} {j₂ : N → P}

end SmoothInvolution

/-- An injective local diffeomorphism on an open set maps it homeomorphically onto the image. -/
theorem nonempty_homeomorph_image {E H E' H' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] {U : Set X} (hU : IsOpen U)
    {j : X → Y} (hj : ∀ x ∈ U, IsLocalDiffeomorphAt I I' ∞ j x) (hi : InjOn j U) :
    IsOpen (j '' U) ∧ Nonempty (U ≃ₜ ↥(j '' U)) := by
  let U' : TopologicalSpace.Opens X := ⟨U, hU⟩
  have h1 : IsLocalDiffeomorph I I' ∞ (j ∘ (Subtype.val : U' → X)) := fun x =>
    (TauCeti.isLocalDiffeomorph_subtype_val x).comp (hg := hj x x.2)
  have h2 : IsOpenEmbedding (j ∘ (Subtype.val : U' → X)) :=
    .of_continuous_injective_isOpenMap h1.contMDiff.continuous
      (fun x y h => Subtype.ext (hi x.2 y.2 h)) h1.isOpenMap
  have h3 : range (j ∘ (Subtype.val : U' → X)) = j '' U := by
    rw [range_comp]
    exact congrArg (image j) Subtype.range_coe
  exact ⟨h3 ▸ h2.isOpen_range, ⟨h2.isEmbedding.toHomeomorph.trans (.setCongr h3)⟩⟩

namespace SmoothInvolution

variable {n k : ℕ} {M N P : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {C : SmoothInvolution n k P}
  {φ₁ : Euc n → M} {φ₂ : Euc n → N} {j₁ : M → P} {j₂ : N → P}

/-- The two parts of a connected sum meet in the image of the punctured chart. -/
theorem IsSumAlong.image_inter_image (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) :
    j₁ '' {φ₁ 0}ᶜ ∩ j₂ '' {φ₂ 0}ᶜ = (j₁ ∘ φ₁) '' {0}ᶜ := by
  ext p
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
    obtain ⟨v, hv, rfl, -⟩ := h.eq_imp x y hx hy hxy.symm
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨_, fun h0 => hv (h.chart₁.injective h0), rfl⟩, _,
      fun h0 => inversion_ne_zero hv (h.chart₂.injective h0), (h.glue v hv).symm⟩

/-- **Connected sums of homotopy spheres are homotopy spheres.** -/
theorem IsSumAlong.nonempty_homotopyEquiv [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    [T2Space P] (hn : 5 ≤ n) (hM : Nonempty (M ≃ₕ USph n)) (hN : Nonempty (N ≃ₕ USph n))
    (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) : Nonempty (P ≃ₕ USph n) := by
  have := h.compactSpace
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨h1, ⟨e₁⟩⟩ := nonempty_homeomorph_image isOpen_compl_singleton
    h.emb₁.isLocalDiffeomorphAt h.emb₁.injOn
  obtain ⟨h2, ⟨e₂⟩⟩ := nonempty_homeomorph_image isOpen_compl_singleton
    h.emb₂.isLocalDiffeomorphAt h.emb₂.injOn
  obtain ⟨-, ⟨e⟩⟩ := nonempty_homeomorph_image (U := ({0}ᶜ : Set (Euc (m + 1)))) (j := j₁ ∘ φ₁)
    (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 1)) isOpen_compl_singleton
    (fun v hv => (h.chart₁.isLocalDiffeomorph v).comp
      (hg := h.emb₁.isLocalDiffeomorphAt _ fun h0 => hv (h.chart₁.injective h0)))
    fun v hv w hw hvw => h.chart₁.injective (h.emb₁.injOn (fun h0 => hv (h.chart₁.injective h0))
      (fun h0 => hw (h.chart₁.injective h0)) hvw)
  have := contractibleSpace_compl_of_homotopySphere hn hM (φ₁ 0)
  have := contractibleSpace_compl_of_homotopySphere hn hN (φ₂ 0)
  have := e₁.symm.contractibleSpace
  have := e₂.symm.contractibleSpace
  refine nonempty_homotopyEquiv_sphere_of_cover (by lia) h1 h2 h.cover ?_
  exact ((Homeomorph.setCongr h.image_inter_image).trans e.symm).toHomotopyEquiv.trans
    (FrProd.punctHomotopyEquiv (Euc (m + 1)))

end SmoothInvolution

namespace HomotopySphereInvolution

variable {n k : ℕ}

instance (A : HomotopySphereInvolution n k) : SecondCountableTopology A.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (Euc n) A.Carrier

/-- **Connected sums of involutions of homotopy spheres exist along all invariant charts** (Bredon,
*Introduction to Compact Transformation Groups*, p. 340). -/
theorem exists_isSumAlong (hn : 5 ≤ n) (hk0 : k ≠ 0) (hk : k ≤ n)
    (A B : HomotopySphereInvolution n k) {φ₁ : Euc n → A.Carrier} {φ₂ : Euc n → B.Carrier}
    (h₁ : A.involution.IsPositiveChart φ₁) (h₂ : B.involution.IsPositiveChart φ₂) :
    ∃ (C : HomotopySphereInvolution n k) (j₁ : A.Carrier → C.Carrier) (j₂ : B.Carrier → C.Carrier),
      A.involution.IsSumAlong B.involution C.involution φ₁ φ₂ j₁ j₂ := by
  obtain ⟨P, i1, i2, i3, i4, i5, C, j₁, j₂, h⟩ := h₁.exists_isSumAlong hk0 hk h₂
  have := h.compactSpace
  exact ⟨⟨P, h.nonempty_homotopyEquiv hn A.nonempty_homotopyEquiv B.nonempty_homotopyEquiv, C⟩,
    j₁, j₂, h⟩

end HomotopySphereInvolution

end TopComb
