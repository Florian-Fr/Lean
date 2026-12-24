module

public import TopComb.EquivariantHopf.SimpleTargets.BoundaryValue

/-!
# From relative homology to the homotopy group of an `n`-simple space

T. tom Dieck, *Transformation Groups*, p. 115. Let `Z` be a path connected `n`-simple space,
`n ≥ 2`, let `B ⊆ Y` be such that cubes of dimension at most `n` with boundary in `B` can be
deformed into `B`, and let `h : B → Z` be a map. The relative Hurewicz theorem gives a homomorphism
`Hₙ₊₁(Y, B) → πₙ(Z)` which sends the class of a cube `c : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (Y, B)` to the class of
`h ∘ c` on `∂Iⁿ⁺¹` (`TopComb.SimpleTarget.exists_homologyValue`). It is constructed directly from
cubical chains, for arbitrary, also for not simply connected, `B`; the necessary relation is
`TopComb.SimpleTarget.sum_faceValue_eq_zero`.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.RelHomotopyGroup unitInterval CategoryTheory
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

variable {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] {d : ℕ}
  (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z) {Y : TopCat.{0}} {B : Set Y}

/-- The homomorphism on relative cubical homology. -/
theorem exists_cubicalHomologyValue (h : C(B, Z))
    (D : SubspaceCubeDeformation (range (TopPair.ofSubset B).map) (d + 3 : ℕ)) :
    ∃ φ : ((TopPair.ofSubset B).cubicalChainComplex ℤ).homology (d + 3) →+
        Additive (π_ (d + 2) Z z₀),
      ∀ (c : SingularCube (TopPair.ofSubset B).fst (d + 3))
        (hc : MapsTo c (Cube.boundary (Fin (d + 3))) (range (TopPair.ofSubset B).map)),
        φ (((TopPair.ofSubset B).cubicalChainComplex ℤ).homologyπ (d + 3)
          (TopPair.cubicalCycleOfCube ℤ c hc)) = cubeValue hZ z₀ h c := by
  let M := Additive (π_ (d + 2) Z z₀)
  let gChain : NormalizedCubicalChain (TopPair.ofSubset B).fst ℤ (d + 3) →ₗ[ℤ] M :=
    NormalizedCubicalChain.desc (cubeValue (Y := Y) hZ z₀ h) fun c hc ↦
      cubeValue_of_isDegenerate (Y := Y) hZ z₀ h hc
  have hgMap : gChain ∘ₗ NormalizedCubicalChain.map ℤ (TopPair.ofSubset B).map.hom (d + 3) = 0 :=
    NormalizedCubicalChain.linearMap_ext fun c ↦ by
      refine (congrArg gChain (NormalizedCubicalChain.map_ofCube _ _ c)).trans
        ((NormalizedCubicalChain.desc_ofCube _ _ _).trans
          (cubeValue_of_range_subset (Y := Y) hZ z₀ h ?_))
      rintro _ ⟨z, rfl⟩
      exact (c z).2
  let relHom : ((TopPair.ofSubset B).cubicalChainComplex ℤ).X (d + 3) →ₗ[ℤ] M :=
    TopPair.cubicalChainComplexXDesc ℤ gChain hgMap
  have hrel (c : SingularCube (TopPair.ofSubset B).fst (d + 3)) :
      relHom (TopPair.cubicalChainOfCube ℤ c) = cubeValue (Y := Y) hZ z₀ h c :=
    (TopPair.cubicalChainComplexXDesc_cubicalChainOfCube ℤ gChain hgMap c).trans
      (NormalizedCubicalChain.desc_ofCube _ _ c)
  have hend {m : ℕ} (c : SingularCube (TopPair.ofSubset B).fst m) :
      (D.relEndChainMap ℤ).f m (TopPair.cubicalChainOfCube ℤ c) =
        TopPair.cubicalChainOfCube ℤ (D.endCube c) := by
    rw [TopPair.cubicalChainOfCube_def, TopPair.cubicalChainOfCube_def,
      ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, D.π_relEndChainMap,
      HomologicalComplex.comp_f, ModuleCat.comp_apply]
    congr 1
    rw [normalizedCubicalChainComplexXEquiv_symm_apply, D.endChainMap_f_apply,
      D.endChain_ofCube, normalizedCubicalChainComplexXEquiv_symm_apply]
  have hd : relHom ∘ₗ (((TopPair.ofSubset B).cubicalChainComplex ℤ).d (d + 4) (d + 3)).hom ∘ₗ
      ((D.relEndChainMap ℤ).f (d + 4)).hom = 0 := by
    refine TopPair.cubicalChainComplexX_linearMap_ext fun c ↦ ?_
    have hc : FacesBoundaryIn (Y := Y) B (D.endCube c) := by
      intro j t ht z hz
      have hface : SingularCube.face j t (D.endCube c) =
          D.endCube (SingularCube.face j t c) := D.face_endCube c j ht
      have hmem := D.mapsTo_endCube_boundary (m := d + 2)
        (by exact_mod_cast Nat.lt_succ_self (d + 2)) (SingularCube.face j t c) hz
      rw [← hface] at hmem
      exact TopPair.range_ofSubset_map.subset hmem
    change relHom (((TopPair.ofSubset B).cubicalChainComplex ℤ).d (d + 4) (d + 3)
      ((D.relEndChainMap ℤ).f (d + 4) (TopPair.cubicalChainOfCube ℤ c))) = 0
    rw [hend c, TopPair.d_cubicalChainOfCube_eq_sum, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_faceValue_eq_zero hZ z₀ h hc)
    refine (relHom.map_smul _ _).trans (congrArg₂ (· • ·) rfl ?_)
    exact (relHom.map_sub _ _).trans (congrArg₂ (· - ·) (hrel _) (hrel _))
  let K := (TopPair.ofSubset B).cubicalChainComplex ℤ
  let ψ : K.cycles (d + 3) →+ M :=
    (relHom ∘ₗ ((D.relEndChainMap ℤ).f (d + 3)).hom).toAddMonoidHom.comp
      (K.iCycles (d + 3)).hom.toAddMonoidHom
  have hle : AddMonoidHom.ker (K.homologyπ (d + 3)).hom.toAddMonoidHom ≤ AddMonoidHom.ker ψ := by
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    obtain ⟨x, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff (m := d + 4) (by simp) z).1 hz
    change relHom ((D.relEndChainMap ℤ).f (d + 3)
      (K.iCycles (d + 3) (K.toCycles (d + 4) (d + 3) x))) = 0
    have hi : K.iCycles (d + 3) (K.toCycles (d + 4) (d + 3) x) = K.d (d + 4) (d + 3) x :=
      ConcreteCategory.congr_hom (K.toCycles_i (d + 4) (d + 3)) x
    rw [hi, ← ModuleCat.comp_apply, ← (D.relEndChainMap ℤ).comm (d + 4) (d + 3),
      ModuleCat.comp_apply]
    exact LinearMap.congr_fun hd x
  let e := QuotientAddGroup.quotientKerEquivOfSurjective
    (K.homologyπ (d + 3)).hom.toAddMonoidHom (K.moduleCat_homologyπ_surjective (d + 3))
  refine ⟨(QuotientAddGroup.lift _ ψ hle).comp e.symm.toAddMonoidHom, fun c hc ↦ ?_⟩
  have h1 : e.symm (K.homologyπ (d + 3) (TopPair.cubicalCycleOfCube ℤ c hc)) =
      QuotientAddGroup.mk (TopPair.cubicalCycleOfCube ℤ c hc) := e.symm_apply_eq.2 rfl
  change QuotientAddGroup.lift _ ψ hle (e.symm _) = _
  rw [h1]
  change relHom ((D.relEndChainMap ℤ).f (d + 3)
    (K.iCycles (d + 3) (TopPair.cubicalCycleOfCube ℤ c hc))) = _
  rw [TopPair.iCycles_cubicalCycleOfCube, hend, hrel]
  -- The deformation is constant on the boundary of the cube.
  obtain ⟨H⟩ := D.homotopicRel hc
  have h2 (z) (hz : z ∈ Cube.boundary (Fin (d + 3))) : D.endCube c z = c z :=
    ((D.endCube_apply c z).trans (H.apply_one z).symm).trans (H.eq_fst 1 hz)
  have hcB : MapsTo c (Cube.boundary (Fin (d + 3))) B :=
    fun z hz ↦ TopPair.range_ofSubset_map.subset (hc hz)
  have heB : MapsTo (D.endCube c) (Cube.boundary (Fin (d + 3))) B := fun z hz ↦ by
    rw [h2 z hz]; exact hcB hz
  rw [cubeValue_of_mapsTo (Y := Y) hZ z₀ h hcB, cubeValue_of_mapsTo (Y := Y) hZ z₀ h heB]
  refine congrArg (fun f ↦ Additive.ofMul (cubeBoundaryValue hZ z₀ (h.comp f))) ?_
  exact ContinuousMap.ext fun z ↦ Subtype.ext (h2 z z.2)

/-- **The homomorphism `Hₙ₊₁(Y, B) → πₙ(Z)`** determined by `h : B → Z`: the image of the class of a
cube `c : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (Y, B)` is the class of `h ∘ c` on `∂Iⁿ⁺¹`. -/
theorem exists_homologyValue (h : C(B, Z)) (hD : Nonempty (SubspaceCubeDeformation B (d + 3 : ℕ))) :
    ∃ φ : ((TopPair.ofSubset B).singularHomology (ModuleCat.of ℤ ℤ) (d + 3) : ModuleCat ℤ) →ₗ[ℤ]
        Additive (π_ (d + 2) Z z₀),
      ∀ (c : SingularCube (TopPair.ofSubset B).fst (d + 3))
        (hc : MapsTo c (Cube.boundary (Fin (d + 3))) (range (TopPair.ofSubset B).map)),
        φ (TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) (ModuleCat.of ℤ ℤ) (d + 3)
          ((singularHomologyCubeBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)) =
            cubeValue hZ z₀ h c := by
  rw [← TopPair.range_ofSubset_map (B := B)] at hD
  obtain ⟨D⟩ := hD
  obtain ⟨φ, hφ⟩ := exists_cubicalHomologyValue hZ z₀ h D
  obtain ⟨ε, hε⟩ :=
    exists_singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_eq_units_smul (d + 2)
  let iso := TopPair.singularCubicalHomologyIso ℤ (TopPair.ofSubset B) (d + 3)
  let ψ := (ε : ℤ) • φ.comp iso.hom.hom.toAddMonoidHom
  refine ⟨{ ψ with map_smul' := fun k x ↦ map_intCast_smul ψ ℤ ℤ k x }, fun c hc ↦ ?_⟩
  have hnat := ConcreteCategory.congr_hom (TopPair.singularCubicalHomologyIso_inv_naturality ℤ
    (cubeBoundaryPairHom c hc) (d + 3)) (((cubeBoundaryPair.{0} (d + 3)).cubicalChainComplex
      ℤ).homologyπ (d + 3) (cubeBoundaryPairCycle ℤ (d + 2)))
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle ℤ c hc] at hnat
  let f := (TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) (ModuleCat.of ℤ ℤ)
    (d + 3)).hom.toAddMonoidHom
  have h2 := hnat.trans ((congrArg f hε).trans (map_zsmul f (ε : ℤ) _))
  have h3 := congrArg iso.hom.hom.toAddMonoidHom h2
  rw [map_zsmul] at h3
  have h4 := congrArg φ ((Iso.inv_hom_id_apply iso _).symm.trans h3)
  rw [map_zsmul] at h4
  exact h4.symm.trans (hφ c hc)

end TopComb.SimpleTarget
