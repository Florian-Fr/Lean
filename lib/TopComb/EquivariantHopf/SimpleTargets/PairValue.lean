module

public import TopComb.EquivariantHopf.SimpleTargets.SphereGenerator
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.DiskBoundary

/-!
# The homomorphism from the relative homology of a pair to the homotopy group of a target

T. tom Dieck, *Transformation Groups*, p. 116. Let `P = (Y, B)` be a pair of spaces such that cubes
of dimension at most `n = d + 2` with boundary in `B` can be deformed into `B`, let `Z` be a path
connected `n`-simple space and `h : B → Z` a map. There is a homomorphism `Hₙ₊₁(Y, B) → πₙ(Z)`
with the following properties (`TopComb.SimpleTarget.exists_pairValue`).

* A map of pairs `ς : (Dⁿ⁺¹, Sⁿ) → (Y, B)` sends the generator of `Hₙ₊₁(Dⁿ⁺¹, Sⁿ)` to a class with
  the image `[h ∘ ς : Sⁿ → Z]`.
* The image in `Hₙ₊₁(Y, B)` of a spherical class of `Hₙ₊₁(Y)` is sent to `0`. This is the reason why
  obstruction cochains are cocycles.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.RelHomotopyGroup unitInterval CategoryTheory
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

variable {d : ℕ} {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
  (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z) {P : TopPair.{0}}

/-- The boundary of the cube as the subspace of the pair `(Iᵐ, ∂Iᵐ)`. -/
def cubeBoundaryUp (m : ℕ) : C(Cube.boundary (Fin m), (cubeBoundaryPair.{0} m).snd) :=
  ⟨fun x ↦ ⟨ULift.up x.1, x.2⟩, by fun_prop⟩

/-- The standard sphere as the subspace of the pair `(Dᵐ⁺¹, Sᵐ)`. -/
def sphereUp (m : ℕ) : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
    (diskBoundaryPair.{0} (m + 1)).snd) :=
  ⟨ULift.up, continuous_uliftUp⟩

/-- The homomorphism `Hₙ₊₁(Y, B) → πₙ(Z)` of a pair, described on maps of the pair
`(Iⁿ⁺¹, ∂Iⁿ⁺¹)`. -/
theorem exists_pairValue_cube (h : C(P.snd, Z))
    (hD : Nonempty (SubspaceCubeDeformation (range P.map) (d + 3 : ℕ))) :
    ∃ φ : (P.singularHomology (ModuleCat.of ℤ ℤ) (d + 3) : ModuleCat ℤ) →ₗ[ℤ]
        Additive (π_ (d + 2) Z z₀), ∀ τ : cubeBoundaryPair.{0} (d + 3) ⟶ P,
      φ (TopPair.singularHomologyMap τ (ModuleCat.of ℤ ℤ) (d + 3)
        ((singularHomologyCubeBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)) =
      .ofMul (cubeBoundaryValue hZ z₀
        (h.comp ((TopPair.Hom.snd τ).hom.comp (cubeBoundaryUp (d + 3))))) := by
  let e := P.isoOfSubsetRange
  let R := ModuleCat.of ℤ ℤ
  let h' : C(range P.map, Z) := h.comp (TopPair.Hom.snd e.inv).hom
  obtain ⟨φ, hφ⟩ := exists_homologyValue hZ z₀ (Y := P.fst) h' hD
  refine ⟨φ.comp (TopPair.singularHomologyMap e.hom R (d + 3)).hom, fun τ ↦ ?_⟩
  let c : SingularCube P.fst (d + 3) := (TopPair.Hom.fst τ).hom.comp ⟨ULift.up, continuous_uliftUp⟩
  have hw (x : Cube.boundary (Fin (d + 3))) :
      P.map (TopPair.Hom.snd τ (cubeBoundaryUp (d + 3) x)) = c x.1 :=
    ConcreteCategory.congr_hom (TopPair.Hom.w τ) (cubeBoundaryUp (d + 3) x)
  have hc : MapsTo c (Cube.boundary (Fin (d + 3))) (range P.map) := fun x hx ↦ ⟨_, hw ⟨x, hx⟩⟩
  have hc' : MapsTo c (Cube.boundary (Fin (d + 3)))
      (range (TopPair.ofSubset (X := P.fst) (range P.map)).map) :=
    fun x hx ↦ TopPair.range_ofSubset_map.superset (hc hx)
  have hτ : τ ≫ e.hom = cubeBoundaryPairHom (P := TopPair.ofSubset (X := P.fst) (range P.map))
      c hc' := TopPair.hom_ext_of_fst _ (by
    ext z
    exact (P.isoOfSubsetRange_hom_fst_apply (TopPair.Hom.fst τ z)).trans
      (cubeBoundaryPairHom_fst_apply (P := TopPair.ofSubset (X := P.fst) (range P.map))
        c hc' z).symm)
  have h1 (x) : (TopPair.singularHomologyMap e.hom R (d + 3)).hom
      (TopPair.singularHomologyMap τ R (d + 3) x) =
      TopPair.singularHomologyMap (τ ≫ e.hom) R (d + 3) x := by
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  rw [LinearMap.comp_apply, h1, hτ]
  refine (hφ c hc').trans ((cubeValue_of_mapsTo (Y := P.fst) hZ z₀ h' hc).trans ?_)
  refine congrArg (fun f ↦ Additive.ofMul (cubeBoundaryValue hZ z₀ f)) (ContinuousMap.ext fun x ↦
    congrArg h (P.isEmbedding_map.injective ?_))
  exact (P.isoOfSubsetRange_inv_snd_apply _).trans (hw x).symm

/-- **The homomorphism `Hₙ₊₁(Y, B) → πₙ(Z)` of a map `h : B → Z`.** It sends the class of a map of
pairs `ς : (Dⁿ⁺¹, Sⁿ) → (Y, B)` to the class of `h ∘ ς` on `Sⁿ`, and it vanishes on the images of
spherical classes of `Hₙ₊₁(Y)`. -/
theorem exists_pairValue (h : C(P.snd, Z)) (h₀ : ∀ x : P.fst, ∃ b, Joined x (P.map b))
    (hD : Nonempty (SubspaceCubeDeformation (range P.map) (d + 3 : ℕ))) :
    ∃ φ : (P.singularHomology (ModuleCat.of ℤ ℤ) (d + 3) : ModuleCat ℤ) →ₗ[ℤ]
        Additive (π_ (d + 2) Z z₀),
      (∀ ς : diskBoundaryPair.{0} (d + 3) ⟶ P,
        φ (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3)
          ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)) =
        .ofMul (sphereValue hZ z₀
          (.mk (h.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2))))))) ∧
      ∀ f : TopCat.diskBoundary.{0} (d + 4) ⟶ P.fst,
        φ (P.singularHomologyπ (ModuleCat.of ℤ ℤ) (d + 3)
          (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) (d + 3)
            ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (d + 3)).app
              (TopCat.diskBoundary.{0} (d + 4))
              ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)))) =
          0 := by
  let R := ModuleCat.of ℤ ℤ
  obtain ⟨φ, hφ⟩ := exists_pairValue_cube hZ z₀ h hD
  let s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1,
      Cube.boundary (Fin (d + 3))) :=
    ⟨fun x ↦ ⟨_, (TopPair.Hom.snd (diskBoundaryPairToCube.{0} (d + 3)) (sphereUp (d + 2) x)).2⟩,
      by fun_prop⟩
  obtain ⟨l, hl⟩ := exists_sphereValue_eq_smul (.mk s)
  refine ⟨l • φ, fun ς ↦ ?_, fun f ↦ ?_⟩
  · let i := diskBoundaryPairIsoCube.{0} (d + 3)
    have h1 : TopPair.singularHomologyMap ς R (d + 3)
        ((singularHomologyDiskBoundaryPairIso R (d + 3)).inv 1) =
        TopPair.singularHomologyMap (i.inv ≫ ς) R (d + 3)
          ((singularHomologyCubeBoundaryPairIso R (d + 3)).inv 1) := by
      rw [singularHomologyCubeBoundaryPairIso_inv, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        Category.assoc, ← TopPair.singularHomologyMap_comp, ← diskBoundaryPairIsoCube_hom,
        Iso.hom_inv_id_assoc]
    rw [LinearMap.smul_apply, h1, hφ, ← hl]
    refine congrArg (fun f ↦ Additive.ofMul (sphereValue hZ z₀ (.mk f)))
      (ContinuousMap.ext fun x ↦ congrArg h ?_)
    have h2 := ConcreteCategory.congr_hom (congrArg TopPair.Hom.snd
      (i.hom_inv_id_assoc ς)) (sphereUp (d + 2) x)
    rw [diskBoundaryPairIsoCube_hom] at h2
    exact h2
  · rw [LinearMap.smul_apply]
    -- Up to homotopy `f` is the map of a cube with boundary at a point of the subspace.
    let w : (TopCat.diskBoundary.{0} (d + 4) : Type) := ⟨sphereNorthPole (d + 3)⟩
    obtain ⟨b, ⟨γ⟩⟩ := h₀ (f w)
    let p : Ω^ (Fin (d + 3)) P.fst (f w) :=
      (GenLoop.sphereEquiv (d + 3) P.fst (f w)).symm
        ⟨f.hom.comp ⟨ULift.up, continuous_uliftUp⟩, rfl⟩
    have hp : GenLoop.toSphere p = f.hom.comp ⟨ULift.up, continuous_uliftUp⟩ := by
      rw [← GenLoop.coe_sphereEquiv_apply, Equiv.apply_symm_apply]
    obtain ⟨q, hq⟩ := Quotient.exists_rep (homotopyGroupTransport γ ⟦p⟧)
    have h1 : f.hom.Homotopic (GenLoop.diskBoundaryMap q).hom := by
      have h2 := toFreeSphere_transport (n := d + 3) γ ⟦p⟧
      rw [← hq, HomotopyGroup.toFreeSphere_mk, HomotopyGroup.toFreeSphere_mk,
        ContinuousMap.FreeHomotopySet.mk_eq_mk_iff, hp] at h2
      have h3 : (GenLoop.diskBoundaryMap q).hom =
          (GenLoop.toSphere q).comp ⟨ULift.down, continuous_uliftDown⟩ :=
        ContinuousMap.ext fun x ↦ GenLoop.diskBoundaryMap_apply q x
      rw [h3]
      exact h2.symm.comp (.refl (⟨ULift.down, continuous_uliftDown⟩ : C(_, _)))
    obtain ⟨H⟩ := h1
    have h3 : SSet.homologyMap (TopCat.toSSet.map f) R (d + 3) =
        SSet.homologyMap (TopCat.toSSet.map (GenLoop.diskBoundaryMap q)) R (d + 3) :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := f)
        (g := GenLoop.diskBoundaryMap q) H R (d + 3)
    obtain ⟨ε, hε⟩ := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz (d + 2)
    let X : BasedTopPair := ⟨P, b⟩
    let r : Ω^ (Option (Fin (d + 2))) P.fst (P.map b) := GenLoop.congr _ (finSuccEquiv (d + 2)) q
    have h4 : (⟦q⟧ : HomotopyGroup (Fin (d + 3)) P.fst (P.map b)) =
        (HomotopyGroup.congrEquiv (finSuccEquiv (d + 2))).symm ⟦r⟧ :=
      ((Equiv.symm_apply_eq _).2 (HomotopyGroup.congrEquiv_mk _ _).symm).symm
    have h5 := RelHomotopyGroup.hurewicz_ofHomotopyGroup (R := R) (n := d + 2) (X := X) ⟦r⟧
    rw [← h4, RelHomotopyGroup.ofHomotopyGroup_mk, RelHomotopyGroup.hurewicz_mk,
      HomotopyGroup.hurewicz_mk, RelGenLoop.hurewicz_def] at h5
    have h6 : φ (P.singularHomologyπ R (d + 3) ((GenLoop.hurewicz R q).hom 1)) = 0 := by
      refine (congrArg φ (ConcreteCategory.congr_hom h5 1).symm).trans ?_
      refine (hφ _).trans ?_
      have h7 : h.comp ((TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom
          (RelGenLoop.ofGenLoop (X := X) r))).hom.comp (cubeBoundaryUp (d + 3))) =
          .const _ (h b) := by
        refine ContinuousMap.ext fun x ↦ congrArg h (P.isEmbedding_map.injective ?_)
        refine (ConcreteCategory.congr_hom (TopPair.Hom.w (RelGenLoop.toCubeBoundaryPairHom
          (RelGenLoop.ofGenLoop (X := X) r))) (cubeBoundaryUp (d + 3) x)).trans ?_
        refine (RelGenLoop.toCubeBoundaryPairHom_fst_apply _ _).trans ?_
        refine (RelGenLoop.ofGenLoop_apply (X := X) r _).trans ?_
        refine r.2 _ (piOptionEquivProdHomeomorph_symm_mem_boundary ?_)
        exact Cube.mem_prodBoundary_iff.2 (Cube.boundary_fin_succ_iff.1 x.2)
      rw [h7, cubeBoundaryValue_const]
      rfl
    refine (congrArg (l • ·) ?_).trans (smul_zero l)
    rw [h3]
    refine (congrArg (fun x ↦ φ (P.singularHomologyπ R (d + 3) x)) (hε _ _ q)).trans ?_
    let F := φ.toAddMonoidHom.comp (P.singularHomologyπ R (d + 3)).hom.toAddMonoidHom
    exact (map_zsmul F (ε : ℤ) _).trans ((congrArg ((ε : ℤ) • ·) h6).trans (smul_zero _))

end TopComb.SimpleTarget
