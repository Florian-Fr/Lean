module

public import TopComb.EquivariantHopf.SimpleTargets.HomologyValue

/-!
# The generator of the homotopy group of the boundary of a cube

T. tom Dieck, *Transformation Groups*, p. 116. The values of cubes in an `n`-simple space `Z` are
defined in `TopComb.EquivariantHopf.SimpleTargets.BoundaryValue` with a map `Sⁿ → ∂Iⁿ⁺¹` which
represents the boundary of the class of `(Iⁿ⁺¹, ∂Iⁿ⁺¹)`. This class generates `πₙ(∂Iⁿ⁺¹)`. Hence for
each map `s : Sⁿ → ∂Iⁿ⁺¹`, in particular for a homeomorphism, the class of `f ∘ s` in `πₙ(Z)` is an
integral multiple of the value of `f`, where the integer does not depend on `Z` and
`f : ∂Iⁿ⁺¹ → Z` (`TopComb.SimpleTarget.exists_sphereValue_eq_smul`).
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.RelHomotopyGroup unitInterval CategoryTheory
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

/-- Two generalized loops in a cube at the same point are homotopic. -/
theorem genLoop_cube_homotopic {N : Type*} {m : ℕ} {x : Fin m → I} (γ δ : Ω^ N (Fin m → I) x) :
    GenLoop.Homotopic γ δ := by
  refine ⟨{ toFun := fun p j ↦ ⟨(1 - (p.1 : ℝ)) * (γ p.2 j : ℝ) + (p.1 : ℝ) * (δ p.2 j : ℝ),
              convex_Icc 0 1 (γ p.2 j).2 (δ p.2 j).2 (by unit_interval) p.1.2.1
                (sub_add_cancel 1 (p.1 : ℝ))⟩
            continuous_toFun := ?_
            map_zero_left := fun y ↦ by ext; simp
            map_one_left := fun y ↦ by ext; simp
            prop' := fun t y hy ↦ ?_ }⟩
  · refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : I × (N → I) ↦ (γ p.2 j : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply j).comp (γ.1.continuous.comp continuous_snd))
    have h2 : Continuous fun p : I × (N → I) ↦ (δ p.2 j : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply j).comp (δ.1.continuous.comp continuous_snd))
    fun_prop
  · have h1 : γ y = x := γ.2 y hy
    have h2 : δ y = x := δ.2 y hy
    ext j
    change (1 - (t : ℝ)) * (γ y j : ℝ) + (t : ℝ) * (δ y j : ℝ) = (γ y j : ℝ)
    rw [h1, h2]
    ring

/-- Cubes of dimension at most `n = d + 2` in `Iⁿ⁺¹` with boundary in `∂Iⁿ⁺¹` can be deformed into
`∂Iⁿ⁺¹`. -/
theorem nonempty_cubeDeformation (d : ℕ) : Nonempty (SubspaceCubeDeformation
    (X := TopCat.of (Fin (d + 3) → I)) (Cube.boundary (Fin (d + 3))) (d + 3 : ℕ)) := by
  refine nonempty_subspaceCubeDeformation_of_relHomotopyGroup
    (X := TopCat.of (Fin (d + 3) → I)) (fun x ↦ ?_) fun k hk a ↦ ?_
  · refine ⟨0, ⟨0, .inl rfl⟩, ?_⟩
    exact (inferInstance : PathConnectedSpace (Fin (d + 3) → I)).joined _ _
  · let X : BasedTopPair :=
      ⟨TopPair.ofSubset (X := TopCat.of (Fin (d + 3) → I)) (Cube.boundary (Fin (d + 3))), a⟩
    have hk' : k + 1 < d + 3 := by exact_mod_cast hk
    have h1 : Subsingleton (π_ k (Cube.boundary (Fin (d + 3))) a) :=
      (isNConnected_cubeBoundary d).subsingleton_homotopyGroup (by omega) a
    have h2 (p : RelGenLoop (Fin k) X) : mk p = mk RelGenLoop.const := by
      obtain ⟨γ, hγ⟩ := RelGenLoop.exists_homotopic_ofGenLoop (p := p)
        (Quotient.exact (h1.elim ⟦RelGenLoop.boundary p⟧ ⟦GenLoop.const⟧))
      refine mk_eq_mk.2 (hγ.trans ?_)
      rw [← RelGenLoop.ofGenLoop_const]
      exact RelGenLoop.Homotopic.ofGenLoop (X := X) (genLoop_cube_homotopic γ GenLoop.const)
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    exact (h2 p).trans (h2 q).symm

variable {d : ℕ}

/-- The value of a composite map. -/
theorem sphereValue_mapRight {S Z : Type} [TopologicalSpace S] [PathConnectedSpace S]
    [TopologicalSpace Z] [PathConnectedSpace Z] {n : ℕ} [NeZero n]
    (hS : TopologicalSpace.IsNSimple n S) (b : S) (hZ : TopologicalSpace.IsNSimple n Z) (z₀ : Z)
    (f : C(S, Z)) (x) :
    sphereValue hZ z₀ (.mapRight f x) = hZ.homotopyGroupMulEquiv (f b) z₀
      (HomotopyGroup.mapHom f rfl (sphereValue hS b x)) := by
  rw [← sphereValue_toFreeSphere hZ z₀]
  congr 1
  refine Eq.trans ?_ (HomotopyGroup.toFreeSphere_map f rfl _).symm
  congr 1
  exact ((TopologicalSpace.IsNSimpleAt.freeSphereEquiv (hS b)).apply_symm_apply x).symm

/-- **Independence of the parametrization of the sphere.** For every homotopy class of maps
`Sⁿ → ∂Iⁿ⁺¹`, `n = d + 2`, there is an integer `l` such that the class of the composite with
`f : ∂Iⁿ⁺¹ → Z` in `πₙ(Z)` is `l` times the value of `f`, for all `n`-simple spaces `Z`. -/
theorem exists_sphereValue_eq_smul (ξ : ContinuousMap.FreeHomotopySet
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1) (Cube.boundary (Fin (d + 3)))) :
    ∃ l : ℤ, ∀ {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
      (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z) (f : C(Cube.boundary (Fin (d + 3)), Z)),
      Additive.ofMul (sphereValue hZ z₀ (.mapRight f ξ)) =
        l • Additive.ofMul (cubeBoundaryValue hZ z₀ f) := by
  let S := Cube.boundary (Fin (d + 3))
  let Q : TopCat := TopCat.of (Fin (d + 3) → I)
  let b : S := ⟨0, 0, .inl rfl⟩
  have hS : TopologicalSpace.IsNSimple (d + 2) S :=
    TopologicalSpace.isHomotopySimple_of_simplyConnectedSpace (d + 2)
  let X : BasedTopPair := ⟨TopPair.ofSubset (X := Q) S, b⟩
  obtain ⟨φ, hφ⟩ := exists_homologyValue hS b (Y := Q) (B := S) (.id _) (nonempty_cubeDeformation d)
  -- The class of `ξ` is the boundary of a class of `πₙ₊₁(Iⁿ⁺¹, ∂Iⁿ⁺¹)`, that is, of a cube `c`.
  obtain ⟨c, hc, h1⟩ : ∃ (c : SingularCube Q (d + 3)) (hc : MapsTo c S S),
      sphereValue hS b ξ = cubeBoundaryValue hS b (restrictBoundary c hc) := by
    induction hv : sphereValue hS b ξ using Quotient.inductionOn with
    | h β =>
      obtain ⟨p, hp⟩ := RelGenLoop.exists_boundary_eq (X := X) (β := β)
        (genLoop_cube_homotopic _ _)
      let c : SingularCube Q (d + 3) := p.1.comp (cubeSplitHomeomorph (d + 2) : C(_, _))
      have hc : MapsTo c S S := fun x hx ↦
        TopPair.range_ofSubset_map.subset (RelGenLoop.mapsTo_comp_cubeSplitHomeomorph p hx)
      have hcp : toProdCube c = p.1 := ContinuousMap.ext fun x ↦
        congrArg p.1 ((cubeSplitHomeomorph (d + 2)).apply_symm_apply x)
      refine ⟨c, hc, ?_⟩
      have h2 : pairClass b (toProdCube c) (mapsTo_toProdCube hc) = mk p := by
        refine pairClass_eq_mk_iff.2 ?_
        rw [hcp]
        exact .refl _ (hcp ▸ mapsTo_toProdCube hc)
      refine Eq.trans ?_ (boundaryValue_pairClass (Y := Q) hS b b (.id _) c hc)
      refine Eq.trans ?_ (boundaryValue_apply hS b X (.id _) _).symm
      rw [h2, boundary_mk, hp]
      refine Eq.trans ?_ (congrArg (sphereValue hS b) (congrFun
        (ContinuousMap.FreeHomotopySet.mapRight_id (X := S)) (HomotopyGroup.toFreeSphere
          (n := d + 2) (x₀ := b) ⟦β⟧))).symm
      exact ((TopologicalSpace.IsNSimpleAt.freeSphereEquiv (hS b)).symm_apply_apply _).symm
  -- In `Hₙ₊₁(Iⁿ⁺¹, ∂Iⁿ⁺¹)` the class of `c` is a multiple of the class of the identity.
  let R := ModuleCat.of ℤ ℤ
  let e := singularHomologyCubeBoundaryPairIso.{0} R (d + 3)
  have hr {c' : SingularCube Q (d + 3)} (hc' : MapsTo c' S S) :
      MapsTo c' (Cube.boundary (Fin (d + 3))) (range (TopPair.ofSubset (X := Q) S).map) :=
    fun x hx ↦ TopPair.range_ofSubset_map.superset (hc' hx)
  let J := cubeBoundaryPairHom (P := TopPair.ofSubset (X := Q) S) (.id _) (hr (mapsTo_id S))
  let g : cubeBoundaryPair.{0} (d + 3) ⟶ cubeBoundaryPair.{0} (d + 3) :=
    cubeBoundaryPairHom (P := cubeBoundaryPair.{0} (d + 3)) (.comp ⟨ULift.up, continuous_uliftUp⟩ c)
      fun x hx ↦ TopPair.range_ofSubset_map.superset (hc hx)
  have hg : cubeBoundaryPairHom (P := TopPair.ofSubset (X := Q) S) c (hr hc) = g ≫ J :=
    TopPair.hom_ext_of_fst _ (by
      ext z
      rw [TopPair.Hom.fst_comp, TopCat.comp_app]
      have hz : (TopPair.Hom.fst g z).down = c z.down :=
        congrArg ULift.down (show TopPair.Hom.fst g z = ULift.up (c z.down) from
          cubeBoundaryPairHom_fst_apply _ _ z)
      exact (cubeBoundaryPairHom_fst_apply _ _ z).trans
        ((cubeBoundaryPairHom_fst_apply _ _ _).trans hz).symm)
  let l : ℤ := e.hom (TopPair.singularHomologyMap g R (d + 3) (e.inv 1))
  have h3 : TopPair.singularHomologyMap g R (d + 3) (e.inv 1) = l • e.inv (1 : ℤ) := by
    rw [← map_zsmul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply]
  have h4 : Additive.ofMul (cubeBoundaryValue hS b (restrictBoundary c hc)) =
      l • Additive.ofMul (cubeBoundaryValue hS b (.id S)) := by
    have h5 := (hφ c (hr hc)).trans (cubeValue_of_mapsTo (Y := Q) hS b (.id _) hc)
    have h6 := (hφ (.id _) (hr (mapsTo_id S))).trans
      (cubeValue_of_mapsTo (Y := Q) hS b (.id _) (c := .id _) (mapsTo_id S))
    refine Eq.trans h5.symm (Eq.trans ?_ (congrArg (l • ·) h6))
    rw [hg, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, h3, map_zsmul, map_zsmul]
  refine ⟨l, fun {Z} _ _ hZ z₀ f ↦ ?_⟩
  let H : Additive (π_ (d + 2) S b) →+ Additive (π_ (d + 2) Z z₀) :=
    ((hZ.homotopyGroupMulEquiv (f b) z₀).toMonoidHom.comp
      (HomotopyGroup.mapHom f rfl)).toAdditive
  have h7 (x) : H (.ofMul (sphereValue hS b x)) = .ofMul (sphereValue hZ z₀ (.mapRight f x)) :=
    congrArg Additive.ofMul (sphereValue_mapRight hS b hZ z₀ f x).symm
  have h8 : H (.ofMul (cubeBoundaryValue hS b (.id S))) = .ofMul (cubeBoundaryValue hZ z₀ f) := by
    rw [cubeBoundaryValue, h7, ContinuousMap.FreeHomotopySet.mapRight_id]
    rfl
  rw [← h7, h1, h4, map_zsmul, h8]

end TopComb.SimpleTarget
