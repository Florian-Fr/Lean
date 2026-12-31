module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConnectedMap
public import TopComb.Hedetniemi.Height.PathComparison
public import TopComb.LoopHomology.James.SphereCells
public import TopComb.LoopHomology.James.WordHomology
public import TopComb.LoopHomology.SphereLoops

@[expose] public section

/-!
# A word complex with the weak homotopy type of the loop space of a sphere

* `exists_isWeakHomotopyEquivalence_jamesSphere`: for the unit sphere `S` of a space of dimension
  `k + 2`, `2 ≤ k`, there is a continuous homomorphism of `J(Sᵏ)` to the monoid of Moore loops of
  `S` that is a weak homotopy equivalence. It extends a map `Sᵏ → ΩSᵏ⁺¹` that represents a
  generator of `H_k(ΩSᵏ⁺¹; ℤ)`.
* `exists_isWordComplex`: there is a word complex `B` such that the space of Moore loops of `B` is
  weakly equivalent to the double loop space of the sphere of dimension `k + 1`.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Theorem 4J.1.
-/

noncomputable section

open Set Metric Topology TauCeti Module AlgebraicTopology
open ContinuousMap (singularHomologyMap)
open scoped unitInterval Topology.Homotopy

namespace TopComb.LoopHomology

section Sphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-- `πᵢ(ΩSᵏ⁺¹) = 0` for `i < k`. -/
theorem subsingleton_homotopyGroup_sphereLoops (hE : finrank ℝ E = k + 2) (b : sphere (0 : E) 1)
    {i : ℕ} (hi : i < k) :
    Subsingleton (HomotopyGroup (Fin i) (MooreLoopSpace (sphere (0 : E) 1) b) 1) := by
  cases i with
  | zero =>
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1
      (pathConnectedSpace_sphereLoops hE (by omega) b)
  | succ j =>
    have h₁ : Subsingleton (π_ (j + 2) (sphere (0 : E) 1) b) :=
      subsingleton_homotopyGroup_sphere_of_lt hE (by simpa using by omega) b
    have h₂ : Subsingleton (π_ (j + 1) (Path b b) (Path.refl b)) :=
      (HomotopyGroup.pathLoopSpaceMulEquiv j).toEquiv.subsingleton
    have h₃ := HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin (j + 1))
      (MooreLoopSpace.homotopyEquivPath b) 1
    have h₄ : (MooreLoopSpace.homotopyEquivPath b).toFun 1 = Path.refl b :=
      (MooreLoopSpace.homotopyEquivPath_apply _).trans MooreLoopSpace.toPath_one
    rw [← h₄] at h₂
    exact h₃.injective.subsingleton

/-- The Moore loop space of a sphere of dimension `k + 1 ≥ 3` is simply connected. -/
theorem simplyConnectedSpace_sphereLoops (hE : finrank ℝ E = k + 2) (hk : 2 ≤ k)
    (b : sphere (0 : E) 1) : SimplyConnectedSpace (MooreLoopSpace (sphere (0 : E) 1) b) := by
  have := pathConnectedSpace_sphereLoops hE (by omega) b
  have := subsingleton_homotopyGroup_sphereLoops hE b (i := 1) (by omega)
  have : Subsingleton (FundamentalGroup (MooreLoopSpace (sphere (0 : E) 1) b) 1) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup 1

/-- **The theorem of James** for the sphere `Sᵏ`, `2 ≤ k`: a continuous homomorphism from the
reduced product to the monoid of Moore loops of `Sᵏ⁺¹` which is a weak homotopy equivalence. -/
theorem exists_isWeakHomotopyEquivalence_jamesSphere (hE : finrank ℝ E = k + 2) (hk : 2 ≤ k)
    (b : sphere (0 : E) 1) :
    ∃ θ : JamesSphere k →ₜ* MooreLoopSpace (sphere (0 : E) 1) b,
      θ.toContinuousMap.IsWeakHomotopyEquivalence := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  have := simplyConnectedSpace_sphereLoops hE hk b
  obtain ⟨x, hx⟩ := exists_isFreeGenerator_sphere (R := ℤ) hE (by omega) b
  -- A generalized loop `p` whose Hurewicz class is the generator `x`.
  let e := HomotopyGroup.hurewiczAddEquiv (n := q) (x := (1 : MooreLoopSpace (sphere (0 : E) 1) b))
    fun i hi ↦ subsingleton_homotopyGroup_sphereLoops hE b hi
  obtain ⟨a, ha⟩ := e.surjective x
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
  let θ : JamesSphere (q + 2) →ₜ* MooreLoopSpace (sphere (0 : E) 1) b :=
    JamesReducedProduct.lift (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p)
  let ι : C(sphere (0 : EuclideanSpace ℝ (Fin (q + 2 + 1))) 1, JamesSphere (q + 2)) :=
    ⟨JamesReducedProduct.letter, JamesReducedProduct.continuous_letter⟩
  have hθ : θ.toContinuousMap.comp ι = GenLoop.toSphere p :=
    ContinuousMap.ext fun s ↦
      JamesReducedProduct.lift_letter _ (GenLoop.toSphere_sphereNorthPole p) s
  let u : Homol ℤ (sphere (0 : EuclideanSpace ℝ (Fin (q + 2 + 1))) 1) (q + 2) :=
    HomotopyGroup.hurewiczIntHom _ (sphereNorthPole (q + 2)) (q + 1)
      (Additive.ofMul ⟦sphereGenLoop (q + 2)⟧)
  have hu : singularHomologyMap ℤ (q + 2) (GenLoop.toSphere p) u = x := by
    refine (HomotopyGroup.hurewiczIntHom_map (GenLoop.toSphere p)
      (GenLoop.toSphere_sphereNorthPole p) ⟦sphereGenLoop (q + 2)⟧).symm.trans ?_
    rw [HomotopyGroup.map_mk, GenLoop.map_toSphere_sphereGenLoop, ← ha]
    refine Eq.trans ?_ (HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom _ a).symm
    exact congrArg _ (congrArg Additive.ofMul hp)
  let := (hasWordCells_jamesCell (k := q + 2) (by omega)).cwComplex (by omega)
  have hW : IsWordComplex (jamesCell (q + 2)) := (hasWordCells_jamesCell (by omega)).isWordComplex _
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (q + 2 + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < q + 2 + 1)
  refine ⟨θ, hW.isWeakHomotopyEquivalence hk θ (y := singularHomologyMap ℤ (q + 2) ι u) ?_⟩
  rw [← ContinuousMap.singularHomologyMap_comp, hθ, hu]
  exact hx

end Sphere

open Hedetniemi.Height in
/-- **A cellular model of the loop space of the sphere of dimension `k + 1`.** There is a
topological monoid `B` with one cell for each length of words such that the space of Moore loops
of `B` is weakly equivalent to the double loop space of the sphere. -/
theorem exists_isWordComplex (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : T2Space B) (_ : Monoid B) (_ : ContinuousMul B)
      (_ : CWComplex (Set.univ : Set B)) (χ : C(Fin k → I, B)),
      IsWordComplex χ ∧
      ∃ f : C(MooreLoopSpace B 1, Hedetniemi.Height.DoubleLoop k),
        f.IsWeakHomotopyEquivalence := by
  refine ⟨JamesSphere k, inferInstance, inferInstance, inferInstance, inferInstance,
    (hasWordCells_jamesCell (by omega)).cwComplex (by omega), jamesCell k,
    (hasWordCells_jamesCell (by omega)).isWordComplex _, ?_⟩
  let b : ModelSphere k := inclusion circlePt
  let e : ModelSphere k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    sphereHomeomorphOfFinrankEq (by simp [add_comm])
  obtain ⟨θ, hθ⟩ := exists_isWeakHomotopyEquivalence_jamesSphere
    (E := EuclideanSpace ℝ (Fin (k + 2))) finrank_euclideanSpace_fin hk (e b)
  have he : (⟨e.symm, e.symm.continuous⟩ : C(_, ModelSphere k)).IsWeakHomotopyEquivalence :=
    e.symm.toHomotopyEquiv.isWeakHomotopyEquivalence
  let ε := MooreLoopSpace.map (⟨e.symm, e.symm.continuous⟩ : C(_, ModelSphere k))
    (e.symm_apply_apply b)
  have hε : ε.toContinuousMap.IsWeakHomotopyEquivalence :=
    ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n ↦
      (he.isNConnected (n + 1)).mooreLoopSpaceMap _
  -- The weak equivalence of the reduced product to the space of loops.
  let ψ : C(JamesSphere k, InnerLoop k) := (MooreLoopSpace.homotopyEquivPath b).toFun.comp
    (ε.toContinuousMap.comp θ.toContinuousMap)
  have hψ : ψ.IsWeakHomotopyEquivalence :=
    (MooreLoopSpace.homotopyEquivPath b).isWeakHomotopyEquivalence.comp (hε.comp hθ)
  have hψ₁ : ψ 1 = Path.refl b :=
    (MooreLoopSpace.homotopyEquivPath_apply _).trans <|
      (congrArg MooreLoopSpace.toPath ((congrArg ε (map_one θ)).trans (map_one ε))).trans
        MooreLoopSpace.toPath_one
  exact ⟨(MooreLoopSpace.homotopyEquivPath (Path.refl b)).toFun.comp
      (MooreLoopSpace.map ψ hψ₁).toContinuousMap,
    (MooreLoopSpace.homotopyEquivPath (Path.refl b)).isWeakHomotopyEquivalence.comp
      (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n ↦
        (hψ.isNConnected (n + 1)).mooreLoopSpaceMap _)⟩

end TopComb.LoopHomology
