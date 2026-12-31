module

public import TopComb.LoopHomology.RelativeChains
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Cell
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Pullback

/-!
# Chains of the path space over a cube

Let `f : I ^ (m + 1) → X` be a map, `b` a point of `X` and `τ d`, for `d` in the cube, a continuous
family of Moore paths from `b` to `f d`.  Let `Q` be the pullback along `f` of the space of Moore
paths that start at `b`, and `∂Q` its part over the boundary of the cube.  Modulo boundaries and
chains supported in `∂Q`, every chain of `Q` whose boundary is supported in `∂Q` is the product
`z · σ` of a cycle `z` of the loop space with the cube `σ d = (d, τ d)`, and `z · σ` is a boundary
only if `z` is one.

## Main results

* `TopComb.LoopHomology.isZero_homology_pullback`: the relative homology of `(Q, ∂Q)` vanishes
  below the dimension of the cube.
* `TopComb.LoopHomology.exists_eq_mulSectionCube_add`: chains of `Q` relative to `∂Q` are
  products with `σ`.
* `TopComb.LoopHomology.exists_differential_eq_of_mulSectionCube`: a cycle whose product with
  `σ` is a relative boundary is a boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti HomologicalComplex
open scoped unitInterval

namespace TopComb.LoopHomology

open TauCeti.MoorePathPullback

variable {X : Type} [TopologicalSpace X] {b : X} {m : ℕ} {f : C(Fin (m + 1) → I, X)}
  (τ : C(Fin (m + 1) → I, MoorePath X)) (h₀ : ∀ d, (τ d).source = b)
  (h₁ : ∀ d, (τ d).target = f d) (k : Type) [CommRing k]

/-- The relative homology of a space times the cube pair vanishes below the dimension of the
cube. -/
theorem isZero_homology_prodLeft_cube (Y : TopCat.{0}) {n : ℕ} (hn : n < m + 1) :
    IsZero ((((cubeBoundaryPair.{0} (m + 1)).prodLeft Y).cubicalChainComplex k).homology n) := by
  have := isIso_cubicalHomologyKunnethRel_of_projective k Y (cubeBoundaryPair.{0} (m + 1)) n
  refine IsZero.of_iso ?_ (asIso (cubicalHomologyKunnethRel k Y (cubeBoundaryPair.{0} (m + 1))
    n)).symm
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  refine IsZero.eq_of_src ?_ _ _
  exact (MonoidalCategory.tensorLeft _).map_isZero
    (isZero_cubicalHomology_cubeBoundaryPair_of_ne k (by omega))

include τ h₀ h₁ in
/-- **The relative homology of the path space over a cube vanishes below the dimension of the
cube.** -/
theorem isZero_homology_pullback {n : ℕ} (hn : n < m + 1) :
    IsZero (((TopPair.ofSubset (X := TopCat.of (MoorePathPullback f b))
      (proj f b ⁻¹' Cube.boundary (Fin (m + 1)))).cubicalChainComplex k).homology n) := by
  let Φ : FiberHomotopyEquiv (ContinuousMap.snd : C(MooreLoopSpace X b × (Fin (m + 1) → I), _))
      (proj f b) := (FiberHomotopyEquiv.ofHomeomorph (Homeomorph.prodComm _ _) rfl).trans
    (fiberHomotopyEquiv τ h₀ h₁)
  refine IsZero.of_iso ?_ ((Φ.relativeCubicalChainHomotopyEquiv
    (Cube.boundary (Fin (m + 1))) k).toHomologyIso n).symm
  refine (isZero_homology_prodLeft_cube k (TopCat.of (MooreLoopSpace X b)) hn).of_iso ?_
  let e := cubeBoundaryPairProdLeftIso (TopCat.of (MooreLoopSpace X b)) (m + 1)
  exact
    { hom := homologyMap (TopPair.cubicalChainComplexMap k e.inv) n
      inv := homologyMap (TopPair.cubicalChainComplexMap k e.hom) n
      hom_inv_id := by
        rw [← homologyMap_comp, ← TopPair.cubicalChainComplexMap_comp, e.inv_hom_id,
          TopPair.cubicalChainComplexMap_id, homologyMap_id]
      inv_hom_id := by
        rw [← homologyMap_comp, ← TopPair.cubicalChainComplexMap_comp, e.hom_inv_id,
          TopPair.cubicalChainComplexMap_id, homologyMap_id] }

/-- The product `z · σ` of a chain `z` of the loop space with the cube `σ d = (d, τ d)` of the
pulled-back path space. -/
def mulSectionCube (z : normalizedCubicalChainAlgebra (MooreLoopSpace X b) k) :
    normalizedCubicalChainAlgebra (MoorePathPullback f b) k :=
  cubicalChainSumPairing k (leftActMap (MooreLoopSpace X b) (MoorePathPullback f b)) z
    (cubicalChainLof _ k (m + 1) (NormalizedCubicalChain.ofCube _ k (sectionCube τ h₀ h₁)))

/-- For a homogeneous cycle `z` of the loop space, `z · σ` is the chain that represents the image of
its class. -/
theorem mulSectionCube_iCycles (q : ℕ)
    (z : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).cycles q) :
    mulSectionCube τ h₀ h₁ k (cubicalChainLof (MooreLoopSpace X b) k q
        (((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles q z)) =
      cubicalChainLof (MoorePathPullback f b) k (q + (m + 1))
        (NormalizedCubicalChain.leftAct (MooreLoopSpace X b) (MoorePathPullback f b) k q (m + 1)
          (normalizedCubicalChainComplexXEquiv _ q
            (((normalizedCubicalChainComplex k).obj
              (TopCat.of (MooreLoopSpace X b))).iCycles q z))
          (NormalizedCubicalChain.ofCube _ k (sectionCube τ h₀ h₁))) := by
  rw [mulSectionCube, NormalizedCubicalChain.leftAct_def]
  exact cubicalChainSumPairing_lof_lof (R := k)
    (leftActMap (MooreLoopSpace X b) (MoorePathPullback f b)) (p := q) (q := m + 1) _ _

/-- **Chains of the path space over a cube, relative to the boundary, are products with the section
cube**, up to boundaries. -/
theorem exists_eq_mulSectionCube_add {n : ℤ}
    {x : normalizedCubicalChainAlgebra (MoorePathPullback f b) k}
    (hx : x ∈ chainsIn k Set.univ n)
    (hdx : cubicalChainDifferential _ k x ∈
      chainsIn k (proj f b ⁻¹' Cube.boundary (Fin (m + 1))) (n - 1)) :
    ∃ z ∈ chainsIn k Set.univ (n - (m + 1 : ℕ)), cubicalChainDifferential _ k z = 0 ∧
      ∃ w ∈ chainsIn k Set.univ (n + 1),
      ∃ g ∈ chainsIn k (proj f b ⁻¹' Cube.boundary (Fin (m + 1))) n,
        x = mulSectionCube τ h₀ h₁ k z + cubicalChainDifferential _ k w + g := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [chainsIn_of_neg _ hn, Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _, 0, zero_mem _, by
      simp [hx, mulSectionCube]⟩
  lift n to ℕ using hn
  obtain ⟨c, rfl⟩ := exists_lof_eq_of_mem_chainsIn hx
  obtain ⟨μ, hμ⟩ := exists_isCubicalRepresentative_of_differential_mem
    (Y := TopCat.of (MoorePathPullback f b)) c (by
      rcases n with _ | n
      · rw [cubicalChainDifferential_lof_zero]
        exact zero_mem _
      · simpa using hdx)
  rcases lt_or_ge n (m + 1) with hnm | hnm
  · have h0 : (0 : ((TopPair.ofSubset (X := TopCat.of (MoorePathPullback f b))
        (proj f b ⁻¹' Cube.boundary (Fin (m + 1)))).cubicalChainComplex k).homology n) = μ :=
      (ModuleCat.subsingleton_of_isZero (isZero_homology_pullback τ h₀ h₁ k hnm)).elim _ _
    subst h0
    obtain ⟨w, g, hg, h⟩ := exists_eq_differential_add_of_isCubicalRepresentative hμ
      ((TopPair.isCubicalRepresentative_iff _ _).2 ⟨0,
        (map_zero _).trans (map_zero _).symm, map_zero _⟩ :
        (TopPair.ofSubset (X := TopCat.of (MoorePathPullback f b))
          (proj f b ⁻¹' Cube.boundary (Fin (m + 1)))).IsCubicalRepresentative k 0 0)
    refine ⟨0, zero_mem _, map_zero _, _, lof_mem_chainsIn_univ w, g, hg, ?_⟩
    have h1 : mulSectionCube τ h₀ h₁ k 0 = 0 := by
      rw [mulSectionCube, map_zero, LinearMap.zero_apply]
    rw [h1, zero_add]
    exact ((sub_zero _).symm.trans (congrArg _ (map_zero _).symm)).trans h
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    obtain ⟨z', rfl⟩ := (cubicalHomologyCubeBoundaryEquiv τ h₀ h₁ k q).surjective μ
    obtain ⟨z, rfl⟩ := ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).moduleCat_homologyπ_surjective q z'
    obtain ⟨w, g, hg, h⟩ := exists_eq_differential_add_of_isCubicalRepresentative hμ
      (isCubicalRepresentative_cubicalHomologyCubeBoundaryEquiv τ h₀ h₁ k q z)
    refine ⟨_, ?_, differential_iCycles z, _, lof_mem_chainsIn_univ w, g, hg, ?_⟩
    · rw [show ((q + (m + 1) : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = q by push_cast; ring]
      exact lof_mem_chainsIn_univ (Y := MooreLoopSpace X b) (((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace X b))).iCycles q z)
    · rw [mulSectionCube_iCycles, add_assoc]
      exact sub_eq_iff_eq_add'.1 h

/-- **A cycle of the loop space whose product with the section cube is a relative boundary is a
boundary.** -/
theorem exists_differential_eq_of_mulSectionCube {q : ℤ}
    {z : normalizedCubicalChainAlgebra (MooreLoopSpace X b) k}
    (hz : z ∈ chainsIn k Set.univ q) (hdz : cubicalChainDifferential _ k z = 0)
    {w g : normalizedCubicalChainAlgebra (MoorePathPullback f b) k}
    (hw : w ∈ chainsIn k Set.univ (q + (m + 1 : ℕ) + 1))
    (hg : g ∈ chainsIn k (proj f b ⁻¹' Cube.boundary (Fin (m + 1))) (q + (m + 1 : ℕ)))
    (h : mulSectionCube τ h₀ h₁ k z = cubicalChainDifferential _ k w + g) :
    ∃ y ∈ chainsIn k Set.univ (q + 1), cubicalChainDifferential _ k y = z := by
  rcases lt_or_ge q 0 with hq | hq
  · rw [chainsIn_of_neg _ hq, Submodule.mem_bot] at hz
    exact ⟨0, zero_mem _, by rw [hz, map_zero]⟩
  lift q to ℕ using hq
  obtain ⟨c, rfl⟩ := exists_lof_eq_of_mem_chainsIn hz
  obtain ⟨ζ, rfl⟩ := exists_cycle_of_differential_eq_zero
    (Y := TopCat.of (MooreLoopSpace X b)) c hdz
  obtain ⟨w, rfl⟩ := exists_lof_eq_of_mem_chainsIn (n := q + (m + 1) + 1) hw
  have h0 := eq_zero_of_isCubicalRepresentative (Y := TopCat.of (MoorePathPullback f b))
    (isCubicalRepresentative_cubicalHomologyCubeBoundaryEquiv τ h₀ h₁ k q ζ) w hg
    ((mulSectionCube_iCycles τ h₀ h₁ k q ζ).symm.trans h)
  obtain ⟨y, hy⟩ := exists_differential_eq_of_homologyπ_eq_zero ζ
    ((map_eq_zero_iff _ (cubicalHomologyCubeBoundaryEquiv τ h₀ h₁ k q).injective).1 h0)
  exact ⟨_, lof_mem_chainsIn_univ y, hy⟩

end TopComb.LoopHomology
