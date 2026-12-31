module

public import TopComb.LoopHomology.CubicalSupport
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Excision

/-!
# One cell of the path fibration, on homogeneous chains

Let `B` be a CW complex with exactly one cell of dimension `n`, whose characteristic map is
`φ : I ^ n → B`.  The pull-back `Q` of the space of Moore paths of `B` along `φ` computes the chains
over the `n`-skeleton relative to the chains over the lower skeleton.  This module states this on
homogeneous chains with supports.

## Main results

* `TopComb.LoopHomology.component`: the homogeneous component of a chain.
* `TopComb.LoopHomology.exists_add_differential_sub_mem_chainsIn`: the comparison between `Q` and
  the skeleta.
-/

@[expose] public section

noncomputable section

open TauCeti DirectSum NormalizedCubicalChain Topology Metric
open scoped unitInterval

namespace TopComb.LoopHomology

section Component

variable (R : Type*) [CommRing R] (Y : Type*) [TopologicalSpace Y]

/-- The homogeneous component of degree `m` of a chain. -/
def component (m : ℤ) :
    normalizedCubicalChainAlgebra Y R →ₗ[R] normalizedCubicalChainAlgebra Y R :=
  DirectSum.toModule R ℕ _ fun n ↦ if (n : ℤ) = m then cubicalChainLof Y R n else 0

variable {R Y}

theorem component_lof (m : ℤ) {n : ℕ} (c : NormalizedCubicalChain Y R n) :
    component R Y m (cubicalChainLof Y R n c) =
      if (n : ℤ) = m then cubicalChainLof Y R n c else 0 := by
  refine (DirectSum.toModule_lof (M := fun n ↦ NormalizedCubicalChain Y R n) R n c).trans ?_
  split_ifs <;> rfl

/-- The component of degree `m` of a chain of degree `m` is the chain. -/
theorem component_of_mem {S : Set Y} {m : ℤ} {x : normalizedCubicalChainAlgebra Y R}
    (hx : x ∈ chainsIn R S m) : component R Y m x = x := by
  refine chainsIn_induction (P := fun x ↦ component R Y m x = x) (map_zero _)
    (fun a b ha hb ↦ by rw [map_add, ha, hb]) (fun r a ha ↦ by rw [map_smul, ha])
    (fun n c hn _ ↦ by rw [component_lof, ite_eq_left hn]) hx

/-- Components are compatible with the differential. -/
theorem component_differential (m : ℤ) (x : normalizedCubicalChainAlgebra Y R) :
    component R Y m (cubicalChainDifferential Y R x) =
      cubicalChainDifferential Y R (component R Y (m + 1) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of n c =>
    change component R Y m (cubicalChainDifferential Y R (cubicalChainLof Y R n c)) =
      cubicalChainDifferential Y R (component R Y (m + 1) (cubicalChainLof Y R n c))
    rcases n with _ | n
    · rw [component_lof, cubicalChainDifferential_lof_zero, map_zero]
      split_ifs
      · rw [cubicalChainDifferential_lof_zero]
      · rw [map_zero]
    · rw [component_lof, cubicalChainDifferential_lof_succ, component_lof]
      push_cast
      simp only [add_left_inj]
      split_ifs
      · rw [cubicalChainDifferential_lof_succ]
      · rw [map_zero]

/-- Components are compatible with push-forward. -/
theorem component_sumMap {Z : Type*} [TopologicalSpace Z] (f : C(Y, Z)) (m : ℤ)
    (x : normalizedCubicalChainAlgebra Y R) :
    component R Z m (cubicalChainSumMap R f x) = cubicalChainSumMap R f (component R Y m x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of n c =>
    change component R Z m (cubicalChainSumMap R f (cubicalChainLof Y R n c)) =
      cubicalChainSumMap R f (component R Y m (cubicalChainLof Y R n c))
    rw [cubicalChainSumMap_lof, component_lof, component_lof]
    split_ifs
    · rw [cubicalChainSumMap_lof]
    · rw [map_zero]

/-- A component of a chain supported in `S` is supported in `S`. -/
theorem component_mem_chainsIn {S : Set Y} (m : ℤ) {x : cubicalChainModule Y Unit R}
    (hx : x ∈ cubicalChainModuleSupportedIn Unit R S) :
    component R Y m (cubicalChainModuleEquiv Y Unit R x) ∈ chainsIn R S m := by
  rw [cubicalChainModuleSupportedIn_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨n, c, hc, rfl⟩ := h
    rw [cubicalChainModuleEquiv_lof, component_lof]
    split_ifs with hn
    · exact lof_ofCube_mem_chainsIn hn fun t ↦ hc ⟨t, rfl⟩
    · exact zero_mem _
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha

/-- Every homogeneous chain is a component. -/
theorem component_mem_chainsIn_univ (m : ℤ) (x : normalizedCubicalChainAlgebra Y R) :
    component R Y m x ∈ chainsIn R (Set.univ : Set Y) m := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | of n c =>
    change component R Y m (cubicalChainLof Y R n c) ∈ _
    rw [component_lof]
    split_ifs with hn
    · exact hn ▸ lof_mem_chainsIn_univ c
    · exact zero_mem _

/-- Homogeneous chains supported in `S` are chains supported in `S`. -/
theorem symm_mem_supportedIn {S : Set Y} {m : ℤ} {x : normalizedCubicalChainAlgebra Y R}
    (hx : x ∈ chainsIn R S m) :
    (cubicalChainModuleEquiv Y Unit R).symm x ∈ cubicalChainModuleSupportedIn Unit R S := by
  refine map_mem_of_mem_chainsIn (cubicalChainModuleEquiv Y Unit R).symm.toLinearMap _
    (fun n c _ hc ↦ ?_) hx
  rw [LinearEquiv.coe_coe, cubicalChainModuleEquiv_symm_lof]
  exact cubicalChainModuleLof_ofCube_mem_cubicalChainModuleSupportedIn
    (by rintro _ ⟨t, rfl⟩; exact hc t)

end Component

section Cell

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B]
  [CWComplex (Set.univ : Set B)] {b : B} {n : ℕ} {i₀ : RelCWComplex.cell (Set.univ : Set B) n}
  (hi : ∀ j : RelCWComplex.cell (Set.univ : Set B) n, j = i₀) {φ : C(Fin n → I, B)}
  (hφ : ∀ d, RelCWComplex.map n i₀ (cubeHomeomorphClosedBall (Fin n) d : Fin n → ℝ) = φ d)

/-- The pull-back over the unique cell of dimension `n`, read over the cube. -/
def cellToCube : C(MoorePathPullback (sigmaCellMap (Set.univ : Set B) n) b,
    MoorePathPullback φ b) where
  toFun z := ⟨((cubeHomeomorphClosedBall (Fin n)).symm z.1.1.2, z.1.2), by
    obtain ⟨⟨⟨j, q⟩, γ⟩, h⟩ := z
    obtain rfl := hi j
    refine h.trans ((sigmaCellMap_apply _ _ _).trans ?_)
    rw [← hφ, Homeomorph.apply_symm_apply]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk
      (Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)) _
    refine (cubeHomeomorphClosedBall (Fin n)).symm.continuous.comp ?_
    exact (continuous_sigma fun _ ↦ continuous_id).comp (continuous_fst.comp continuous_subtype_val)

/-- The pull-back over the cube, read over the cell of dimension `n`. -/
def cubeToCell : C(MoorePathPullback φ b,
    MoorePathPullback (sigmaCellMap (Set.univ : Set B) n) b) where
  toFun z := ⟨(⟨i₀, cubeHomeomorphClosedBall (Fin n) z.1.1⟩, z.1.2), by
    exact z.2.trans ((sigmaCellMap_apply _ _ _).trans (hφ _)).symm⟩
  continuous_toFun := by
    refine Continuous.subtype_mk
      (Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)) _
    exact continuous_sigmaMk.comp ((cubeHomeomorphClosedBall (Fin n)).continuous.comp
      (continuous_fst.comp continuous_subtype_val))

omit [CWComplex (Set.univ : Set B)] in
theorem toMoorePathFrom_mk {D : Type*} [TopologicalSpace D] {f : C(D, B)} (d : D)
    (γ : MoorePathFrom B b) (h : γ.toMoorePath.target = f d) :
    MoorePathPullback.toMoorePathFrom (f := f) ⟨(d, γ), h⟩ = γ :=
  MoorePathFrom.ext ((MoorePathPullback.toMoorePathFrom_toMoorePath _).trans
    (MoorePathPullback.path_mk _ _ _))

@[simp]
theorem toMoorePathFrom_cellToCube (z : MoorePathPullback (sigmaCellMap (Set.univ : Set B) n) b) :
    MoorePathPullback.toMoorePathFrom (cellToCube hi hφ z) =
      MoorePathPullback.toMoorePathFrom z := by
  obtain ⟨⟨q, γ⟩, h⟩ := z
  exact (toMoorePathFrom_mk _ γ _).trans (toMoorePathFrom_mk _ γ _).symm

@[simp]
theorem toMoorePathFrom_cubeToCell (z : MoorePathPullback φ b) :
    MoorePathPullback.toMoorePathFrom (cubeToCell hφ z) = MoorePathPullback.toMoorePathFrom z := by
  obtain ⟨⟨q, γ⟩, h⟩ := z
  exact (toMoorePathFrom_mk _ γ _).trans (toMoorePathFrom_mk _ γ _).symm

theorem cellToCube_cubeToCell (z : MoorePathPullback φ b) :
    cellToCube hi hφ (cubeToCell hφ z) = z :=
  Subtype.ext (Prod.ext (Homeomorph.symm_apply_apply _ _) rfl)

variable [T2Space B]

/-- The preimage of a skeleton under the end point map. -/
theorem preimageSkeleton_eq (q : ℤ) (l : ℕ) (hl : (q + 1).toNat = l) :
    preimageSkeleton (Set.univ : Set B) (MoorePathFrom.endpoint B b) q =
      MoorePathFrom.endpoint B b ⁻¹' RelCWComplex.skeletonLT (Set.univ : Set B) (l : ℕ∞) := by
  rw [preimageSkeleton_def, hl]

include hi hφ in
/-- **The chains over the `n`-skeleton relative to the lower skeleton are computed by the pull-back
over the cell.**  If `x` is a chain of the pull-back `Q` with boundary over the boundary of the
cube, and `y` is a chain over the `n`-skeleton such that `x - ∂y` lies over the lower skeleton, then
`x = ∂u` and `y = u + ∂v` relative to the boundary and to the lower skeleton. -/
theorem exists_add_differential_sub_mem_chainsIn (m : ℤ)
    {x : normalizedCubicalChainAlgebra (MoorePathPullback φ b) R}
    {y : normalizedCubicalChainAlgebra (MoorePathFrom B b) R}
    (hx : x ∈ chainsIn R Set.univ m)
    (hdx : cubicalChainDifferential _ R x ∈
      chainsIn R (MoorePathPullback.proj φ b ⁻¹' Cube.boundary (Fin n)) (m - 1))
    (hy : y ∈ chainsIn R (MoorePathFrom.endpoint B b ⁻¹'
      RelCWComplex.skeletonLT (Set.univ : Set B) ((n + 1 : ℕ) : ℕ∞)) (m + 1))
    (hxy : cubicalChainSumMap R MoorePathPullback.toMoorePathFrom x -
        cubicalChainDifferential _ R y ∈ chainsIn R (MoorePathFrom.endpoint B b ⁻¹'
      RelCWComplex.skeletonLT (Set.univ : Set B) (n : ℕ∞)) m) :
    ∃ u ∈ chainsIn R Set.univ (m + 1), ∃ v ∈ chainsIn R (MoorePathFrom.endpoint B b ⁻¹'
        RelCWComplex.skeletonLT (Set.univ : Set B) ((n + 1 : ℕ) : ℕ∞)) (m + 1 + 1),
      cubicalChainDifferential _ R u - x ∈
        chainsIn R (MoorePathPullback.proj φ b ⁻¹' Cube.boundary (Fin n)) m ∧
      cubicalChainSumMap R MoorePathPullback.toMoorePathFrom u +
          cubicalChainDifferential _ R v - y ∈ chainsIn R (MoorePathFrom.endpoint B b ⁻¹'
        RelCWComplex.skeletonLT (Set.univ : Set B) (n : ℕ∞)) (m + 1) := by
  have hc : (cellToCube hi hφ).comp (cubeToCell (b := b) hφ) = ContinuousMap.id _ :=
    ContinuousMap.ext (cellToCube_cubeToCell hi hφ)
  have hp : MoorePathPullback.toMoorePathFrom.comp (cellToCube (b := b) hi hφ) =
      MoorePathPullback.toMoorePathFrom :=
    ContinuousMap.ext (toMoorePathFrom_cellToCube hi hφ)
  have hp' : MoorePathPullback.toMoorePathFrom.comp (cubeToCell (b := b) hφ) =
      MoorePathPullback.toMoorePathFrom := ContinuousMap.ext (toMoorePathFrom_cubeToCell hφ)
  have hg : Set.MapsTo (cubeToCell (b := b) hφ)
      (MoorePathPullback.proj φ b ⁻¹' Cube.boundary (Fin n))
      (MoorePathPullback.proj (sigmaCellMap (Set.univ : Set B) n) b ⁻¹'
        {q | ‖(q.2 : Fin n → ℝ)‖ = 1}) := by
    rintro ⟨⟨d, γ⟩, h⟩ hz
    rw [Set.mem_preimage, MoorePathPullback.proj_apply, MoorePathPullback.point_mk] at hz
    refine Set.mem_preimage.2 ?_
    rw [MoorePathPullback.proj_apply]
    exact Set.mem_of_eq_of_mem (MoorePathPullback.point_mk _ γ _)
      ((norm_cubeHomeomorphClosedBall_eq_one_iff d).2 hz)
  have hf : Set.MapsTo (cellToCube (b := b) hi hφ)
      (MoorePathPullback.proj (sigmaCellMap (Set.univ : Set B) n) b ⁻¹'
        {q | ‖(q.2 : Fin n → ℝ)‖ = 1})
      (MoorePathPullback.proj φ b ⁻¹' Cube.boundary (Fin n)) := by
    rintro ⟨⟨d, γ⟩, h⟩ hz
    rw [Set.mem_preimage, MoorePathPullback.proj_apply, MoorePathPullback.point_mk] at hz
    refine Set.mem_preimage.2 ?_
    rw [MoorePathPullback.proj_apply]
    refine Set.mem_of_eq_of_mem (MoorePathPullback.point_mk _ γ _) ?_
    refine (norm_cubeHomeomorphClosedBall_eq_one_iff _).1 ?_
    refine Eq.trans ?_ hz
    exact congrArg (fun q : closedBall (0 : Fin n → ℝ) 1 ↦ ‖(q : Fin n → ℝ)‖)
      ((cubeHomeomorphClosedBall (Fin n)).apply_symm_apply d.2)
  have h1 := preimageSkeleton_eq (B := B) (b := b) (n : ℤ) (n + 1) (by omega)
  have h2 := preimageSkeleton_eq (B := B) (b := b) ((n : ℤ) - 1) n (by omega)
  obtain ⟨U, V, hV, hU, hUV⟩ := exists_add_differential_sub_mem_pathFromChainSkeleton (n := n)
    (C := (Set.univ : Set B)) (H := Unit) (b := b) (R := R)
    (x := (cubicalChainModuleEquiv _ Unit R).symm (cubicalChainSumMap R (cubeToCell hφ) x))
    (y := (cubicalChainModuleEquiv _ Unit R).symm y)
    (by
      rw [← cubicalChainModuleEquiv_symm_differential, cubicalChainDifferential_cubicalChainSumMap]
      exact symm_mem_supportedIn (sumMap_mem_chainsIn hg hdx))
    (mem_pathFromChainSkeleton.2 (h1 ▸ symm_mem_supportedIn hy))
    (mem_pathFromChainSkeleton.2 (by
      rw [h2]
      convert symm_mem_supportedIn hxy using 1
      rw [map_sub, cubicalChainModuleEquiv_symm_differential]
      congr 1
      apply (cubicalChainModuleEquiv _ Unit R).injective
      rw [cubicalChainModuleEquiv_linearMap, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← cubicalChainSumMap_comp, hp']))
  rw [mem_pathFromChainSkeleton] at hV hUV
  rw [h1] at hV
  rw [h2] at hUV
  refine ⟨component R _ (m + 1) (cubicalChainSumMap R (cellToCube hi hφ)
    (cubicalChainModuleEquiv _ Unit R U)), component_mem_chainsIn_univ _ _,
    component R _ (m + 1 + 1) (cubicalChainModuleEquiv _ Unit R V), component_mem_chainsIn _ hV,
    ?_, ?_⟩
  · have h := sumMap_mem_chainsIn hf (component_mem_chainsIn m hU)
    convert h using 1
    rw [← component_differential, ← component_sumMap, map_sub, map_sub, map_sub,
      cubicalChainModuleEquiv_differential, LinearEquiv.apply_symm_apply,
      ← cubicalChainDifferential_cubicalChainSumMap]
    congr 1
    rw [← LinearMap.comp_apply (cubicalChainSumMap R (cellToCube hi hφ)),
      ← cubicalChainSumMap_comp, hc, cubicalChainSumMap_id, LinearMap.id_apply,
      component_of_mem hx]
  · have h := component_mem_chainsIn (m + 1) hUV
    convert h using 1
    rw [← component_differential, ← component_sumMap, map_sub, map_add, map_sub, map_add,
      cubicalChainModuleEquiv_differential, LinearEquiv.apply_symm_apply,
      cubicalChainModuleEquiv_linearMap, component_of_mem hy]
    congr 3
    rw [← LinearMap.comp_apply, ← cubicalChainSumMap_comp, hp]

end Cell

end TopComb.LoopHomology
