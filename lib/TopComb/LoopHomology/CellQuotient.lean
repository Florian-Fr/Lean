module

public import TopComb.LoopHomology.CellStage
public import TopComb.LoopHomology.CubeCell
public import TopComb.LoopHomology.LoopChains

/-!
# Chains of paths over one cell

Let `B` be a topological monoid with a CW structure that has exactly one cell of dimension `n ≠ 0`,
with characteristic map `φ : I ^ n → B`, and let `ψ d`, for `d` in the cube, be a continuous family
of Moore paths from `1` to `φ d`.  Let `E` be the chain of the cube `ψ`.  Relative to the chains
over the lower skeleton, the chains of paths over the `n`-skeleton are the pointwise products
`α * E` with cycles `α` of loops, up to boundaries.

## Main results

* `TopComb.LoopHomology.exists_eq_mul_cell_add`: every relative cycle over the `n`-skeleton is a
  product `α * E`, up to a boundary.
* `TopComb.LoopHomology.exists_differential_eq_of_mul_cell`: if `α * E` is a relative boundary, then
  `α` is a boundary of chains of loops.
-/

@[expose] public section

noncomputable section

open TauCeti Topology
open scoped unitInterval

namespace TopComb.LoopHomology

variable {B : Type} [TopologicalSpace B] [T2Space B] [Monoid B] [ContinuousMul B]
  [CWComplex (Set.univ : Set B)] {n : ℕ} {i₀ : RelCWComplex.cell (Set.univ : Set B) n}

section Section

variable {m : ℕ} {φ : C(Fin (m + 1) → I, B)} (ψ : C(Fin (m + 1) → I, MoorePathFrom B 1))

omit [T2Space B] [ContinuousMul B] [CWComplex (Set.univ : Set B)] in
theorem target_toMoorePath {ψ : C(Fin (m + 1) → I, MoorePathFrom B 1)}
    (hψ : ∀ d, MoorePathFrom.endpoint B 1 (ψ d) = φ d) (d : Fin (m + 1) → I) :
    (ψ d).toMoorePath.target = φ d :=
  (MoorePathFrom.endpoint_apply _).symm.trans (hψ d)

omit [T2Space B] [ContinuousMul B] [CWComplex (Set.univ : Set B)] in
theorem mem_pathsOver_of_eq {γ : MoorePathFrom B 1} {b : B} {T : Set B}
    (h : MoorePathFrom.endpoint B 1 γ = b) (hb : b ∈ T) : γ ∈ pathsOver B T :=
  Set.mem_preimage.2 (h ▸ hb)

/-- The family of Moore paths underlying a cube of paths from `1`. -/
def pathFamily : C(Fin (m + 1) → I, MoorePath B) :=
  ⟨fun d ↦ (ψ d).toMoorePath, MoorePathFrom.continuous_toMoorePath.comp ψ.continuous⟩

/-- The cube `d ↦ (d, ψ d)` of the pull-back of the path space along `φ`. -/
def liftCube (hψ : ∀ d, MoorePathFrom.endpoint B 1 (ψ d) = φ d) :
    SingularCube (MoorePathPullback φ 1) (m + 1) :=
  MoorePathPullback.sectionCube (pathFamily ψ) (fun d ↦ (ψ d).source) (target_toMoorePath hψ)

variable {ψ} (hψ : ∀ d, MoorePathFrom.endpoint B 1 (ψ d) = φ d)

omit [T2Space B] [CWComplex (Set.univ : Set B)] in
/-- The push-forward to the path space of the product `z · σ` in the pull-back along `φ` is the
product by concatenation of the loops `z` with the cube `ψ`. -/
theorem sumMap_mulSectionCube (z : normalizedCubicalChainAlgebra (MooreLoopSpace B 1) (ZMod 2)) :
    cubicalChainSumMap (ZMod 2) MoorePathPullback.toMoorePathFrom
        (mulSectionCube (pathFamily ψ) (fun d ↦ (ψ d).source) (target_toMoorePath hψ) (ZMod 2) z) =
      cubicalChainSumPairing (ZMod 2) (concat B) (cubicalChainSumMap (ZMod 2) (loopInclusion B) z)
        (cubicalChainLof _ (ZMod 2) (m + 1) (NormalizedCubicalChain.ofCube _ (ZMod 2) ψ)) := by
  refine (cubicalChainSumMap_cubicalChainSumPairing_of_comp (f' := concat B)
    (h := loopInclusion B) (h' := MoorePathPullback.toMoorePathFrom) (fun ω q ↦ by
      rw [concat_loopInclusion, leftActMap_apply, MoorePathPullback.smul_eq_leftAct,
        MoorePathPullback.toMoorePathFrom_leftAct]) _ _).trans ?_
  rw [cubicalChainSumMap_lof, NormalizedCubicalChain.map_ofCube]
  congr 4
  refine ContinuousMap.ext fun d ↦ MoorePathFrom.ext ?_
  exact (MoorePathPullback.toMoorePathFrom_toMoorePath _).trans
    (MoorePathPullback.path_sectionCube _ _ _ d)

end Section

variable (hi : ∀ j : RelCWComplex.cell (Set.univ : Set B) n, j = i₀) {φ : C(Fin n → I, B)}
  (hφ : ∀ d, RelCWComplex.map n i₀ (cubeHomeomorphClosedBall (Fin n) d : Fin n → ℝ) = φ d)

include hφ

omit [Monoid B] [ContinuousMul B] in
theorem mem_skeletonLT_of_mem_boundary {d : Fin n → I} (hd : d ∈ Cube.boundary (Fin n)) :
    φ d ∈ RelCWComplex.skeletonLT (Set.univ : Set B) (n : ℕ∞) := by
  refine RelCWComplex.cellFrontier_subset_skeletonLT n i₀ ⟨cubeHomeomorphClosedBall (Fin n) d, ?_,
    hφ d⟩
  rw [mem_sphere_zero_iff_norm]
  exact (norm_cubeHomeomorphClosedBall_eq_one_iff d).2 hd

omit [Monoid B] [ContinuousMul B] in
theorem mem_skeletonLT_succ (d : Fin n → I) :
    φ d ∈ RelCWComplex.skeletonLT (Set.univ : Set B) ((n + 1 : ℕ) : ℕ∞) :=
  RelCWComplex.closedCell_subset_skeletonLT n i₀
    ⟨cubeHomeomorphClosedBall (Fin n) d, (cubeHomeomorphClosedBall (Fin n) d).2, hφ d⟩

variable {ψ : C(Fin n → I, MoorePathFrom B 1)}
  (hψ : ∀ d, MoorePathFrom.endpoint B 1 (ψ d) = φ d)

include hψ

omit [ContinuousMul B] in
theorem lof_cell_mem : cubicalChainLof _ (ZMod 2) n (NormalizedCubicalChain.ofCube _ (ZMod 2) ψ) ∈
    chainsIn (ZMod 2) (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B)
      ((n + 1 : ℕ) : ℕ∞))) n :=
  lof_ofCube_mem_chainsIn rfl fun d ↦
    mem_pathsOver_of_eq (hψ d) (mem_skeletonLT_succ hφ d)

omit [ContinuousMul B] in
theorem differential_cell_mem : cubicalChainDifferential _ (ZMod 2)
      (cubicalChainLof _ (ZMod 2) n (NormalizedCubicalChain.ofCube _ (ZMod 2) ψ)) ∈
    chainsIn (ZMod 2) (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B) (n : ℕ∞)))
      ((n : ℤ) - 1) :=
  differential_ofCube_mem_chainsIn fun d hd ↦
    mem_pathsOver_of_eq (hψ d) (mem_skeletonLT_of_mem_boundary hφ hd)

include hi in
/-- **Every chain of paths over the `n`-skeleton whose boundary lies over the lower skeleton is a
product `α * E`** with a cycle `α` of loops, up to a boundary and a chain over the lower
skeleton. -/
theorem exists_eq_mul_cell_add (hn : n ≠ 0) {j : ℤ}
    {x : normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2)}
    (hx : x ∈ chainsIn (ZMod 2) (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B)
      ((n + 1 : ℕ) : ℕ∞))) j)
    (hdx : cubicalChainDifferential _ (ZMod 2) x ∈ chainsIn (ZMod 2)
      (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B) (n : ℕ∞))) (j - 1)) :
    ∃ α ∈ chainsIn (ZMod 2) (pathsOver B {1}) (j - n), cubicalChainDifferential _ (ZMod 2) α = 0 ∧
      ∃ y ∈ chainsIn (ZMod 2) (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B)
        ((n + 1 : ℕ) : ℕ∞))) (j + 1),
      ∃ f ∈ chainsIn (ZMod 2) (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B)
        (n : ℕ∞))) j,
        x = α * cubicalChainLof _ (ZMod 2) n (NormalizedCubicalChain.ofCube _ (ZMod 2) ψ) +
          cubicalChainDifferential _ (ZMod 2) y + f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨u, hu, v, hv, hdu, huv⟩ := exists_add_differential_sub_mem_chainsIn (R := ZMod 2) (b := 1)
    hi hφ (j - 1) (x := 0) (y := x) (zero_mem _) (by rw [map_zero]; exact zero_mem _)
    (by rwa [sub_add_cancel]) (by rw [map_zero, zero_sub]; exact neg_mem hdx)
  rw [sub_zero] at hdu
  rw [sub_add_cancel] at hu hv huv
  obtain ⟨z, hz, hdz, w, hw, g, hg, hzw⟩ := exists_eq_mulSectionCube_add (pathFamily ψ)
    (fun d ↦ (ψ d).source) (target_toMoorePath hψ) (ZMod 2) hu hdu
  have hα := sumMap_mem_chainsIn (f := loopInclusion B) (T := pathsOver B {1})
    (fun ω _ ↦ loopInclusion_mem ω) hz
  have hdα : cubicalChainDifferential _ (ZMod 2)
      (cubicalChainSumMap (ZMod 2) (loopInclusion B) z) = 0 := by
    rw [cubicalChainDifferential_cubicalChainSumMap, hdz, map_zero]
  obtain ⟨v', hv', w', hw', h⟩ := exists_mul_eq_concat_add hα hdα (lof_cell_mem hφ hψ)
    (differential_cell_mem hφ hψ)
  rw [sub_add_cancel] at hv' hw'
  have hpw := sumMap_mem_chainsIn (f := MoorePathPullback.toMoorePathFrom)
    (T := pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B) ((m + 1 + 1 : ℕ) : ℕ∞)))
    (fun q _ ↦ by
      refine mem_pathsOver_of_eq (MoorePathPullback.endpoint_toMoorePathFrom q) ?_
      exact mem_skeletonLT_succ hφ _) hw
  have hpg := sumMap_mem_chainsIn (f := MoorePathPullback.toMoorePathFrom)
    (T := pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B) ((m + 1 : ℕ) : ℕ∞)))
    (fun q hq ↦ by
      refine mem_pathsOver_of_eq (MoorePathPullback.endpoint_toMoorePathFrom q) ?_
      exact mem_skeletonLT_of_mem_boundary hφ (by
        rwa [Set.mem_preimage, MoorePathPullback.proj_apply] at hq)) hg
  refine ⟨_, hα, hdα, _, add_mem (add_mem hpw hv) hv', _, add_mem (add_mem hpg huv) hw', ?_⟩
  have h2 := congrArg (cubicalChainSumMap (ZMod 2) MoorePathPullback.toMoorePathFrom) hzw
  rw [map_add, map_add, sumMap_mulSectionCube hψ, ← cubicalChainDifferential_cubicalChainSumMap]
    at h2
  rw [h, h2, map_add, map_add]
  char_two

include hi in
/-- **If `α * E` is a boundary relative to the lower skeleton, the cycle `α` of loops is a boundary
of a chain of loops.** -/
theorem exists_differential_eq_of_mul_cell (hn : n ≠ 0) {q : ℤ}
    {α y : normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2)}
    (hα : α ∈ chainsIn (ZMod 2) (pathsOver B {1}) q)
    (hdα : cubicalChainDifferential _ (ZMod 2) α = 0)
    (hy : y ∈ chainsIn (ZMod 2) (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B)
      ((n + 1 : ℕ) : ℕ∞))) (q + n + 1))
    (h : α * cubicalChainLof _ (ZMod 2) n (NormalizedCubicalChain.ofCube _ (ZMod 2) ψ) +
        cubicalChainDifferential _ (ZMod 2) y ∈ chainsIn (ZMod 2)
      (pathsOver B (RelCWComplex.skeletonLT (Set.univ : Set B) (n : ℕ∞))) (q + n)) :
    ∃ β ∈ chainsIn (ZMod 2) (pathsOver B {1}) (q + 1),
      cubicalChainDifferential _ (ZMod 2) β = α := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨z, hz, hdz, rfl⟩ := exists_loop_cycle hα hdα
  obtain ⟨v', hv', w', hw', h'⟩ := exists_mul_eq_concat_add hα hdα (lof_cell_mem hφ hψ)
    (differential_cell_mem hφ hψ)
  let x := mulSectionCube (pathFamily ψ) (fun d ↦ (ψ d).source) (target_toMoorePath hψ) (ZMod 2) z
  have hx : x ∈ chainsIn (ZMod 2) Set.univ (q + (m + 1 : ℕ)) :=
    sumPairing_mem_chainsIn (fun _ _ _ _ ↦ Set.mem_univ _) hz (lof_mem_chainsIn_univ _)
  have hdx : cubicalChainDifferential _ (ZMod 2) x ∈ chainsIn (ZMod 2)
      (MoorePathPullback.proj φ 1 ⁻¹' Cube.boundary (Fin (m + 1))) (q + (m + 1 : ℕ) - 1) := by
    have e := cubicalChainDifferential_cubicalChainSumPairing (R := ZMod 2)
      (leftActMap (MooreLoopSpace B 1) (MoorePathPullback φ 1)) (chainsIn_le_grading _ _ hz)
      (cubicalChainLof _ (ZMod 2) (m + 1) (NormalizedCubicalChain.ofCube _ (ZMod 2)
        (liftCube ψ hψ)))
    rw [hdz, map_zero, LinearMap.zero_apply, zero_add] at e
    refine Set.mem_of_eq_of_mem e ?_
    have h1 := sumPairing_mem_chainsIn (R := ZMod 2)
      (f := leftActMap (MooreLoopSpace B 1) (MoorePathPullback φ 1))
      (T := MoorePathPullback.proj φ 1 ⁻¹' Cube.boundary (Fin (m + 1)))
      (U := MoorePathPullback.proj φ 1 ⁻¹' Cube.boundary (Fin (m + 1))) (fun ω _ y hy ↦ by
        rw [Set.mem_preimage, MoorePathPullback.proj_apply] at hy ⊢
        rwa [leftActMap_apply, MoorePathPullback.smul_eq_leftAct,
          MoorePathPullback.point_leftAct]) hz
      (differential_ofCube_mem_chainsIn (R := ZMod 2) (c := liftCube ψ hψ) (fun d hd ↦ by
        rw [Set.mem_preimage, MoorePathPullback.proj_apply]
        exact Set.mem_of_eq_of_mem (MoorePathPullback.point_sectionCube _ _ _ d) hd))
    rw [← add_sub_assoc] at h1
    rcases Int.units_eq_one_or (-q).negOnePow with e | e
    · rw [e, one_smul]
      exact h1
    · rw [e, Units.neg_smul, one_smul]
      exact neg_mem h1
  obtain ⟨u, hu, v, hv, hdu, huv⟩ := exists_add_differential_sub_mem_chainsIn (R := ZMod 2) (b := 1)
    hi hφ (q + (m + 1 : ℕ)) (x := x) (y := y + v') hx hdx (add_mem hy hv') (by
      rw [sumMap_mulSectionCube hψ]
      refine Set.mem_of_eq_of_mem ?_ (add_mem h hw')
      rw [h', map_add]
      char_two)
  obtain ⟨y', hy', hdy'⟩ := exists_differential_eq_of_mulSectionCube (pathFamily ψ)
    (fun d ↦ (ψ d).source) (target_toMoorePath hψ) (ZMod 2) hz hdz hu hdu (by
      change x = _
      char_two)
  exact ⟨_, sumMap_mem_chainsIn (fun ω _ ↦ loopInclusion_mem ω) hy', by
    rw [cubicalChainDifferential_cubicalChainSumMap, hdy']⟩

end TopComb.LoopHomology
