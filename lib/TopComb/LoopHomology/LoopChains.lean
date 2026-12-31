module

public import TopComb.LoopHomology.PathCommutator
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic

/-!
# Chains of loops acting on chains of paths

Let `B` be a topological monoid.  The Moore loops of `B` at `1` act on the Moore paths from `1` by
concatenation, and are themselves paths from `1`, which can be multiplied pointwise.  This module
compares the two products on chains with coefficients in the field with two elements, and identifies
the chains of the loop space with the chains of paths from `1` that end at `1`.

## Main results

* `TopComb.LoopHomology.exists_mul_eq_concat_add`: the pointwise product of a cycle of loops with
  a chain of paths is the product by concatenation, up to a boundary and a correction over the
  end points of the boundary.
* `TopComb.LoopHomology.exists_loop_cycle`: a cycle of paths that end at `1` comes from a cycle of
  the loop space.
* `TopComb.LoopHomology.differential_ofCube_mem_chainsIn`: the boundary of a cube is supported in
  the image of the boundary.
-/

@[expose] public section

noncomputable section

open TauCeti unitInterval

namespace TopComb.LoopHomology

/-- If a cube sends the boundary into `S`, its boundary chain is supported in `S`. -/
theorem differential_ofCube_mem_chainsIn {R Y : Type*} [CommRing R] [TopologicalSpace Y] {S : Set Y}
    {n : ℕ} {c : SingularCube Y n} (hc : ∀ d ∈ Cube.boundary (Fin n), c d ∈ S) :
    cubicalChainDifferential Y R (cubicalChainLof Y R n (NormalizedCubicalChain.ofCube Y R c)) ∈
      chainsIn R S ((n : ℤ) - 1) := by
  rcases n with _ | n
  · rw [cubicalChainDifferential_lof_zero]
    exact zero_mem _
  · rw [cubicalChainDifferential_lof_succ, NormalizedCubicalChain.boundary_ofCube, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul, map_sub]
    refine Submodule.smul_mem _ _ (sub_mem ?_ ?_) <;>
      refine lof_ofCube_mem_chainsIn (by push_cast; omega) fun t ↦ ?_
    all_goals
      rw [SingularCube.face_apply]
      exact hc _ ⟨i, by simp⟩

variable {B : Type} [TopologicalSpace B] [Monoid B] [ContinuousMul B]

variable (B) in
/-- Concatenation of paths, on all pairs of paths from `1`: the product of the first path with the
second one delayed by the length of the first. -/
def concat : C(MoorePathFrom B 1 × MoorePathFrom B 1, MoorePathFrom B 1) :=
  (delayMul B).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

theorem concat_loopInclusion (ω : MooreLoopSpace B 1) (γ : MoorePathFrom B 1) :
    concat B (loopInclusion B ω, γ) = ω • γ := delayMul_one_loopInclusion ω γ

/-- **The pointwise product of a cycle of loops with a chain of paths** differs from the product by
concatenation by a boundary and a chain over the end points of the boundary of the second
factor. -/
theorem exists_mul_eq_concat_add {T S : Set B} {m n : ℤ}
    {u c : normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2)}
    (hu : u ∈ chainsIn (ZMod 2) (pathsOver B {1}) m)
    (hdu : cubicalChainDifferential _ (ZMod 2) u = 0)
    (hc : c ∈ chainsIn (ZMod 2) (pathsOver B T) n)
    (hdc : cubicalChainDifferential _ (ZMod 2) c ∈ chainsIn (ZMod 2) (pathsOver B S) (n - 1)) :
    ∃ v ∈ chainsIn (ZMod 2) (pathsOver B T) (m + n + 1),
      ∃ w ∈ chainsIn (ZMod 2) (pathsOver B S) (m + n),
        u * c = cubicalChainSumPairing (ZMod 2) (concat B) u c +
          cubicalChainDifferential _ (ZMod 2) v + w := by
  set dc := cubicalChainDifferential _ (ZMod 2) c with hdc'
  let P := MoorePathFrom B 1
  let x := cubicalChainSumPairing (ZMod 2) (ContinuousMap.id (P × P)) u c
  let y := cubicalChainSumPairing (ZMod 2) (ContinuousMap.id (P × P)) u dc
  have hx : x ∈ chainsIn (ZMod 2) (pathsOver B {1} ×ˢ pathsOver B T) (m + n) :=
    sumPairing_mem_chainsIn (fun a ha b hb ↦ Set.mk_mem_prod ha hb) hu hc
  have hy : y ∈ chainsIn (ZMod 2) (pathsOver B {1} ×ˢ pathsOver B S) (m + (n - 1)) :=
    sumPairing_mem_chainsIn (fun a ha b hb ↦ Set.mk_mem_prod ha hb) hu hdc
  have hdx : cubicalChainDifferential _ (ZMod 2) x = y := by
    refine (cubicalChainDifferential_cubicalChainSumPairing _ (chainsIn_le_grading _ _ hu) c).trans
      ?_
    rw [hdu, map_zero, LinearMap.zero_apply, zero_add]
    rcases Int.units_eq_one_or (-m).negOnePow with e | e
    · rw [e, one_smul]
    · rw [e, Units.neg_smul, one_smul]
      change -y = y
      char_two
  have h1 := differential_sumPrism (R := ZMod 2) (delayMulHomotopy B) x
  have h4 : cubicalChainSumMap (ZMod 2) (mulMap P) x = u * c := by
    rw [cubicalChainSumMap_cubicalChainSumPairing, ← cubicalChainSumPairing_mulMap]
    rfl
  have h5 : cubicalChainSumMap (ZMod 2) (concat B) x =
      cubicalChainSumPairing (ZMod 2) (concat B) u c := by
    rw [cubicalChainSumMap_cubicalChainSumPairing]
    rfl
  rw [hdx, h4] at h1
  have hH1 {S : Set B} : ∀ t, ∀ p ∈ pathsOver B {1} ×ˢ pathsOver B S,
      delayMulHomotopy B (t, p) ∈ pathsOver B S := by
    rintro t ⟨γ, δ⟩ ⟨hγ, hδ⟩
    change MoorePathFrom.endpoint B 1 (delayMul B (t, γ, δ)) ∈ S
    rw [endpoint_delayMul, show MoorePathFrom.endpoint B 1 γ = 1 from hγ, one_mul]
    exact hδ
  refine ⟨sumPrism (ZMod 2) (delayMulHomotopy B) x, sumPrism_mem_chainsIn _ hH1 hx,
    sumPrism (ZMod 2) (delayMulHomotopy B) y,
    (show m + (n - 1) + 1 = m + n by ring) ▸ sumPrism_mem_chainsIn _ hH1 hy, ?_⟩
  rw [← h5, eq_comm, add_assoc, h1, concat]
  char_two

section Loops

variable (B) in
/-- A path from `1` that ends at `1`, as a Moore loop. -/
def loopOf : C(pathsOver B {1}, MooreLoopSpace B 1) where
  toFun γ := ⟨γ.1.toMoorePath, γ.1.source, (MoorePathFrom.endpoint_apply _).symm.trans γ.2⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2
    (MoorePathFrom.continuous_toMoorePath.comp continuous_subtype_val)

omit [ContinuousMul B] in
theorem loopInclusion_loopOf (γ : pathsOver B {1}) : loopInclusion B (loopOf B γ) = γ :=
  MoorePathFrom.ext (toMoorePath_loopInclusion _)

omit [ContinuousMul B] in
theorem loopInclusion_mem (ω : MooreLoopSpace B 1) : loopInclusion B ω ∈ pathsOver B {1} :=
  endpoint_loopInclusion ω

/-- **A cycle of paths that end at `1` is the image of a cycle of the loop space.** -/
theorem exists_loop_cycle {R : Type*} [CommRing R] {m : ℤ}
    {u : normalizedCubicalChainAlgebra (MoorePathFrom B 1) R}
    (hu : u ∈ chainsIn R (pathsOver B {1}) m) (hdu : cubicalChainDifferential _ R u = 0) :
    ∃ z ∈ chainsIn R (Set.univ : Set (MooreLoopSpace B 1)) m,
      cubicalChainDifferential _ R z = 0 ∧ cubicalChainSumMap R (loopInclusion B) z = u := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [chainsIn_of_neg _ hm, Submodule.mem_bot] at hu
    exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, hu]⟩
  lift m to ℕ using hm
  obtain ⟨c, rfl⟩ := mem_chainsIn_natCast_iff.1 hu
  have hc : cubicalChainDifferential _ R (cubicalChainLof _ R m c) = 0 := by
    rcases m with _ | m
    · rw [cubicalChainDifferential_lof_zero]
    · rw [← cubicalChainSumMap_lof, cubicalChainDifferential_cubicalChainSumMap,
        cubicalChainDifferential_lof_succ, cubicalChainSumMap_lof] at hdu
      rw [cubicalChainDifferential_lof_succ]
      have h0 := DirectSum.of_injective
        (β := fun n ↦ NormalizedCubicalChain (MoorePathFrom B 1) R n) m
        (hdu.trans (map_zero _).symm)
      rw [(map_eq_zero_iff _ (NormalizedCubicalChain.map_injective R _
        Subtype.val_injective m)).1 h0, map_zero]
  refine ⟨cubicalChainSumMap R (loopOf B) (cubicalChainLof _ R m c),
    sumMap_mem_chainsIn (Set.mapsTo_univ _ _) (lof_mem_chainsIn_univ c), ?_, ?_⟩
  · rw [cubicalChainDifferential_cubicalChainSumMap, hc, map_zero]
  · rw [← LinearMap.comp_apply, ← cubicalChainSumMap_comp, ← cubicalChainSumMap_lof]
    congr 2
    exact ContinuousMap.ext loopInclusion_loopOf

end Loops

end TopComb.LoopHomology
