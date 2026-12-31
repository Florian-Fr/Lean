module

public import TopComb.LoopHomology.CubicalSupport
public import TopComb.LoopHomology.PathMonoid
public import TopComb.LoopHomology.WordFiltration

/-!
# Commutators in the chains of the path monoid

For a topological monoid `B`, the pointwise product of Moore paths that start at `1` makes the
normalized cubical chains of the path space a differential graded algebra.  Products of a loop and
a path in the two orders are homotopic through paths with the same end point.  Together with the
natural homotopy between a cross product and its transpose this shows that a cycle of loops
commutes with a relative cycle of paths, up to boundaries and chains of loops.

## Main definitions

* `TopComb.LoopHomology.pathsOver B T`: the paths that start at `1` and end in `T`.

## Main results

* `TopComb.LoopHomology.exists_commutator_eq`: the commutation of cycles of loops with chains whose
  boundary consists of loops.
-/

@[expose] public section

noncomputable section

open TauCeti unitInterval

namespace TopComb.LoopHomology

variable (B : Type) [TopologicalSpace B] [Monoid B] [ContinuousMul B]

/-- The Moore paths of `B` that start at `1` and end in `T`. -/
def pathsOver (T : Set B) : Set (MoorePathFrom B 1) := MoorePathFrom.endpoint B 1 ⁻¹' T

/-- The homotopy that delays the second factor in the product of two paths. -/
def delayMulHomotopy : ContinuousMap.Homotopy (mulMap (MoorePathFrom B 1))
    ((delayMul B).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))) where
  toContinuousMap := delayMul B
  map_zero_left p := (delayMul_zero p.1 p.2).trans (mulMap_apply _ p).symm
  map_one_left _ := rfl

/-- The homotopy that delays the first factor in the product of two paths, the factors being
listed in the opposite order. -/
def mulDelayHomotopy : ContinuousMap.Homotopy
    ((mulMap (MoorePathFrom B 1)).comp ContinuousMap.prodSwap)
    ((mulDelay B).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))) where
  toContinuousMap := mulDelay B
  map_zero_left p := (mulDelay_zero p.1 p.2).trans (mulMap_apply _ p.swap).symm
  map_one_left _ := rfl

variable {B}

theorem delayMulHomotopy_apply (t : I) (p : MoorePathFrom B 1 × MoorePathFrom B 1) :
    delayMulHomotopy B (t, p) = delayMul B (t, p) := rfl

theorem mulDelayHomotopy_apply (t : I) (p : MoorePathFrom B 1 × MoorePathFrom B 1) :
    mulDelayHomotopy B (t, p) = mulDelay B (t, p) := rfl

/-- **A cycle of loops commutes with a chain of paths whose boundary consists of loops**, up to the
boundary of a chain of paths with the same end points and a chain of loops. -/
theorem exists_commutator_eq {T : Set B} {m n : ℤ}
    {u c : normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2)}
    (hu : u ∈ chainsIn (ZMod 2) (pathsOver B {1}) m)
    (hdu : cubicalChainDifferential _ (ZMod 2) u = 0)
    (hc : c ∈ chainsIn (ZMod 2) (pathsOver B T) n)
    (hdc : cubicalChainDifferential _ (ZMod 2) c ∈ chainsIn (ZMod 2) (pathsOver B {1}) (n - 1)) :
    ∃ v ∈ chainsIn (ZMod 2) (pathsOver B T) (m + n + 1),
      ∃ w ∈ chainsIn (ZMod 2) (pathsOver B {1}) (m + n),
        u * c + c * u = cubicalChainDifferential _ (ZMod 2) v + w := by
  set dc := cubicalChainDifferential _ (ZMod 2) c with hdc'
  let P := MoorePathFrom B 1
  let Q := TopCat.of P
  let x := cubicalChainSumPairing (ZMod 2) (ContinuousMap.id (P × P)) u c
  let y := cubicalChainSumPairing (ZMod 2) (ContinuousMap.id (P × P)) u dc
  let D := crossSwap (ZMod 2) Q Q
  let mulOp : C(P × P, P) := (mulMap P).comp ContinuousMap.prodSwap
  have hx : x ∈ chainsIn (ZMod 2) (pathsOver B {1} ×ˢ pathsOver B T) (m + n) :=
    sumPairing_mem_chainsIn (fun a ha b hb ↦ Set.mk_mem_prod ha hb) hu hc
  have hy : y ∈ chainsIn (ZMod 2) (pathsOver B {1} ×ˢ pathsOver B {1}) (m + (n - 1)) :=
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
  have h2 := differential_sumPrism (R := ZMod 2) (mulDelayHomotopy B) x
  have h3 := sumMap_congr (R := ZMod 2) (S := pathsOver B {1} ×ˢ pathsOver B T)
    (f := (delayMul B).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)))
    (g := (mulDelay B).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)))
    (fun p hp ↦ delayMul_one_eq_mulDelay_one hp.1 p.2) hx
  have h4 : cubicalChainSumMap (ZMod 2) (mulMap P) x = u * c := by
    rw [cubicalChainSumMap_cubicalChainSumPairing, ← cubicalChainSumPairing_mulMap]
    rfl
  have h5 : cubicalChainSumMap (ZMod 2) mulOp
      (cubicalChainSumPairing (ZMod 2) (ContinuousMap.prodSwap : C(P × P, P × P)) c u) = c * u := by
    rw [cubicalChainSumMap_cubicalChainSumPairing, ← cubicalChainSumPairing_mulMap]
    rfl
  have h6 := congrArg (cubicalChainSumMap (ZMod 2) mulOp)
    (crossSwap_spec (ZMod 2) (X := Q) (Y := Q) u c)
  rw [hdu, map_zero, LinearMap.zero_apply, zero_add, map_add, map_add,
    ← cubicalChainDifferential_cubicalChainSumMap] at h6
  have h7 : c * u = cubicalChainSumMap (ZMod 2) mulOp x +
      (cubicalChainSumMap (ZMod 2) mulOp (D u dc) +
        cubicalChainDifferential P (ZMod 2) (cubicalChainSumMap (ZMod 2) mulOp (D u c))) := by
    rw [← h5]
    refine Eq.trans ?_ (congrArg (· + _) h6).symm
    change _ = (cubicalChainSumMap (ZMod 2) mulOp (D u dc) +
      cubicalChainDifferential P (ZMod 2) (cubicalChainSumMap (ZMod 2) mulOp (D u c)) +
      cubicalChainSumMap (ZMod 2) mulOp _) + _
    char_two
  rw [hdx, h4] at h1
  rw [hdx] at h2
  have hop {S : Set B} : ∀ p ∈ pathsOver B {1} ×ˢ pathsOver B S, mulOp p ∈ pathsOver B S := by
    rintro ⟨γ, δ⟩ ⟨hγ, hδ⟩
    change MoorePathFrom.endpoint B 1 (mulMap P (δ, γ)) ∈ S
    rw [mulMap_apply, endpoint_mul, show MoorePathFrom.endpoint B 1 γ = 1 from hγ, mul_one]
    exact hδ
  have hH1 {S : Set B} : ∀ t, ∀ p ∈ pathsOver B {1} ×ˢ pathsOver B S,
      delayMulHomotopy B (t, p) ∈ pathsOver B S := by
    rintro t ⟨γ, δ⟩ ⟨hγ, hδ⟩
    change MoorePathFrom.endpoint B 1 (delayMul B (t, γ, δ)) ∈ S
    rw [endpoint_delayMul, show MoorePathFrom.endpoint B 1 γ = 1 from hγ, one_mul]
    exact hδ
  have hH2 {S : Set B} : ∀ t, ∀ p ∈ pathsOver B {1} ×ˢ pathsOver B S,
      mulDelayHomotopy B (t, p) ∈ pathsOver B S := by
    rintro t ⟨γ, δ⟩ ⟨hγ, hδ⟩
    change MoorePathFrom.endpoint B 1 (mulDelay B (t, γ, δ)) ∈ S
    rw [endpoint_mulDelay, show MoorePathFrom.endpoint B 1 γ = 1 from hγ, mul_one]
    exact hδ
  have hD : D u c ∈ chainsIn (ZMod 2) (pathsOver B {1} ×ˢ pathsOver B T) (m + n + 1) :=
    crossSwap_mem_chainsIn (X := Q) (Y := Q) hu hc
  have hD' : D u dc ∈ chainsIn (ZMod 2) (pathsOver B {1} ×ˢ pathsOver B {1}) (m + n) := by
    have := crossSwap_mem_chainsIn (X := Q) (Y := Q) hu hdc
    rwa [show m + (n - 1) + 1 = m + n by ring] at this
  refine ⟨sumPrism (ZMod 2) (delayMulHomotopy B) x + sumPrism (ZMod 2) (mulDelayHomotopy B) x +
      cubicalChainSumMap (ZMod 2) mulOp (D u c), ?_,
    sumPrism (ZMod 2) (delayMulHomotopy B) y + sumPrism (ZMod 2) (mulDelayHomotopy B) y +
      cubicalChainSumMap (ZMod 2) mulOp (D u dc), ?_, ?_⟩
  · exact add_mem (add_mem (sumPrism_mem_chainsIn _ hH1 hx) (sumPrism_mem_chainsIn _ hH2 hx))
      (sumMap_mem_chainsIn hop hD)
  · have e : m + (n - 1) + 1 = m + n := by ring
    exact add_mem (add_mem (e ▸ sumPrism_mem_chainsIn _ hH1 hy)
      (e ▸ sumPrism_mem_chainsIn _ hH2 hy)) (sumMap_mem_chainsIn hop hD')
  · have e1 : u * c =
        cubicalChainDifferential P (ZMod 2) (sumPrism (ZMod 2) (delayMulHomotopy B) x) +
        sumPrism (ZMod 2) (delayMulHomotopy B) y + cubicalChainSumMap (ZMod 2)
          ((delayMul B).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))) x := by
      rw [h1]
      char_two
    have e2 : cubicalChainSumMap (ZMod 2) mulOp x =
        cubicalChainDifferential P (ZMod 2) (sumPrism (ZMod 2) (mulDelayHomotopy B) x) +
        sumPrism (ZMod 2) (mulDelayHomotopy B) y + cubicalChainSumMap (ZMod 2)
          ((delayMul B).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))) x := by
      rw [h2, h3]
      char_two
    rw [e1, h7, e2, map_add, map_add]
    char_two

end TopComb.LoopHomology
