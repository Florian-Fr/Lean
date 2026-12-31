module

public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TopComb.LoopHomology.James.CellStructure
public import TopComb.LoopHomology.James.Topology

@[expose] public section

/-!
# The cells of the James reduced product of a sphere

The reduced product `J(Sᵏ)`, `1 ≤ k`, has the CW structure of a word complex: one cell in each
dimension `kl`, and the characteristic map of this cell is the product of `l` copies of the map
`Iᵏ → Iᵏ / ∂Iᵏ = Sᵏ ⊆ J(Sᵏ)`.

* `JamesSphere k`: the space `J(Sᵏ)`.
* `jamesCell k : C(Fin k → I, JamesSphere k)`: the characteristic map of the `k`-cell.
* `hasWordCells_jamesCell`: the criterion `HasWordCells` for `jamesCell k`.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Section 3.2, *The James reduced product*.
-/

noncomputable section

open Set Metric Topology TauCeti
open scoped unitInterval

namespace TopComb.LoopHomology

/-- The James reduced product of the unit sphere of `ℝᵏ⁺¹`. -/
abbrev JamesSphere (k : ℕ) : Type :=
  JamesReducedProduct (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (sphereNorthPole k)

/-- The map `Iᵏ → Sᵏ ⊆ J(Sᵏ)` that collapses the boundary of the cube. -/
def jamesCell (k : ℕ) : C(Fin k → I, JamesSphere k) :=
  ⟨fun d ↦ JamesReducedProduct.letter (cubeToSphere k d),
    JamesReducedProduct.continuous_letter.comp (cubeToSphere k).continuous⟩

theorem jamesCell_apply (k : ℕ) (d : Fin k → I) :
    jamesCell k d = JamesReducedProduct.letter (cubeToSphere k d) := rfl

variable {k : ℕ}

/-- The word of points of `Sᵏ` given by the blocks of `k` coordinates of a point of `I^{kl}`. -/
def sphereWord : ∀ l : ℕ, (Fin (k * l) → I) → Fin l → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  | 0 => fun _ ↦ Fin.elim0
  | l + 1 => fun d ↦ Fin.append (sphereWord l fun i ↦ d (Fin.castAdd k i))
      fun _ : Fin 1 ↦ cubeToSphere k fun j ↦ d (Fin.natAdd (k * l) j)

theorem sphereWord_succ (l : ℕ) (d : Fin (k * (l + 1)) → I) :
    sphereWord (l + 1) d = Fin.append (sphereWord l fun i ↦ d (Fin.castAdd k i))
      fun _ : Fin 1 ↦ cubeToSphere k fun j ↦ d (Fin.natAdd (k * l) j) := rfl

theorem wordMap_jamesCell (l : ℕ) (d : Fin (k * l) → I) :
    wordMap (jamesCell k) l d = JamesReducedProduct.mk (sphereWord l d) := by
  rw [wordMap_apply]
  induction l with
  | zero => rw [wordFun_zero, JamesReducedProduct.mk_fin_zero]
  | succ l ih =>
    rw [wordFun_succ, ih, sphereWord_succ, JamesReducedProduct.mk_append,
      JamesReducedProduct.mk_fin_one, jamesCell_apply]

theorem sphereWord_surjective [NeZero k] (l : ℕ) :
    Function.Surjective (sphereWord (k := k) l) := by
  induction l with
  | zero => exact fun v ↦ ⟨fun _ ↦ 0, funext fun i ↦ i.elim0⟩
  | succ l ih =>
    intro v
    obtain ⟨d, hd⟩ := ih fun i ↦ v (Fin.castAdd 1 i)
    obtain ⟨e, he⟩ := cubeToSphere_surjective k (v (Fin.natAdd l 0))
    refine ⟨(Fin.append d e : Fin (k * l + k) → I), ?_⟩
    refine (sphereWord_succ l _).trans ?_
    simp only [Fin.append_left, Fin.append_right, hd, he]
    refine funext fun i ↦ ?_
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right i => rw [Fin.append_right, Subsingleton.elim i 0]

theorem range_wordMap_jamesCell [NeZero k] (l : ℕ) :
    range (wordMap (jamesCell k) l) = JamesReducedProduct.filtration _ (sphereNorthPole k) l := by
  rw [← JamesReducedProduct.range_mk, ← (sphereWord_surjective l).range_comp]
  exact congrArg range (funext (wordMap_jamesCell l))

theorem cubeToSphere_ne {d : Fin k → I} (hd : d ∈ cubeInterior k) :
    cubeToSphere k d ≠ sphereNorthPole k := fun h ↦
  notMem_cubeInterior_iff.2 (cubeToSphere_eq_sphereNorthPole_iff.1 h) hd

theorem sphereWord_ne (l : ℕ) {d : Fin (k * l) → I} (hd : d ∈ cubeInterior (k * l)) (i : Fin l) :
    sphereWord l d i ≠ sphereNorthPole k := by
  induction l with
  | zero => exact i.elim0
  | succ l ih =>
    rw [sphereWord_succ]
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ih (fun j ↦ hd _) i
    | right i => rw [Fin.append_right]; exact cubeToSphere_ne fun j ↦ hd _

theorem sphereWord_injOn (l : ℕ) :
    InjOn (sphereWord (k := k) l) (cubeInterior (k * l)) := by
  induction l with
  | zero => exact fun d _ d' _ _ ↦ funext fun i ↦ absurd i.2 (by simp)
  | succ l ih =>
    intro d hd d' hd' h
    rw [sphereWord_succ, sphereWord_succ] at h
    have h₁ := ih (fun j ↦ hd _) (fun j ↦ hd' _) (funext fun i ↦ by
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd 1 i))
    have h₂ : cubeToSphere k (fun j ↦ d (Fin.natAdd (k * l) j)) =
        cubeToSphere k fun j ↦ d' (Fin.natAdd (k * l) j) := by
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd l 0)
    have h₃ := (cubeToSphere_eq_cubeToSphere_iff.1 h₂).resolve_right fun hb ↦
      notMem_cubeInterior_iff.2 hb.1 fun j ↦ hd _
    refine funext fun i ↦ ?_
    induction i using Fin.addCases (m := k * l) (n := k) with
    | left i => exact congrFun h₁ i
    | right i => exact congrFun h₃ i

/-- **The cells of `J(Sᵏ)`.** The products of copies of the `k`-cell of `Sᵏ` are the characteristic
maps of the cells of the reduced product. -/
theorem hasWordCells_jamesCell (hk : 1 ≤ k) : HasWordCells (jamesCell k) := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun d hd ↦ ?_, fun l d hd d' hd' h ↦ ?_, fun l d hd h ↦ ?_, ?_, ?_⟩
  · rw [jamesCell_apply, cubeToSphere_eq_sphereNorthPole_iff.2 hd,
      JamesReducedProduct.letter_basepoint]
  · rw [wordMap_jamesCell, wordMap_jamesCell] at h
    exact sphereWord_injOn l hd hd'
      (JamesReducedProduct.mk_injOn (sphereWord_ne l hd) (sphereWord_ne l hd') h)
  · rw [range_wordMap_jamesCell, wordMap_jamesCell,
      JamesReducedProduct.mk_mem_filtration_iff_mem_fatWedge] at h
    obtain ⟨i, hi⟩ := mem_fatWedge_iff.1 h
    exact sphereWord_ne (l + 1) hd i hi
  · simp_rw [range_wordMap_jamesCell]
    exact JamesReducedProduct.iUnion_filtration
  · simp_rw [range_wordMap_jamesCell]
    exact JamesReducedProduct.isCoherentWith_filtration _ _

end TopComb.LoopHomology
