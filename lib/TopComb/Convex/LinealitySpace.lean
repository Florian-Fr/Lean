module

public import TauCeti.Analysis.Convex.Recession.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The lineality space of a set

The *lineality space* of a subset `P` of a real vector space, `TopComb.linealitySpace P`, consists
of the vectors `y` with `x + t y ∈ P` for all `x ∈ P` and all real numbers `t`. It is the largest
linear subspace contained in the recession cone (`TopComb.lineal_recessionCone`). A nonempty
polyhedron is *pointed* if its lineality space is `⊥`.

* `TopComb.eq_linealitySpace_add_inter`: if `U` is a linear complement of the lineality space, then
  `P` is the Minkowski sum of its lineality space and of `P ∩ U`.
* `TopComb.linealitySpace_inter_eq_bot`: if `P` is nonempty, then the lineality space of `P ∩ U` is
  zero.
* `TopComb.linealitySpace_setOf_forall_le`: the lineality space of a nonempty set of solutions of
  affine inequalities `g i x ≤ 0` is the common kernel of the linear parts of the `g i`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Definition 1.11 and p. 43.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace TopComb

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **lineality space** of a set `P`: the vectors `y` with `x + t y ∈ P` for all `x ∈ P` and all
real numbers `t` (G. M. Ziegler, *Lectures on Polytopes*, Definition 1.11). The lineality space of
the empty set is the whole space. -/
def linealitySpace (P : Set E) : Submodule ℝ E where
  carrier := {y | ∀ x ∈ P, ∀ t : ℝ, x + t • y ∈ P}
  zero_mem' := fun x hx t => by simpa using hx
  add_mem' := fun {y y'} hy hy' x hx t => by
    rw [smul_add, ← add_assoc]
    exact hy' _ (hy x hx t) t
  smul_mem' := fun c y hy x hx t => by
    rw [smul_smul]
    exact hy x hx _

@[simp]
theorem mem_linealitySpace {P : Set E} {y : E} :
    y ∈ linealitySpace P ↔ ∀ x ∈ P, ∀ t : ℝ, x + t • y ∈ P :=
  Iff.rfl

@[simp]
theorem linealitySpace_empty : linealitySpace (∅ : Set E) = ⊤ := by
  ext
  simp

@[simp]
theorem linealitySpace_univ : linealitySpace (univ : Set E) = ⊤ := by
  ext
  simp

theorem add_mem_of_mem_linealitySpace {P : Set E} {x y : E} (hy : y ∈ linealitySpace P)
    (hx : x ∈ P) : x + y ∈ P := by
  simpa using hy x hx 1

/-- The lineality space is the lineality space of the recession cone. -/
theorem lineal_recessionCone (P : Set E) :
    (recessionCone ℝ P).lineal = linealitySpace P := by
  ext y
  rw [PointedCone.mem_lineal, mem_linealitySpace, mem_recessionCone, mem_recessionCone]
  constructor
  · rintro ⟨h, h'⟩ x hx t
    rcases le_total 0 t with ht | ht
    · exact h x hx t ht
    · simpa using h' x hx (-t) (neg_nonneg.2 ht)
  · exact fun h => ⟨fun x hx t _ => h x hx t, fun x hx t _ => by simpa using h x hx (-t)⟩

theorem mem_recessionCone_of_mem_linealitySpace {P : Set E} {y : E} (hy : y ∈ linealitySpace P) :
    y ∈ recessionCone ℝ P :=
  mem_recessionCone.2 fun x hx t _ => hy x hx t

/-- **Splitting off the lineality space** (G. M. Ziegler, *Lectures on Polytopes*, p. 43). If the
linear subspace `U` and the lineality space of `P` span the whole space, then `P` is the Minkowski
sum of its lineality space and of `P ∩ U`. -/
theorem eq_linealitySpace_add_inter {P : Set E} {U : Submodule ℝ E}
    (hU : Codisjoint (linealitySpace P) U) : P = (linealitySpace P : Set E) + P ∩ U := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨l, u, hl, hu, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hU x
    refine ⟨l, hl, u, ⟨?_, hu⟩, rfl⟩
    have h := add_mem_of_mem_linealitySpace ((linealitySpace P).neg_mem hl) hx
    simpa [add_comm l u] using h
  · rintro _ ⟨l, hl, u, ⟨hu, -⟩, rfl⟩
    simpa only [add_comm] using add_mem_of_mem_linealitySpace hl hu

/-- If `P` is nonempty and `U` is a linear complement of the lineality space of `P`, then the
lineality space of `P ∩ U` is zero (G. M. Ziegler, *Lectures on Polytopes*, p. 43). -/
theorem linealitySpace_inter_eq_bot {P : Set E} (hP : P.Nonempty) {U : Submodule ℝ E}
    (hU : IsCompl (linealitySpace P) U) : linealitySpace (P ∩ U) = ⊥ := by
  have hsum := eq_linealitySpace_add_inter hU.codisjoint
  obtain ⟨u, hu⟩ : (P ∩ U : Set E).Nonempty := by
    rw [hsum] at hP
    exact hP.of_add_right
  refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
  have hyU : y ∈ U := by
    simpa using U.sub_mem (add_mem_of_mem_linealitySpace hy hu).2 hu.2
  refine Submodule.disjoint_def.1 hU.disjoint y (fun x hx t => ?_) hyU
  rw [hsum] at hx
  obtain ⟨l, hl, w, hw, rfl⟩ := hx
  have h := add_mem_of_mem_linealitySpace hl (hy w hw t).1
  rwa [add_comm, ← add_assoc] at h

/-- The lineality space of a nonempty set of solutions of affine inequalities `g i x ≤ 0` is the
common kernel of the linear parts of the `g i`. -/
theorem linealitySpace_setOf_forall_le {ι : Type*} (g : ι → (E →ᵃ[ℝ] ℝ))
    (hne : {x : E | ∀ i, g i x ≤ 0}.Nonempty) :
    linealitySpace {x : E | ∀ i, g i x ≤ 0} = ⨅ i, (g i).linear.ker := by
  ext y
  rw [← lineal_recessionCone, PointedCone.mem_lineal, mem_recessionCone_setOf_forall_iff hne,
    mem_recessionCone_setOf_forall_iff hne]
  simp only [map_neg, Left.neg_nonpos_iff, Submodule.mem_iInf, LinearMap.mem_ker, le_antisymm_iff,
    forall_and]

/-- The lineality space of a nonempty polyhedron `{x | f i x ≤ c i}` is the common kernel of the
linear functionals `f i`. -/
theorem linealitySpace_setOf_forall_le_const {ι : Type*} (f : ι → Module.Dual ℝ E) (c : ι → ℝ)
    (hne : {x : E | ∀ i, f i x ≤ c i}.Nonempty) :
    linealitySpace {x : E | ∀ i, f i x ≤ c i} = ⨅ i, (f i).ker := by
  have h : {x : E | ∀ i, f i x ≤ c i} =
      {x : E | ∀ i, ((f i).toAffineMap - AffineMap.const ℝ E (c i)) x ≤ 0} := by
    ext x
    simp
  rw [h] at hne ⊢
  rw [linealitySpace_setOf_forall_le _ hne]
  simp

end TopComb
