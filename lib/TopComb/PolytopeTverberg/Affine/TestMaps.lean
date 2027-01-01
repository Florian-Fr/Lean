module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import TopComb.PolytopeTverberg.Affine.DeletedJoins

/-!
# Test maps on joins

An affine map `Φ` on the join `F₁ * ⋯ * F_r` is given by its restrictions `Φ_i(x) = Φ(joinIncl i x)`
to the slots: `Φ(t₁ x₁ ⊕ ⋯ ⊕ t_r x_r) = ∑ t_i Φ_i(x_i)` (`map_joinPoint`). Conversely, affine maps
`f i : E → V` are the restrictions of the linear map `joinMap f`.

Let `u₁, …, u_r` be vectors for which `u₁ + ⋯ + u_r = 0` generates the linear relations. The test
map of an affine map `φ` has the restrictions `Φ_i(x) = (φ(x), 1) ⊗ u_i` (`tensorTestMap`).

* `TopComb.PolytopeTverberg.eq_of_sum_tmul_eq_zero`: if `∑ a_i ⊗ u_i = 0`, then all `a_i` are equal.
* `TopComb.PolytopeTverberg.exists_disjoint_faces_of_zero_mem`: **zeros of the test map on the
  deleted join give Tverberg points**: if the test map has a zero on the deleted join of a family of
  sets, then there are pairwise disjoint members `F₁, …, F_r` of the family whose images under `φ`
  have a common point. This is the deduction of Theorem 1.1 from Theorem 2.1 in arXiv:2609.12483, in
  the polytopal case and in the simplicial-ball case.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 2.
* K. S. Sarkaria, *Tverberg's theorem via number fields*, Israel J. Math. 79 (1992), 317–320.
-/

@[expose] public section

open Set Convex Module TensorProduct TopComb.Polytopes

namespace TopComb.PolytopeTverberg

variable {ι E V : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

/-! ### Affine maps on the space of the join -/

section Maps

/-- **The linear map with given restrictions to the slots**,
`t₁ x₁ ⊕ ⋯ ⊕ t_r x_r ↦ t₁ f₁(x₁) + ⋯ + t_r f_r(x_r)`. -/
def joinMap (f : ι → E →ᵃ[ℝ] V) : JoinSpace ι E →ₗ[ℝ] V :=
  ∑ i, ((f i).linear ∘ₗ LinearMap.snd ℝ ℝ E + (LinearMap.fst ℝ ℝ E).smulRight (f i 0)) ∘ₗ
    LinearMap.proj i

theorem joinMap_joinPoint (f : ι → E →ᵃ[ℝ] V) (t : ι → ℝ) (x : ι → E) :
    joinMap f (joinPoint t x) = ∑ i, t i • f i (x i) := by
  rw [joinMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : f i (x i) = (f i).linear (x i) + f i 0 := by
    have := (f i).map_vadd 0 (x i)
    simpa using this
  simp [h]

variable [DecidableEq ι]

@[simp] theorem joinMap_joinIncl (f : ι → E →ᵃ[ℝ] V) (i : ι) (x : E) :
    joinMap f (joinIncl i x) = f i x := by
  have h : joinIncl i x = joinPoint (Pi.single i (1 : ℝ)) fun _ : ι => x := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [joinIncl_apply_of_ne hj]
      refine Prod.ext ?_ ?_ <;> simp [hj]
  rw [h, joinMap_joinPoint, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The values of an affine map on the points `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r` with `t₁ + ⋯ + t_r = 1`. -/
theorem map_joinPoint (Φ : JoinSpace ι E →ᵃ[ℝ] V) {t : ι → ℝ} (ht : ∑ i, t i = 1) (x : ι → E) :
    Φ (joinPoint t x) = ∑ i, t i • Φ (joinIncl i (x i)) := by
  have h : ∀ z, Φ z = Φ.linear z + Φ 0 := fun z => by
    have := Φ.map_vadd 0 z
    simpa using this
  rw [joinPoint_eq_sum, h, map_sum]
  simp only [h (joinIncl _ _), smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul,
    map_smul]

/-- An affine map on the space of the join agrees on every join with the linear map that has the
same restrictions to the slots. -/
theorem eqOn_joinMap (Φ : JoinSpace ι E →ᵃ[ℝ] V) {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i)) :
    EqOn (joinMap fun i => Φ.comp (joinIncl i)) Φ (joinHull F) := by
  intro z hz
  obtain ⟨t, x, -, ht, -, rfl⟩ := (mem_joinHull_iff_exists hF).1 hz
  rw [joinMap_joinPoint, map_joinPoint Φ ht]
  rfl

end Maps

/-! ### The test map -/

section Tensor

variable {W U : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]

omit [Fintype ι] in
/-- **The restrictions of the test map**, `Φ_i(x) = (φ(x), 1) ⊗ u_i`. -/
noncomputable def tensorTestMap (φ : E →ᵃ[ℝ] W) (u : ι → U) (i : ι) : E →ᵃ[ℝ] (W × ℝ) ⊗[ℝ] U :=
  ((TensorProduct.mk ℝ (W × ℝ) U).flip (u i)).toAffineMap.comp (φ.prod (AffineMap.const ℝ E 1))

omit [Fintype ι] in
@[simp] theorem tensorTestMap_apply (φ : E →ᵃ[ℝ] W) (u : ι → U) (i : ι) (x : E) :
    tensorTestMap φ u i x = (φ x, (1 : ℝ)) ⊗ₜ[ℝ] u i := rfl

/-- The sum of the restrictions of the test map is zero if `u₁ + ⋯ + u_r = 0`. -/
theorem sum_tensorTestMap (φ : E →ᵃ[ℝ] W) {u : ι → U} (hu : ∑ i, u i = 0) (x : E) :
    ∑ i, tensorTestMap φ u i x = 0 := by
  simp only [tensorTestMap_apply]
  rw [← TensorProduct.tmul_sum, hu, TensorProduct.tmul_zero]

/-- **The kernel of `(a₁, …, a_r) ↦ ∑ a_i ⊗ u_i` is the diagonal** if all linear relations of the
vectors `u_i` are multiples of `u₁ + ⋯ + u_r = 0`. -/
theorem eq_of_sum_tmul_eq_zero {u : ι → U}
    (hu : ∀ s : ι → ℝ, ∑ i, s i • u i = 0 → ∀ i j, s i = s j) {a : ι → W}
    (ha : ∑ i, a i ⊗ₜ[ℝ] u i = 0) (i j : ι) : a i = a j := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro g
  have h := congrArg ((TensorProduct.lid ℝ U).toLinearMap ∘ₗ LinearMap.rTensor U g) ha
  rw [map_sum, map_zero] at h
  rw [map_sub, sub_eq_zero]
  exact hu (fun i => g (a i)) (by simpa using h) i j

/-- There are vectors `u₁, …, u_r` that span `ℝ^{r-1}` and whose linear relations are the multiples
of `u₁ + ⋯ + u_r = 0`. -/
theorem exists_tensorTestVectors (n : ℕ) : ∃ u : Fin (n + 1) → Fin n → ℝ, ∑ i, u i = 0 ∧
    ∀ s : Fin (n + 1) → ℝ, ∑ i, s i • u i = 0 → ∀ i j, s i = s j := by
  refine ⟨Fin.snoc (fun j => Pi.single j 1) fun _ => -1, ?_, fun s hs => ?_⟩
  · rw [Fin.sum_univ_castSucc]
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  · have h : ∀ i : Fin (n + 1), s i = s (Fin.last n) := fun i => by
      refine Fin.lastCases rfl (fun k => ?_) i
      rw [Fin.sum_univ_castSucc] at hs
      have := congrFun hs k
      simp [Finset.sum_apply, Pi.single_apply] at this
      linarith
    exact fun i j => (h i).trans (h j).symm

/-- **Zeros of the test map on the deleted join give Tverberg points** (the deduction of
Theorem 1.1 from Theorem 2.1 in arXiv:2609.12483). Let `𝓕` be a set of convex sets, `φ` an affine
map and `u₁, …, u_r` vectors whose linear relations are multiples of `u₁ + ⋯ + u_r = 0`. If the
map with the restrictions `Φ_i(x) = (φ(x), 1) ⊗ u_i` has a zero on the deleted join of `𝓕`, then
there are pairwise disjoint members `F₁, …, F_r` of `𝓕` whose images under `φ` have a common point.
-/
theorem exists_disjoint_faces_of_zero_mem [DecidableEq ι] {𝓕 : Set (Set E)}
    (h𝓕 : ∀ F ∈ 𝓕, Convex ℝ F) {φ : E →ᵃ[ℝ] W} {u : ι → U}
    (hu : ∀ s : ι → ℝ, ∑ i, s i • u i = 0 → ∀ i j, s i = s j)
    (h0 : 0 ∈ joinMap (tensorTestMap φ u) '' deletedJoin ι 𝓕) :
    ∃ F : ι → Set E, (∀ i, F i ∈ 𝓕) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      ∃ y, ∀ i, y ∈ φ '' F i := by
  obtain ⟨z, hz, hz0⟩ := h0
  obtain ⟨F, hF, hd, hzF⟩ := mem_deletedJoin_iff.1 hz
  obtain ⟨t, x, ht, hsum, hx, rfl⟩ := (mem_joinHull_iff_exists fun i => h𝓕 _ (hF i)).1 hzF
  rw [joinMap_joinPoint] at hz0
  simp only [tensorTestMap_apply, TensorProduct.smul_tmul'] at hz0
  have h1 := eq_of_sum_tmul_eq_zero hu hz0
  have h2 : ∀ i j, t i = t j := fun i j => by simpa using congrArg Prod.snd (h1 i j)
  have h3 : ∀ i, t i ≠ 0 := fun i h => by
    rw [Finset.sum_eq_zero fun j _ => (h2 j i).trans h] at hsum
    exact zero_ne_one hsum
  have h4 : ∀ i j, φ (x i) = φ (x j) := fun i j => by
    have h5 : t i • φ (x i) = t j • φ (x j) := by simpa using congrArg Prod.fst (h1 i j)
    rw [h2 i j] at h5
    exact smul_right_injective W (h3 j) h5
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  exact ⟨F, hF, hd, φ (x i₀), fun i => ⟨x i, hx i (h3 i), h4 i i₀⟩⟩

end Tensor

end TopComb.PolytopeTverberg
