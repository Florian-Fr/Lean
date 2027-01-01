module

public import TopComb.CubeColorings.RadialBoundaries
public import TopComb.CubeColorings.RookGalleries

/-!
# The chains of the root arrangement

Let `W_K` be the space of the vectors in `ℝᴷ` with coordinate sum zero. The roots, the vectors
`e_a - e_b` with `a ≠ b`, span `W_K`, and the hyperplanes that are spanned by roots form a central
arrangement. This module contains the cellular chains of the fan of this arrangement, with
coefficients in the field with two elements, and the radial chains of families of roots. The complex
has the role of the polyhedral chains of the sphere `S(W_K)` of H. Wu and N. Yang, arXiv:2607.19276,
Section 4. The index set `{1, …, K}` is replaced by any finite type `κ`.

## Main definitions

* `TopComb.CubeColorings.sumZero κ`: the space `W_K`.
* `TopComb.CubeColorings.root`, `TopComb.CubeColorings.rootSet`: the vectors `e_a - e_b`, and the
  set of those with `a ≠ b`.
* `TopComb.CubeColorings.rootComplex κ`: the cellular chains.
* `TopComb.CubeColorings.radial v`: the radial chain of a family of vectors of `W_K`.

## Main results

* `TopComb.CubeColorings.subsingleton_rootComplex`: there are no chains in the degrees greater than
  `K - 2`.
* `TopComb.CubeColorings.ker_one_add_inv_rootComplex`: the analogue of Lemma 4.7 of
  arXiv:2607.19276.
* `TopComb.CubeColorings.sum_radial_succAbove_eq_zero`: Lemma 5.4 of arXiv:2607.19276.
* `TopComb.CubeColorings.d_radial`, `TopComb.CubeColorings.inv_radial`: equations (6) and (7),
  Corollary 5.5 of arXiv:2607.19276.
-/

@[expose] public section

open Module Set

namespace TopComb.CubeColorings

variable (κ : Type*) [Fintype κ]

/-- The space `W_K` of the vectors with coordinate sum zero. -/
def sumZero : Submodule ℝ (κ → ℝ) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i, (x i + y i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, x i = 0 from hx, show ∑ i, y i = 0 from hy, add_zero]
  smul_mem' c x hx := by
    change ∑ i, c * x i = 0
    rw [← Finset.mul_sum, show ∑ i, x i = 0 from hx, mul_zero]

variable {κ}

theorem mem_sumZero {x : κ → ℝ} : x ∈ sumZero κ ↔ ∑ i, x i = 0 := Iff.rfl

/-- The dimension of `W_K` is less than `K` for `K ≥ 1`. -/
theorem finrank_sumZero_lt [Nonempty κ] : finrank ℝ (sumZero κ) < Fintype.card κ := by
  classical
  obtain ⟨a⟩ := ‹Nonempty κ›
  rw [← finrank_fintype_fun_eq_card ℝ]
  refine Submodule.finrank_lt fun h => ?_
  have h1 : Pi.single a (1 : ℝ) ∈ sumZero κ := h ▸ Submodule.mem_top
  simp [mem_sumZero] at h1

variable [DecidableEq κ]

/-- The vector `e_a - e_b` of `W_K`, for a pair `(a, b)`. -/
noncomputable def root (p : κ × κ) : sumZero κ :=
  ⟨rootVector p, by simp [mem_sumZero, rootVector_apply, Finset.sum_sub_distrib]⟩

@[simp]
theorem coe_root (p : κ × κ) : (root p : κ → ℝ) = rootVector p := rfl

theorem root_swap (p : κ × κ) : root p.swap = -root p := Subtype.ext (rootVector_swap p)

theorem root_ne_zero {p : κ × κ} (hp : p.1 ≠ p.2) : root p ≠ 0 := fun h => by
  have h1 := congrFun (congrArg Subtype.val h) p.1
  simp [rootVector_apply, hp.symm] at h1

variable (κ) in
/-- The set of the roots `e_a - e_b`, `a ≠ b`. -/
noncomputable def rootSet : Set (sumZero κ) := root '' {p | p.1 ≠ p.2}

instance : Finite (rootSet κ) := ((toFinite {p : κ × κ | p.1 ≠ p.2}).image root).to_subtype

theorem root_mem_rootSet {p : κ × κ} (hp : p.1 ≠ p.2) : root p ∈ rootSet κ := ⟨p, hp, rfl⟩

variable (κ) in
/-- The roots span the space of the vectors with coordinate sum zero. -/
theorem span_rootSet : Submodule.span ℝ (rootSet κ) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rcases isEmpty_or_nonempty κ with h | ⟨⟨a⟩⟩
  · rw [Subsingleton.elim x 0]
    exact zero_mem _
  have h1 : x = ∑ b, (x : κ → ℝ) b • root (b, a) := by
    refine Subtype.ext (funext fun i => ?_)
    have h2 : ∑ b, (x : κ → ℝ) b = 0 := x.2
    simp [Finset.sum_apply, rootVector_apply, mul_sub, Finset.sum_sub_distrib, h2]
  rw [h1]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hb : b = a
  · have h2 : root (b, a) = 0 := Subtype.ext (by simp [hb, rootVector])
    rw [h2, smul_zero]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (root_mem_rootSet hb))

variable (κ) in
/-- **The target complex**: the cellular chains, with coefficients in the field with two elements,
of the fan of the hyperplanes of `W_K` that are spanned by roots. -/
noncomputable def rootComplex : InvolutiveComplex :=
  arrangementComplex (coordForms (rootSet κ)) (hasTrivialKernel_coordForms (span_rootSet κ))

/-- There are no chains in the degrees greater than `K - 2`. -/
theorem subsingleton_rootComplex {j : ℕ} (hj : Fintype.card κ ≤ j + 1) :
    Subsingleton ((rootComplex κ).X j) := by
  refine subsingleton_arrangementComplex ?_
  rcases isEmpty_or_nonempty κ with h | h
  · rw [finrank_zero_of_subsingleton]
    exact j.zero_le
  · have := finrank_sumZero_lt (κ := κ)
    omega

/-- **The kernel and the image of `1 + U`** for the antipodal involution `U`, the analogue of Lemma
4.7 of arXiv:2607.19276. -/
theorem ker_one_add_inv_rootComplex (j : ℕ) : LinearMap.ker (1 + (rootComplex κ).inv j) =
    LinearMap.range (1 + (rootComplex κ).inv j) := ker_one_add_inv_arrangementComplex j

variable {j : ℕ}

/-- **The radial chain** of vectors `v_0, …, v_j` of `W_K`: the sum of the cones of dimension `j +
1` of the fan that are contained in the positive cone of the vectors, if they are linearly
independent, and zero otherwise. -/
noncomputable def radial (v : Fin (j + 1) → sumZero κ) : (rootComplex κ).X j :=
  radialChain (coordForms (rootSet κ)) v

theorem radial_of_not_linearIndependent {v : Fin (j + 1) → sumZero κ}
    (hv : ¬ LinearIndependent ℝ v) : radial v = 0 := radialChain_of_not_linearIndependent hv

/-- The radial chain of a family of roots is not zero if and only if the roots are linearly
independent. -/
theorem radial_ne_zero_iff {v : Fin (j + 1) → sumZero κ} (hv : ∀ i, v i ∈ rootSet κ) :
    radial v ≠ 0 ↔ LinearIndependent ℝ v := radialChain_ne_zero_iff (span_rootSet κ) hv

/-- Radial chains do not depend on the order of the vectors. -/
theorem radial_comp_perm (v : Fin (j + 1) → sumZero κ) (e : Equiv.Perm (Fin (j + 1))) :
    radial (v ∘ e) = radial v := radialChain_comp_perm v e

/-- **The antipode of a radial chain**: equation (7), Corollary 5.5 of arXiv:2607.19276. -/
theorem inv_radial (v : Fin (j + 1) → sumZero κ) :
    (rootComplex κ).inv j (radial v) = radial (-v) := funext fun σ => radialChain_neg v σ

/-- The radial chain of a single root has the augmentation `1`. -/
theorem aug_radial {v : Fin 1 → sumZero κ} (hv : v 0 ∈ rootSet κ) :
    (rootComplex κ).aug (radial v) = 1 := by
  refine sum_radialChain (span_rootSet κ) hv ?_
  obtain ⟨p, hp, h⟩ := hv
  exact h ▸ root_ne_zero hp

/-- **Cancellation of the radial chains of a dependent family of roots**: Lemma 5.4 of
arXiv:2607.19276, with `j + 1` in place of `j`. -/
theorem sum_radial_succAbove_eq_zero {v : Fin (j + 2) → sumZero κ} (hv : ∀ i, v i ∈ rootSet κ)
    (hd : ¬ LinearIndependent ℝ v) (h0 : 0 ∉ convexHull ℝ (range v)) :
    ∑ i : Fin (j + 2), radial (v ∘ i.succAbove) = 0 :=
  sum_radialChain_succAbove_eq_zero (span_rootSet κ) hv hd h0

/-- **The boundary of a radial chain**: equation (6), Corollary 5.5 of arXiv:2607.19276, with `j +
1` in place of `j`. If `0` is not in the convex hull of the roots `v_0, …, v_{j+1}`, then the
boundary of their radial chain is the sum of the radial chains of the families that are obtained by
leaving out one root. -/
theorem d_radial {v : Fin (j + 2) → sumZero κ} (hv : ∀ i, v i ∈ rootSet κ)
    (h0 : 0 ∉ convexHull ℝ (range v)) :
    (rootComplex κ).d j (radial v) = ∑ i : Fin (j + 2), radial (v ∘ i.succAbove) :=
  cellBoundary_radialChain (span_rootSet κ) hv h0

end TopComb.CubeColorings
