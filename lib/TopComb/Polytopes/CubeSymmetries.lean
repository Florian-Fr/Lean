module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# The symmetries of the cube in Euclidean space

The linear isometries of `ℝ^m` that map the cube `[-1, 1]^m` onto itself form a group. Its elements
are the signed permutations of the coordinates: products of a permutation of the coordinates and
of reflections in coordinate hyperplanes. Every vector is the image of a vector with
`w₀ ≥ w₁ ≥ ⋯ ≥ 0` under such a symmetry.

## Main definitions

* `TopComb.euclideanCube m`: the cube `[-1, 1]^m` in `EuclideanSpace ℝ (Fin m)`.
* `TopComb.cubeSymmetries m`: the group of the linear isometries that map the cube onto itself.
* `TopComb.signedPermutation σ ε`: the isometry `x ↦ (i ↦ ε i * x (σ⁻¹ i))`.

## Main results

* `TopComb.mem_cubeSymmetries_iff`: the symmetries of the cube are the signed permutations.
* `TopComb.exists_cubeSymmetry_antitone`: every vector is the image of a vector with
  nonincreasing nonnegative coordinates.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace TopComb

variable {m : ℕ}

/-- The cube `[-1, 1]^m` in the Euclidean space `ℝ^m`. -/
def euclideanCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, |x i| ≤ 1}

/-- The group of the linear isometries of `ℝ^m` that map the cube `[-1, 1]^m` onto itself. -/
def cubeSymmetries (m : ℕ) :
    Subgroup (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) where
  carrier := {g | g '' euclideanCube m = euclideanCube m}
  one_mem' := Set.image_id _
  mul_mem' {g h} hg hh := by
    change (g ∘ h) '' _ = _
    rw [Set.image_comp, hh, hg]
  inv_mem' {g} hg := by
    change g.symm '' _ = _
    conv_lhs => rw [← hg]
    rw [← Set.image_comp]
    simp

theorem mem_cubeSymmetries {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} :
    g ∈ cubeSymmetries m ↔ g '' euclideanCube m = euclideanCube m := Iff.rfl

/-- The signed permutation of the coordinates with the permutation `σ` and the signs `ε`. -/
noncomputable def signedPermutation (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if ε i = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

@[simp]
theorem signedPermutation_apply (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    signedPermutation σ ε x i = ((ε i : ℤ) : ℝ) * x (σ.symm i) := by
  rcases Int.units_eq_one_or (ε i) with h | h <;>
    simp [signedPermutation, h, Equiv.piCongrLeft']

theorem signedPermutation_symm (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ) :
    (signedPermutation σ ε).symm = signedPermutation σ.symm (ε ∘ σ) := by
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

private theorem image_signedPermutation_subset (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ) :
    signedPermutation σ ε '' euclideanCube m ⊆ euclideanCube m := by
  rintro _ ⟨x, hx, rfl⟩ i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simpa [h] using hx (σ.symm i)

theorem signedPermutation_mem_cubeSymmetries (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ) :
    signedPermutation σ ε ∈ cubeSymmetries m := by
  refine (image_signedPermutation_subset σ ε).antisymm fun x hx =>
    ⟨(signedPermutation σ ε).symm x, ?_, by simp⟩
  rw [signedPermutation_symm]
  exact image_signedPermutation_subset _ _ ⟨x, hx, rfl⟩

/-- A vector `a` of Euclidean norm `1` with `∑ |a i| ≤ 1` is a signed unit vector. -/
private theorem exists_eq_single {a : EuclideanSpace ℝ (Fin m)} (h2 : ‖a‖ = 1)
    (h1 : ∑ i, |a i| ≤ 1) : ∃ (j : Fin m) (ε : ℤˣ), a = EuclideanSpace.single j ((ε : ℤ) : ℝ) := by
  have h3 : ∑ i, |a i| ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq a
    simpa [h2] using this.symm
  have hle (i) : |a i| ≤ 1 :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)).trans h1
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ |a i| * (1 - |a i|) := fun i _ =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.2 (hle i))
  have h4 : ∑ i, |a i| * (1 - |a i|) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    have : ∑ i, |a i| * (1 - |a i|) = ∑ i, |a i| - ∑ i, |a i| ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h3]
    linarith
  have h5 (i) : |a i| = 0 ∨ |a i| = 1 := by
    rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h4 i (Finset.mem_univ i)) with
      h | h
    · exact .inl h
    · exact .inr (by linarith)
  obtain ⟨j, hj⟩ : ∃ j, |a j| = 1 := by
    by_contra! h
    have : ∑ i, |a i| ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [(h5 i).resolve_right (h i)]
    linarith
  have h6 (i) (hi : i ≠ j) : a i = 0 := by
    refine abs_eq_zero.1 ((h5 i).resolve_right fun h => ?_)
    have h7 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      fun k _ _ => abs_nonneg (a k)
    rw [Finset.sum_pair hi, h, hj] at h7
    linarith
  have key (ε : ℤˣ) (h : a j = ((ε : ℤ) : ℝ)) : a = EuclideanSpace.single j ((ε : ℤ) : ℝ) := by
    ext i
    by_cases hi : i = j
    · subst hi
      simpa using h
    · simp [hi, h6 i hi]
  rcases (abs_eq zero_le_one).1 hj with h | h
  · exact ⟨j, 1, key 1 (by simpa using h)⟩
  · exact ⟨j, -1, key (-1) (by simpa using h)⟩

/-- **The symmetries of the cube** are the signed permutations of the coordinates. -/
theorem mem_cubeSymmetries_iff {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} :
    g ∈ cubeSymmetries m ↔ ∃ (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ),
      g = signedPermutation σ ε := by
  constructor
  · intro hg
    have h1 (i : Fin m) : ∃ (j : Fin m) (ε : ℤˣ),
        g (EuclideanSpace.single i 1) = EuclideanSpace.single j ((ε : ℤ) : ℝ) := by
      refine exists_eq_single (by simp) ?_
      set a := g (EuclideanSpace.single i 1)
      let s : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j => (SignType.sign (a j) : ℝ)
      have hs : s ∈ euclideanCube m := fun j => by
        rcases lt_trichotomy (a j) 0 with h | h | h <;> simp [s, h]
      obtain ⟨y, hy, hys⟩ : s ∈ g '' euclideanCube m := by rwa [mem_cubeSymmetries.1 hg]
      have h2 : ⟪a, s⟫ = ∑ j, |a j| := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, s]
        exact Finset.sum_congr rfl fun j _ => sign_mul_self (a j)
      rw [← h2, ← hys, LinearIsometryEquiv.inner_map_map]
      simpa [EuclideanSpace.inner_single_left] using (le_abs_self _).trans (hy i)
    choose f ε hf using h1
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      have h2 : ⟪g (EuclideanSpace.single i 1), g (EuclideanSpace.single j 1)⟫ = 0 := by
        rw [LinearIsometryEquiv.inner_map_map]
        simp [EuclideanSpace.inner_single_left, hne]
      rw [hf, hf, hij] at h2
      rcases Int.units_eq_one_or (ε i) with h | h <;> rcases Int.units_eq_one_or (ε j) with h' | h'
        <;> simp [EuclideanSpace.inner_single_left, h, h'] at h2
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    refine ⟨σ, ε ∘ σ.symm, ?_⟩
    have h3 : g.toLinearEquiv.toLinearMap =
        (signedPermutation σ (ε ∘ σ.symm)).toLinearEquiv.toLinearMap := by
      refine (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun i => ?_
      ext j
      have h4 : g (EuclideanSpace.single i 1) j = signedPermutation σ (ε ∘ σ.symm)
          (EuclideanSpace.single i 1) j := by
        rw [hf, signedPermutation_apply]
        by_cases hj : j = f i
        · subst hj
          have : σ.symm (f i) = i := by rw [Equiv.symm_apply_eq]; rfl
          simp [this]
        · have : σ.symm j ≠ i := by rw [Ne, Equiv.symm_apply_eq]; exact hj
          simp [this, hj]
      simpa using h4
    exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun h3 x
  · rintro ⟨σ, ε, rfl⟩
    exact signedPermutation_mem_cubeSymmetries σ ε

/-- Every vector is the image of a vector with nonincreasing nonnegative coordinates under a
symmetry of the cube. -/
theorem exists_cubeSymmetry_antitone (x : EuclideanSpace ℝ (Fin m)) :
    ∃ g ∈ cubeSymmetries m, ∃ w : EuclideanSpace ℝ (Fin m),
      Antitone w ∧ (∀ i, 0 ≤ w i) ∧ g w = x := by
  let σ := Tuple.sortDesc fun i => |x i|
  refine ⟨signedPermutation σ fun i => if 0 ≤ x i then 1 else -1,
    signedPermutation_mem_cubeSymmetries _ _, WithLp.toLp 2 fun i => |x (σ i)|,
    Tuple.antitone_sortDesc fun i => |x i|, fun i => abs_nonneg _, ?_⟩
  ext i
  rw [signedPermutation_apply]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

end TopComb
