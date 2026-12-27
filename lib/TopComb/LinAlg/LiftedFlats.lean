module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Affine subspaces, linear subspaces of one dimension more, and equations

A vector space `E` is identified with the affine hyperplane `E × {1}` of `E × K`.

* `TopComb.linearIndependent_prod_one_iff`: the points `a i` are affinely independent if and only if
  the vectors `(a i, 1)` are linearly independent.
* `TopComb.liftedSpan A`: the linear hull of `A × {1}` for an affine subspace `A` of `E`, and
  `TopComb.affineSlice W = {x | (x, 1) ∈ W}` for a linear subspace `W` of `E × K`.
* `TopComb.affineSubspaceOrderIso`: **these maps are inverse bijections between the nonempty affine
  subspaces of `E` and the linear subspaces of `E × K` that are not contained in `E × {0}`**, and
  they preserve inclusions. The dimension grows by one
  (`TopComb.finrank_liftedSpan`, `TopComb.finrank_affineSlice_direction_add_one`).

An affine subspace of `K^d` can be given by equations or by parameters.

* `TopComb.exists_solutionSubspace_eq`: a nonempty affine subspace of dimension `d - m` is the set
  of solutions of a system `M x = b` of `m` equations of rank `m`, and conversely
  (`TopComb.finrank_direction_solutionSubspace_add_rank`).
* `TopComb.finrank_direction_parametricSubspace`: the image of `y ↦ B y + c` is an affine subspace
  of dimension `rank B`; every nonempty affine subspace of dimension `k` has this form with
  `y ∈ K^k` (`TopComb.exists_parametricSubspace_eq`).

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 1.1.
-/

@[expose] public section

noncomputable section

open Module Set

namespace TopComb

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

/-! ### Lifting to one dimension more -/

/-- **Affine independence by lifting**: points `a i` are affinely independent if and only if the
vectors `(a i, 1)` are linearly independent. -/
theorem linearIndependent_prod_one_iff {a : ι → E} :
    LinearIndependent K (fun i => (a i, (1 : K))) ↔ AffineIndependent K a := by
  rw [affineIndependent_iff, linearIndependent_iff']
  refine forall₂_congr fun s w => ?_
  have : ∑ i ∈ s, w i • (a i, (1 : K)) = 0 ↔ ∑ i ∈ s, w i = 0 ∧ ∑ i ∈ s, w i • a i = 0 := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, and_comm]
  rw [this, and_imp]

/-- The linear hull of `A × {1}`, where `A` is an affine subspace. -/
def liftedSpan (A : AffineSubspace K E) : Submodule K (E × K) :=
  Submodule.span K ((fun x => (x, 1)) '' (A : Set E))

/-- The affine subspace of the points `x` such that `(x, 1)` belongs to the linear subspace `W`. -/
def affineSlice (W : Submodule K (E × K)) : AffineSubspace K E :=
  W.toAffineSubspace.comap ((AffineMap.id K E).prod (AffineMap.const K E 1))

@[simp]
theorem mem_affineSlice {W : Submodule K (E × K)} {x : E} :
    x ∈ affineSlice W ↔ (x, (1 : K)) ∈ W := by
  simp [affineSlice, AffineSubspace.mem_comap]

/-- The vectors of the linear hull of `A × {1}`, where `p ∈ A`: a vector `(v, t)` belongs to it if
and only if `v - t p` is a direction of `A`. -/
theorem mem_liftedSpan_iff {A : AffineSubspace K E} {p : E} (hp : p ∈ A) {w : E × K} :
    w ∈ liftedSpan A ↔ w.1 - w.2 • p ∈ A.direction := by
  have hd : ∀ v ∈ A.direction, (v, (0 : K)) ∈ liftedSpan A := fun v hv => by
    have h1 : (v + p, (1 : K)) ∈ liftedSpan A :=
      Submodule.subset_span ⟨v + p, AffineSubspace.vadd_mem_of_mem_direction hv hp, rfl⟩
    have h2 : (p, (1 : K)) ∈ liftedSpan A := Submodule.subset_span ⟨p, hp, rfl⟩
    simpa using sub_mem h1 h2
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, hx, rfl⟩ := h
      simpa using AffineSubspace.vsub_mem_direction hx hp
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
    | smul c x _ hx =>
      convert A.direction.smul_mem c hx using 1
      simp [smul_sub, mul_smul]
  · intro h
    have h2 : w.2 • (p, (1 : K)) ∈ liftedSpan A :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    convert add_mem (hd _ h) h2 using 1
    ext <;> simp

@[simp]
theorem liftedSpan_bot : liftedSpan (⊥ : AffineSubspace K E) = ⊥ := by simp [liftedSpan]

theorem liftedSpan_mono {A B : AffineSubspace K E} (h : A ≤ B) : liftedSpan A ≤ liftedSpan B :=
  Submodule.span_mono (image_mono h)

theorem affineSlice_mono {W W' : Submodule K (E × K)} (h : W ≤ W') :
    affineSlice W ≤ affineSlice W' := fun x hx => by
  rw [mem_affineSlice] at hx ⊢
  exact h hx

/-- The affine subspace `A` is recovered from the linear hull of `A × {1}`. -/
@[simp]
theorem affineSlice_liftedSpan (A : AffineSubspace K E) : affineSlice (liftedSpan A) = A := by
  ext x
  rw [mem_affineSlice]
  refine ⟨fun hx => ?_, fun hx => Submodule.subset_span ⟨x, hx, rfl⟩⟩
  rcases A.eq_bot_or_nonempty with rfl | ⟨p, hp⟩
  · simp at hx
  · have h := (mem_liftedSpan_iff hp).1 hx
    simpa using AffineSubspace.vadd_mem_of_mem_direction h hp

/-- The slice of a linear subspace that is not contained in `E × {0}` is not empty. -/
theorem affineSlice_nonempty_iff {W : Submodule K (E × K)} :
    (affineSlice W : Set E).Nonempty ↔ ∃ w ∈ W, w.2 ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, mem_affineSlice.1 hx, one_ne_zero⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨w.2⁻¹ • w.1, mem_affineSlice.2 ?_⟩
    convert W.smul_mem w.2⁻¹ hw using 1
    ext <;> simp [h]

/-- A linear subspace that is not contained in `E × {0}` is recovered from its slice. -/
theorem liftedSpan_affineSlice {W : Submodule K (E × K)} (hW : ∃ w ∈ W, w.2 ≠ 0) :
    liftedSpan (affineSlice W) = W := by
  obtain ⟨p, hp⟩ := affineSlice_nonempty_iff.2 hW
  have hp' := mem_affineSlice.1 hp
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_affineSlice.1 hx
  · rw [mem_liftedSpan_iff hp]
    have h : (w.1 - w.2 • p) +ᵥ p ∈ affineSlice W := by
      rw [mem_affineSlice, vadd_eq_add]
      convert add_mem (sub_mem hw (W.smul_mem w.2 hp')) hp' using 1
      ext <;> simp
    exact (AffineSubspace.vadd_mem_iff_mem_direction _ hp).1 h

variable (K E) in
/-- **Affine subspaces as slices of linear subspaces.** The nonempty affine subspaces of `E`
correspond to the linear subspaces of `E × K` that are not contained in `E × {0}`. The bijection
preserves inclusions. -/
def affineSubspaceOrderIso :
    {A : AffineSubspace K E // (A : Set E).Nonempty} ≃o
      {W : Submodule K (E × K) // ¬ W ≤ LinearMap.ker (LinearMap.snd K E K)} where
  toFun A := ⟨liftedSpan A, fun h => by
    obtain ⟨x, hx⟩ := A.2
    simpa using h (Submodule.subset_span ⟨x, hx, rfl⟩)⟩
  invFun W := ⟨affineSlice W, affineSlice_nonempty_iff.2 (by
    simpa [IsConcreteLE.le_iff] using W.2)⟩
  left_inv A := Subtype.ext (affineSlice_liftedSpan A.1)
  right_inv W := Subtype.ext (liftedSpan_affineSlice (by simpa [IsConcreteLE.le_iff] using W.2))
  map_rel_iff' {A B} := by
    refine ⟨fun h => ?_, liftedSpan_mono⟩
    have := affineSlice_mono h
    simpa using this

@[simp]
theorem coe_affineSubspaceOrderIso (A : {A : AffineSubspace K E // (A : Set E).Nonempty}) :
    (affineSubspaceOrderIso K E A : Submodule K (E × K)) = liftedSpan (A : AffineSubspace K E) :=
  rfl

@[simp]
theorem coe_affineSubspaceOrderIso_symm
    (W : {W : Submodule K (E × K) // ¬ W ≤ LinearMap.ker (LinearMap.snd K E K)}) :
    ((affineSubspaceOrderIso K E).symm W : AffineSubspace K E) =
      affineSlice (W : Submodule K (E × K)) :=
  rfl

/-- The linear hull of `A × {1}` has one dimension more than the nonempty affine subspace `A`. -/
theorem finrank_liftedSpan [FiniteDimensional K E] {A : AffineSubspace K E}
    (hA : (A : Set E).Nonempty) : finrank K (liftedSpan A) = finrank K A.direction + 1 := by
  obtain ⟨p, hp⟩ := hA
  let e : liftedSpan A ≃ₗ[K] A.direction × K :=
    { toFun := fun w => (⟨w.1.1 - w.1.2 • p, (mem_liftedSpan_iff hp).1 w.2⟩, w.1.2)
      invFun := fun v => ⟨(v.1 + v.2 • p, v.2), (mem_liftedSpan_iff hp).2 (by simp)⟩
      map_add' := fun x y => by
        ext <;> simp [add_smul]
        abel
      map_smul' := fun c x => by ext <;> simp [smul_sub, mul_smul]
      left_inv := fun w => by ext <;> simp
      right_inv := fun v => by ext <;> simp }
  rw [e.finrank_eq, finrank_prod, finrank_self]

/-- The slice of a linear subspace that is not contained in `E × {0}` has one dimension less. -/
theorem finrank_affineSlice_direction_add_one [FiniteDimensional K E] {W : Submodule K (E × K)}
    (hW : ∃ w ∈ W, w.2 ≠ 0) : finrank K (affineSlice W).direction + 1 = finrank K W := by
  rw [← finrank_liftedSpan (affineSlice_nonempty_iff.2 hW), liftedSpan_affineSlice hW]

/-! ### Equations and parameters -/

section Matrix

variable {d m k : ℕ}

/-- The set of solutions of `M x = b` as an affine subspace. -/
def solutionSubspace (M : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    AffineSubspace K (Fin d → K) :=
  (AffineSubspace.mk' b (⊥ : Submodule K (Fin m → K))).comap M.mulVecLin.toAffineMap

@[simp]
theorem mem_solutionSubspace {M : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {x : Fin d → K} :
    x ∈ solutionSubspace M b ↔ M.mulVec x = b := by
  simp [solutionSubspace, AffineSubspace.mem_comap, AffineSubspace.mem_mk', sub_eq_zero]

/-- The solutions of a solvable system `M x = b` form an affine subspace of dimension
`d - rank M`. -/
theorem finrank_direction_solutionSubspace_add_rank {M : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    (h : (solutionSubspace M b : Set (Fin d → K)).Nonempty) :
    finrank K (solutionSubspace M b).direction + M.rank = d := by
  obtain ⟨p, hp⟩ := h
  have hker : (solutionSubspace M b).direction = LinearMap.ker M.mulVecLin := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp, mem_solutionSubspace, vadd_eq_add,
      Matrix.mulVec_add, mem_solutionSubspace.1 hp, add_eq_right, LinearMap.mem_ker,
      Matrix.mulVecLin_apply]
  rw [hker, add_comm, Matrix.rank, LinearMap.finrank_range_add_finrank_ker, finrank_fin_fun]

/-- **Affine subspaces by equations**: a nonempty affine subspace of `K^d` of dimension `d - m` is
the set of solutions of a system of `m` linear equations of rank `m`; in other words, it is an
intersection of `m` hyperplanes. -/
theorem exists_solutionSubspace_eq {A : AffineSubspace K (Fin d → K)}
    (hA : (A : Set (Fin d → K)).Nonempty) (hm : finrank K A.direction + m = d) :
    ∃ (M : Matrix (Fin m) (Fin d) K) (b : Fin m → K), M.rank = m ∧ solutionSubspace M b = A := by
  obtain ⟨p, hp⟩ := hA
  have hq : finrank K ((Fin d → K) ⧸ A.direction) = finrank K (Fin m → K) := by
    have := A.direction.finrank_quotient_add_finrank
    rw [finrank_fin_fun] at this ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hq
  let f : (Fin d → K) →ₗ[K] (Fin m → K) := e.toLinearMap ∘ₗ A.direction.mkQ
  have hM : (LinearMap.toMatrix' f).mulVecLin = f := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨LinearMap.toMatrix' f, f p, ?_, ?_⟩
  · have hf : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_comp_of_range_eq_top _ A.direction.range_mkQ, e.range]
    rw [Matrix.rank, hM, hf, finrank_top, finrank_fin_fun]
  · ext x
    rw [mem_solutionSubspace, ← Matrix.mulVecLin_apply, hM, ← sub_eq_zero, ← map_sub]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ e.injective,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hp]
    simp

/-- The image of the map `y ↦ B y + c` as an affine subspace. -/
def parametricSubspace (B : Matrix (Fin d) (Fin k) K) (c : Fin d → K) :
    AffineSubspace K (Fin d → K) :=
  AffineSubspace.mk' c (LinearMap.range B.mulVecLin)

/-- The affine subspace `parametricSubspace B c` is the image of the map `y ↦ B y + c`. -/
theorem coe_parametricSubspace (B : Matrix (Fin d) (Fin k) K) (c : Fin d → K) :
    (parametricSubspace B c : Set (Fin d → K)) = range fun y => B.mulVec y + c := by
  ext x
  simp [parametricSubspace, AffineSubspace.mem_mk', eq_sub_iff_add_eq]

/-- **The image of the affine map `y ↦ B y + c` has the dimension `rank B`.** -/
theorem finrank_direction_parametricSubspace (B : Matrix (Fin d) (Fin k) K) (c : Fin d → K) :
    finrank K (parametricSubspace B c).direction = B.rank := by
  rw [parametricSubspace, AffineSubspace.direction_mk', Matrix.rank]

/-- **Affine subspaces by parameters**: every nonempty affine subspace of `K^d` of dimension `k` is
the image of an injective affine map `K^k → K^d`. -/
theorem exists_parametricSubspace_eq {A : AffineSubspace K (Fin d → K)}
    (hA : (A : Set (Fin d → K)).Nonempty) (hk : finrank K A.direction = k) :
    ∃ (B : Matrix (Fin d) (Fin k) K) (c : Fin d → K), B.rank = k ∧ parametricSubspace B c = A := by
  obtain ⟨p, hp⟩ := hA
  let e : (Fin k → K) ≃ₗ[K] A.direction :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun, hk])
  let f : (Fin k → K) →ₗ[K] (Fin d → K) := A.direction.subtype ∘ₗ e.toLinearMap
  have hB : (LinearMap.toMatrix' f).mulVecLin = f := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hr : LinearMap.range f = A.direction := by
    rw [LinearMap.range_comp_of_range_eq_top _ e.range, Submodule.range_subtype]
  refine ⟨LinearMap.toMatrix' f, p, ?_, ?_⟩
  · rw [Matrix.rank, hB, hr, hk]
  · rw [parametricSubspace, hB, hr, AffineSubspace.mk'_eq hp]

end Matrix

end TopComb
