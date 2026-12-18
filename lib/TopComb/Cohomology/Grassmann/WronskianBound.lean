module

public import TopComb.Cohomology.Grassmann.ExactHeight
import TauCeti.LinearAlgebra.Matrix.Determinant.PluckerRelation

public section

/-!
# The dimension bound for orientation height

Group the signed Plücker coordinates of an oriented plane by the sum of their column
indices. These are the same groups as in the coefficients of a Wronskian. We can omit
the Vandermonde factors because the group of least weight containing a nonzero minor
has exactly one such minor, by the Plücker exchange identity.

After shifting the weights by the sum of the first `r` indices, this yields an odd map
to the sphere of dimension `r * (n - r)`.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti Set Set.powersetCard Finset

namespace MinorWeight

variable {k n : ℕ}

private def weight (s : powersetCard (Fin n) k) : ℕ := ∑ i ∈ s.val, i.val

private theorem weight_eq (s : powersetCard (Fin n) k) :
    weight s = ∑ i, (ofFinEmbEquiv.symm s i).val := by
  have he : s.val = Finset.univ.map (ofFinEmbEquiv.symm s).toEmbedding := by
    rw [← val_ofFinEmb, ← ofFinEmbEquiv_apply, Equiv.apply_symm_apply]
  rw [weight, he, sum_map]
  rfl

private theorem le_of_strictMono {f : Fin k → Fin n} (hf : StrictMono f) (i : Fin k) :
    i.val ≤ (f i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi := hf (Fin.castSucc_lt_succ (i := i))
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hi)

private theorem weight_bounds (s : powersetCard (Fin n) k) :
    (∑ i : Fin k, i.val) ≤ weight s ∧
    weight s ≤ (∑ i : Fin k, i.val) + k * (n - k) := by
  rw [weight_eq]
  let e := ofFinEmbEquiv.symm s
  refine ⟨sum_le_sum fun i _ => le_of_strictMono e.strictMono i, ?_⟩
  have hr : StrictMono (fun i : Fin k => (e i.rev).rev) :=
    fun _ _ hij => Fin.rev_lt_rev.mpr (e.strictMono (Fin.rev_lt_rev.mpr hij))
  calc
    _ ≤ ∑ i : Fin k, (i.val + (n - k)) := by
      apply sum_le_sum
      intro i _
      have h := le_of_strictMono hr i.rev
      simp only [Fin.rev_rev, Fin.val_rev] at h
      change (e i).val ≤ _
      omega
    _ = _ := by simp [sum_add_distrib]

private theorem weight_update {f : Fin k → Fin n} {i : Fin k} {b : Fin n}
    (hle : (∑ a, (f a).val) ≤ ∑ a, (Function.update f i b a).val) : f i ≤ b := by
  change (∑ a, (Fin.val ∘ f) a) ≤ ∑ a, (Fin.val ∘ Function.update f i b) a at hle
  rw [Function.comp_update, sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase,
    ← add_sum_erase _ _ (mem_univ i)] at hle
  exact Nat.le_of_add_le_add_right hle

private theorem update_le {x : Fin k → Fin n → ℝ} {s : powersetCard (Fin n) k}
    (hmin : ∀ t, plucker x t ≠ 0 → weight s ≤ weight t) (i : Fin k) (b : Fin n)
    (hd : ((Matrix.of x).transpose.submatrix
      (Function.update (ofFinEmbEquiv.symm s) i b) id).det ≠ 0) :
    ofFinEmbEquiv.symm s i ≤ b := by
  let f := Function.update (ofFinEmbEquiv.symm s) i b
  have hinj : Function.Injective f := by
    intro a c he
    by_contra hne
    exact hd (Matrix.det_zero_of_row_eq hne (by
      ext j
      change x j (f a) = x j (f c)
      rw [he]))
  let e : Fin k ↪ Fin n := ⟨f, hinj⟩
  have h : plucker x (ofFinEmb k (Fin n) e) ≠ 0 := by
    obtain ⟨σ, hσ⟩ := Matrix.exists_det_submatrix_eq_sign_mul_plucker (Matrix.of x) e
    intro hz
    apply hd
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    change ((Matrix.of x).submatrix id e).det = 0
    rw [hσ, Matrix.row_of, hz, mul_zero]
  have hw := hmin _ h
  rw [weight_eq s, weight, val_ofFinEmb, sum_map] at hw
  exact weight_update hw

private theorem min_unique {x : Fin k → Fin n → ℝ} {s t : powersetCard (Fin n) k}
    (hmin : ∀ u, plucker x u ≠ 0 → weight s ≤ weight u)
    (hs : plucker x s ≠ 0) (ht : plucker x t ≠ 0) (he : weight t = weight s) : s = t := by
  have hmin' : ∀ u, plucker x u ≠ 0 → weight t ≤ weight u := by rw [he]; exact hmin
  let A := (Matrix.of x).transpose
  have hdet (u : powersetCard (Fin n) k) :
      (A.submatrix (ofFinEmbEquiv.symm u) id).det = plucker x u := by
    rw [← Matrix.det_transpose, plucker_apply]
    rfl
  apply Subtype.ext
  refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq (t.property.trans s.property.symm))
  intro a ha
  obtain ⟨i, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr (mem_coe_iff.mp ha)
  have hx := mul_ne_zero hs ht
  rw [← hdet, ← hdet, Matrix.det_submatrix_mul_det_submatrix_eq_sum _ _ _ _ i] at hx
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hx
  have h₁ := update_le hmin i (ofFinEmbEquiv.symm t j) (left_ne_zero_of_mul hj)
  have h₂ := update_le hmin' j (ofFinEmbEquiv.symm s i) (right_ne_zero_of_mul hj)
  exact mem_coe_iff.mpr ((mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp
    ⟨j, le_antisymm h₂ h₁⟩)

private def level (s : powersetCard (Fin n) k) : Fin (k * (n - k) + 1) :=
  ⟨weight s - ∑ i : Fin k, i.val, by have := (weight_bounds s).2; omega⟩

private theorem level_eq {s t : powersetCard (Fin n) k} (h : level t = level s) :
    weight t = weight s := by
  have h' := congrArg Fin.val h
  simp only [level] at h'
  have hs := (weight_bounds s).1
  have ht := (weight_bounds t).1
  omega

private theorem exists_level (x : Fin k → Fin n → ℝ) (hx : plucker x ≠ 0) :
    ∃ i : Fin (k * (n - k) + 1), ∑ s with level s = i, plucker x s ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun s => plucker x s ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hx
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  obtain ⟨s, hs, hmin⟩ := exists_min_image S weight hS
  have hs' : plucker x s ≠ 0 := (mem_filter.mp hs).2
  refine ⟨level s, ?_⟩
  rw [sum_eq_single s]
  · exact hs'
  · intro t ht hne
    by_contra ht'
    exact hne (min_unique (fun u hu => hmin u (mem_filter.mpr ⟨mem_univ _, hu⟩))
      hs' ht' (level_eq (mem_filter.mp ht).2)).symm
  · simp

end MinorWeight

open MinorWeight

/-- Summing signed maximal minors of equal weight gives an odd map to a sphere
of the same dimension as the Grassmannian. -/
theorem grassmann_orientation_indexLE_dim (r : ℕ+) (n : ℕ) :
    IndexLE (VectorBundleOrientationCover.deck : finiteOrientedGrassmannian r n ≃ₜ _)
      (r.val * (n - r.val)) := by
  classical
  refine indexLE_of_coordinates
    (fun i p => ∑ s with level s = i, orientedPlucker r n p s)
    (fun _ => continuous_finsetSum _ fun _ _ =>
      (continuous_apply _).comp (orientedPlucker r n).continuous)
    (fun i p => ?_) (fun p => ?_)
  · simp only [orientedPlucker_deck, Pi.neg_apply, Finset.sum_neg_distrib]
  · have hp := orientedPlucker_ne_zero p
    obtain ⟨f, rfl⟩ :=
      finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame p
    rw [orientedPlucker_orientedFrameSpan] at hp
    simp only [orientedPlucker_orientedFrameSpan]
    exact exists_level f.val hp

/-- The height of the tautological orientation class is at most the dimension
of the real Grassmannian. -/
theorem grassmann_orientation_ht_le_dim (r : ℕ+) (n : ℕ) :
    letI := grassmannOrientationSigns r n
    Z2.ht (finiteOrientedGrassmannian r n) ≤ ((r.val * (n - r.val) : ℕ) : WithBot ℕ∞) := by
  let := grassmannOrientationSigns r n
  let hp := grassmann_orientation_principal r n
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian r n) := ⟨hp.continuous_const_smul⟩
  let := hp.isCancelSMul
  exact Z2.ht_le_iff.mpr ((Z2.indexLE_ofInvolution_iff
    VectorBundleOrientationCover.deck_deck).mpr (grassmann_orientation_indexLE_dim r n)).heightLE

end TopComb.Geometry
