module

public import TopComb.Arrangement.Zaslavsky.GeneralPosition
public import TopComb.Convex.CoordinateDuality

/-!
# Points in general position and simple arrangements

Let `p i` be points of `E × ℝ`, `dim E = n`. Their dual hyperplanes are in general position if any
at most `n + 1` of the projections of the points to `E` are affinely independent and any `n + 2` of
the points are affinely independent.

* `TopComb.isGeneralPosition_heightForm`: this statement, for the affine forms `heightForm (p i)`
  that define the dual hyperplanes.
* `TopComb.linearIndependent_heightForm_iff`: points are affinely independent if and only if the
  affine forms of their dual hyperplanes are linearly independent.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.1.
-/

@[expose] public section

open Module Set RealInnerProductSpace

namespace TopComb

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem linear_heightForm_apply (p v : E × ℝ) : (heightForm p).linear v = v.2 - ⟪p.1, v.1⟫ := by
  have h := (heightForm p).map_vadd 0 v
  rw [vadd_eq_add, add_zero, vadd_eq_add, heightForm_apply, heightForm_apply] at h
  simp only [heightOver, Prod.snd_zero, Prod.fst_zero, inner_zero_right] at h
  linarith

/-- A linear dependence of the affine forms `heightForm (p i)` is an affine dependence of the
points. -/
theorem sum_smul_heightForm_eq_zero_iff {s : Finset ι} {c : ι → ℝ} {p : ι → E × ℝ} :
    ∑ i ∈ s, c i • heightForm (p i) = 0 ↔ ∑ i ∈ s, c i = 0 ∧ ∑ i ∈ s, c i • p i = 0 := by
  have key : ∀ q, (∑ i ∈ s, c i • heightForm (p i)) q =
      (∑ i ∈ s, c i) * q.2 + (∑ i ∈ s, c i • p i).2 - ⟪(∑ i ∈ s, c i • p i).1, q.1⟫ := by
    intro q
    have h1 : (∑ i ∈ s, c i • heightForm (p i)) q = ∑ i ∈ s, c i * heightOver (p i) q := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih, ← heightForm_apply]
        rfl
    rw [h1, Prod.fst_sum, Prod.snd_sum, sum_inner, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [heightOver, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
    ring
  constructor
  · intro h
    have h1 : ∀ q : E × ℝ, (∑ i ∈ s, c i) * q.2 + (∑ i ∈ s, c i • p i).2 -
        ⟪(∑ i ∈ s, c i • p i).1, q.1⟫ = 0 := fun q => by rw [← key, h]; rfl
    have h2 : (∑ i ∈ s, c i • p i).2 = 0 := by simpa using h1 0
    have h3 : ∑ i ∈ s, c i = 0 := by simpa [h2] using h1 (0, 1)
    have h4 : (∑ i ∈ s, c i • p i).1 = 0 := by
      have := h1 ((∑ i ∈ s, c i • p i).1, 0)
      rw [h2, mul_zero, zero_add, zero_sub, neg_eq_zero] at this
      exact inner_self_eq_zero.1 this
    exact ⟨h3, Prod.ext h4 h2⟩
  · rintro ⟨h1, h2⟩
    ext q
    rw [key, h1, h2]
    simp

/-- **Points of `E × ℝ` are affinely independent if and only if the affine forms of the dual
hyperplanes are linearly independent.** -/
theorem linearIndependent_heightForm_iff {p : ι → E × ℝ} :
    LinearIndependent ℝ (fun i => heightForm (p i)) ↔ AffineIndependent ℝ p := by
  rw [affineIndependent_iff, linearIndependent_iff']
  simp only [sum_smul_heightForm_eq_zero_iff, and_imp]

variable [FiniteDimensional ℝ E]

/-- **The dual arrangement of points in general position is simple.** Let any at most `dim E + 1` of
the projections of the points `p i` to `E` be affinely independent, and let any `dim E + 2` of the
points be affinely independent. Then the dual hyperplanes are in general position. -/
theorem isGeneralPosition_heightForm {p : ι → E × ℝ}
    (h1 : ∀ t : Finset ι, t.card ≤ finrank ℝ E + 1 → AffineIndependent ℝ fun i : t => (p i).1)
    (h2 : ∀ t : Finset ι, t.card = finrank ℝ E + 2 → AffineIndependent ℝ fun i : t => p i) :
    AffineArrangement.IsGeneralPosition fun i => heightForm (p i) := by
  classical
  intro t
  rw [finrank_prod, finrank_self]
  constructor
  · intro ht
    let e : E × ℝ →ₗ[ℝ] t → ℝ := LinearMap.pi fun i => (heightForm (p i)).linear
    have hsurj : Function.Surjective e := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      have h3 : ∀ y : t → ℝ, f y = ∑ i, f (Pi.single i 1) * y i := fun y => by
        rw [LinearMap.pi_apply_eq_sum_univ f y]
        exact Finset.sum_congr rfl fun i _ => by
          rw [smul_eq_mul, mul_comm]
          congr 2
          ext j
          simp [Pi.single_apply, eq_comm]
      have h4 : ∀ v : E × ℝ, ∑ i, f (Pi.single i 1) * (v.2 - ⟪(p i).1, v.1⟫) = 0 := fun v => by
        have h5 : f (e v) = 0 := hle ⟨v, rfl⟩
        rw [h3] at h5
        rw [← h5]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← linear_heightForm_apply]
        rfl
      have h5 : ∑ i, f (Pi.single i 1) = 0 := by simpa using h4 (0, 1)
      have h6 : ∑ i : t, f (Pi.single i 1) • (p i).1 = 0 := by
        refine ext_inner_right ℝ fun x => ?_
        have h7 := h4 (x, 0)
        rw [sum_inner, inner_zero_left]
        simp only [zero_sub, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h7
        simpa only [real_inner_smul_left] using h7
      have h7 := affineIndependent_iff.1 (h1 t ht) Finset.univ _ h5 h6
      refine hf (LinearMap.ext fun y => ?_)
      rw [h3, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun i hi => by rw [h7 i hi, zero_mul]
    obtain ⟨x, hx⟩ := hsurj fun i => -(p i).2
    have hx' : x ∈ AffineArrangement.flat (fun i => heightForm (p i)) ⊤ t := by
      refine AffineArrangement.mem_flat.2 ⟨AffineSubspace.mem_top ℝ _ x, fun i hi => ?_⟩
      have h : (heightForm (p i)).linear x = -(p i).2 := congrFun hx ⟨i, hi⟩
      rw [linear_heightForm_apply] at h
      rw [heightForm_apply, heightOver]
      linarith
    refine ⟨⟨x, hx'⟩, ?_⟩
    have h : (AffineArrangement.flat (fun i => heightForm (p i)) ⊤ t).direction =
        LinearMap.ker e := by
      ext v
      rw [AffineArrangement.mem_direction_flat hx', LinearMap.mem_ker, funext_iff]
      simp [e]
    have h3 := e.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_coe, finrank_prod, finrank_self] at h3
    rw [h]
    omega
  · rintro ht ⟨x, hx⟩
    obtain ⟨s, hst, hs⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt ht)
    have h3 := h2 s hs
    -- the points of `s` lie on the dual hyperplane of `x`, which has dimension `dim E`
    have h4 : affineSpan ℝ (range fun i : s => p i) ≤ graphDual x := by
      refine affineSpan_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h5 := (AffineArrangement.mem_flat.1 hx).2 i (hst i.2)
      rw [heightForm_apply] at h5
      exact mem_graphDual_comm.1 (mem_graphDual_iff_heightOver.2 h5)
    have h5 := Submodule.finrank_mono (AffineSubspace.direction_le h4)
    rw [direction_affineSpan, h3.finrank_vectorSpan (n := finrank ℝ E + 1)
      (by rw [Fintype.card_coe, hs]), finrank_direction_graphDual] at h5
    omega

end TopComb
