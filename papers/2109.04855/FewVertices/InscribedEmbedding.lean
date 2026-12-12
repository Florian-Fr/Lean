module

public import FewVertices.InscribedRealization
public import FewVertices.LinearFaces

/-! # The global affine embedding from an inscribed realization -/

@[expose] public section
noncomputable section
namespace FewVertices.InscribedRealization
open Set TopComb

private theorem sum_over_face {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (s : Finset ι) (f : ι → E) (h : ∀ i ∉ s, f i = 0) : ∑ j : s, f j = ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ s, f i := Finset.sum_attach s f
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => h i hi)

/-- The affine extension of the polytope's labeled positions is injective on the realization.
A supporting functional forces two coincident convex combinations onto the same simplex, whose
affine independence then identifies their barycentric coordinates. -/
theorem affine_injOn {N r : ℕ} {K : Cx N} (P : InscribedRealization K r) :
    InjOn (fun x : Fin (N+1) → ℝ => ∑ i, x i • P.position i) K.space := by
  classical
  intro x hx y hy hxy
  change ∑ i, x i • P.position i = ∑ i, y i • P.position i at hxy
  let s := supp x
  have hs : s ∈ K.faces := hx.2.2
  obtain ⟨f, hon, hstrict, _⟩ := P.supports s hs
  have xzero (i : Fin (N+1)) (hi : i ∉ s) : x i = 0 := notMem_supp.mp hi
  have h1 : ∑ i, x i * f (P.position i) = 1 := by
    calc
      _ = ∑ i, x i := Finset.sum_congr rfl fun i _ => by
        by_cases h : i ∈ s
        · rw [hon i h, mul_one]
        · rw [xzero i h, zero_mul]
      _ = 1 := hx.2.1
  have h2 := congrArg f hxy
  simp only [map_sum, map_smul, smul_eq_mul, h1] at h2
  have hoff (i : Fin (N+1)) (hyn : y i ≠ 0) (his : i ∉ s) : f (P.position i) < 1 := by
    have hi : {i} ∈ K.faces := K.down_closed (supp y) hy.2.2 _
      (Finset.singleton_subset_iff.mpr (mem_supp.mpr hyn)) (Finset.singleton_nonempty _)
    apply hstrict _ (P.labels hi)
    rintro ⟨j, hj, hji⟩
    have hje : {j} ∈ K.faces :=
      K.down_closed s hs _ (Finset.singleton_subset_iff.mpr hj) (Finset.singleton_nonempty _)
    exact his ((P.injective hje hi hji) ▸ hj)
  have gap : ∑ i, y i * (1-f (P.position i)) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hy.2.1, h2.symm, sub_self]
  have nonneg (i : Fin (N+1)) (_ : i ∈ Finset.univ) : 0 ≤ y i * (1-f (P.position i)) := by
    by_cases hs' : i ∈ s
    · simp [hon i hs']
    · by_cases hz : y i = 0
      · simp [hz]
      · exact mul_nonneg (hy.1 i) (sub_nonneg.mpr (hoff i hz hs').le)
  have yzero (i : Fin (N+1)) (hi : i ∉ s) : y i = 0 := by
    by_contra hyn
    have hgi := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp gap i (Finset.mem_univ i)
    exact (mul_pos (lt_of_le_of_ne (hy.1 i) (Ne.symm hyn)) (sub_pos.mpr (hoff i hyn hi))).ne' hgi
  have ax := (sum_over_face s x xzero).trans hx.2.1
  have ay := (sum_over_face s y yzero).trans hy.2.1
  have eqface : ∑ j : s, x j • P.position j = ∑ j : s, y j • P.position j := by
    rw [sum_over_face s (fun i => x i • P.position i) (fun i hi => by rw [xzero i hi, zero_smul]),
      sum_over_face s (fun i => y i • P.position i)
        (fun i hi => by rw [yzero i hi, zero_smul]), hxy]
  have coords := (P.independent s hs).affineCombination_eq_iff_eq ax ay
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ax,
    Finset.affineCombination_eq_linear_combination _ _ _ ay] at coords
  funext i
  by_cases hi : i ∈ s
  · exact coords.mp eqface ⟨i, hi⟩ (Finset.mem_univ _)
  · rw [xzero i hi, yzero i hi]

/-- The injective affine realization maps the entire complex into the boundary of the polytope. -/
theorem affine_mapsTo_frontier {N r : ℕ} {K : Cx N} (P : InscribedRealization K r) :
    MapsTo (fun x : Fin (N+1) → ℝ => ∑ i, x i • P.position i) K.space
      (frontier (convexHull ℝ (P.vertices : Set (Point r)))) := by
  intro x hx
  apply P.face_subset_frontier (supp x) hx.2.2
  rw [← affineImage_face]
  exact ⟨x, mem_face_supp ⟨hx.1, hx.2.1⟩, rfl⟩

/-- An inscribed realization gives a linear embedding of the complex in `ℝ^r`. -/
theorem embedsLinearly {N r : ℕ} {K : Cx N} (P : InscribedRealization K r) : EmbedsLinearly K r :=
  ⟨P.position, P.affine_injOn⟩

end FewVertices.InscribedRealization
