module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.FaceCounts.CentralArrangements
public import TopComb.Arrangement.FaceCounts.FaceComponents
public import TopComb.Arrangement.FaceCounts.LowSections
public import TopComb.Arrangement.FaceCounts.Perturbation

/-!
# Chapter 6: The numbers of faces of arrangements of hyperplanes

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.1, pp. 126–129.

An arrangement in `ℝ^d` is given by finitely many affine forms `f_i`. The set `faces f` consists of
the sign vectors of the faces, `regions f` of those of the cells, `faceSet f σ` is the face with the
sign vector `σ` and `faceDim f σ` its dimension. `IsGeneralPosition f` says that the arrangement is
simple: any `k ≤ d` of the hyperplanes meet in a flat of dimension `d - k`, and more than `d` of
them have no common point.
-/

public section

open Finset Module TopComb.AffineArrangement

namespace LecturesOnDiscreteGeometry

variable {n d : ℕ}

private theorem coe_flat (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (t : Finset (Fin n)) :
    (flat f ⊤ t : Set (EuclideanSpace ℝ (Fin d))) = ⋂ i ∈ t, {x | f i x = 0} := by
  ext x
  simp

/-- **Definition of the faces** (p. 126). Let `X` be the intersection of the hyperplanes with
indices in `t`. The faces of the arrangement are the connected components of the sets that arise
from such flats `X` by removing all hyperplanes that do not contain `X`. The dimension of the face
is the dimension of `X`. -/
theorem page_126_faces (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (∀ (t : Finset (Fin n)) (X : Set (EuclideanSpace ℝ (Fin d))), X = ⋂ i ∈ t, {x | f i x = 0} →
      ∀ x ∈ X \ ⋃ i ∈ {i | ¬X ⊆ {x | f i x = 0}}, {x | f i x = 0},
        connectedComponentIn (X \ ⋃ i ∈ {i | ¬X ⊆ {x | f i x = 0}}, {x | f i x = 0}) x =
          faceSet f (signVector f x) ∧
        faceDim f (signVector f x) = finrank ℝ (vectorSpan ℝ X)) ∧
    ∀ x, ∃ t : Finset (Fin n), x ∈ (⋂ i ∈ t, {x | f i x = 0}) \
      ⋃ i ∈ {i | ¬(⋂ i ∈ t, {x | f i x = 0}) ⊆ {x | f i x = 0}}, {x | f i x = 0} := by
  have hh : ∀ i, (hyperplane (f i) : Set (EuclideanSpace ℝ (Fin d))) = {x | f i x = 0} := by
    intro i
    ext x
    exact mem_hyperplane
  constructor
  · rintro t _ rfl x ⟨hx, hx'⟩
    rw [← coe_flat] at hx hx' ⊢
    have h1 : ∀ i, ¬flat f ⊤ t ≤ hyperplane (f i) → f i x ≠ 0 := fun i hi h0 => hx' (by
      simp only [Set.mem_iUnion]
      exact ⟨i, fun h => hi fun y hy => mem_hyperplane.2 (h hy), h0⟩)
    have h2 := connectedComponentIn_flat hx h1
    have h3 : ∀ i, (flat f ⊤ t ≤ hyperplane (f i)) ↔
        (flat f ⊤ t : Set (EuclideanSpace ℝ (Fin d))) ⊆ {x | f i x = 0} := fun i => by
      rw [← hh]
      rfl
    simp only [h3, hh] at h2
    refine ⟨h2, ?_⟩
    have h4 : faceSpan f (signVector f x) = flat f ⊤ t := by
      refine le_antisymm (fun y hy => mem_flat.2 ⟨AffineSubspace.mem_top ℝ _ y, fun i hi => ?_⟩)
        fun y hy => mem_faceSpan.2 fun i hi => ?_
      · exact mem_faceSpan.1 hy i (signVector_eq_zero_iff.2 ((mem_flat.1 hx).2 i hi))
      · by_contra h5
        exact h1 i (fun h6 => h5 (mem_hyperplane.1 (h6 hy))) (signVector_eq_zero_iff.1 hi)
    rw [faceDim, h4, ← AffineSubspace.direction_eq_vectorSpan]
  · intro x
    refine ⟨zeroIndices f x, by simp, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun i hi h0 => hi fun y hy => Set.mem_iInter₂.1 hy i (mem_zeroIndices.2 h0)

/-- **Simple arrangements** (p. 127). If there are at least `d` hyperplanes, then the arrangement is
simple if and only if any `d` of the hyperplanes meet in exactly one point and no `d + 1` have a
common point. (The book assumes that there are at least `d + 1` hyperplanes.) -/
theorem page_127_simple (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (hn : d ≤ n) :
    IsGeneralPosition f ↔
      (∀ t : Finset (Fin n), #t = d → ∃ v, ⋂ i ∈ t, {x | f i x = 0} = {v}) ∧
        ∀ t : Finset (Fin n), #t = d + 1 → ⋂ i ∈ t, {x | f i x = 0} = ∅ := by
  have h := isGeneralPosition_iff_of_card (f := f) (by simpa using hn)
  simpa only [finrank_euclideanSpace_fin, coe_flat] using h

/-- **Vertices of a simple arrangement** (p. 127). Any `d` of the hyperplanes determine exactly one
vertex, which lies on no other hyperplane, and there are `C(n, d)` vertices. -/
theorem page_127_vertices (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hf : IsGeneralPosition f) :
    (∀ t : Finset (Fin n), #t = d → ∃! v, ∀ i, f i v = 0 ↔ i ∈ t) ∧
      {σ ∈ faces f | faceDim f σ = 0}.ncard = n.choose d := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  constructor
  · intro t ht
    obtain ⟨v, hv⟩ := ((hf t).1 (by rw [ht, hd])).1
    have h1 : t = zeroIndices f v := eq_of_subset_of_card_le
      (fun i hi => mem_zeroIndices.2 ((mem_flat.1 hv).2 i hi))
      (by rw [ht]; exact (hf.card_le mem_flat_zeroIndices).trans hd.le)
    refine ⟨v, fun i => by rw [h1, mem_zeroIndices], fun w hw => ?_⟩
    refine (hf.eq_of_zeroIndices (by rw [← h1, ht, hd]) fun i hi => ?_).symm
    exact (hw i).2 (h1 ▸ mem_zeroIndices.2 hi)
  · rw [hf.ncard_vertices, hd, Fintype.card_fin]

/-- **Second proof of Proposition 6.1.1** (p. 128). Let `l` be the height, a linear form that has
different values at all vertices of a simple arrangement of `n ≥ d + 1` hyperplanes. If the height
is bounded from below on a cell, then the closure of the cell has a unique lowest point, and this
point is a vertex. Every vertex is the lowest point of exactly one cell, so there are `C(n, d)`
such cells. If the hyperplane `g` given by `h = l - c` lies below all vertices, then the other cells
are the cells that meet `g`. They correspond to the cells of the arrangement in `g`, and their
number is `Φ_{d-1}(n)`. -/
theorem page_128_second_proof (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hf : IsGeneralPosition f) (hn : d + 1 ≤ n) (l : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (hl : Set.InjOn l {v | #{i | f i v = 0} = d}) :
    (∀ σ ∈ regions f, (∃ c, ∀ y ∈ faceSet f σ, c ≤ l y) →
      ∃ v ∈ closure (faceSet f σ), #{i | f i v = 0} = d ∧
        ∀ y ∈ closure (faceSet f σ), y ≠ v → l v < l y) ∧
    (∀ v, #{i | f i v = 0} = d → ∃! σ, σ ∈ regions f ∧ v ∈ closure (faceSet f σ) ∧
      ∀ y ∈ closure (faceSet f σ), l v ≤ l y) ∧
    {σ ∈ regions f | ∃ c, ∀ y ∈ faceSet f σ, c ≤ l y}.ncard = n.choose d ∧
    ∀ h : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, h.linear = l →
      (∀ v, #{i | f i v = 0} = d → 0 < h v) →
      {σ ∈ regions f | ¬∃ c, ∀ y ∈ faceSet f σ, c ≤ l y} =
          {σ | ∃ x, h x = 0 ∧ (∀ i, f i x ≠ 0) ∧ signVector f x = σ} ∧
        {σ ∈ regions f | ¬∃ c, ∀ y ∈ faceSet f σ, c ≤ l y}.ncard = ∑ i ∈ range d, n.choose i := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hz : ∀ v, #{i | f i v = 0} = d ↔
      (zeroIndices f v).card = finrank ℝ (EuclideanSpace ℝ (Fin d)) := fun v => by
    rw [hd]
    rfl
  have hg : IsGenericHeight f l := isGenericHeight_of_injOn hf (by simpa using hn)
    (by simpa only [hz] using hl)
  refine ⟨fun σ hσ ⟨c, hc⟩ => ?_, fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨v, h1, h2, h3⟩ := hg.existsUnique_lowest hf (regions_subset_faces hσ) hc
    rw [closure_faceSet_eq_closedFace (regions_subset_faces hσ)]
    exact ⟨v, h1, (hz v).2 h2, h3⟩
  · obtain ⟨σ, ⟨h1, h2, h3⟩, h4⟩ := hg.existsUnique_region hf ((hz v).1 hv)
    refine ⟨σ, ?_, fun τ ⟨h5, h6⟩ => h4 τ ⟨h5, ?_⟩⟩
    · simp only [closure_faceSet_eq_closedFace (regions_subset_faces h1)]
      exact ⟨h1, h2, h3⟩
    · rwa [closure_faceSet_eq_closedFace (regions_subset_faces h5)] at h6
  · rw [hg.ncard_regions_bddBelow hf, hd, Fintype.card_fin]
  · rintro h rfl hv
    have h1 := hg.setOf_not_bddBelow_eq hf fun v hv' => hv v ((hz v).2 hv')
    refine ⟨?_, ?_⟩
    · rw [h1]
      ext σ
      simp only [regionsOn, signsOn_univ, mem_univ, true_implies, mem_hyperplane]
      rfl
    · rw [h1, hg.ncard_regionsOn_hyperplane hf fun v hv' => hv v ((hz v).2 hv'), hd,
        Fintype.card_fin]

/-- **Exercise 6.1.1** (p. 129). (a) A simple arrangement of `n` planes in `ℝ^3` has
`C(n, 2) (n - 1)` faces of dimension one and `n (C(n - 1, 0) + C(n - 1, 1) + C(n - 1, 2))` faces of
dimension two.
(b) A simple arrangement of `n` hyperplanes in `ℝ^d` has `C(n, d - k) Φ_k(n - d + k)` faces of
dimension `k`, for `k ≤ d`. -/
theorem exercise_6_1_1 :
    (∀ f : Fin n → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ, IsGeneralPosition f →
      {σ ∈ faces f | faceDim f σ = 1}.ncard = n.choose 2 * (n - 1) ∧
      {σ ∈ faces f | faceDim f σ = 2}.ncard =
        n * ((n - 1).choose 0 + (n - 1).choose 1 + (n - 1).choose 2)) ∧
    ∀ f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, IsGeneralPosition f → ∀ k ≤ d,
      {σ ∈ faces f | faceDim f σ = k}.ncard =
        n.choose (d - k) * ∑ j ∈ range (k + 1), (n - (d - k)).choose j := by
  refine ⟨fun f hf => ⟨?_, ?_⟩, fun f hf k hk => ?_⟩
  · rw [hf.ncard_faces_dim (by simp), finrank_euclideanSpace_fin, Fintype.card_fin]
    rcases lt_or_ge n 2 with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right]
      congr 1
      omega
  · rw [hf.ncard_faces_dim (by simp), finrank_euclideanSpace_fin, Fintype.card_fin]
    simp [sum_range_succ]
  · rw [hf.ncard_faces_dim (by simpa using hk), finrank_euclideanSpace_fin, Fintype.card_fin]

/-- **The number of all faces** (p. 128). A simple arrangement of `n` hyperplanes in `ℝ^d` has
`∑ i ≤ d, 2^i C(n, i)` faces, and this is at most `(2 n + 1)^d`. -/
theorem page_128_all_faces (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hf : IsGeneralPosition f) :
    (faces f).ncard = ∑ i ∈ range (d + 1), 2 ^ i * n.choose i ∧
      (faces f).ncard ≤ (2 * n + 1) ^ d := by
  have h1 := hf.ncard_faces
  have h2 := ncard_faces_le_pow f
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- **Simple arrangements are extremal** (p. 128). Among all arrangements of `n` hyperplanes in
`ℝ^d` the simple arrangements have the largest number of faces of dimension `k`, for every `k`.
Simple arrangements of `n` hyperplanes exist, also arbitrarily close to a given arrangement. -/
theorem page_128_nonsimple (g : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (∀ f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, IsGeneralPosition f → ∀ k,
      {σ ∈ faces g | faceDim g σ = k}.ncard ≤ {σ ∈ faces f | faceDim f σ = k}.ncard) ∧
    ∃ h : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∃ δ > (0 : ℝ), ∀ t, 0 < t → t < δ →
      IsGeneralPosition fun i => g i + t • h i := by
  refine ⟨fun f hf k => ?_, ?_⟩
  · by_cases hk : k ≤ finrank ℝ (EuclideanSpace ℝ (Fin d))
    · rw [hf.ncard_faces_dim hk]
      exact ncard_faces_dim_le g hk
    · have h1 : {σ ∈ faces g | faceDim g σ = k} = ∅ := Set.eq_empty_of_forall_notMem
        fun σ hσ => hk (hσ.2 ▸ faceDim_le σ)
      rw [h1, Set.ncard_empty]
      exact Nat.zero_le _
  · obtain ⟨h, hh⟩ := exists_isGeneralPosition (Fin n) ℝ (EuclideanSpace ℝ (Fin d))
    obtain ⟨δ, hδ, h1⟩ := exists_simple_perturbation hh g
    exact ⟨h, δ, hδ, fun t h2 h3 => (h1 t h2 h3).1⟩

/-- **Central and affine arrangements** (p. 129). Let the affine map `ψ` identify `ℝ^d` with the
hyperplane `φ = 1` of `ℝ^{d+1}`. (1) A central arrangement of linear forms `l_i` cuts an affine
arrangement out of this hyperplane. Its faces are the faces of the central arrangement that contain
points with `φ > 0`, and such a face has one dimension more than its section. (2) Every affine
arrangement in `ℝ^d` arises in this way from exactly one central arrangement. -/
theorem page_129_central {φ : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hψ : Function.Injective ψ) (hr : Set.range ψ = {x | φ x = 1}) :
    (∀ l : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ,
      faces (fun i => (l i).toAffineMap.comp ψ) =
        {σ | ∃ x ∈ faceSet (fun i => (l i).toAffineMap) σ, 0 < φ x} ∧
      ∀ σ ∈ faces (fun i => (l i).toAffineMap.comp ψ),
        faceDim (fun i => (l i).toAffineMap) σ =
          faceDim (fun i => (l i).toAffineMap.comp ψ) σ + 1) ∧
    ∀ f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      ∃! l : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ,
        ∀ i, (l i).toAffineMap.comp ψ = f i := by
  refine ⟨fun l => ⟨faces_restrict_eq_of_linear l hr, fun σ hσ =>
    (faceDim_restrict_add_one l hψ hr hσ).symm⟩, fun f => ?_⟩
  obtain ⟨l, h1, h2⟩ := existsUnique_linear_comp_eq hψ hr f
  exact ⟨l, fun i => congrFun h1 i, fun l' h => h2 l' (funext h)⟩

end LecturesOnDiscreteGeometry
