module

public import TopComb.Arrangement.Levels.CellVertices
public import TopComb.Arrangement.Levels.FaceCounts
public import TopComb.Arrangement.Zones.Basic

/-!
# Counting the faces of the cells that meet a hyperplane

Let `n` hyperplanes `F (some i) = 0` and the hyperplane `F none = 0` be in general position in a
space of dimension `d`, and consider the faces of the cells that meet the hyperplane `F none = 0`.
This file has the counting steps for the zone theorem.

* Deletion of one hyperplane `h`: the number of the `(k + 1)`-faces that do not lie in `h` is at
  most the corresponding number for the arrangement without `h` plus the number of the `k`-faces for
  the arrangement that is induced in `h`. For, if `h` cuts a face into two parts and both parts
  belong to cells that meet `F none = 0`, then this hyperplane contains two points on the two sides
  of `h` with the signs of the face, and the segment between them contains a point of `h`.
* Every `k`-face is outside of `n - (d - k)` of the hyperplanes. The sum over all hyperplanes `h` is
  the average over a random choice of `h`.
* The number of vertices is at most twice the number of `k`-faces if `2 k ≤ d + 1`: every vertex of
  a cell is the unique lowest or the unique highest point of a `k`-face of the cell. For `d ≥ 3`
  this holds for `k = 2`.
* The number of edges is at most `2 d` times the number of vertices, and the number of all faces is
  at most `3 ^ d` times the number of vertices, if `n ≥ d`.

## Main results

* `AffineArrangement.IsGeneralPosition.ncard_faces_not_mem_le`: deletion.
* `AffineArrangement.IsGeneralPosition.sum_ncard_faces_not_mem`: the sum over all hyperplanes.
* `AffineArrangement.IsGeneralPosition.ncard_vertices_facesOfCellsMeeting_le`: vertices.
* `AffineArrangement.IsGeneralPosition.ncard_edges_facesOfCellsMeeting_le_mul`,
  `AffineArrangement.IsGeneralPosition.ncard_facesOfCellsMeeting_le_mul`: edges and all faces.

## References

* H. Edelsbrunner, R. Seidel, M. Sharir, *On the zone theorem for hyperplane arrangements*,
  SIAM J. Comput. 22 (1993), 418–429.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.4.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement.IsGeneralPosition

variable {ι K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] [Fintype ι] {F : Option ι → V →ᵃ[K] K}
  {σ τ : ι → SignType} {v : V} {i : ι}

/-! ### Deletion of a hyperplane -/

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- General position is preserved if one of the hyperplanes is deleted. -/
theorem comp_map_val (hF : IsGeneralPosition F) (i : ι) :
    IsGeneralPosition fun o : Option {j // j ≠ i} => F (o.map Subtype.val) :=
  hF.comp_injective (Option.map_injective Subtype.val_injective)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- General position is preserved for the induced arrangement in one of the hyperplanes, which is
the image of the affine map `φ`. -/
theorem comp_map_val_restrict (hF : IsGeneralPosition F)
    (hd : 1 ≤ finrank K V) (i : ι) {φ : W →ᵃ[K] V} (hφ : Function.Injective φ)
    (hr : Set.range φ = hyperplane (F (some i))) :
    IsGeneralPosition fun o : Option {j // j ≠ i} => (F (o.map Subtype.val)).comp φ := by
  classical
  have h1 := hF.restrict (t := {some i}) (by simpa using hd) hφ (by
    rw [hr]
    ext x
    simp)
  refine h1.comp_injective (e := fun o : Option {j // j ≠ i} =>
    (⟨o.map Subtype.val, ?_⟩ : {o : Option ι // o ∉ ({some i} : Finset (Option ι))}))
      fun a b h => Option.map_injective Subtype.val_injective (congrArg Subtype.val h)
  cases o with
  | none => simp
  | some j => simpa using j.2

/-- **Deletion of one hyperplane**: among the `(k + 1)`-faces of the cells that meet `F none = 0`,
the number of those that do not lie in the hyperplane `h` of `F (some i)` is at most the number of
the `(k + 1)`-faces for the arrangement without `h` plus the number of the `k`-faces for the
arrangement induced in `h`. -/
theorem ncard_faces_not_mem_le [DecidableEq ι] [FiniteDimensional K V] (hF : IsGeneralPosition F)
    (hd : 1 ≤ finrank K V) (i : ι) {φ : W →ᵃ[K] V} (hφ : Function.Injective φ)
    (hr : Set.range φ = hyperplane (F (some i))) (k : ℕ) :
    {σ | (σ ∈ facesOfCellsMeeting (fun j => F (some j)) (hyperplane (F none)) ∧
      faceDim (fun j => F (some j)) σ = k + 1) ∧ σ i ≠ 0}.ncard ≤
    {τ ∈ facesOfCellsMeeting (fun j : {j // j ≠ i} => F (some j)) (hyperplane (F none)) |
      faceDim (fun j : {j // j ≠ i} => F (some j)) τ = k + 1}.ncard +
    {τ ∈ facesOfCellsMeeting (fun j : {j // j ≠ i} => (F (some j)).comp φ)
      (hyperplane ((F none).comp φ)) |
        faceDim (fun j : {j // j ≠ i} => (F (some j)).comp φ) τ = k}.ncard := by
  set f : ι → V →ᵃ[K] K := fun j => F (some j) with hf
  have hfi : ∀ y, f i (φ y) = 0 := fun y => mem_hyperplane.1 (by
    rw [← SetLike.mem_coe, ← hr]
    exact ⟨y, rfl⟩)
  let r : (ι → SignType) → {j // j ≠ i} → SignType := fun σ j => σ j
  let S : SignType → Set (ι → SignType) := fun ε =>
    {σ | (σ ∈ facesOfCellsMeeting f (hyperplane (F none)) ∧ faceDim f σ = k + 1) ∧ σ i = ε}
  have hrS : ∀ ε, (r '' S ε).ncard = (S ε).ncard := fun ε =>
    Set.InjOn.ncard_image fun σ hσ σ' hσ' h => by
      rw [← extendSign_restrict (i := i) σ, ← extendSign_restrict (i := i) σ', hσ.2, hσ'.2]
      exact congrArg (extendSign i · ε) h
  have h1 : {σ | (σ ∈ facesOfCellsMeeting f (hyperplane (F none)) ∧ faceDim f σ = k + 1) ∧
      σ i ≠ 0} = S 1 ∪ S (-1) := by
    ext σ
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, ← and_or_left]
    refine and_congr_right fun _ => ?_
    generalize σ i = s
    revert s
    decide
  have h2 : ∀ ε, ε ≠ 0 → ∀ σ ∈ S ε, r σ ∈ faces (AffineArrangement.deletion f i) ∧
      faceDim (AffineArrangement.deletion f i) (r σ) = k + 1 ∧ ∃ y, F none y = 0 ∧
        SignType.sign (f i y) = ε ∧ ∀ j, r σ j ≠ 0 →
          SignType.sign (AffineArrangement.deletion f i j y) = r σ j := by
    rintro ε hε σ ⟨⟨h3, h4⟩, h5⟩
    obtain ⟨h6, y, hy, h7⟩ := hF.mem_facesOfCellsMeeting_iff.1 h3
    refine ⟨mem_faces_of_extendSign (ε := σ i) (by rwa [extendSign_restrict]), ?_, y, hy, ?_,
      fun j hj => h7 j hj⟩
    · rw [← h4, ← faceDim_extendSign_of_ne_zero (f := f) (i := i) (τ := r σ) hε, ← h5]
      exact congrArg _ (extendSign_restrict σ)
    · rw [h7 i (by rwa [h5]), h5]
  rw [h1]
  refine (Set.ncard_union_le _ _).trans ?_
  rw [← hrS, ← hrS, ← Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _)]
  refine Nat.add_le_add (Set.ncard_le_ncard ?_ (Set.toFinite _))
    (Set.ncard_le_ncard ?_ (Set.toFinite _))
  · have h3 : ∀ ε, ε ≠ 0 → r '' S ε ⊆ {τ ∈ facesOfCellsMeeting (AffineArrangement.deletion f i)
        (hyperplane (F none)) | faceDim (AffineArrangement.deletion f i) τ = k + 1} := by
      rintro ε hε _ ⟨σ, hσ, rfl⟩
      obtain ⟨h4, h5, y, hy, -, h6⟩ := h2 ε hε σ hσ
      exact ⟨(hF.comp_map_val i).mem_facesOfCellsMeeting_iff.2 ⟨h4, y, hy, h6⟩, h5⟩
    exact Set.union_subset (h3 1 (by decide)) (h3 (-1) (by decide))
  · rintro τ ⟨⟨σ, hσ, rfl⟩, ⟨σ', hσ', h3⟩⟩
    obtain ⟨-, h5, y, hy, hyi, h6⟩ := h2 1 (by decide) σ hσ
    obtain ⟨-, -, y', hy', hyi', h6'⟩ := h2 (-1) (by decide) σ' hσ'
    rw [h3] at h6'
    -- both parts are faces, so the hyperplane cuts the face
    have hcut : IsCut f i (r σ) := isCut_of_mem_of_mem
      (by rw [← hσ.2, extendSign_restrict]; exact hσ.1.1.1)
      (by rw [← h3, ← hσ'.2, extendSign_restrict]; exact hσ'.1.1.1)
    obtain ⟨x, hx, hxi⟩ := extendSign_mem_faces_iff.1 hcut.1
    obtain ⟨w, rfl⟩ : x ∈ Set.range φ := by
      rw [hr]
      exact mem_hyperplane.2 (sign_eq_zero_iff.1 hxi)
    -- the point of the segment from `y` to `y'` in the hyperplane
    rw [sign_eq_one_iff] at hyi
    rw [sign_eq_neg_one_iff] at hyi'
    have h7 : 0 < f i y - f i y' := by linarith
    set s := f i y / (f i y - f i y') with hs
    have hs0 : 0 ≤ s := (div_pos hyi h7).le
    have hs1 : s ≤ 1 := (div_le_one h7).2 (by linarith)
    obtain ⟨z, hz⟩ : y + s • (y' - y) ∈ Set.range φ := by
      rw [hr]
      refine mem_hyperplane.2 ?_
      change f i _ = 0
      rw [map_add_smul, linear_sub, hs]
      field_simp
      ring
    refine ⟨(hF.comp_map_val_restrict hd i hφ hr).mem_facesOfCellsMeeting_iff.2
      ⟨⟨w, hx⟩, z, ?_, fun j hj => ?_⟩, ?_⟩
    · change F none (φ z) = 0
      rw [hz, map_add_smul, linear_sub, hy, hy', sub_zero, mul_zero, add_zero]
    · change SignType.sign (f j (φ z)) = _
      rw [hz, map_add_smul, linear_sub, sign_add_mul_sub _ hs0 hs1]
      · exact h6 j hj
      · exact (h6 j hj).trans (h6' j hj).symm
    · have h8 := hcut.faceDim_add_one
      have h9 := faceDim_restrict (f := f) (t := {i}) hφ (by
        rw [hr]
        ext x
        simp [f]) (σ := extendSign i (r σ) 0) (by simp)
      have h10 := faceDim_extendSign_zero_of_le
        (f := AffineArrangement.restrict f φ) (i := i) (τ := r σ)
        fun y _ => mem_hyperplane.2 (hfi y)
      change faceDim (AffineArrangement.deletion (AffineArrangement.restrict f φ) i) (r σ) = k
      omega

omit [IsStrictOrderedRing K] in
/-- **The sum over all hyperplanes** of the numbers of the `k`-faces that do not lie in the
hyperplane: every `k`-face lies in exactly `d - k` of the hyperplanes. -/
theorem sum_ncard_faces_not_mem {f : ι → V →ᵃ[K] K} (hf : IsGeneralPosition f)
    {A : Set (ι → SignType)} {k e : ℕ} (hd : finrank K V = k + e)
    (hA : ∀ σ ∈ A, σ ∈ faces f ∧ faceDim f σ = k) :
    ∑ i, {σ | σ ∈ A ∧ σ i ≠ 0}.ncard + e * A.ncard = Fintype.card ι * A.ncard := by
  classical
  have h1 : ∀ i, {σ | σ ∈ A ∧ σ i ≠ 0}.ncard = ∑ σ ∈ A.toFinset, if σ i ≠ 0 then 1 else 0 :=
    fun i => by
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1
      ext σ
      simp
  have h2 : ∀ σ ∈ A.toFinset, (∑ i, if σ i ≠ 0 then 1 else 0) + e = Fintype.card ι := by
    intro σ hσ
    obtain ⟨h3, h4⟩ := hA σ (Set.mem_toFinset.1 hσ)
    have h5 := hf.faceDim_add_card h3
    have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      fun i => σ i = 0
    rw [Finset.card_univ] at h6
    rw [← Finset.card_filter]
    simp only [ne_eq]
    omega
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, Set.ncard_eq_toFinset_card' A,
    mul_comm e, mul_comm (Fintype.card ι), ← smul_eq_mul, ← smul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h2

/-! ### Vertices and faces of higher dimension -/

/-- At a vertex `v` of a cell `τ` there is, for `2 k ≤ d + 1`, a `k`-face `ρ` of the cell such that
`v` is the unique lowest or the unique highest point of the closed face. -/
private theorem exists_extreme_face [FiniteDimensional K V] {f : ι → V →ᵃ[K] K}
    (hf : IsGeneralPosition f) {l : V →ₗ[K] K} (hl : IsGenericHeight f l) (hτ : ∀ i, τ i ≠ 0)
    (hv : (zeroIndices f v).card = finrank K V) (hvτ : signVector f v ≤ₛ τ) {k : ℕ}
    (hk : 2 * k ≤ finrank K V + 1) :
    ∃ p : Bool × (ι → SignType), (p.2 ∈ faces f ∧ faceDim f p.2 = k ∧ p.2 ≤ₛ τ) ∧
      v ∈ closedFace f p.2 ∧ ∀ y ∈ closedFace f p.2, y ≠ v →
        bif p.1 then l v < l y else l y < l v := by
  classical
  obtain ⟨u, -, hu0, hlu⟩ := hl.exists_dual_vectors hf hv
  let P : SignType → Finset ι := fun ε =>
    (zeroIndices f v).filter fun i => τ i * SignType.sign (l (u i)) = ε
  have hP : (P 1).card + (P (-1)).card = finrank K V := by
    rw [← hv, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [P, Finset.mem_union, Finset.mem_filter, ← and_or_left, and_iff_left_iff_imp]
      intro hi
      have h1 := hτ i
      have h2 := sign_ne_zero.2 (hu0 i hi)
      revert h1 h2
      generalize τ i = a
      generalize SignType.sign (l (u i)) = b
      revert a b
      decide
    · refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      have h3 := (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
      exact absurd h3 (by decide)
  -- the main step, for the coefficients of one sign
  have key : ∀ ε : SignType, ε ≠ 0 → k ≤ (P ε).card → ∃ ρ,
      (ρ ∈ faces f ∧ faceDim f ρ = k ∧ ρ ≤ₛ τ) ∧ v ∈ closedFace f ρ ∧
        ∀ y ∈ closedFace f ρ, y ≠ v → SignType.sign (l y - l v) = ε := by
    intro ε hε hc
    obtain ⟨U, hUP, hU⟩ := Finset.exists_subset_card_eq hc
    have hUv : U ⊆ zeroIndices f v := hUP.trans (Finset.filter_subset _ _)
    let ρ : ι → SignType := fun i => if i ∈ zeroIndices f v \ U then 0 else τ i
    have hρ0 : ∀ i, ρ i = 0 ↔ i ∈ zeroIndices f v \ U := fun i => by
      by_cases hi : i ∈ zeroIndices f v \ U
      · exact iff_of_true (ite_eq_left hi) hi
      · refine iff_of_false ?_ hi
        rw [show ρ i = τ i from ite_eq_right hi]
        exact hτ i
    have hρτ : ρ ≤ₛ τ := fun i hi => ite_eq_right fun h => hi (ite_eq_left h)
    have hρf : ρ ∈ faces f := by
      obtain ⟨w, hw⟩ := exists_forall_linear_eq (hf.linearIndepOn hv.le)
        fun i => ((ρ i : SignType) : K)
      obtain ⟨δ, hδ, h1⟩ := exists_pos_signsOn (f := f) (s := (zeroIndices f v)ᶜ) (x := v)
        (fun i hi => by simpa using hi) w
      refine ⟨v + δ • w, funext fun i => ?_⟩
      by_cases hi : i ∈ zeroIndices f v
      · rw [signVector, map_add_smul, mem_zeroIndices.1 hi, zero_add, hw i hi, sign_mul,
          sign_pos hδ, one_mul]
        generalize ρ i = s
        cases s <;> simp
      · rw [signVector, signsOn_eq_iff.1 (h1 δ (abs_of_pos hδ).le) i (by simpa using hi)]
        have h2 : ρ i = τ i := ite_eq_right fun h => hi (Finset.mem_sdiff.1 h).1
        rw [h2]
        exact hvτ i fun h => hi (mem_zeroIndices.2 (signVector_eq_zero_iff.1 h))
    refine ⟨ρ, ⟨hρf, ?_, hρτ⟩, mem_closedFace_iff.2 fun i hi => ?_, fun y hy hyv => ?_⟩
    · have h1 := hf.faceDim_add_card hρf
      have h2 : (Finset.univ.filter fun i => ρ i = 0) = zeroIndices f v \ U := by
        ext i
        rw [Finset.mem_filter_univ, hρ0]
      rw [h2, Finset.card_sdiff_of_subset hUv, hU, hv] at h1
      have h3 := Finset.card_le_card hUv
      omega
    · have h2 : ρ i = τ i := ite_eq_right fun h =>
        hi (mem_zeroIndices.1 (Finset.mem_sdiff.1 h).1)
      rw [h2]
      exact hvτ i fun h => hi (signVector_eq_zero_iff.1 h)
    · -- all terms of the height difference have the sign `ε`
      have h1 : l y - l v = ∑ i ∈ zeroIndices f v, f i y * l (u i) := by
        rw [← map_sub, hlu]
        exact Finset.sum_congr rfl fun i hi => by
          rw [linear_sub, mem_zeroIndices.1 hi, sub_zero]
      have h2 : ∀ i ∈ zeroIndices f v, f i y ≠ 0 → SignType.sign (f i y * l (u i)) = ε :=
        fun i hi h0 => by
          have h3 : i ∈ U := by
            by_contra h4
            exact h0 (eq_zero_of_mem_closedFace hy ((hρ0 i).2 (Finset.mem_sdiff.2 ⟨hi, h4⟩)))
          have h4 : ρ i = τ i := ite_eq_right fun h => (Finset.mem_sdiff.1 h).2 h3
          rw [sign_mul, mem_closedFace_iff.1 hy i h0, h4]
          exact (Finset.mem_filter.1 (hUP h3)).2
      obtain ⟨j, hj, hj0⟩ : ∃ j ∈ zeroIndices f v, f j y ≠ 0 := by
        by_contra! h
        exact hyv (hf.eq_of_zeroIndices hv fun i hi => h i (mem_zeroIndices.2 hi)).symm
      rw [h1]
      rcases SignType.trichotomy ε with rfl | rfl | rfl
      · rw [sign_eq_neg_one_iff]
        refine Finset.sum_neg' (fun i hi => ?_) ⟨j, hj, sign_eq_neg_one_iff.1 (h2 j hj hj0)⟩
        by_cases h0 : f i y = 0
        · rw [h0, zero_mul]
        · exact (sign_eq_neg_one_iff.1 (h2 i hi h0)).le
      · exact absurd rfl hε
      · rw [sign_eq_one_iff]
        refine Finset.sum_pos' (fun i hi => ?_) ⟨j, hj, sign_eq_one_iff.1 (h2 j hj hj0)⟩
        by_cases h0 : f i y = 0
        · rw [h0, zero_mul]
        · exact (sign_eq_one_iff.1 (h2 i hi h0)).le
  rcases le_or_gt k (P 1).card with h | h
  · obtain ⟨ρ, h1, h2, h3⟩ := key 1 (by decide) h
    exact ⟨(true, ρ), h1, h2, fun y hy hyv => sub_pos.1 (sign_eq_one_iff.1 (h3 y hy hyv))⟩
  · obtain ⟨ρ, h1, h2, h3⟩ := key (-1) (by decide) (by omega)
    exact ⟨(false, ρ), h1, h2, fun y hy hyv => sub_neg.1 (sign_eq_neg_one_iff.1 (h3 y hy hyv))⟩

omit [IsStrictOrderedRing K] in
/-- The vertices of a simple arrangement are the points on `d` of the hyperplanes. -/
private theorem card_zeroIndices_of_faceDim {f : ι → V →ᵃ[K] K} (hf : IsGeneralPosition f) :
    (zeroIndices f v).card = finrank K V ↔ faceDim f (signVector f v) = 0 := by
  have h1 := hf.faceDim_add_card (σ := signVector f v) ⟨v, rfl⟩
  have h2 : (Finset.univ.filter fun i => signVector f v i = 0) = zeroIndices f v := by
    ext i
    rw [Finset.mem_filter_univ, signVector_eq_zero_iff, mem_zeroIndices]
  rw [h2] at h1
  omega

/-- **Vertices and `k`-faces**: for `2 k ≤ d + 1` the cells of a simple arrangement that meet a set
`G` have at most twice as many vertices as `k`-faces, where every vertex and every `k`-face is
counted once. -/
theorem ncard_vertices_facesOfCellsMeeting_le [FiniteDimensional K V] {f : ι → V →ᵃ[K] K}
    (hf : IsGeneralPosition f) (G : Set V) {k : ℕ} (hk : 2 * k ≤ finrank K V + 1) :
    {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 0}.ncard ≤
      2 * {σ ∈ facesOfCellsMeeting f G | faceDim f σ = k}.ncard := by
  classical
  obtain ⟨l, hl⟩ := exists_isGenericHeight f
  have key : ∀ σ ∈ {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 0}, ∃ (v : V)
      (p : Bool × (ι → SignType)), signVector f v = σ ∧
        p.2 ∈ {σ ∈ facesOfCellsMeeting f G | faceDim f σ = k} ∧ v ∈ closedFace f p.2 ∧
          ∀ y ∈ closedFace f p.2, y ≠ v → bif p.1 then l v < l y else l y < l v := by
    rintro _ ⟨⟨⟨v, rfl⟩, τ, hτ, h1⟩, h2⟩
    obtain ⟨p, ⟨h3, h4, h5⟩, h6, h7⟩ := exists_extreme_face hf hl (mem_cellsMeeting_iff.1 hτ).1
      ((card_zeroIndices_of_faceDim hf).2 h2) h1 hk
    exact ⟨v, p, rfl, ⟨⟨h3, τ, hτ, h5⟩, h4⟩, h6, h7⟩
  choose! v p h1 h2 h3 h4 using key
  have h5 : ((Set.univ : Set Bool) ×ˢ
      {σ ∈ facesOfCellsMeeting f G | faceDim f σ = k}).ncard =
        2 * {σ ∈ facesOfCellsMeeting f G | faceDim f σ = k}.ncard := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [← h5]
  refine Set.ncard_le_ncard_of_injOn p (fun σ hσ => ⟨Set.mem_univ _, h2 σ hσ⟩)
    (fun σ hσ σ' hσ' h => ?_) (Set.toFinite _)
  rw [← h1 σ hσ, ← h1 σ' hσ']
  by_contra hne
  have hne : v σ ≠ v σ' := fun h => hne (by rw [h])
  have h6 := h4 σ hσ (v σ') (h ▸ h3 σ' hσ') hne.symm
  have h7 := h4 σ' hσ' (v σ) (h ▸ h3 σ hσ) hne
  rw [h] at h6
  cases hb : (p σ').1 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h6 h7 <;>
    exact lt_asymm h6 h7

/-- If every vertex belongs to at most `c` of the closed faces in a set `A` of faces of the cells
that meet `G`, then `A` has at most `c` times as many members as these cells have vertices. -/
private theorem ncard_le_mul_vertices [FiniteDimensional K V] {f : ι → V →ᵃ[K] K}
    (hf : IsGeneralPosition f) (hn : finrank K V ≤ Fintype.card ι) {G : Set V}
    {A : Set (ι → SignType)} (hA : A ⊆ facesOfCellsMeeting f G) {c : ℕ}
    (hc : ∀ v, (zeroIndices f v).card = finrank K V → {σ ∈ A | v ∈ closedFace f σ}.ncard ≤ c) :
    A.ncard ≤ c * {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 0}.ncard := by
  classical
  have key : ∀ σ, σ ∈ faces f → ∃ v ∈ closedFace f σ, (zeroIndices f v).card = finrank K V :=
    fun σ hσ => hf.exists_vertex_mem_closedFace hn hσ
  choose! p hp1 hp2 using key
  rw [Set.ncard_eq_toFinset_card' A,
    Set.ncard_eq_toFinset_card' {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 0}]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun σ => signVector f (p σ))
    (fun σ hσ => ?_) _ fun ρ hρ => ?_
  · have hσ := hA (Set.mem_toFinset.1 hσ)
    refine Set.mem_toFinset.2 ?_
    exact ⟨mem_facesOfCellsMeeting_of_conforms ⟨p σ, rfl⟩ (hp1 σ hσ.1) hσ,
      (card_zeroIndices_of_faceDim hf).1 (hp2 σ hσ.1)⟩
  · obtain ⟨⟨⟨v, rfl⟩, -⟩, h0⟩ := Set.mem_toFinset.1 hρ
    refine le_trans ?_ (hc v ((card_zeroIndices_of_faceDim hf).2 h0))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun σ hσ => ?_) (Set.toFinite _)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
    have h1 := Set.mem_toFinset.1 h1
    refine ⟨h1, ?_⟩
    have h3 := hp1 σ (hA h1).1
    rw [closedFace, Set.mem_ofPred_eq] at h3 ⊢
    exact h2 ▸ h3

omit [IsStrictOrderedRing K] in
/-- A vertex of a simple arrangement is an end of at most `2 d` edges. -/
theorem ncard_edges_closedFace_le {f : ι → V →ᵃ[K] K} (hf : IsGeneralPosition f)
    (hv : (zeroIndices f v).card = finrank K V) :
    {σ | (σ ∈ faces f ∧ faceDim f σ = 1) ∧ v ∈ closedFace f σ}.ncard ≤ 2 * finrank K V := by
  classical
  have key : ∀ σ ∈ {σ | (σ ∈ faces f ∧ faceDim f σ = 1) ∧ v ∈ closedFace f σ},
      ∃ i ∈ zeroIndices f v, σ i ≠ 0 ∧ ∀ j ∈ zeroIndices f v, j ≠ i → σ j = 0 := by
    rintro σ ⟨⟨h1, h2⟩, h3⟩
    have h4 := hf.faceDim_add_card h1
    have h5 : (Finset.univ.filter fun i => σ i = 0) ⊆ zeroIndices f v := fun i hi =>
      mem_zeroIndices.2 (eq_zero_of_mem_closedFace h3 (Finset.mem_filter.1 hi).2)
    have h6 := Finset.card_sdiff_add_card_eq_card h5
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1
      (show (zeroIndices f v \ Finset.univ.filter fun i => σ i = 0).card = 1 by omega)
    have h7 : ∀ j, (j ∈ zeroIndices f v ∧ σ j ≠ 0) ↔ j = i := fun j => by
      simpa using Finset.ext_iff.1 hi j
    refine ⟨i, ((h7 i).2 rfl).1, ((h7 i).2 rfl).2, fun j hj hji => ?_⟩
    by_contra h8
    exact hji ((h7 j).1 ⟨hj, h8⟩)
  rcases Set.eq_empty_or_nonempty
    {σ | (σ ∈ faces f ∧ faceDim f σ = 1) ∧ v ∈ closedFace f σ} with h | ⟨σ₀, h₀⟩
  · rw [h, Set.ncard_empty]
    exact Nat.zero_le _
  have : Nonempty ι := ⟨(key σ₀ h₀).choose⟩
  choose! i h1 h2 h3 using key
  have h4 : (zeroIndices f v ×ˢ ({1, -1} : Finset SignType)).card = 2 * finrank K V := by
    rw [Finset.card_product, hv, mul_comm]
    rfl
  rw [← h4, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun σ => (i σ, σ (i σ))) (fun σ hσ => ?_)
    (fun σ hσ σ' hσ' h => ?_) (Finset.finite_toSet _)
  · rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨h1 σ hσ, ?_⟩
    have h5 := h2 σ hσ
    have h6 : ∀ s : SignType, s ≠ 0 → s ∈ ({1, -1} : Finset SignType) := by decide
    exact h6 _ h5
  · obtain ⟨h5, h6⟩ := Prod.mk.inj h
    funext j
    by_cases hj : j ∈ zeroIndices f v
    · by_cases hji : j = i σ
      · rw [hji, h6, h5]
      · rw [h3 σ hσ j hj hji, h3 σ' hσ' j hj (h5 ▸ hji)]
    · have hj' : f j v ≠ 0 := fun h => hj (mem_zeroIndices.2 h)
      rw [← mem_closedFace_iff.1 hσ.2 j hj', ← mem_closedFace_iff.1 hσ'.2 j hj']

/-- For at least `d` hyperplanes in general position, the cells that meet a set `G` have at most
`2 d` times as many edges as vertices. -/
theorem ncard_edges_facesOfCellsMeeting_le_mul [FiniteDimensional K V] {f : ι → V →ᵃ[K] K}
    (hf : IsGeneralPosition f) (hn : finrank K V ≤ Fintype.card ι) (G : Set V) :
    {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 1}.ncard ≤
      2 * finrank K V * {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 0}.ncard := by
  refine ncard_le_mul_vertices hf hn (Set.sep_subset _ _) fun v hv =>
    (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hf.ncard_edges_closedFace_le hv)
  rintro σ ⟨⟨⟨h1, -⟩, h2⟩, h3⟩
  exact ⟨⟨h1, h2⟩, h3⟩

/-- For at least `d` hyperplanes in general position, the cells that meet a set `G` have at most
`3 ^ d` times as many faces as vertices. -/
theorem ncard_facesOfCellsMeeting_le_mul [FiniteDimensional K V] {f : ι → V →ᵃ[K] K}
    (hf : IsGeneralPosition f) (hn : finrank K V ≤ Fintype.card ι) (G : Set V) :
    (facesOfCellsMeeting f G).ncard ≤
      3 ^ finrank K V * {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 0}.ncard := by
  refine ncard_le_mul_vertices hf hn subset_rfl fun v hv =>
    (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (ncard_faces_closedFace_le hv)
  rintro σ ⟨-, h⟩
  exact h

end TopComb.AffineArrangement.IsGeneralPosition
