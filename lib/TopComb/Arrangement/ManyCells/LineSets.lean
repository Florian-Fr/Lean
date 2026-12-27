module

public import TopComb.Arrangement.FaceCounts.FaceComponents
public import TopComb.Arrangement.ManyCells.DoubledLines

/-!
# Cells, edges and vertices of a finite set of lines

For a finite set `L` of lines in the plane, the cells of the arrangement are the connected
components of the complement of the lines. A vertex of a cell is a point of its closure that lies on
two different lines of `L`. An edge of a cell is a connected component of a line of `L` without the
points on the other lines that is contained in the closure of the cell. These definitions do not use
equations of the lines. Here they are compared with the sign vectors of affine forms, and the
numbers `maxCellFaces 0 m n` and `maxCellFaces 1 m n` are described in terms of sets of lines.

## Main definitions

* `AffineArrangement.lineCells`, `AffineArrangement.cellVertices`, `AffineArrangement.cellEdges`.

## Main results

* `AffineArrangement.isGreatest_vertices`, `AffineArrangement.isGreatest_edges`: **the largest
  number of vertices, and of edges, of at most `m` cells** in an arrangement of `n` lines.
* `AffineArrangement.isGreatest_vertices_eq`, `AffineArrangement.isGreatest_edges_eq`: the same for
  exactly `m` cells, if `m ≤ C(n, 2) + n + 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.1.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

/-- The euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The cells of the arrangement of the lines in `L`: the connected components of the complement of
the lines. -/
def lineCells (L : Finset (AffineSubspace ℝ ℝ²)) : Set (Set ℝ²) :=
  {S | ∃ x, (∀ ℓ ∈ L, x ∉ ℓ) ∧ S = connectedComponentIn {y | ∀ ℓ ∈ L, y ∉ ℓ} x}

/-- The vertices of a cell `S`: the points of the closure of `S` on two different lines of `L`. -/
def cellVertices (L : Finset (AffineSubspace ℝ ℝ²)) (S : Set ℝ²) : Set ℝ² :=
  {v ∈ closure S | ∃ ℓ ∈ L, ∃ ℓ' ∈ L, ℓ ≠ ℓ' ∧ v ∈ ℓ ∧ v ∈ ℓ'}

/-- The edges of a cell `S`: the connected components of a line `ℓ` of `L` without the other lines
that are contained in the closure of `S`. -/
def cellEdges (L : Finset (AffineSubspace ℝ ℝ²)) (S : Set ℝ²) : Set (Set ℝ²) :=
  {e | e ⊆ closure S ∧ ∃ ℓ ∈ L, ∃ x ∈ ℓ, (∀ ℓ' ∈ L, ℓ' ≠ ℓ → x ∉ ℓ') ∧
    e = connectedComponentIn {y | y ∈ ℓ ∧ ∀ ℓ' ∈ L, ℓ' ≠ ℓ → y ∉ ℓ'} x}

private theorem finrank_plane : finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin

variable {m n : ℕ} {f : Fin n → ℝ² →ᵃ[ℝ] ℝ}

/-! ### Comparison with sign vectors -/

open scoped Classical in
/-- The set of the lines `f i = 0`. -/
private noncomputable def lineSet (f : Fin n → ℝ² →ᵃ[ℝ] ℝ) : Finset (AffineSubspace ℝ ℝ²) :=
  Finset.univ.image fun i => hyperplane (f i)

private theorem forall_lineSet {p : AffineSubspace ℝ ℝ² → Prop} :
    (∀ ℓ ∈ lineSet f, p ℓ) ↔ ∀ i, p (hyperplane (f i)) := by
  simp [lineSet]

private theorem exists_lineSet {p : AffineSubspace ℝ ℝ² → Prop} :
    (∃ ℓ ∈ lineSet f, p ℓ) ↔ ∃ i, p (hyperplane (f i)) := by
  simp [lineSet]

private theorem forall_not_mem_iff {y : ℝ²} : (∀ ℓ ∈ lineSet f, y ∉ ℓ) ↔ ∀ i, f i y ≠ 0 :=
  forall_lineSet.trans (forall_congr' fun _ => mem_hyperplane.not)

private theorem lineCells_lineSet : lineCells (lineSet f) = faceSet f '' regions f := by
  have h1 : ∀ x : ℝ², (∀ i, f i x ≠ 0) →
      connectedComponentIn {y | ∀ ℓ ∈ lineSet f, y ∉ ℓ} x = faceSet f (signVector f x) := by
    intro x hx
    have h2 : {y | ∀ ℓ ∈ lineSet f, y ∉ ℓ} = {y | ∀ i, f i y ≠ 0} := by
      ext y
      exact forall_not_mem_iff
    rw [h2, connectedComponentIn_eq_image (show x ∈ {y | ∀ i, f i y ≠ 0} from hx)]
    exact image_connectedComponent_eq_faceSet (f := f) ⟨x, hx⟩
  ext S
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : ∀ i, f i x ≠ 0 := forall_not_mem_iff.1 hx
    exact ⟨_, mem_regions_iff.2 ⟨⟨x, rfl⟩, fun i => signVector_eq_zero_iff.not.2 (hx i)⟩,
      (h1 x hx).symm⟩
  · rintro ⟨_, hτ, rfl⟩
    obtain ⟨⟨x, rfl⟩, h0⟩ := mem_regions_iff.1 hτ
    have hx : ∀ i, f i x ≠ 0 := fun i => signVector_eq_zero_iff.not.1 (h0 i)
    exact ⟨x, forall_not_mem_iff.2 hx, (h1 x hx).symm⟩

private theorem mem_closure_iff {τ : Fin n → SignType} (hτ : τ ∈ faces f) {x : ℝ²} :
    x ∈ closure (faceSet f τ) ↔ signVector f x ≤ₛ τ := by
  rw [closure_faceSet_eq_closedFace hτ]
  rfl

section Lines

variable (hf : ∀ i, (f i).linear ≠ 0) (hinj : Function.Injective fun i => hyperplane (f i))
include hf hinj

/-- A face is a vertex if and only if it lies on two lines. -/
private theorem faceDim_eq_zero_iff (v : ℝ²) : faceDim f (signVector f v) = 0 ↔
    ∃ i j, i ≠ j ∧ f i v = 0 ∧ f j v = 0 := by
  have hd := finrank_plane
  have hv : v ∈ faceSpan f (signVector f v) := faceSet_subset_faceSpan rfl
  constructor
  · intro h
    by_contra! h1
    by_cases h2 : ∃ i, f i v = 0
    · obtain ⟨i, hi⟩ := h2
      have h3 := faceSpan_eq_hyperplane (f := f) (σ := signVector f v) (i := i) fun j => by
        rw [signVector_eq_zero_iff]
        exact ⟨fun hj => by_contra fun hne => h1 i j (Ne.symm hne) hi hj, fun hj => hj ▸ hi⟩
      rw [faceDim, h3, finrank_direction_hyperplane hd (hf i)] at h
      exact absurd h one_ne_zero
    · push Not at h2
      have h3 : faceSpan f (signVector f v) = ⊤ := by
        ext x
        simp [mem_faceSpan, signVector_eq_zero_iff, h2]
      rw [faceDim, h3, AffineSubspace.direction_top, finrank_top, hd] at h
      exact absurd h two_ne_zero
  · rintro ⟨i, j, hij, hi, hj⟩
    by_contra h
    have h1 : ∀ k, f k v = 0 → faceSpan f (signVector f v) = hyperplane (f k) := fun k hk => by
      have hle : faceSpan f (signVector f v) ≤ hyperplane (f k) := fun x hx =>
        mem_hyperplane.2 (mem_faceSpan.1 hx k (signVector_eq_zero_iff.2 hk))
      refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨v, hv⟩ hle
      refine Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) ?_
      rw [finrank_direction_hyperplane hd (hf k)]
      exact Nat.one_le_iff_ne_zero.2 h
    exact hij (hinj ((h1 i hi).symm.trans (h1 j hj)))

private theorem ncard_cellVertices {τ : Fin n → SignType} (hτ : τ ∈ faces f) :
    (cellVertices (lineSet f) (faceSet f τ)).ncard = (cellFaces f 0 τ).ncard := by
  have h1 : ∀ v, v ∈ cellVertices (lineSet f) (faceSet f τ) ↔
      signVector f v ≤ₛ τ ∧ faceDim f (signVector f v) = 0 := fun v => by
    rw [faceDim_eq_zero_iff hf hinj, ← mem_closure_iff hτ]
    refine and_congr_right fun _ => ?_
    rw [exists_lineSet (p := fun ℓ => ∃ ℓ' ∈ lineSet f, ℓ ≠ ℓ' ∧ v ∈ ℓ ∧ v ∈ ℓ')]
    refine exists_congr fun i => ?_
    rw [exists_lineSet (p := fun ℓ' => hyperplane (f i) ≠ ℓ' ∧ v ∈ hyperplane (f i) ∧ v ∈ ℓ')]
    exact exists_congr fun j => and_congr hinj.ne_iff (and_congr mem_hyperplane mem_hyperplane)
  refine Set.ncard_congr (fun v _ => signVector f v)
    (fun v hv => ⟨⟨v, rfl⟩, (h1 v).1 hv⟩) (fun v w hv _ h => ?_) fun σ hσ => ?_
  · have h2 : v ∈ faceSpan f (signVector f v) := faceSet_subset_faceSpan rfl
    have h3 : w ∈ faceSpan f (signVector f v) := faceSet_subset_faceSpan h.symm
    have h4 := AffineSubspace.vsub_mem_direction h2 h3
    rw [Submodule.finrank_eq_zero.1 ((h1 v).1 hv).2, Submodule.mem_bot] at h4
    exact vsub_eq_zero_iff_eq.1 h4
  · obtain ⟨⟨v, rfl⟩, h2⟩ := hσ
    exact ⟨v, (h1 v).2 h2, rfl⟩

omit hinj in
/-- A face is an edge if and only if it lies on exactly one line. -/
private theorem faceDim_eq_one {i : Fin n} {x : ℝ²} (hx : ∀ j, f j x = 0 ↔ j = i) :
    faceDim f (signVector f x) = 1 := by
  rw [faceDim, faceSpan_eq_hyperplane (i := i) fun j => signVector_eq_zero_iff.trans (hx j)]
  exact finrank_direction_hyperplane finrank_plane (hf i)

private theorem ncard_cellEdges {τ : Fin n → SignType} (hτ : τ ∈ faces f) :
    (cellEdges (lineSet f) (faceSet f τ)).ncard = (cellFaces f 1 τ).ncard := by
  classical
  have hd := finrank_plane
  have h1 : ∀ i x, (∀ j, f j x = 0 ↔ j = i) →
      connectedComponentIn {y | y ∈ hyperplane (f i) ∧
        ∀ ℓ' ∈ lineSet f, ℓ' ≠ hyperplane (f i) → y ∉ ℓ'} x = faceSet f (signVector f x) := by
    intro i x hx
    have h2 : flat f ⊤ {i} = hyperplane (f i) := by
      ext y
      simp [mem_flat, mem_hyperplane]
    have h3 : ∀ j, flat f ⊤ {i} ≤ hyperplane (f j) ↔ j = i := fun j => by
      rw [h2]
      exact ⟨fun h => hinj (hyperplane_eq_of_le hd (hf i) (hf j) ((hx i).2 rfl) h).symm,
        fun h => h ▸ le_rfl⟩
    have h4 := connectedComponentIn_flat (f := f) (t := {i}) (x := x)
      (h2 ▸ mem_hyperplane.2 ((hx i).2 rfl)) fun j hj h => hj ((h3 j).2 ((hx j).1 h))
    rw [← h4]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, h2, SetLike.mem_coe, Set.mem_iUnion, not_exists]
    refine and_congr_right fun _ => ?_
    rw [forall_lineSet (p := fun ℓ' => ℓ' ≠ hyperplane (f i) → y ∉ ℓ')]
    refine forall_congr' fun j => imp_congr_left (hinj.ne_iff.trans ?_)
    rw [← h2]
    exact (h3 j).not.symm
  have h2 : cellEdges (lineSet f) (faceSet f τ) = faceSet f '' cellFaces f 1 τ := by
    have hsub : ∀ x, faceSet f (signVector f x) ⊆ closure (faceSet f τ) ↔ signVector f x ≤ₛ τ :=
      fun x => ⟨fun h => (mem_closure_iff hτ).1 (h rfl), fun h y hy =>
        (mem_closure_iff hτ).2 (by rwa [show signVector f y = signVector f x from hy])⟩
    ext e
    constructor
    · rintro ⟨h, ℓ, hℓ, x, hx, hx', rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hℓ
      have h3 : ∀ j, f j x = 0 ↔ j = i := fun j => ⟨fun hj => by_contra fun hne =>
        forall_lineSet.1 hx' j (hinj.ne hne) (mem_hyperplane.2 hj),
        fun hj => hj ▸ mem_hyperplane.1 hx⟩
      rw [h1 i x h3] at h ⊢
      exact ⟨_, ⟨⟨x, rfl⟩, (hsub x).1 h, faceDim_eq_one hf h3⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, rfl⟩, h, h0⟩, rfl⟩
      obtain ⟨i, hi⟩ : ∃ i, f i x = 0 := by
        by_contra! h3
        have h4 : faceSpan f (signVector f x) = ⊤ := by
          ext y
          simp [mem_faceSpan, signVector_eq_zero_iff, h3]
        rw [faceDim, h4, AffineSubspace.direction_top, finrank_top, hd] at h0
        omega
      have h3 : ∀ j, f j x = 0 ↔ j = i := fun j => ⟨fun hj => by_contra fun hne => by
        rw [(faceDim_eq_zero_iff hf hinj x).2 ⟨j, i, hne, hj, hi⟩] at h0
        omega, fun hj => hj ▸ hi⟩
      refine ⟨(hsub x).2 h, _, Finset.mem_image_of_mem _ (Finset.mem_univ i), x,
        mem_hyperplane.2 hi, ?_, (h1 i x h3).symm⟩
      exact forall_lineSet.2 fun j hj hjx => hj (congrArg (fun k => hyperplane (f k))
        ((h3 j).1 (mem_hyperplane.1 hjx)))
  rw [h2, Set.InjOn.ncard_image (injOn_faceSet.mono fun σ hσ => (mem_cellFaces.1 hσ).1)]

end Lines

/-! ### The maximum -/

/-- A set of `n` lines as the set of the zero sets of `n` forms. -/
private theorem exists_lineSet_eq {L : Finset (AffineSubspace ℝ ℝ²)} (hn : L.card = n)
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) : ∃ f : Fin n → ℝ² →ᵃ[ℝ] ℝ,
      (∀ i, (f i).linear ≠ 0) ∧ (Function.Injective fun i => hyperplane (f i)) ∧
        lineSet f = L := by
  let e := (L.equivFinOfCardEq hn).symm
  choose f a b h1 h2 h3 using fun i => exists_normalized_form (e i).1 (hL _ (e i).2)
  have h4 : ∀ i, hyperplane (f i) = (e i).1 := fun i => by
    ext x
    rw [mem_hyperplane, h3]
  refine ⟨f, fun i h => ?_, fun i j h => e.injective (Subtype.ext ?_), ?_⟩
  · have h5 := h2 i !₂[a i, b i]
    rw [h] at h5
    simp only [LinearMap.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h5
    nlinarith [h1 i]
  · exact (h4 i).symm.trans (Eq.trans h (h4 j))
  · ext ℓ
    simp only [lineSet, Finset.mem_image, Finset.mem_univ, true_and, h4]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hℓ => ⟨e.symm ⟨ℓ, hℓ⟩, by simp⟩⟩

/-- The transfer of the maximum to sets of lines, for a number `w L S` that counts the `k`-faces of
the cell `S`. -/
private theorem isGreatest_aux (k m n : ℕ) (w : Finset (AffineSubspace ℝ ℝ²) → Set ℝ² → ℕ)
    (hw : ∀ f : Fin n → ℝ² →ᵃ[ℝ] ℝ, (∀ i, (f i).linear ≠ 0) →
      (Function.Injective fun i => hyperplane (f i)) → ∀ τ ∈ faces f,
        w (lineSet f) (faceSet f τ) = (cellFaces f k τ).ncard) :
    (∀ (L : Finset (AffineSubspace ℝ ℝ²)) (C : Finset (Set ℝ²)), L.card = n →
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) → (C : Set (Set ℝ²)) ⊆ lineCells L → C.card ≤ m →
        ∑ S ∈ C, w L S ≤ maxCellFaces k m n) ∧
      ∃ (L : Finset (AffineSubspace ℝ ℝ²)) (C : Finset (Set ℝ²)), L.card = n ∧
        (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ (C : Set (Set ℝ²)) ⊆ lineCells L ∧
          C.card = min m (n.choose 2 + n + 1) ∧ ∑ S ∈ C, w L S = maxCellFaces k m n := by
  classical
  have hd := finrank_plane
  constructor
  · intro L C hn hL hC hm
    obtain ⟨f, hf, hinj, rfl⟩ := exists_lineSet_eq hn hL
    rw [lineCells_lineSet] at hC
    obtain ⟨D, hD, rfl⟩ := Finset.subset_set_image_iff.1 hC
    have h1 : Set.InjOn (faceSet f) D :=
      injOn_faceSet.mono fun τ hτ => regions_subset_faces (hD hτ)
    rw [Finset.card_image_of_injOn h1] at hm
    rw [Finset.sum_image h1, Finset.sum_congr rfl fun τ hτ =>
      hw f hf hinj τ (regions_subset_faces (hD hτ))]
    have := sum_ncard_cellFaces_le_maxCellFaces f hD hm k
    rwa [Fintype.card_fin] at this
  · obtain ⟨f, hf, D, hD, hm, h⟩ := exists_sum_eq_maxCellFaces k m n
    have hlin := hf.linear_ne_zero (by omega)
    have hinj := hf.injective_hyperplane (by omega)
    have h1 : Set.InjOn (faceSet f) D :=
      injOn_faceSet.mono fun τ hτ => regions_subset_faces (hD hτ)
    refine ⟨lineSet f, D.image (faceSet f), ?_, ?_, ?_, ?_, ?_⟩
    · rw [lineSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · exact forall_lineSet.2 fun i => finrank_direction_hyperplane hd (hlin i)
    · rw [lineCells_lineSet, Finset.coe_image]
      exact Set.image_mono hD
    · rw [Finset.card_image_of_injOn h1, hm]
    · rw [Finset.sum_image h1, ← h]
      exact Finset.sum_congr rfl fun τ hτ => hw f hlin hinj τ (regions_subset_faces (hD hτ))

/-- **The largest number of vertices of at most `m` cells** in an arrangement of `n` lines. -/
theorem isGreatest_vertices (m n : ℕ) : IsGreatest
    {N | ∃ (L : Finset (AffineSubspace ℝ ℝ²)) (C : Finset (Set ℝ²)), L.card = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ (C : Set (Set ℝ²)) ⊆ lineCells L ∧ C.card ≤ m ∧
        ∑ S ∈ C, (cellVertices L S).ncard = N} (maxCellFaces 0 m n) := by
  obtain ⟨h1, L, C, hn, hL, hC, hm, h⟩ := isGreatest_aux 0 m n
    (fun L S => (cellVertices L S).ncard) fun f hf hinj τ hτ => ncard_cellVertices hf hinj hτ
  refine ⟨⟨L, C, hn, hL, hC, hm ▸ min_le_left _ _, h⟩, ?_⟩
  rintro _ ⟨L, C, hn, hL, hC, hm, rfl⟩
  exact h1 L C hn hL hC hm

/-- **The largest number of edges of at most `m` cells** in an arrangement of `n` lines. -/
theorem isGreatest_edges (m n : ℕ) : IsGreatest
    {N | ∃ (L : Finset (AffineSubspace ℝ ℝ²)) (C : Finset (Set ℝ²)), L.card = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ (C : Set (Set ℝ²)) ⊆ lineCells L ∧ C.card ≤ m ∧
        ∑ S ∈ C, (cellEdges L S).ncard = N} (maxCellFaces 1 m n) := by
  obtain ⟨h1, L, C, hn, hL, hC, hm, h⟩ := isGreatest_aux 1 m n
    (fun L S => (cellEdges L S).ncard) fun f hf hinj τ hτ => ncard_cellEdges hf hinj hτ
  refine ⟨⟨L, C, hn, hL, hC, hm ▸ min_le_left _ _, h⟩, ?_⟩
  rintro _ ⟨L, C, hn, hL, hC, hm, rfl⟩
  exact h1 L C hn hL hC hm

/-- The largest number of vertices of exactly `m` cells in an arrangement of `n` lines. The number
`C(n, 2) + n + 1` is the largest number of cells of such an arrangement. -/
theorem isGreatest_vertices_eq (hm : m ≤ n.choose 2 + n + 1) : IsGreatest
    {N | ∃ (L : Finset (AffineSubspace ℝ ℝ²)) (C : Finset (Set ℝ²)), L.card = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ (C : Set (Set ℝ²)) ⊆ lineCells L ∧ C.card = m ∧
        ∑ S ∈ C, (cellVertices L S).ncard = N} (maxCellFaces 0 m n) := by
  obtain ⟨-, L, C, hn, hL, hC, hm', h⟩ := isGreatest_aux 0 m n
    (fun L S => (cellVertices L S).ncard) fun f hf hinj τ hτ => ncard_cellVertices hf hinj hτ
  refine ⟨⟨L, C, hn, hL, hC, hm'.trans (min_eq_left hm), h⟩, ?_⟩
  rintro _ ⟨L, C, hn, hL, hC, hm, rfl⟩
  exact (isGreatest_vertices m n).2 ⟨L, C, hn, hL, hC, hm.le, rfl⟩

/-- The largest number of edges of exactly `m` cells in an arrangement of `n` lines. The number
`C(n, 2) + n + 1` is the largest number of cells of such an arrangement. -/
theorem isGreatest_edges_eq (hm : m ≤ n.choose 2 + n + 1) : IsGreatest
    {N | ∃ (L : Finset (AffineSubspace ℝ ℝ²)) (C : Finset (Set ℝ²)), L.card = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ (C : Set (Set ℝ²)) ⊆ lineCells L ∧ C.card = m ∧
        ∑ S ∈ C, (cellEdges L S).ncard = N} (maxCellFaces 1 m n) := by
  obtain ⟨-, L, C, hn, hL, hC, hm', h⟩ := isGreatest_aux 1 m n
    (fun L S => (cellEdges L S).ncard) fun f hf hinj τ hτ => ncard_cellEdges hf hinj hτ
  refine ⟨⟨L, C, hn, hL, hC, hm'.trans (min_eq_left hm), h⟩, ?_⟩
  rintro _ ⟨L, C, hn, hL, hC, hm, rfl⟩
  exact (isGreatest_edges m n).2 ⟨L, C, hn, hL, hC, hm.le, rfl⟩

end TopComb.AffineArrangement
