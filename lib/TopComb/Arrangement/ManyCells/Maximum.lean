module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.ManyCells.VertexCounts
public import TopComb.Arrangement.Zones.Perturbation

/-!
# The largest number of vertices and edges of `m` cells

For natural numbers `m` and `n` let `maxCellFaces k m n` be the largest sum of the numbers of
`k`-dimensional faces of at most `m` different cells in an arrangement of `n` different lines in the
plane. For `k = 0` these are the vertices and for `k = 1` the edges; a face of several of the cells
is counted for each of them. If there are arrangements of `n` lines with at least `m` cells, that is
for `m ≤ C(n, 2) + n + 1`, then the maximum is attained by exactly `m` cells.

## Main definitions

* `AffineArrangement.maxCellFaces k m n`.

## Main results

* `AffineArrangement.exists_simple_cells`: every arrangement can be moved into general position such
  that its cells remain cells, with at least as many faces of every dimension.
* `AffineArrangement.sum_ncard_cellFaces_le_maxCellFaces`: the maximum is a bound for all families
  of forms, which may be constant or repeated.
* `AffineArrangement.exists_sum_eq_maxCellFaces`: **the maximum is attained** by `m` cells of an
  arrangement in general position, or by all of its cells.
* `AffineArrangement.maxCellFaces_mono`: the maximum is monotone in `m` and in `n`.
* `AffineArrangement.maxCellFaces_zero_le_one`: `m` cells have at most as many vertices as edges.
* `AffineArrangement.maxCellFaces_zero_le`, `AffineArrangement.maxCellFaces_zero_eq`: the maximal
  number of vertices is at most `4 C(n, 2)`, with equality for `m ≥ C(n, 2) + n + 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.1.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

/-! ### Perturbation -/

section General

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι]

/-- **Moving an arrangement into general position**: the cells remain cells, with the same signs and
with at least as many faces of every dimension. -/
theorem exists_simple_cells (hd : 0 < finrank K V) (f : ι → V →ᵃ[K] K) :
    ∃ F : ι → V →ᵃ[K] K, IsGeneralPosition F ∧ regions f ⊆ regions F ∧
      ∀ τ ∈ regions f, ∀ k, (cellFaces f k τ).ncard ≤ (cellFaces F k τ).ncard := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos hd
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  obtain ⟨l, hl⟩ := exists_ne (0 : Dual K V)
  obtain ⟨F, hF, -, h⟩ := exists_simple_perturbation_cells f (g := l.toAffineMap) (by simpa)
  refine ⟨fun i => F (some i), hF.comp_some, fun τ hτ => ?_, fun τ hτ k => ?_⟩
  · obtain ⟨ρ, hρ, -, h2, -⟩ := h τ hτ τ (regions_subset_faces hτ) (.refl τ)
    have h0 := (mem_regions_iff.1 hτ).2
    obtain rfl : ρ = τ := funext fun i => h2.eq_of_ne_zero i (h0 i)
    exact mem_regions_iff.2 ⟨hρ, h0⟩
  · choose! G hG h1 h2 h3 using h τ hτ
    refine Set.ncard_le_ncard_of_injOn G (fun σ hσ => ⟨hG σ hσ.1 hσ.2.1, h1 σ hσ.1 hσ.2.1,
      (h3 σ hσ.1 hσ.2.1).trans hσ.2.2⟩) (fun σ hσ σ' hσ' he => ?_) (Set.toFinite _)
    exact (h2 σ hσ.1 hσ.2.1).eq (he ▸ h2 σ' hσ'.1 hσ'.2.1) hσ.1 hσ'.1

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem IsGeneralPosition.linear_ne_zero {f : ι → V →ᵃ[K] K} [FiniteDimensional K V]
    (hf : IsGeneralPosition f) (hd : 1 ≤ finrank K V) (i : ι) : (f i).linear ≠ 0 := by
  have h1 := hf.linearIndepOn (t := {i}) (by simpa)
  rw [Finset.coe_singleton] at h1
  exact h1.ne_zero (Set.mem_singleton i)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem IsGeneralPosition.injective_hyperplane {f : ι → V →ᵃ[K] K}
    (hf : IsGeneralPosition f) (hd : 1 ≤ finrank K V) :
    Function.Injective fun i => hyperplane (f i) := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := ((hf {i}).1 (by simpa)).1
  refine hf.not_flat_le hx (i := j) (by simpa using Ne.symm hne) fun y hy => ?_
  have h1 : y ∈ hyperplane (f i) := mem_hyperplane.2 ((mem_flat.1 hy).2 i (by simp))
  have hij : hyperplane (f i) = hyperplane (f j) := hij
  rwa [hij] at h1

end General

/-! ### The maximum -/

/-- The euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The largest number of `k`-faces of `m` cells** in an arrangement of `n` different lines in the
plane: the largest sum of the numbers of `k`-dimensional faces of at most `m` different cells. The
vertices are the faces of dimension `0`, the edges those of dimension `1`. -/
noncomputable def maxCellFaces (k m n : ℕ) : ℕ :=
  sSup {N | ∃ f : Fin n → ℝ² →ᵃ[ℝ] ℝ, (∀ i, (f i).linear ≠ 0) ∧
    (Function.Injective fun i => hyperplane (f i)) ∧
    ∃ C : Finset (Fin n → SignType), (C : Set (Fin n → SignType)) ⊆ regions f ∧ C.card ≤ m ∧
      ∑ τ ∈ C, (cellFaces f k τ).ncard = N}

private theorem finrank_plane : finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin

variable {ι : Type*} [Fintype ι] {k m m' n n' : ℕ}

private theorem bddAbove_counts (k m n : ℕ) :
    BddAbove {N | ∃ f : Fin n → ℝ² →ᵃ[ℝ] ℝ, (∀ i, (f i).linear ≠ 0) ∧
      (Function.Injective fun i => hyperplane (f i)) ∧
      ∃ C : Finset (Fin n → SignType), (C : Set (Fin n → SignType)) ⊆ regions f ∧ C.card ≤ m ∧
        ∑ τ ∈ C, (cellFaces f k τ).ncard = N} := by
  refine ⟨m * Nat.card (Fin n → SignType), ?_⟩
  rintro _ ⟨f, -, -, C, -, hC, rfl⟩
  refine (Finset.sum_le_card_nsmul _ _ (Nat.card (Fin n → SignType)) fun τ _ => ?_).trans ?_
  · rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hC

/-- **The maximum bounds all families of forms**: the forms may be constant, and the lines may be
repeated. -/
theorem sum_ncard_cellFaces_le_maxCellFaces (f : ι → ℝ² →ᵃ[ℝ] ℝ) {C : Finset (ι → SignType)}
    (hC : (C : Set (ι → SignType)) ⊆ regions f) (hm : C.card ≤ m) (k : ℕ) :
    ∑ τ ∈ C, (cellFaces f k τ).ncard ≤ maxCellFaces k m (Fintype.card ι) := by
  classical
  -- the index set `Fin n`
  have key : ∀ n (f : Fin n → ℝ² →ᵃ[ℝ] ℝ) (C : Finset (Fin n → SignType)),
      (C : Set (Fin n → SignType)) ⊆ regions f → C.card ≤ m →
        ∑ τ ∈ C, (cellFaces f k τ).ncard ≤ maxCellFaces k m n := by
    intro n f C hC hm
    have hd := finrank_plane
    obtain ⟨F, hF, h1, h2⟩ := exists_simple_cells (by omega) f
    refine (Finset.sum_le_sum fun τ hτ => h2 τ (hC hτ) k).trans ?_
    exact le_csSup (bddAbove_counts k m n) ⟨F, hF.linear_ne_zero (by omega),
      hF.injective_hyperplane (by omega), C, hC.trans h1, hm, rfl⟩
  let e := Fintype.equivFin ι
  let E : (ι → SignType) ≃ (Fin (Fintype.card ι) → SignType) := e.arrowCongr (Equiv.refl _)
  have hE : ∀ σ i, E σ (e i) = σ i := fun σ i => by simp [E]
  let f' : Fin (Fintype.card ι) → ℝ² →ᵃ[ℝ] ℝ := fun i => f (e.symm i)
  have h1 : ∀ x, signVector f' x = E (signVector f x) := fun x => funext fun i => by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [hE]
    simp [signVector, f']
  have h2 : ∀ σ, E σ ∈ faces f' ↔ σ ∈ faces f := fun σ => by
    simp only [faces, Set.mem_range, h1, E.injective.eq_iff]
  have h3 : ∀ σ, faceDim f' (E σ) = faceDim f σ := fun σ => by
    have : faceSpan f' (E σ) = faceSpan f σ := by
      ext x
      rw [mem_faceSpan, mem_faceSpan, e.symm.forall_congr_left]
      simp [hE, f']
    rw [faceDim, faceDim, this]
  have h4 : ∀ τ, (cellFaces f k τ).ncard = (cellFaces f' k (E τ)).ncard := fun τ => by
    refine Set.ncard_congr (fun σ _ => E σ) (fun σ hσ => ⟨(h2 σ).2 hσ.1, fun i => ?_,
      (h3 σ).trans hσ.2.2⟩) (fun σ σ' _ _ h => E.injective h) fun σ hσ => ?_
    · obtain ⟨i, rfl⟩ := e.surjective i
      rw [hE, hE]
      exact hσ.2.1 i
    · obtain ⟨σ, rfl⟩ := E.surjective σ
      refine ⟨σ, ⟨(h2 σ).1 hσ.1, fun i hi => ?_, (h3 σ).symm.trans hσ.2.2⟩, rfl⟩
      have := hσ.2.1 (e i)
      rw [hE, hE] at this
      exact this hi
  have h5 := key _ f' (C.map E.toEmbedding) ?_ (by rwa [Finset.card_map])
  · rw [Finset.sum_map] at h5
    exact (Finset.sum_congr rfl fun τ _ => h4 τ).trans_le h5
  · intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hσ)
    obtain ⟨h6, h7⟩ := mem_regions_iff.1 (hC hτ)
    refine mem_regions_iff.2 ⟨(h2 τ).2 h6, fun i => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    exact (hE τ i).symm ▸ h7 i

theorem ncard_regions_of_finrank_eq_two {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] {f : ι → V →ᵃ[K] K}
    (hd : finrank K V = 2) (hf : IsGeneralPosition f) :
    (regions f).ncard = (Fintype.card ι).choose 2 + Fintype.card ι + 1 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  rw [hf.ncard_regions, hd]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    Nat.choose_one_right]
  omega

variable (k m n) in
/-- **The maximum is attained** by an arrangement in general position, and by exactly `m` cells if
`m` is at most the number `C(n, 2) + n + 1` of all cells of this arrangement. -/
theorem exists_sum_eq_maxCellFaces : ∃ f : Fin n → ℝ² →ᵃ[ℝ] ℝ, IsGeneralPosition f ∧
    ∃ C : Finset (Fin n → SignType), (C : Set (Fin n → SignType)) ⊆ regions f ∧
      C.card = min m (n.choose 2 + n + 1) ∧
        ∑ τ ∈ C, (cellFaces f k τ).ncard = maxCellFaces k m n := by
  classical
  have hd := finrank_plane
  have h0 : {N | ∃ f : Fin n → ℝ² →ᵃ[ℝ] ℝ, (∀ i, (f i).linear ≠ 0) ∧
      (Function.Injective fun i => hyperplane (f i)) ∧
      ∃ C : Finset (Fin n → SignType), (C : Set (Fin n → SignType)) ⊆ regions f ∧ C.card ≤ m ∧
        ∑ τ ∈ C, (cellFaces f k τ).ncard = N}.Nonempty := by
    obtain ⟨f, hf⟩ := exists_isGeneralPosition (Fin n) ℝ ℝ²
    exact ⟨_, f, hf.linear_ne_zero (by omega), hf.injective_hyperplane (by omega), ∅, by simp,
      by simp, rfl⟩
  obtain ⟨f, -, -, C, hC, hm, h⟩ := Nat.sSup_mem h0 (bddAbove_counts k m n)
  obtain ⟨F, hF, h1, h2⟩ := exists_simple_cells (by omega) f
  obtain ⟨R, hR⟩ := (Set.toFinite (regions F)).exists_finset_coe
  have hRc : R.card = n.choose 2 + n + 1 := by
    rw [← Set.ncard_coe_finset, hR, ncard_regions_of_finrank_eq_two hd hF, Fintype.card_fin]
  have hCR : C ⊆ R := fun τ hτ => by
    rw [← Finset.mem_coe, hR]
    exact h1 (hC hτ)
  obtain ⟨D, hCD, hDR, hD⟩ := Finset.exists_subsuperset_card_eq (n := min m (n.choose 2 + n + 1))
    hCR (le_min hm (hRc ▸ Finset.card_le_card hCR)) (hRc ▸ min_le_right _ _)
  have hDr : (D : Set (Fin n → SignType)) ⊆ regions F := hR ▸ Finset.coe_subset.2 hDR
  refine ⟨F, hF, D, hDr, hD, le_antisymm ?_ ?_⟩
  · have := sum_ncard_cellFaces_le_maxCellFaces (m := m) F hDr (hD ▸ min_le_left _ _) k
    rwa [Fintype.card_fin] at this
  · refine h.symm.trans_le ?_
    exact (Finset.sum_le_sum fun τ hτ => h2 τ (hC hτ) k).trans
      (Finset.sum_le_sum_of_subset hCD)

/-- An upper bound for the maximum has to be proved for arrangements in general position only. -/
theorem maxCellFaces_le_iff {N : ℕ} : maxCellFaces k m n ≤ N ↔
    ∀ f : Fin n → ℝ² →ᵃ[ℝ] ℝ, IsGeneralPosition f → ∀ C : Finset (Fin n → SignType),
      (C : Set (Fin n → SignType)) ⊆ regions f → C.card ≤ m →
        ∑ τ ∈ C, (cellFaces f k τ).ncard ≤ N := by
  constructor
  · intro h f _ C hC hm
    have := sum_ncard_cellFaces_le_maxCellFaces f hC hm k
    rw [Fintype.card_fin] at this
    exact this.trans h
  · intro h
    obtain ⟨f, hf, C, hC, hm, h1⟩ := exists_sum_eq_maxCellFaces k m n
    exact h1 ▸ h f hf C hC (hm ▸ min_le_left _ _)

private theorem maxCellFaces_succ_le (k m n : ℕ) :
    maxCellFaces k m n ≤ maxCellFaces k m (n + 1) := by
  classical
  refine maxCellFaces_le_iff.2 fun f _ C hC hm => ?_
  -- add a constant form
  let g : Option (Fin n) → ℝ² →ᵃ[ℝ] ℝ := fun o => o.elim (AffineMap.const ℝ ℝ² 1) f
  let E : (Fin n → SignType) → Option (Fin n) → SignType := fun σ o => o.elim 1 σ
  have hE : Function.Injective E := fun σ σ' h => funext fun i => congrFun h (some i)
  have h1 : ∀ x, signVector g x = E (signVector f x) := fun x => funext fun o => by
    cases o
    · simp [signVector, g, E]
    · rfl
  have h2 : ∀ σ, E σ ∈ faces g ↔ σ ∈ faces f := fun σ => by
    simp only [faces, Set.mem_range, h1, hE.eq_iff]
  have h3 : ∀ σ, faceDim g (E σ) = faceDim f σ := fun σ => by
    have : faceSpan g (E σ) = faceSpan f σ := by
      ext x
      rw [mem_faceSpan, mem_faceSpan, Option.forall]
      simp [g, E]
    rw [faceDim, faceDim, this]
  have h4 : ∀ τ ∈ C, (cellFaces f k τ).ncard ≤ (cellFaces g k (E τ)).ncard := fun τ _ => by
    refine Set.ncard_le_ncard_of_injOn E (fun σ hσ => ⟨(h2 σ).2 hσ.1, fun o => ?_,
      (h3 σ).trans hσ.2.2⟩) hE.injOn (Set.toFinite _)
    cases o
    · exact fun _ => rfl
    · exact hσ.2.1 _
  have h5 := sum_ncard_cellFaces_le_maxCellFaces (m := m) g (C := C.map ⟨E, hE⟩) ?_
    (by rwa [Finset.card_map]) k
  · rw [Finset.sum_map, Fintype.card_option, Fintype.card_fin] at h5
    exact (Finset.sum_le_sum h4).trans h5
  · intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hσ)
    obtain ⟨h6, h7⟩ := mem_regions_iff.1 (hC hτ)
    refine mem_regions_iff.2 ⟨(h2 τ).2 h6, fun o => ?_⟩
    cases o
    · exact one_ne_zero
    · exact h7 _

/-- The maximum is monotone in the number of cells and in the number of lines. -/
theorem maxCellFaces_mono (hm : m ≤ m') (hn : n ≤ n') :
    maxCellFaces k m n ≤ maxCellFaces k m' n' := by
  refine le_trans ?_ (monotone_nat_of_le_succ (f := maxCellFaces k m') (maxCellFaces_succ_le k m')
    hn)
  refine maxCellFaces_le_iff.2 fun f _ C hC hC' => ?_
  have := sum_ncard_cellFaces_le_maxCellFaces f hC (hC'.trans hm) k
  rwa [Fintype.card_fin] at this

/-- The largest number of edges of `m` cells in terms of the sides. -/
theorem maxCellFaces_one_le_iff {N : ℕ} : maxCellFaces 1 m n ≤ N ↔
    ∀ f : Fin n → ℝ² →ᵃ[ℝ] ℝ, IsGeneralPosition f → ∀ C : Finset (Fin n → SignType),
      (C : Set (Fin n → SignType)) ⊆ regions f → C.card ≤ m → ∑ τ ∈ C, (sides f τ).card ≤ N := by
  have hd := finrank_plane
  rw [maxCellFaces_le_iff]
  refine forall₂_congr fun f hf => forall₃_congr fun C hC _ => ?_
  rw [Finset.sum_congr rfl fun τ hτ => ncard_cellFaces_one hd (hf.linear_ne_zero (by omega))
    (hf.injective_hyperplane (by omega)) (hC hτ)]

/-- **Vertices and edges**: `m` cells have at most as many vertices as edges. -/
theorem maxCellFaces_zero_le_one (m n : ℕ) : maxCellFaces 0 m n ≤ maxCellFaces 1 m n :=
  maxCellFaces_le_iff.2 fun f hf C hC hm =>
    (Finset.sum_le_sum fun _ hτ => hf.ncard_cellFaces_zero_le finrank_plane (hC hτ)).trans
      (maxCellFaces_one_le_iff.1 le_rfl f hf C hC hm)

/-- **All cells**: `m` cells in an arrangement of `n` lines have at most `4 C(n, 2)` vertices. -/
theorem maxCellFaces_zero_le (m n : ℕ) : maxCellFaces 0 m n ≤ 4 * n.choose 2 := by
  refine maxCellFaces_le_iff.2 fun f hf C hC _ => ?_
  obtain ⟨R, hR⟩ := (Set.toFinite (regions f)).exists_finset_coe
  have h1 := hf.sum_ncard_cellFaces_zero finrank_plane hR
  rw [Fintype.card_fin] at h1
  exact h1 ▸ Finset.sum_le_sum_of_subset (Finset.coe_subset.1 (hR ▸ hC))

/-- An arrangement of `n` lines has at most `C(n, 2)` vertices, so each cell has at most this number
of vertices. -/
theorem maxCellFaces_zero_le_mul (m n : ℕ) : maxCellFaces 0 m n ≤ m * n.choose 2 := by
  refine maxCellFaces_le_iff.2 fun f hf C _ hm => ?_
  have h1 := hf.ncard_vertices
  rw [finrank_plane, Fintype.card_fin] at h1
  refine (Finset.sum_le_card_nsmul _ _ (n.choose 2) fun τ _ => ?_).trans ?_
  · rw [← h1]
    exact Set.ncard_le_ncard (fun σ hσ => ⟨hσ.1, hσ.2.2⟩) (Set.toFinite _)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hm

/-- Each cell in an arrangement of `n` lines has at most `n` edges. -/
theorem maxCellFaces_one_le_mul (m n : ℕ) : maxCellFaces 1 m n ≤ m * n := by
  refine maxCellFaces_one_le_iff.2 fun f _ C _ hm => ?_
  refine (Finset.sum_le_card_nsmul _ _ n fun τ _ => ?_).trans (Nat.mul_le_mul_right _ hm)
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- **All cells**: for `m ≥ C(n, 2) + n + 1`, the largest number of vertices of `m` cells is
`4 C(n, 2)`. -/
theorem maxCellFaces_zero_eq (hm : n.choose 2 + n + 1 ≤ m) :
    maxCellFaces 0 m n = 4 * n.choose 2 := by
  refine le_antisymm (maxCellFaces_zero_le m n) ?_
  obtain ⟨f, hf⟩ := exists_isGeneralPosition (Fin n) ℝ ℝ²
  obtain ⟨R, hR⟩ := (Set.toFinite (regions f)).exists_finset_coe
  have h1 := hf.sum_ncard_cellFaces_zero finrank_plane hR
  rw [Fintype.card_fin] at h1
  have h2 : R.card = n.choose 2 + n + 1 := by
    rw [← Set.ncard_coe_finset, hR, ncard_regions_of_finrank_eq_two finrank_plane hf,
      Fintype.card_fin]
  have h3 := sum_ncard_cellFaces_le_maxCellFaces (m := m) f hR.subset (h2.trans_le hm) 0
  rwa [h1, Fintype.card_fin] at h3

end TopComb.AffineArrangement
