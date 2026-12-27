module

public import TopComb.Arrangement.Zones.Perturbation
public import TopComb.Arrangement.Zones.SimpleZones

/-!
# The zone theorem

The zone of a hyperplane in an arrangement of `n ≥ 1` hyperplanes in dimension `d ≥ 1` has at most
`24 ^ d (d - 1)! n ^ (d - 1)` faces, of all dimensions together. The arrangement need not be simple,
and the hyperplane may belong to it. For the proof the hyperplane is replaced by two parallel
hyperplanes close to it; every face of the zone belongs to a cell that meets one of them. The
arrangement is then moved into general position together with this hyperplane.

The bound also holds, with a larger constant, for the sum of the numbers of faces of the cells that
meet a hyperplane. Here a face is counted for every cell to which it belongs. In the plane the cells
that meet a line have at most `5 n` edges, and the sum of the numbers of their edges is at most
`10 n`. The same bounds hold for a subset of a line, for example a segment. For a set in the union
of several lines, such as the boundary of a triangle, the bounds for the lines are added.

## Main results

* `AffineArrangement.ncard_zone_le`: **the zone theorem**.
* `AffineArrangement.two_mul_ncard_facesOfCellsMeeting_le`: the faces of the cells that meet a
  hyperplane.
* `AffineArrangement.two_mul_ncard_cell_face_pairs_le`: the sum of the numbers of faces of these
  cells.
* `AffineArrangement.ncard_edges_facesOfCellsMeeting_le`,
  `AffineArrangement.ncard_cell_edge_pairs_le`, `AffineArrangement.ncard_cell_edge_pairs_le_mul`,
  `AffineArrangement.ncard_edges_zone_le`: the bounds in the plane.
* `AffineArrangement.ncard_cells_zone_le`: the cells of the zone.

## References

* B. Chazelle, L. J. Guibas, D. T. Lee, *The power of geometric duality*, BIT 25 (1985), 76–90.
* H. Edelsbrunner, R. Seidel, M. Sharir, *On the zone theorem for hyperplane arrangements*,
  SIAM J. Comput. 22 (1993), 418–429.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 6.4.1.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector Nat

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [Fintype ι]
  {f : ι → V →ᵃ[K] K} {g : V →ᵃ[K] K} {G : Set V} {σ : ι → SignType}

/-! ### Pairs of a cell and a face -/

/-- A sign vector with `e` zeros conforms to at most `2 ^ e` sign vectors without zeros. -/
private theorem ncard_conforms_le (σ : ι → SignType) :
    {τ : ι → SignType | (∀ i, τ i ≠ 0) ∧ σ ≤ₛ τ}.ncard ≤
      2 ^ (Finset.univ.filter fun i => σ i = 0).card := by
  classical
  have h1 : (Set.univ : Set ((Finset.univ.filter fun i => σ i = 0) → Bool)).ncard =
      2 ^ (Finset.univ.filter fun i => σ i = 0).card := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_bool]
  rw [← h1]
  refine Set.ncard_le_ncard_of_injOn (fun τ i => decide (τ i = 1)) (fun _ _ => Set.mem_univ _)
    (fun τ hτ τ' hτ' h => funext fun i => ?_) (Set.toFinite _)
  by_cases hi : σ i = 0
  · have h2 := congrFun h ⟨i, by simpa using hi⟩
    have h3 := hτ.1 i
    have h4 := hτ'.1 i
    simp only [decide_eq_decide] at h2
    revert h2 h3 h4
    generalize τ i = a
    generalize τ' i = b
    revert a b
    decide
  · rw [← hτ.2 i hi, ← hτ'.2 i hi]

/-- If every face with the property `P` lies in at most `e` of the hyperplanes, then the number of
the pairs of a cell that meets `G` and a face of it with the property `P` is at most `2 ^ e` times
the number of these faces. -/
private theorem ncard_pairs_le_mul {P : (ι → SignType) → Prop} {e : ℕ}
    (hP : ∀ σ ∈ faces f, P σ → (Finset.univ.filter fun i => σ i = 0).card ≤ e) :
    {q : (ι → SignType) × (ι → SignType) | q.1 ∈ cellsMeeting f G ∧ q.2 ∈ faces f ∧
      q.2 ≤ₛ q.1 ∧ P q.2}.ncard ≤ 2 ^ e * {σ ∈ facesOfCellsMeeting f G | P σ}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card' {q : (ι → SignType) × (ι → SignType) | _},
    Set.ncard_eq_toFinset_card' {σ ∈ facesOfCellsMeeting f G | P σ}]
  refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun q hq => ?_) _
    fun σ hσ => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := Set.mem_toFinset.1 hq
    exact Set.mem_toFinset.2 ⟨⟨h2, q.1, h1, h3⟩, h4⟩
  · obtain ⟨h1, h2⟩ := Set.mem_toFinset.1 hσ
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (hP σ h1.1 h2))
    refine le_trans ?_ (ncard_conforms_le σ)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Prod.fst (fun q hq => ?_) (fun q hq q' hq' h => ?_)
      (Set.toFinite _)
    · obtain ⟨h3, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      obtain ⟨h4, -, h5, -⟩ := Set.mem_toFinset.1 h3
      exact ⟨(mem_cellsMeeting_iff.1 h4).1, h5⟩
    · have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      have h4 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2
      exact Prod.ext h (h3.trans h4.symm)

/-! ### The cells of the zone -/

omit [Fintype ι] in
/-- The cells among the faces of the cells that meet `G` are the cells that meet `G`. -/
theorem facesOfCellsMeeting_inter_regions :
    facesOfCellsMeeting f G ∩ regions f = cellsMeeting f G := by
  refine Set.Subset.antisymm ?_ fun τ hτ => ⟨cellsMeeting_subset hτ, hτ.1⟩
  rintro σ ⟨⟨-, τ, hτ, h⟩, hσ⟩
  rwa [show σ = τ from funext fun i => h i ((mem_regions_iff.1 hσ).2 i)]

variable [IsStrictOrderedRing K] [FiniteDimensional K V]

/-- **The cells of the zone of a hyperplane** in an arrangement of `n` hyperplanes in dimension `d`:
there are at most `2 ∑_{j ≤ d - 1} C(n, j)`. (For a hyperplane in general position the factor `2` is
not needed, see `AffineArrangement.ncard_cellsMeeting_le` and
`AffineArrangement.IsGeneralPosition.zone_eq`.) -/
theorem ncard_cells_zone_le (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) :
    (zone f (hyperplane g) ∩ regions f).ncard ≤
      2 * ∑ j ∈ Finset.range (finrank K V), (Fintype.card ι).choose j := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_zone_subset f hg
  have h1 := Set.inter_subset_inter_left (regions f) (h δ hδ le_rfl)
  rw [Set.union_inter_distrib_right, facesOfCellsMeeting_inter_regions,
    facesOfCellsMeeting_inter_regions] at h1
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add (ncard_cellsMeeting_le f (by simpa using hg))
    (ncard_cellsMeeting_le f (by simpa using hg))

/-! ### The zone theorem -/

/-- **The faces of the cells that meet a hyperplane**: in an arrangement of `n ≥ 1` hyperplanes in
dimension `d = m + 1`, the cells that meet a given hyperplane have at most
`24 ^ d (d - 1)! n ^ (d - 1) / 2` faces altogether. The arrangement need not be simple. -/
theorem two_mul_ncard_facesOfCellsMeeting_le (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) {m : ℕ}
    (hd : finrank K V = m + 1) (hn : 0 < Fintype.card ι) :
    2 * (facesOfCellsMeeting f (hyperplane g)).ncard ≤
      24 ^ (m + 1) * m ! * Fintype.card ι ^ m := by
  obtain ⟨F, hF, h⟩ := exists_simple_forall_ncard_facesOfCellsMeeting_le f hg
  have h1 := (h fun _ => True).1
  simp only [and_true, Set.ofPred_mem_eq] at h1
  exact (Nat.mul_le_mul_left 2 h1).trans (hF.two_mul_ncard_facesOfCellsMeeting_le hd hn)

/-- **The zone theorem** (H. Edelsbrunner, R. Seidel, M. Sharir, 1993; J. Matoušek, *Lectures on
Discrete Geometry*, Theorem 6.4.1): the zone of a hyperplane in an arrangement of `n ≥ 1`
hyperplanes in dimension `d = m + 1` has at most `24 ^ d (d - 1)! n ^ (d - 1)` faces, of all
dimensions together. The arrangement need not be simple, and the hyperplane may belong to it. -/
theorem ncard_zone_le (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) {m : ℕ}
    (hd : finrank K V = m + 1) (hn : 0 < Fintype.card ι) :
    (zone f (hyperplane g)).ncard ≤ 24 ^ (m + 1) * m ! * Fintype.card ι ^ m := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_zone_subset f hg
  have h1 := two_mul_ncard_facesOfCellsMeeting_le f (g := g - AffineMap.const K V δ)
    (by simpa using hg) hd hn
  have h2 := two_mul_ncard_facesOfCellsMeeting_le f (g := g + AffineMap.const K V δ)
    (by simpa using hg) hd hn
  have h3 := (Set.ncard_le_ncard (h δ hδ le_rfl) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  omega

/-- **The sum of the numbers of faces of the cells that meet a hyperplane**: in an arrangement of
`n ≥ 1` hyperplanes in dimension `d = m + 1` there are at most `48 ^ d (d - 1)! n ^ (d - 1) / 2`
pairs of a cell that meets a given hyperplane and a face of this cell. -/
theorem two_mul_ncard_cell_face_pairs_le (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) {m : ℕ}
    (hd : finrank K V = m + 1) (hn : 0 < Fintype.card ι) :
    2 * {q : (ι → SignType) × (ι → SignType) | q.1 ∈ cellsMeeting f (hyperplane g) ∧
      q.2 ∈ faces f ∧ q.2 ≤ₛ q.1}.ncard ≤ 48 ^ (m + 1) * m ! * Fintype.card ι ^ m := by
  obtain ⟨F, hF, h⟩ := exists_simple_forall_ncard_facesOfCellsMeeting_le f hg
  have h1 := (h fun _ => True).2
  have h2 := ncard_pairs_le_mul (f := fun i => F (some i)) (G := hyperplane (F none))
    (P := fun _ => True) (e := m + 1) fun σ hσ _ => by
      have := hF.comp_some.faceDim_add_card hσ
      omega
  simp only [and_true, Set.ofPred_mem_eq] at h1 h2
  have h3 := hF.two_mul_ncard_facesOfCellsMeeting_le hd hn
  calc _ ≤ 2 * (2 ^ (m + 1) *
        (facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none))).ncard) :=
        Nat.mul_le_mul_left 2 (h1.trans h2)
    _ = 2 ^ (m + 1) *
        (2 * (facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none))).ncard) := by ring
    _ ≤ 2 ^ (m + 1) * (24 ^ (m + 1) * m ! * Fintype.card ι ^ m) := Nat.mul_le_mul_left _ h3
    _ = (2 * 24) ^ (m + 1) * m ! * Fintype.card ι ^ m := by rw [mul_pow]; ring
    _ = _ := by norm_num

/-! ### The plane -/

/-- **The zone theorem in the plane**: in an arrangement of `n` lines, the cells that meet a subset
`G` of a line, for example a segment, have at most `5 n` edges altogether. An edge of two cells is
counted once. The lines need not be in general position. -/
theorem ncard_edges_facesOfCellsMeeting_le (hd : finrank K V = 2) (f : ι → V →ᵃ[K] K)
    (hg : g.linear ≠ 0) (hG : G ⊆ hyperplane g) :
    {σ ∈ facesOfCellsMeeting f G | faceDim f σ = 1}.ncard ≤ 5 * Fintype.card ι := by
  obtain ⟨F, hF, h⟩ := exists_simple_forall_ncard_facesOfCellsMeeting_le f hg
  refine (Set.ncard_le_ncard (fun σ hσ => ?_) (Set.toFinite _)).trans
    (((h fun k => k = 1).1).trans (hF.ncard_edges_facesOfCellsMeeting_le hd))
  exact ⟨facesOfCellsMeeting_mono hG hσ.1, hσ.2⟩

/-- **The sum of the numbers of edges of the cells that meet a line**: in an arrangement of `n`
lines in the plane there are at most `10 n` pairs of a cell that meets a subset `G` of a given line,
for example a segment, and an edge of this cell. The lines need not be in general position. -/
theorem ncard_cell_edge_pairs_le (hd : finrank K V = 2) (f : ι → V →ᵃ[K] K)
    (hg : g.linear ≠ 0) (hG : G ⊆ hyperplane g) :
    {q : (ι → SignType) × (ι → SignType) | q.1 ∈ cellsMeeting f G ∧ q.2 ∈ faces f ∧ q.2 ≤ₛ q.1 ∧
      faceDim f q.2 = 1}.ncard ≤ 10 * Fintype.card ι := by
  obtain ⟨F, hF, h⟩ := exists_simple_forall_ncard_facesOfCellsMeeting_le f hg
  have h1 := (h fun k => k = 1).2
  have h2 := ncard_pairs_le_mul (f := fun i => F (some i)) (G := hyperplane (F none))
    (P := fun σ => faceDim (fun i => F (some i)) σ = 1) (e := 1) fun σ hσ h => by
      have := hF.comp_some.faceDim_add_card hσ
      omega
  have h3 := hF.ncard_edges_facesOfCellsMeeting_le hd
  have h4 : {q : (ι → SignType) × (ι → SignType) | q.1 ∈ cellsMeeting f G ∧ q.2 ∈ faces f ∧
      q.2 ≤ₛ q.1 ∧ faceDim f q.2 = 1} ⊆ {q : (ι → SignType) × (ι → SignType) |
        q.1 ∈ cellsMeeting f (hyperplane g) ∧ q.2 ∈ faces f ∧ q.2 ≤ₛ q.1 ∧ faceDim f q.2 = 1} :=
    fun q hq => ⟨cellsMeeting_mono hG hq.1, hq.2⟩
  have h5 := (Set.ncard_le_ncard h4 (Set.toFinite _)).trans (h1.trans h2)
  omega

/-- **Several lines**: in an arrangement of `n` lines in the plane there are at most `10 n #J` pairs
of a cell that meets `G` and an edge of this cell, if `G` is contained in the union of the lines
`g j = 0`, `j ∈ J`. An example is the boundary of a triangle, with three lines. -/
theorem ncard_cell_edge_pairs_le_mul {κ : Type*} (hd : finrank K V = 2) (f : ι → V →ᵃ[K] K)
    {g : κ → V →ᵃ[K] K} (hg : ∀ j, (g j).linear ≠ 0) (J : Finset κ)
    (hG : G ⊆ ⋃ j ∈ J, (hyperplane (g j) : Set V)) :
    {q : (ι → SignType) × (ι → SignType) | q.1 ∈ cellsMeeting f G ∧ q.2 ∈ faces f ∧ q.2 ≤ₛ q.1 ∧
      faceDim f q.2 = 1}.ncard ≤ 10 * Fintype.card ι * J.card := by
  have h1 : {q : (ι → SignType) × (ι → SignType) | q.1 ∈ cellsMeeting f G ∧ q.2 ∈ faces f ∧
      q.2 ≤ₛ q.1 ∧ faceDim f q.2 = 1} ⊆ ⋃ j ∈ J, {q : (ι → SignType) × (ι → SignType) |
        q.1 ∈ cellsMeeting f (hyperplane (g j)) ∧ q.2 ∈ faces f ∧ q.2 ≤ₛ q.1 ∧
          faceDim f q.2 = 1} := by
    rintro q ⟨⟨h2, y, hy, hyG⟩, h3⟩
    obtain ⟨j, hj, h4⟩ := Set.mem_iUnion₂.1 (hG hyG)
    exact Set.mem_iUnion₂.2 ⟨j, hj, ⟨h2, y, hy, h4⟩, h3⟩
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Finset.set_ncard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    ncard_cell_edge_pairs_le hd f (hg j) subset_rfl).trans (le_of_eq ?_)
  rw [smul_eq_mul, mul_comm]

/-- **The edges of the zone of a line** in an arrangement of `n` lines in the plane: there are at
most `10 n`. The lines need not be in general position, and the line may belong to the
arrangement. -/
theorem ncard_edges_zone_le (hd : finrank K V = 2) (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) :
    {σ ∈ zone f (hyperplane g) | faceDim f σ = 1}.ncard ≤ 10 * Fintype.card ι := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_zone_subset f hg
  have h1 := ncard_edges_facesOfCellsMeeting_le hd f (g := g - AffineMap.const K V δ)
    (by simpa using hg) subset_rfl
  have h2 := ncard_edges_facesOfCellsMeeting_le hd f (g := g + AffineMap.const K V δ)
    (by simpa using hg) subset_rfl
  have h3 : {σ ∈ zone f (hyperplane g) | faceDim f σ = 1} ⊆
      {σ ∈ facesOfCellsMeeting f (hyperplane (g - AffineMap.const K V δ)) | faceDim f σ = 1} ∪
        {σ ∈ facesOfCellsMeeting f (hyperplane (g + AffineMap.const K V δ)) |
          faceDim f σ = 1} := by
    rintro σ ⟨hσ, h4⟩
    exact (h δ hδ le_rfl hσ).imp (fun h5 => ⟨h5, h4⟩) fun h5 => ⟨h5, h4⟩
  have h4 := (Set.ncard_le_ncard h3 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  omega

end TopComb.AffineArrangement
