module

public import TopComb.SphereGraphs.PolygonCount
public import TopComb.OrientedMatroid.Sphere
public import TopComb.OrientedMatroid.Pseudosphere
public import TopComb.GraphConfiguration.CoWeight
public import TopComb.FaceNumbers.SimplicialSphere

/-!
# The cells of an oriented matroid of rank three

Let `M` be an oriented matroid of rank `3`. Its nonzero covectors are the cells of a sphere of
dimension two. The covectors `X` with `M.corank X = 1, 2, 3` are the vertices, the edges and the
regions (topes) of this cell decomposition; they form the finite sets `M.level 1`, `M.level 2`,
`M.level 3`. The zero sets of the vertices are the flats of rank two (lines), and those of the edges
are the flats of rank one (points).

* `OrientedMatroid.card_level_add`: **Euler's formula** `v + f = e + 2`.
* `OrientedMatroid.card_edges_of_region`: a region has as many edges as vertices, and at least
  three.
* `OrientedMatroid.sum_card_vertices`: the numbers of vertices of the regions add up to `2 e`.
* `OrientedMatroid.card_edges_above_zeros_eq`: in every point of a line there are exactly two edges
  at a vertex of the line; so the vertex is on twice as many edges as the line has points.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex

namespace TopComb.OrientedMatroid

open SignVector SphereGraphs

variable {E : Type*} [Finite E] {M : OrientedMatroid E}

/-- The covectors are a finite type. -/
noncomputable local instance : Fintype M.Covector := Fintype.ofFinite _

/-- The set of the covectors of corank `k`. In rank three these are the vertices (`k = 1`), the
edges (`k = 2`) and the regions (`k = 3`) of the sphere of the oriented matroid. -/
noncomputable def level (M : OrientedMatroid E) (k : ℕ) : Finset M.Covector :=
  letI := Fintype.ofFinite M.Covector
  {X | M.corank X.1 = k}

@[simp]
theorem mem_level {k : ℕ} {X : M.Covector} : X ∈ M.level k ↔ M.corank X.1 = k := by
  simp [level]

theorem mem_level_three_iff (hM : M.rank = 3) {T : M.Covector} : T ∈ M.level 3 ↔ T.1 ∈ M.topes := by
  rw [mem_level, mem_topes_iff_corank T.2, hM]

/-- Covectors of different corank are different. -/
theorem Covector.ne_of_corank {X Y : M.Covector} (h : M.corank X.1 ≠ M.corank Y.1) : X.1 ≠ Y.1 :=
  fun h' => h (h' ▸ rfl)

open Classical in
/-- Between two covectors whose coranks differ by two there are exactly two covectors. -/
theorem card_between {k : ℕ} {X Y : M.Covector} (hX : X ∈ M.level k) (hY : Y ∈ M.level (k + 2))
    (hXY : X ≤ Y) : #{Z ∈ M.level (k + 1) | X ≤ Z ∧ Z ≤ Y} = 2 := by
  rw [mem_level] at hX hY
  obtain ⟨Z₁, h1, Z₂, h2, hne, h⟩ := exists_pair_of_corank X.2 Y.2 (Covector.le_iff.1 hXY)
    (by rw [hX, hY])
  refine card_eq_two.2 ⟨⟨Z₁, h1⟩, ⟨Z₂, h2⟩,
    fun h' => hne (congrArg (fun Z : M.Covector => Z.1) h'), ?_⟩
  ext Z
  rw [mem_filter, mem_level, mem_insert, mem_singleton, Covector.ext_iff, Covector.ext_iff,
    ← h Z.1 Z.2, Covector.le_iff, Covector.le_iff]
  refine ⟨fun ⟨h3, h4, h5⟩ => ⟨h4, h5, Covector.ne_of_corank (by omega),
    Covector.ne_of_corank (by omega)⟩, fun ⟨h4, h5, h6, h7⟩ => ⟨?_, h4, h5⟩⟩
  have h8 := corank_lt Z.2 h4 h6
  have h9 := corank_lt Y.2 h5 h7
  omega

open Classical in
/-- An edge has two vertices. -/
theorem card_vertices_of_edge {Y : M.Covector} (hY : Y ∈ M.level 2) :
    #{X ∈ M.level 1 | X ≤ Y} = 2 := by
  have h := card_between (X := (⊥ : M.Covector)) (k := 0) (by simp) hY bot_le
  simpa using h

open Classical in
/-- An edge is in two regions. -/
theorem card_regions_of_edge (hM : M.rank = 3) {Y : M.Covector} (hY : Y ∈ M.level 2) :
    #{T ∈ M.level 3 | Y ≤ T} = 2 := by
  rw [mem_level] at hY
  obtain ⟨T₁, h1, T₂, h2, hne, h⟩ := exists_pair_topes Y.2 (by rw [hY, hM])
  refine card_eq_two.2 ⟨⟨T₁, h1.1⟩, ⟨T₂, h2.1⟩,
    fun h' => hne (congrArg (fun Z : M.Covector => Z.1) h'), ?_⟩
  ext T
  rw [mem_filter, mem_level, mem_insert, mem_singleton, Covector.ext_iff, Covector.ext_iff,
    ← h T.1 T.2, Covector.le_iff]
  refine ⟨fun ⟨h3, h4⟩ => ⟨h4, Covector.ne_of_corank (by omega)⟩, fun ⟨h4, h5⟩ => ⟨?_, h4⟩⟩
  have h6 := corank_lt T.2 h4 h5
  have h7 := M.corank_le_rank T.1
  omega

/-- An edge is determined by its vertices. -/
theorem edge_eq_of_vertices {Y Y' : M.Covector} (hY : Y ∈ M.level 2) (hY' : Y' ∈ M.level 2)
    (h : ∀ X ∈ M.level 1, X ≤ Y → X ≤ Y') : Y = Y' := by
  classical
  obtain ⟨X₁, X₂, hne, hX⟩ := card_eq_two.1 (card_vertices_of_edge hY)
  have h1 : X₁ ∈ M.level 1 ∧ X₁ ≤ Y :=
    mem_filter.1 (hX ▸ mem_insert_self X₁ {X₂})
  have h2 : X₂ ∈ M.level 1 ∧ X₂ ≤ Y :=
    mem_filter.1 (hX ▸ mem_insert_of_mem (mem_singleton_self X₂))
  rw [mem_level] at hY hY'
  have h1' := mem_level.1 h1.1
  have h2' := mem_level.1 h2.1
  have h3 : M.corank X₁.1 < M.corank (X₁.1 ∘ₛ X₂.1) := by
    refine corank_lt (M.comp_mem X₁.2 X₂.2) (conforms_comp _ _) fun h4 => hne ?_
    have h5 : zeros X₁.1 ⊆ zeros X₂.1 := by
      have := zeros_comp X₁.1 X₂.1
      rw [← h4] at this
      exact this.le.trans Set.inter_subset_right
    by_contra h6
    have h7 : X₂.1 ≠ X₁.1 := fun h => h6 (Covector.ext h.symm)
    have h8 : X₂.1 ≤ₛ X₁.1 := conforms_of_zeros_subset h5 (by
      by_contra h9
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 h9
      have h10 := (Covector.le_iff.1 h1.2).sep_subset (Z := X₂.1) (mem_sep_comm.1 he)
      have h11 := (Covector.le_iff.1 h2.2).sep_subset (Z := Y.1) (mem_sep_comm.1 h10)
      rw [sep_self] at h11
      exact h11)
    have := corank_lt X₁.2 h8 h7
    omega
  have h4 : ∀ Z : M.Covector, M.corank Z.1 = 2 → X₁ ≤ Z → X₂ ≤ Z → X₁.1 ∘ₛ X₂.1 = Z.1 := by
    intro Z hZ h5 h6
    by_contra h7
    have := corank_lt Z.2 ((Covector.le_iff.1 h5).comp (Covector.le_iff.1 h6)) h7
    omega
  exact Covector.ext ((h4 Y hY h1.2 h2.2).symm.trans
    (h4 Y' hY' (h X₁ h1.1 h1.2) (h X₂ h2.1 h2.2)))

section Regions

open Classical

/-- A vertex of a region is on two edges of the region. -/
theorem card_edges_of_vertex_region {T : M.Covector} (hT : T ∈ M.level 3) :
    ∀ X ∈ ({X ∈ M.level 1 | X ≤ T} : Finset M.Covector),
      #{Y ∈ ({Y ∈ M.level 2 | Y ≤ T} : Finset M.Covector) | X ≤ Y} = 2 := fun X hX => by
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  rw [filter_filter]
  refine Eq.trans ?_ (card_between h1 hT h2)
  simp only [and_comm]

/-- An edge of a region has two vertices, which are vertices of the region. -/
theorem card_vertices_of_edge_region {T : M.Covector} :
    ∀ Y ∈ ({Y ∈ M.level 2 | Y ≤ T} : Finset M.Covector),
      #{X ∈ ({X ∈ M.level 1 | X ≤ T} : Finset M.Covector) | X ≤ Y} = 2 := fun Y hY => by
  obtain ⟨h1, h2⟩ := mem_filter.1 hY
  rw [filter_filter, ← card_vertices_of_edge h1]
  exact congrArg card (filter_congr fun X _ => ⟨fun h => h.2, fun h => ⟨h.trans h2, h⟩⟩)

/-- **A region has as many edges as vertices, and at least three.** -/
theorem card_edges_of_region {T : M.Covector} (hT : T ∈ M.level 3) :
    #{X ∈ M.level 1 | X ≤ T} = #{Y ∈ M.level 2 | Y ≤ T} ∧ 3 ≤ #{X ∈ M.level 1 | X ≤ T} := by
  refine card_eq_and_three_le (r := (· ≤ ·)) ?_ (card_edges_of_vertex_region hT)
    card_vertices_of_edge_region fun Y hY Y' hY' h => ?_
  · have h1 : ∃ Y ∈ M.level 2, Y ≤ T := by
      have h2 : (⊥ : M.Covector) < T := by
        refine bot_lt_iff_ne_bot.2 fun h => ?_
        rw [h, mem_level] at hT
        simp at hT
      obtain ⟨Y, -, hY⟩ := exists_le_covBy_of_lt h2
      have h3 := corank_eq_of_covBy hY
      rw [mem_level] at hT
      exact ⟨Y, mem_level.2 (by omega), hY.le⟩
    obtain ⟨Y, hY, hYT⟩ := h1
    have h2 := card_vertices_of_edge hY
    obtain ⟨X, hX⟩ := card_pos.1 (h2 ▸ two_pos)
    exact ⟨X, mem_filter.2 ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.trans hYT⟩⟩
  · refine edge_eq_of_vertices (mem_filter.1 hY).1 (mem_filter.1 hY').1 fun X hX hXY => ?_
    exact (h X (mem_filter.2 ⟨hX, hXY.trans (mem_filter.1 hY).2⟩)).1 hXY

/-- A sum over the vertices of the regions: every edge is in two regions. -/
theorem sum_card_vertices (hM : M.rank = 3) :
    ∑ T ∈ M.level 3, #{X ∈ M.level 1 | X ≤ T} = 2 * #(M.level 2) := by
  rw [sum_congr rfl fun T hT => (card_edges_of_region hT).1]
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M.level 2) (t := M.level 3)
    (· ≤ ·)
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [← h, sum_congr rfl fun Y hY => card_regions_of_edge hM hY, sum_const, Nat.nsmul_eq_mul,
    mul_comm]

/-- The edges at the vertices: every edge has two vertices. -/
theorem sum_card_edges :
    ∑ X ∈ M.level 1, #{Y ∈ M.level 2 | X ≤ Y} = 2 * #(M.level 2) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M.level 1) (t := M.level 2)
    (· ≤ ·)
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [h, sum_congr rfl fun Y hY => card_vertices_of_edge hY, sum_const, Nat.nsmul_eq_mul, mul_comm]

/-- **Euler's formula** for an oriented matroid of rank three: `v + f = e + 2`. -/
theorem card_level_add (hM : M.rank = 3) :
    #(M.level 1) + #(M.level 3) = #(M.level 2) + 2 := by
  let := Fintype.ofFinite M.Cell
  have hpos : ∀ X : M.Cell, 1 ≤ M.corank X.1.1 ∧ M.corank X.1.1 ≤ 3 := fun X =>
    ⟨Nat.one_le_iff_ne_zero.2 fun h => X.ne_zero ((corank_eq_zero_iff X.1.2).1 h),
      hM ▸ M.corank_le_rank _⟩
  -- sums over cells of a given corank
  have hsum : ∀ (p : M.Covector → Prop), ∑ X : M.Cell with p X.1, (-1 : ℤ) ^ (M.corank X.1.1 + 1) =
      (#{X ∈ M.level 1 | p X} : ℤ) - #{X ∈ M.level 2 | p X} + #{X ∈ M.level 3 | p X} := by
    intro p
    have h1 : ∀ k ≠ 0, ∑ X : M.Cell with p X.1 ∧ M.corank X.1.1 = k,
        (-1 : ℤ) ^ (M.corank X.1.1 + 1) = (-1) ^ (k + 1) * #{X ∈ M.level k | p X} := by
      intro k hk
      rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2.2], sum_const, nsmul_eq_mul,
        mul_comm]
      congr 2
      refine card_bij (fun X _ => X.1) (fun X hX => ?_) (fun _ _ _ _ h => Subtype.ext h)
        fun X hX => ?_
      · have := (mem_filter.1 hX).2
        exact mem_filter.2 ⟨mem_level.2 this.2, this.1⟩
      · obtain ⟨h2, h3⟩ := mem_filter.1 hX
        rw [mem_level] at h2
        refine ⟨⟨X, fun h => hk ?_⟩, mem_filter.2 ⟨mem_univ _, h3, h2⟩, rfl⟩
        rw [← h2, h, Covector.coe_bot, corank_zero]
    have h2 : ∀ X ∈ ({X : M.Cell | p X.1} : Finset M.Cell), M.corank X.1.1 ∈ Finset.Icc 1 3 :=
      fun X _ => Finset.mem_Icc.2 (hpos X)
    rw [← sum_fiberwise_of_maps_to h2, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) from rfl]
    simp only [filter_filter]
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton, h1 1 one_ne_zero,
      h1 2 two_ne_zero, h1 3 three_ne_zero]
    ring
  have hw : ∀ Z : M.Cell, ∑ᶠ X : {X // X ≤ Z}, (-1 : ℤ) ^ (M.corank X.1.1.1 + 1) = 1 := by
    intro Z
    rw [finsum_eq_sum_of_fintype,
      ← sum_subtype {X : M.Cell | X.1 ≤ Z.1} (fun X => by simp)
        (fun X : M.Cell => (-1 : ℤ) ^ (M.corank X.1.1 + 1)), hsum (· ≤ Z.1)]
    have h0 : ∀ k, M.corank Z.1.1 < k → #{X ∈ M.level k | X ≤ Z.1} = 0 := fun k hk =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun X hX h => by
        have := corank_le (M := M) (Covector.le_iff.1 h)
        rw [mem_level] at hX
        omega)
    have h1 : #{X ∈ M.level (M.corank Z.1.1) | X ≤ Z.1} = 1 := card_eq_one.2 ⟨Z.1, by
      ext X
      rw [mem_filter, mem_level, mem_singleton]
      refine ⟨fun ⟨h, h'⟩ => ?_, fun h => by simp [h]⟩
      by_contra h2
      have := corank_lt Z.1.2 (Covector.le_iff.1 h') fun h3 => h2 (Covector.ext h3)
      omega⟩
    obtain ⟨h2, h3⟩ := hpos Z
    obtain h4 | h4 | h4 : M.corank Z.1.1 = 1 ∨ M.corank Z.1.1 = 2 ∨ M.corank Z.1.1 = 3 := by omega
    · rw [h4] at h1
      rw [h1, h0 2 (by omega), h0 3 (by omega)]
      norm_num
    · rw [h4] at h1
      rw [h1, h0 3 (by omega), card_vertices_of_edge (mem_level.2 h4)]
      norm_num
    · rw [h4] at h1
      rw [h1, (card_edges_of_region (mem_level.2 h4)).1]
      norm_num
  have h1 := eulerChar_orderComplex_eq_sum
    (g := fun X : M.Cell => (-1 : ℤ) ^ (M.corank X.1.1 + 1)) hw
  have h2 := hsum fun _ => True
  simp only [filter_true] at h2
  rw [finsum_eq_sum_of_fintype, h2] at h1
  have h3 : IsCombinatorialSphere (TauCeti.AbstractSimplicialComplex.orderComplex
      M.Cell).toPreAbstractSimplicialComplex 2 := by
    convert isCombinatorialSphere_cells (d := 2) hM using 1
    refine SetLike.ext fun σ => ?_
    rw [mem_chainComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
    simp
  have h4 := ((isEulerianSphere_def _ _).1
    (FaceNumbers.isEulerianSphere_of_isCombinatorialSphere h3)).2.2.1
  rw [← AbstractSimplicialComplex.eulerChar_def, h1] at h4
  norm_num at h4
  omega

/-! ### The points of a line -/

/-- The points of an oriented matroid: the flats of rank one. -/
def IsPoint (M : OrientedMatroid E) (P : Set E) : Prop :=
  M.toMatroid.IsFlat P ∧ M.rk P = 1

/-- The zero set of an edge is a point. -/
theorem isPoint_zeros (hM : M.rank = 3) {Y : M.Covector} (hY : Y ∈ M.level 2) :
    M.IsPoint (zeros Y.1) := by
  have := M.corank_add_rk Y.1
  rw [mem_level] at hY
  exact ⟨isFlat_toMatroid_iff.2 ⟨Y.1, Y.2, rfl⟩, by omega⟩

/-- **The two covectors above a covector with a given zero set.** Let `X` be a covector and `F` a
flat in the zero set of `X` whose rank is smaller by one. Exactly two covectors above `X` have the
zero set `F`. -/
theorem card_above_zeros_eq {X : M.Covector} {F : Set E} (hF : M.toMatroid.IsFlat F)
    (hFX : F ⊆ zeros X.1) (hr : M.rk F + M.corank X.1 + 1 = M.rank) :
    #{Y : M.Covector | X ≤ Y ∧ zeros Y.1 = F} = 2 := by
  have hr' := M.rank_loopContract F
  have hX' : X.1 ∈ (M.loopContract F).covectors := mem_covectors_loopContract.2 ⟨X.2, hFX⟩
  obtain ⟨T₁, h1, T₂, h2, hne, h⟩ := exists_pair_topes hX' (by
    rw [corank_loopContract hX']; omega)
  obtain ⟨Z, hZ, hZP⟩ := isFlat_toMatroid_iff.1 hF
  have h3 : ∀ T ∈ (M.loopContract F).topes, zeros T = F := fun T hT =>
    ((hT.2 Z (mem_covectors_loopContract.2 ⟨hZ, hZP.ge⟩)).trans hZP.le).antisymm
      (mem_covectors_loopContract.1 hT.1).2
  have h4 : ∀ T ∈ (M.loopContract F).topes, T ∈ M.covectors := fun T hT =>
    (mem_covectors_loopContract.1 hT.1).1
  refine card_eq_two.2 ⟨⟨T₁, h4 _ h1⟩, ⟨T₂, h4 _ h2⟩,
    fun h' => hne (congrArg (fun Z : M.Covector => Z.1) h'), ?_⟩
  ext Y
  rw [mem_filter, mem_insert, mem_singleton, Covector.ext_iff, Covector.ext_iff]
  constructor
  · rintro ⟨-, h6, h7⟩
    refine (h Y.1 (mem_covectors_loopContract.2 ⟨Y.2, h7.ge⟩)).1 ⟨h6, fun h8 => ?_⟩
    have := M.corank_add_rk X.1
    rw [h8, h7, ← h8] at this
    omega
  · intro h5
    have h6 : Y.1 ∈ (M.loopContract F).topes := by
      rcases h5 with h5 | h5 <;> rw [h5] <;> assumption
    exact ⟨mem_univ _, ((h Y.1 h6.1).2 h5).1, h3 _ h6⟩

/-- At a vertex `X` there are exactly two edges with a given zero set, for each point of the line
`zeros X`. -/
theorem card_edges_above_zeros_eq (hM : M.rank = 3) {X : M.Covector} (hX : X ∈ M.level 1)
    {P : Set E} (hP : M.IsPoint P) (hPX : P ⊆ zeros X.1) :
    #{Y ∈ M.level 2 | X ≤ Y ∧ zeros Y.1 = P} = 2 := by
  rw [mem_level] at hX
  refine Eq.trans ?_ (card_above_zeros_eq hP.1 hPX (by rw [hP.2, hX, hM]))
  refine congrArg card (Finset.ext fun Y => ?_)
  rw [mem_filter, mem_filter, mem_level]
  refine ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  have := M.corank_add_rk Y.1
  rw [h.2.2, hP.2, hM] at this
  omega

/-- **The edges at a vertex**: there are twice as many as the line of the vertex has points. -/
theorem card_edges_above (hM : M.rank = 3) {X : M.Covector} (hX : X ∈ M.level 1) :
    #{Y ∈ M.level 2 | X ≤ Y} = 2 * {P | M.IsPoint P ∧ P ⊆ zeros X.1}.ncard := by
  have hf : {P | M.IsPoint P ∧ P ⊆ zeros X.1}.Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hf, card_eq_sum_card_fiberwise (f := fun Y => zeros Y.1)
    (t := hf.toFinset) fun Y hY => ?_, sum_congr rfl fun P hP => ?_, sum_const, Nat.nsmul_eq_mul,
    mul_comm]
  · have h1 := (hf.mem_toFinset).1 hP
    rw [filter_filter]
    exact card_edges_above_zeros_eq hM hX h1.1 h1.2
  · have h1 := mem_filter.1 hY
    exact hf.mem_toFinset.2 ⟨isPoint_zeros hM h1.1, (Covector.le_iff.1 h1.2).zeros_subset⟩

/-- A line has at least two points. -/
theorem two_le_ncard_points (hM : M.rank = 3) {X : M.Covector} (hX : X ∈ M.level 1) :
    2 ≤ {P | M.IsPoint P ∧ P ⊆ zeros X.1}.ncard := by
  obtain ⟨T, hT, hXT⟩ := exists_tope_ge X.2
  have h1 := card_between (Y := ⟨T, hT.1⟩) hX ((mem_level_three_iff hM).2 hT) hXT
  obtain ⟨Y₁, Y₂, hne, hY⟩ := card_eq_two.1 h1
  have h2 : ∀ Y ∈ ({Y₁, Y₂} : Finset M.Covector), M.IsPoint (zeros Y.1) ∧
      zeros Y.1 ⊆ zeros X.1 ∧ Y.1 ≤ₛ T := fun Y h => by
    rw [← hY, mem_filter] at h
    exact ⟨isPoint_zeros hM h.1, (Covector.le_iff.1 h.2.1).zeros_subset, h.2.2⟩
  have h3 := h2 Y₁ (by simp)
  have h4 := h2 Y₂ (by simp)
  refine (Set.one_lt_ncard (Set.toFinite _)).2 ⟨_, ⟨h3.1, h3.2.1⟩, _, ⟨h4.1, h4.2.1⟩, fun h => ?_⟩
  refine hne (Covector.ext (funext fun e => ?_))
  by_cases he : Y₁.1 e = 0
  · have : e ∈ zeros Y₂.1 := h ▸ he
    rw [he, mem_zeros.1 this]
  · have he' : Y₂.1 e ≠ 0 := fun h' => he (mem_zeros.1 (h ▸ mem_zeros.2 h'))
    exact (h3.2.2 e he).trans (h4.2.2 e he').symm

/-! ### The lines -/

/-- The lines of an oriented matroid: the flats of rank two. -/
def IsLine (M : OrientedMatroid E) (L : Set E) : Prop :=
  M.toMatroid.IsFlat L ∧ M.rk L = 2

/-- The number of the points of a set. -/
noncomputable def numPoints (M : OrientedMatroid E) (L : Set E) : ℕ :=
  {P | M.IsPoint P ∧ P ⊆ L}.ncard

/-- The finite set of the lines. -/
noncomputable def lines (M : OrientedMatroid E) : Finset (Set E) :=
  (Set.toFinite {L | M.IsLine L}).toFinset

@[simp]
theorem mem_lines {L : Set E} : L ∈ M.lines ↔ M.IsLine L := by
  simp [lines]

/-- The zero set of a vertex is a line. -/
theorem isLine_zeros (hM : M.rank = 3) {X : M.Covector} (hX : X ∈ M.level 1) :
    M.IsLine (zeros X.1) := by
  have := M.corank_add_rk X.1
  rw [mem_level] at hX
  exact ⟨isFlat_toMatroid_iff.2 ⟨X.1, X.2, rfl⟩, by omega⟩

/-- **Every line is the zero set of exactly two vertices.** -/
theorem card_vertices_of_line (hM : M.rank = 3) {L : Set E} (hL : M.IsLine L) :
    #{X ∈ M.level 1 | zeros X.1 = L} = 2 := by
  refine Eq.trans ?_ (card_above_zeros_eq (X := ⊥) hL.1 (by simp) (by simp [hL.2, hM]))
  refine congrArg card (Finset.ext fun Y => ?_)
  rw [mem_filter, mem_filter, mem_level]
  refine ⟨fun h => ⟨mem_univ _, bot_le, h.2⟩, fun h => ⟨?_, h.2.2⟩⟩
  have := M.corank_add_rk Y.1
  rw [h.2.2, hL.2, hM] at this
  omega

/-- A sum over the vertices is twice the sum over the lines. -/
theorem sum_vertices_eq (hM : M.rank = 3) (g : Set E → ℕ) :
    ∑ X ∈ M.level 1, g (zeros X.1) = 2 * ∑ L ∈ M.lines, g L := by
  rw [← sum_fiberwise_of_maps_to (g := fun X : M.Covector => zeros X.1) (t := M.lines)
    fun X hX => mem_lines.2 (isLine_zeros hM hX), mul_sum]
  refine sum_congr rfl fun L hL => ?_
  rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const,
    card_vertices_of_line hM (mem_lines.1 hL), Nat.nsmul_eq_mul]

/-- There are twice as many vertices as lines. -/
theorem card_level_one (hM : M.rank = 3) : #(M.level 1) = 2 * #M.lines := by
  simpa using sum_vertices_eq hM fun _ => 1

/-- **The number of edges** is the sum of the numbers of points of the lines. -/
theorem card_level_two (hM : M.rank = 3) :
    #(M.level 2) = 2 * ∑ L ∈ M.lines, M.numPoints L := by
  have h := sum_card_edges (M := M)
  rw [sum_congr rfl fun X hX => card_edges_above hM hX] at h
  have h1 := sum_vertices_eq hM M.numPoints
  rw [← mul_sum] at h
  simp only [numPoints] at h h1 ⊢
  omega

theorem two_le_numPoints (hM : M.rank = 3) {L : Set E} (hL : M.IsLine L) : 2 ≤ M.numPoints L := by
  obtain ⟨X, hX⟩ := card_pos.1 (card_vertices_of_line hM hL ▸ two_pos)
  obtain ⟨h1, rfl⟩ := mem_filter.1 hX
  exact two_le_ncard_points hM h1

end Regions

end TopComb.OrientedMatroid
