module

public import TopComb.ConfigurationCells.Attach
public import TopComb.ConfigurationCells.Charts

@[expose] public section

/-!
# An upper bound for the mod-2 cohomology of the space of unordered configurations

The images of the charts of `Charts` cover `F(ℝ^d, n)/𝔖_n`, `n = N + 1`. Added in the order of the
codimension of their cells, each of them has the effect of a cell of dimension `codim l`:

* `chartUnion s`: the union of the charts with `l ∈ s`;
* `cellBound_insert`: the step from `chartUnion s` to `chartUnion (insert a s)`;
* `cellBound_unordered`, `finrank_unordered_le`: the dimension of `Hⁱ(F(ℝ^d, n)/𝔖_n; 𝔽₂)` is at most
  the number of `l : Fin N → Fin d` with `∑ l k = i`, and the Euler characteristics agree;
* `subsingleton_unordered`: `Hⁱ(F(ℝ^d, n)/𝔖_n; 𝔽₂) = 0` for `i > (d - 1)(n - 1)`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)

variable {d N : ℕ} {l l' : Fin N → Fin d}

/-- The restriction of the projection to a set of tuples that is contained in a chart. -/
def chartMap {T : Set (Tuple d N)} (hT : T ⊆ chart l) : T → UnorderedEuclidean d (N + 1) :=
  fun x ↦ proj d N ⟨x.1, injective_of_mem_chart (hT x.2)⟩

theorem isOpenEmbedding_chartMap {T : Set (Tuple d N)} (hT : T ⊆ chart l) (ho : IsOpen T) :
    IsOpenEmbedding (chartMap hT) := by
  have hc : Continuous fun x : T ↦ (⟨x.1, injective_of_mem_chart (hT x.2)⟩ : Conf d (N + 1)) :=
    continuous_subtype_val.subtype_mk _
  refine .of_continuous_injective_isOpenMap ((proj d N).continuous.comp hc) (fun x y h ↦ ?_) ?_
  · exact Subtype.ext (congrArg (fun p : Conf d (N + 1) ↦ p.1)
      (proj_injOn_chart (hT x.2) (hT y.2) h))
  · refine (isOpenMap_proj d N).comp fun U hU ↦ ?_
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    refine isOpen_induced_iff.mpr ⟨V ∩ T, hV.inter ho, ?_⟩
    ext p
    constructor
    · exact fun h ↦ ⟨⟨p.1, h.2⟩, h.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩

/-- The sets of points with a numbering in `chart l`. -/
def chartSet (l : Fin N → Fin d) : Set (UnorderedEuclidean d (N + 1)) :=
  proj d N '' {p | p.1 ∈ chart l}

/-- The sets of points with a numbering in `cell l`. -/
def cellSet (l : Fin N → Fin d) : Set (UnorderedEuclidean d (N + 1)) :=
  proj d N '' {p | p.1 ∈ cell l}

theorem cellSet_subset_chartSet (l : Fin N → Fin d) : cellSet l ⊆ chartSet l :=
  Set.image_mono fun _ h ↦ cell_subset_chart l h

theorem exists_mem_cellSet (z : UnorderedEuclidean d (N + 1)) : ∃ l, z ∈ cellSet l := by
  obtain ⟨p, rfl⟩ := proj_surjective d N z
  obtain ⟨l, q, hq, h⟩ := exists_mem_cell p
  exact ⟨l, q, hq, h⟩

theorem range_chartMap : Set.range (chartMap (subset_refl (chart l))) = chartSet l := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, x.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p.1, hp⟩, rfl⟩

theorem isOpen_chartSet (l : Fin N → Fin d) : IsOpen (chartSet l) :=
  range_chartMap ▸ (isOpenEmbedding_chartMap _ (isOpen_chart l)).isOpen_range

instance (l : Fin N → Fin d) : ContractibleSpace (chartSet l) := by
  have := (convex_chart l).contractibleSpace ((nonempty_cell l).mono (cell_subset_chart l))
  exact (((isOpenEmbedding_chartMap _ (isOpen_chart l)).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_chartMap)).symm).contractibleSpace

/-- The part of a chart outside its cell has the cohomology of a sphere. -/
theorem isLink_chartSet (l : Fin N → Fin d) :
    IsLink (codim l) ↥(chartSet l \ cellSet l) := by
  let T : Set (Tuple d N) := {x | x ∈ chart l ∧ gaps l x ≠ 0}
  have hT : T ⊆ chart l := fun _ h ↦ h.1
  have ho : IsOpen T := (isOpen_chart l).inter (isOpen_ne_fun (gaps l).continuous continuous_const)
  have hr : Set.range (chartMap hT) = chartSet l \ cellSet l := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, x.2.1, rfl⟩, ?_⟩
      rintro ⟨q, hq, h⟩
      have := congrArg Subtype.val (proj_injOn_chart (cell_subset_chart l hq) (hT x.2) h)
      exact x.2.2 (mem_cell_iff.mp (this ▸ hq : x.1 ∈ cell l)).2
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨⟨p.1, hp, fun h0 ↦ h ⟨p, mem_cell_iff.mpr ⟨hp, h0⟩, rfl⟩⟩, rfl⟩
  obtain ⟨p, hp⟩ := nonempty_cell l
  have hp' := mem_cell_iff.mp hp
  have hl : IsLink (codim l) T := isLink_convex (gaps_gapsSection l) (convex_chart l)
    (isOpen_chart l) hp'.1 hp'.2 (card_gapIndex l)
  exact hl.of_homotopyEquiv (((isOpenEmbedding_chartMap hT ho).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).symm.toHomotopyEquiv)

/-- The union of the charts with index in `s`. -/
def chartUnion (s : Finset (Fin N → Fin d)) : Set (UnorderedEuclidean d (N + 1)) :=
  ⋃ l ∈ s, chartSet l

/-- A set of indices that contains all indices of smaller codimension than one of its elements. -/
def Saturated (s : Finset (Fin N → Fin d)) : Prop :=
  ∀ l ∈ s, ∀ l', codim l' < codim l → l' ∈ s

theorem isOpen_chartUnion (s : Finset (Fin N → Fin d)) : IsOpen (chartUnion s) :=
  isOpen_biUnion fun l _ ↦ isOpen_chartSet l

variable {s : Finset (Fin N → Fin d)} {a : Fin N → Fin d}

theorem chartUnion_insert [DecidableEq (Fin N → Fin d)] :
    chartUnion (insert a s) = chartUnion s ∪ chartSet a := by
  rw [chartUnion, Finset.set_biUnion_insert, Set.union_comm]
  rfl

theorem chartUnion_inter [DecidableEq (Fin N → Fin d)] (hs : Saturated (insert a s)) (ha : a ∉ s)
    (hmax : ∀ l ∈ s, codim l ≤ codim a) :
    chartUnion s ∩ chartSet a = chartSet a \ cellSet a := by
  ext z
  constructor
  · rintro ⟨hz, hza⟩
    refine ⟨hza, ?_⟩
    rintro ⟨q, hq, rfl⟩
    obtain ⟨l, hl, p, hp, h⟩ := Set.mem_iUnion₂.mp hz
    have := eq_of_proj_eq hp hq h (le_antisymm (hmax l hl) (codim_le_of_proj_eq hp hq h))
    exact ha (this ▸ hl)
  · rintro ⟨hza, hz⟩
    refine ⟨?_, hza⟩
    obtain ⟨l, hl⟩ := exists_mem_cellSet z
    obtain ⟨p, hp, h⟩ := hza
    obtain ⟨q, hq, h'⟩ := hl
    have hne : a ≠ l := by
      rintro rfl
      exact hz ⟨q, hq, h'⟩
    have hlt : codim l < codim a := lt_of_le_of_ne
      (codim_le_of_proj_eq hp hq (h.trans h'.symm))
      fun hc ↦ hne (eq_of_proj_eq hp hq (h.trans h'.symm) hc.symm)
    have hls : l ∈ s :=
      (Finset.mem_insert.mp (hs a (Finset.mem_insert_self a s) l hlt)).resolve_left hne.symm
    exact Set.mem_iUnion₂.mpr ⟨l, hls, cellSet_subset_chartSet l ⟨q, hq, h'⟩⟩

/-- Adding the chart `a` has the effect of a cell of dimension `codim a`. -/
theorem cellBound_insert [DecidableEq (Fin N → Fin d)] (hs : Saturated (insert a s)) (ha : a ∉ s)
    (hmax : ∀ l ∈ s, codim l ≤ codim a) {b : ℕ → ℕ} (h : CellBound (chartUnion s) b) :
    CellBound (chartUnion (insert a s)) (addCell b (codim a)) := by
  rw [chartUnion_insert]
  refine CellBound.of_isLink (isOpen_chartUnion s) (isOpen_chartSet a) ?_ h
  rw [chartUnion_inter hs ha hmax]
  exact isLink_chartSet a

/-- The number of indices in `s` of codimension `i`. -/
def countCells (s : Finset (Fin N → Fin d)) (i : ℕ) : ℕ := (s.filter fun l ↦ codim l = i).card

theorem countCells_insert [DecidableEq (Fin N → Fin d)] (ha : a ∉ s) :
    countCells (insert a s) = addCell (countCells s) (codim a) := by
  funext i
  rw [countCells, addCell, countCells, Finset.filter_insert]
  by_cases h : codim a = i
  · rw [ite_eq_left h, ite_eq_left h.symm, Finset.card_insert_of_notMem]
    exact fun h' ↦ ha (Finset.mem_filter.mp h').1
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]

theorem cellBound_chartUnion (s : Finset (Fin N → Fin d)) :
    Saturated s → CellBound (chartUnion s) (countCells s) := by
  classical
  induction s using Finset.induction_on_max_value codim with
  | empty =>
    intro _
    have : IsEmpty ↥(chartUnion (∅ : Finset (Fin N → Fin d))) :=
      ⟨fun x ↦ by simpa [chartUnion] using x.2⟩
    exact cellBound_of_isEmpty
  | insert a s ha hmax ih =>
    intro hs
    rw [countCells_insert ha]
    refine cellBound_insert hs ha hmax (ih fun l hl l' h ↦ ?_)
    refine (Finset.mem_insert.mp (hs l (Finset.mem_insert_of_mem hl) l' h)).resolve_left ?_
    rintro rfl
    exact absurd (hmax l hl) (not_le.mpr h)

theorem chartUnion_univ : chartUnion (Finset.univ : Finset (Fin N → Fin d)) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨l, hl⟩ := exists_mem_cellSet z
  exact Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, cellSet_subset_chartSet l hl⟩

/-- A bound for the union of all charts is a bound for the space of unordered configurations. -/
theorem CellBound.unordered {b : ℕ → ℕ}
    (h : CellBound (chartUnion (Finset.univ : Finset (Fin N → Fin d))) b) :
    CellBound (UnorderedEuclidean d (N + 1)) b :=
  h.of_homotopyEquiv ((Homeomorph.Set.univ _).symm.trans
    (Homeomorph.setCongr chartUnion_univ.symm)).toHomotopyEquiv

/-- The Betti numbers are bounded by the numbers of cells, with the same Euler characteristic. -/
theorem cellBound_unordered (d N : ℕ) : CellBound (UnorderedEuclidean d (N + 1))
    (countCells (Finset.univ : Finset (Fin N → Fin d))) :=
  (cellBound_chartUnion _ fun _ _ l' _ ↦ Finset.mem_univ l').unordered

/-- The dimension of `Hⁱ(F(ℝ^d, N + 1)/𝔖_{N+1}; 𝔽₂)` is at most the number of `l : Fin N → Fin d`
with `∑ l k = i`. -/
theorem finrank_unordered_le (d N i : ℕ) :
    finrank F (H (UnorderedEuclidean d (N + 1)) i) ≤
      (Finset.univ.filter fun l : Fin N → Fin d ↦ ∑ k, (l k : ℕ) = i).card :=
  (cellBound_unordered d N).finrank_le i

instance finite_unordered (d N i : ℕ) :
    Module.Finite F (H (UnorderedEuclidean d (N + 1)) i) :=
  (cellBound_unordered d N).finite i

/-- The mod-2 cohomology of `F(ℝ^d, N + 1)/𝔖_{N+1}` vanishes in degrees above `(d - 1)N`. -/
theorem subsingleton_unordered {d N i : ℕ} (h : N * (d - 1) < i) :
    Subsingleton (H (UnorderedEuclidean d (N + 1)) i) := by
  refine (cellBound_unordered d N).subsingleton (Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun l _ hl ↦ ?_))
  have : codim l ≤ ∑ _k : Fin N, (d - 1) :=
    Finset.sum_le_sum fun k _ ↦ Nat.le_sub_one_of_lt (l k).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

end TopComb.ConfigurationCells
