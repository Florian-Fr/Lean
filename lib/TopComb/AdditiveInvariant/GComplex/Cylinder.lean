module

public import TopComb.AdditiveInvariant.GComplex.Cells
public import TopComb.GCW.Cylinder

/-!
# The cylinder of a `G`-complex as a `G`-complex

`TopComb.RelGCWComplex.cylinder` is the cylinder `I × X` of a relative `G`-complex, relative to its
two ends. Here the cylinder of a `G`-complex `X` is made into a `G`-complex: the cells of
`I × X` are `{0} × e`, `{1} × e` and `(0, 1) × e`, for the cells `e` of `X`
(`TopComb.RelGCWComplex.absCylinder`, with skeleta `cylSkel`), as described by
`absCylinder_openCell` and `exists_absCylinder_level`, `exists_absCylinder_prod`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace TopComb

universe u v

namespace RelGCWComplex

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {C : Set X} (K : GCWComplex G C)

/-- The skeleta of the cylinder: `cylSkel (m + 1) = {0, 1} × X_m ∪ I × X_{m-1}`. -/
def cylSkel : ℕ → Set (GCyl X)
  | 0 => ∅
  | m + 1 => {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ K.skeletonLT (m + 1)} ∪ {p | p.2 ∈ K.skeletonLT m}

theorem smul_mem_cylSkel (g : G) {m : ℕ} {p : GCyl X} (hp : p ∈ K.cylSkel m) :
    g • p ∈ K.cylSkel m := by
  cases m with
  | zero => exact hp.elim
  | succ m =>
    rcases hp with h | h
    · exact .inl ⟨h.1, K.smul_mem_skeletonLT g h.2⟩
    · exact .inr (K.smul_mem_skeletonLT g h)

theorem isClosed_cylSkel (m : ℕ) : IsClosed (K.cylSkel m) := by
  cases m with
  | zero => exact isClosed_empty
  | succ m =>
    exact (((isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_fst)).inter
        ((K.isClosed_skeletonLT _).preimage continuous_snd)).union
      ((K.isClosed_skeletonLT m).preimage (continuous_snd (X := I) (Y := X)))

/-- At the ends of the cylinder, `cylSkel m` is `X_{m-1}`. -/
theorem mem_cylSkel_of_end {m : ℕ} {ε : I} (hε : ε = 0 ∨ ε = 1) {x : X} :
    ((ε, x) : GCyl X) ∈ K.cylSkel m ↔ x ∈ K.skeletonLT m := by
  cases m with
  | zero => rw [K.skeletonLT_zero]; exact Iff.rfl
  | succ m => exact ⟨fun h ↦ h.elim (·.2) (K.skeletonLT_subset_succ m ·), fun h ↦ .inl ⟨hε, h⟩⟩

variable [ContinuousSMul G X]

/-- The cells `{ε} × e` of the cylinder, for `ε = 0, 1`. -/
def levelCells (m : ℕ) (ε : I) (hε : ε = 0 ∨ ε = 1) :
    GCellAttachment.{u, v, u} G (K.cylSkel m)
      (K.cylSkel m ∪ {p | p.1 = ε ∧ p.2 ∈ K.skeletonLT (m + 1)}) m where
  ι := K.cell m
  isotropy := K.isotropy m
  isClosed_isotropy := (K.cells m).isClosed_isotropy
  charMap j := ⟨fun y ↦ ((ε, K.charMap m j y) : I × X), by fun_prop⟩
  smul_charMap j h hh y := Prod.ext rfl ((K.cells m).smul_charMap j h hh _)
  subset := subset_union_left
  smul_mem_base g p hp := K.smul_mem_cylSkel g hp
  smul_charMap_mem j g y := .inr ⟨rfl, (K.cells m).smul_charMap_mem j g _⟩
  charMap_mem_base j y hy := (K.mem_cylSkel_of_end hε).2 ((K.cells m).charMap_mem_base j y hy)
  charMap_notMem_base j y hy h :=
    (K.cells m).charMap_notMem_base j y hy ((K.mem_cylSkel_of_end hε).1 h)
  injective hy hy' h := (K.cells m).injective hy hy' (congrArg Prod.snd h)
  exists_eq p hp hpA := by
    obtain ⟨t, x⟩ := p
    obtain ⟨rfl, hx⟩ : t = ε ∧ x ∈ K.skeletonLT (m + 1) := hp.resolve_left hpA
    obtain ⟨j, g, y, hy, rfl⟩ := (K.cells m).exists_eq x hx fun h ↦
      hpA ((K.mem_cylSkel_of_end hε).2 h)
    exact ⟨j, g, y, hy, rfl⟩
  isClosed_of S hS hSA hS' := by
    have hc : Continuous fun x : X ↦ ((ε, x) : GCyl X) :=
      (continuous_const.prodMk continuous_id : Continuous fun x : X ↦ ((ε, x) : I × X))
    have hT : IsClosed ((fun x : X ↦ ((ε, x) : GCyl X)) ⁻¹' S ∩ K.skeletonLT (m + 1)) := by
      refine (K.cells m).isClosed_of _ inter_subset_right ?_ fun j ↦ ?_
      · convert (hSA.preimage hc) using 1
        ext x
        have hx := K.mem_cylSkel_of_end hε (m := m) (x := x)
        exact ⟨fun h ↦ ⟨h.1.1, hx.2 h.2⟩,
          fun h ↦ ⟨⟨h.1, K.skeletonLT_subset_succ m (hx.1 h.2)⟩, hx.1 h.2⟩⟩
      · convert hS' j using 1
        ext p
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (K.cells m).smul_charMap_mem j _ _⟩⟩
    have : S = (S ∩ K.cylSkel m) ∪ {p : GCyl X | p.1 = ε ∧
        p.2 ∈ (fun x : X ↦ ((ε, x) : GCyl X)) ⁻¹' S ∩ K.skeletonLT (m + 1)} := by
      ext ⟨t, x⟩
      constructor
      · intro h
        rcases hS h with h' | ⟨h1, h2⟩
        · exact .inl ⟨h, h'⟩
        · obtain rfl : t = ε := h1
          exact .inr ⟨rfl, h, h2⟩
      · rintro (h | ⟨h1, h2, -⟩)
        · exact h.1
        · obtain rfl : t = ε := h1
          exact h2
    rw [this]
    exact hSA.union ((isClosed_singleton.preimage continuous_fst).inter
      (hT.preimage (continuous_snd (X := I) (Y := X))))

omit [ContinuousSMul G X] in
theorem cylSkel_subset (m : ℕ) : K.cylSkel (m + 1) ⊆ K.cylSkeletonLT (m + 1) := by
  rintro p (h | h)
  · exact .inl (.inl ⟨h.1, K.skeletonLT_subset _ h.2⟩)
  · exact .inr h

/-- The cells `(0, 1) × e` of the cylinder. -/
def prodCells (m : ℕ) :=
  (K.cylCells m).restrictBase (K.cylSkel_subset m) (fun g _ h ↦ K.smul_mem_cylSkel g h)
    fun j y hy ↦ by
      rcases (cubeSuccHomeomorph_mem_iff y).2 hy with h | h | h
      · exact .inl ⟨.inl h, (K.cells m).charMap_mem j _⟩
      · exact .inl ⟨.inr h, (K.cells m).charMap_mem j _⟩
      · exact .inr ((K.cells m).charMap_mem_base j _ h)

/-- The two families `{0} × e` and `{1} × e`. -/
def endCells (m : ℕ) :=
  (K.levelCells m 0 (.inl rfl)).union (K.levelCells m 1 (.inr rfl)) (by
    rintro p ⟨h | h, h' | h'⟩
    exacts [h, h, h', absurd (h.1.symm.trans h'.1) zero_ne_one])

/-- All cells of dimension `m + 1` of the cylinder. -/
def cylSuccCells (m : ℕ) :=
  (K.endCells (m + 1)).union (K.prodCells m) (by
    rintro ⟨t, x⟩ ⟨h, h' | h'⟩
    · exact h'
    · rcases h with (h | h) | (h | h)
      · exact h
      · exact absurd (.inl (.inl ⟨.inl h.1, K.skeletonLT_subset _ h.2⟩)) h'.2
      · exact h
      · exact absurd (.inl (.inl ⟨.inr h.1, K.skeletonLT_subset _ h.2⟩)) h'.2)

omit [ContinuousSMul G X] in
theorem endCells_target (m : ℕ) : (K.cylSkel m ∪ {p | p.1 = 0 ∧ p.2 ∈ K.skeletonLT (m + 1)}) ∪
    (K.cylSkel m ∪ {p | p.1 = 1 ∧ p.2 ∈ K.skeletonLT (m + 1)}) =
      K.cylSkel m ∪ {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ K.skeletonLT (m + 1)} := by
  ext p
  simp only [mem_union, mem_ofPred_eq]
  tauto

omit [ContinuousSMul G X] in
theorem cylSkel_one : (K.cylSkel 0 ∪ {p | p.1 = 0 ∧ p.2 ∈ K.skeletonLT (0 + 1)}) ∪
    (K.cylSkel 0 ∪ {p | p.1 = 1 ∧ p.2 ∈ K.skeletonLT (0 + 1)}) = K.cylSkel (0 + 1) := by
  rw [endCells_target]
  ext p
  simp [cylSkel, K.skeletonLT_zero]

omit [ContinuousSMul G X] in
theorem cylSkel_succ_succ (m : ℕ) :
    ((K.cylSkel (m + 1) ∪ {p | p.1 = 0 ∧ p.2 ∈ K.skeletonLT (m + 1 + 1)}) ∪
      (K.cylSkel (m + 1) ∪ {p | p.1 = 1 ∧ p.2 ∈ K.skeletonLT (m + 1 + 1)})) ∪
      (K.cylSkel (m + 1) ∪ (K.cylSkeletonLT (m + 2) \ K.cylSkeletonLT (m + 1))) =
        K.cylSkel (m + 1 + 1) := by
  rw [endCells_target]
  ext ⟨t, x⟩
  constructor
  · rintro ((h | h) | (h | ⟨h, h'⟩))
    · rcases h with h | h
      · exact .inr h.2
      · exact .inr (K.skeletonLT_subset_succ m h)
    · exact .inl h
    · rcases h with h | h
      · exact .inr h.2
      · exact .inr (K.skeletonLT_subset_succ m h)
    · exact .inr (h.resolve_left fun h ↦ h' (.inl h))
  · rintro (h | h)
    · exact .inl (.inr h)
    · by_cases ht : t = 0 ∨ t = 1
      · exact .inl (.inl (.inl ⟨ht, h⟩))
      · by_cases hx : x ∈ K.skeletonLT m
        · exact .inl (.inl (.inr hx))
        · refine .inr (.inr ⟨.inr h, ?_⟩)
          rintro ((h' | h') | h')
          exacts [ht h'.1, h', hx h']

/-- **The cylinder `I × X` of a `G`-complex as a `G`-complex.** -/
@[simps]
def absCylinder : GCWComplex G {p : GCyl X | p.2 ∈ C} where
  skeletonLT := K.cylSkel
  skeletonLT_zero := rfl
  isGCellAttachment m := by
    cases m with
    | zero => exact K.cylSkel_one ▸ (K.endCells 0).isGCellAttachment
    | succ m => exact K.cylSkel_succ_succ m ▸ (K.cylSuccCells m).isGCellAttachment
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := by
    refine Subset.antisymm (iUnion_subset fun m p hp ↦ ?_) fun p hp ↦ ?_
    · cases m with
      | zero => exact hp.elim
      | succ m => exact hp.elim (fun h ↦ K.skeletonLT_subset _ h.2) (K.skeletonLT_subset _ ·)
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset (show p.2 ∈ C from hp))
      exact mem_iUnion.2 ⟨m + 1, .inr hm⟩
  isClosed_of_inter S hS h := by
    rw [← GCyl.isClosed_toProdSet]
    refine K.isClosed_prod_of_skeletonLT (W := I) (fun p hp ↦ ⟨mem_univ _, hS hp⟩) fun n ↦ ?_
    have hset : GCyl.toProdSet S ∩ (univ : Set I) ×ˢ K.skeletonLT n =
        GCyl.toProdSet ((S ∩ K.cylSkel (n + 1)) ∩ {p : GCyl X | p.2 ∈ K.skeletonLT n}) := by
      ext p
      rw [mem_inter_iff, GCyl.mem_toProdSet, GCyl.mem_toProdSet, mem_prod]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨⟨h1, .inr h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, mem_univ _, h2⟩⟩
    rw [hset, GCyl.isClosed_toProdSet]
    exact (h (n + 1)).inter ((K.isClosed_skeletonLT n).preimage
      (continuous_snd (X := I) (Y := X)))

omit [ContinuousSMul G X] in
theorem levelCells_openCell (m : ℕ) (ε : I) (hε : ε = 0 ∨ ε = 1) (j : K.cell m) :
    (K.levelCells m ε hε).openCell j = {z | z.1 = ε ∧ z.2 ∈ K.openCell m j} := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨g, y, hy, h⟩
    exact ⟨(congrArg Prod.fst h).symm, g, y, hy, congrArg Prod.snd h⟩
  · rintro ⟨rfl, g, y, hy, h⟩
    exact ⟨g, y, hy, Prod.ext rfl h⟩

theorem cylCells_openCell (m : ℕ) (j : K.cell m) :
    (K.cylCells m).openCell j = {z | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ∈ K.openCell m j} := by
  have key : ∀ y : CubeDisk (m + 1), ‖(y : Fin (m + 1) → ℝ)‖ < 1 ↔
      (cubeSuccHomeomorph m y).1 ≠ 0 ∧ (cubeSuccHomeomorph m y).1 ≠ 1 ∧
        ‖(((cubeSuccHomeomorph m y).2 : CubeDisk m) : Fin m → ℝ)‖ < 1 := by
    intro y
    have h := (cubeSuccHomeomorph_mem_iff y).not
    have h1 : y ∉ CubeDisk.boundary (m + 1) ↔ ‖(y : Fin (m + 1) → ℝ)‖ < 1 :=
      ⟨(CubeDisk.norm_lt_one_or_eq_one y).resolve_right, fun h h' ↦ h.ne h'⟩
    have h2 : (cubeSuccHomeomorph m y).2 ∉ CubeDisk.boundary m ↔
        ‖(((cubeSuccHomeomorph m y).2 : CubeDisk m) : Fin m → ℝ)‖ < 1 :=
      ⟨(CubeDisk.norm_lt_one_or_eq_one _).resolve_right, fun h h' ↦ h.ne h'⟩
    rw [← h1, ← h, cubeSuccBoundary, mem_ofPred_eq, not_or, not_or, h2]
  ext ⟨t, x⟩
  constructor
  · rintro ⟨g, y, hy, h⟩
    obtain ⟨h0, h1, h2⟩ := (key y).1 hy
    obtain rfl : (cubeSuccHomeomorph m y).1 = t := congrArg Prod.fst h
    exact ⟨h0, h1, g, _, h2, congrArg Prod.snd h⟩
  · rintro ⟨h0, h1, g, z, hz, h⟩
    refine ⟨g, (cubeSuccHomeomorph m).symm (t, z), (key _).2 ?_, ?_⟩
    · rw [Homeomorph.apply_symm_apply]
      exact ⟨h0, h1, hz⟩
    · change ((cubeSuccHomeomorph m ((cubeSuccHomeomorph m).symm (t, z))).1,
        g • K.charMap m j (cubeSuccHomeomorph m ((cubeSuccHomeomorph m).symm (t, z))).2) = (t, x)
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext rfl h

/-- The open cells of the cylinder are the sets `{0} × e`, `{1} × e` and `(0, 1) × e`, for the open
cells `e` of `X`. -/
theorem absCylinder_openCell (p : K.absCylinder.Cells) :
    ∃ q : K.Cells, (∃ ε : I, (ε = 0 ∨ ε = 1) ∧ p.dim = q.dim ∧
        p.openCell = {z | z.1 = ε ∧ z.2 ∈ q.openCell}) ∨
      (p.dim = q.dim + 1 ∧ p.openCell = {z | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ∈ q.openCell}) := by
  obtain ⟨n, j⟩ := p
  cases n with
  | zero =>
    obtain ⟨i, hi⟩ := (K.absCylinder.exists_openCell_eq_iff (K.endCells 0) rfl K.cylSkel_one).1 j
    rcases i with i | i
    · exact ⟨⟨0, i⟩, .inl ⟨0, .inl rfl, rfl, hi.symm.trans (K.levelCells_openCell _ _ (by simp) i)⟩⟩
    · exact ⟨⟨0, i⟩, .inl ⟨1, .inr rfl, rfl, hi.symm.trans (K.levelCells_openCell _ _ (by simp) i)⟩⟩
  | succ m =>
    obtain ⟨i, hi⟩ := (K.absCylinder.exists_openCell_eq_iff (K.cylSuccCells m) rfl
      (K.cylSkel_succ_succ m)).1 j
    rcases i with (i | i) | i
    · exact ⟨⟨m + 1, i⟩, .inl ⟨0, .inl rfl, rfl,
        hi.symm.trans (K.levelCells_openCell _ _ (by simp) i)⟩⟩
    · exact ⟨⟨m + 1, i⟩, .inl ⟨1, .inr rfl, rfl,
        hi.symm.trans (K.levelCells_openCell _ _ (by simp) i)⟩⟩
    · exact ⟨⟨m, i⟩, .inr ⟨rfl, hi.symm.trans (K.cylCells_openCell _ i)⟩⟩

/-- Every set `{ε} × e`, `ε = 0, 1`, is an open cell of the cylinder. -/
theorem exists_absCylinder_level (q : K.Cells) {ε : I} (hε : ε = 0 ∨ ε = 1) :
    ∃ p : K.absCylinder.Cells, p.dim = q.dim ∧ p.openCell = {z | z.1 = ε ∧ z.2 ∈ q.openCell} := by
  obtain ⟨n, i⟩ := q
  cases n with
  | zero =>
    have h := (K.absCylinder.exists_openCell_eq_iff (K.endCells 0) rfl K.cylSkel_one).2
    rcases hε with rfl | rfl
    · obtain ⟨j, hj⟩ := h (.inl i)
      exact ⟨⟨0, j⟩, rfl, hj.trans (K.levelCells_openCell _ _ (by simp) i)⟩
    · obtain ⟨j, hj⟩ := h (.inr i)
      exact ⟨⟨0, j⟩, rfl, hj.trans (K.levelCells_openCell _ _ (by simp) i)⟩
  | succ m =>
    have h := (K.absCylinder.exists_openCell_eq_iff (K.cylSuccCells m) rfl
      (K.cylSkel_succ_succ m)).2
    rcases hε with rfl | rfl
    · obtain ⟨j, hj⟩ := h (.inl (.inl i))
      exact ⟨⟨m + 1, j⟩, rfl, hj.trans (K.levelCells_openCell _ _ (by simp) i)⟩
    · obtain ⟨j, hj⟩ := h (.inl (.inr i))
      exact ⟨⟨m + 1, j⟩, rfl, hj.trans (K.levelCells_openCell _ _ (by simp) i)⟩

/-- Every set `(0, 1) × e` is an open cell of the cylinder. -/
theorem exists_absCylinder_prod (q : K.Cells) :
    ∃ p : K.absCylinder.Cells, p.dim = q.dim + 1 ∧
      p.openCell = {z | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ∈ q.openCell} := by
  obtain ⟨j, hj⟩ := (K.absCylinder.exists_openCell_eq_iff (K.cylSuccCells q.1) rfl
    (K.cylSkel_succ_succ q.1)).2 (.inr q.2)
  exact ⟨⟨q.1 + 1, j⟩, rfl, hj.trans (K.cylCells_openCell _ q.2)⟩

/-- The cylinder of a finite complex is finite. -/
instance [Finite K.Cells] : Finite K.absCylinder.Cells := by
  have h : (range (Cells.openCell (K := K.absCylinder))).Finite := by
    refine (((finite_range fun q : K.Cells ↦ {z : GCyl X | z.1 = 0 ∧ z.2 ∈ q.openCell}).union
      (finite_range fun q : K.Cells ↦ {z : GCyl X | z.1 = 1 ∧ z.2 ∈ q.openCell})).union
      (finite_range fun q : K.Cells ↦
        {z : GCyl X | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ∈ q.openCell})).subset ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, ⟨ε, rfl | rfl, -, h⟩ | ⟨-, h⟩⟩ := K.absCylinder_openCell p
    · exact .inl (.inl ⟨q, h.symm⟩)
    · exact .inl (.inr ⟨q, h.symm⟩)
    · exact .inr ⟨q, h.symm⟩
  have := h.to_subtype
  exact Finite.of_injective (rangeFactorization (Cells.openCell (K := K.absCylinder)))
    (rangeFactorization_injective.2 Cells.openCell_injective)

end RelGCWComplex

end TopComb
