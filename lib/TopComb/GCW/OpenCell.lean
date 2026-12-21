module

public import TopComb.GCW.CellAttachmentHausdorff
public import TopComb.GCW.CellAttachmentHomotopy

/-!
# Coordinates on the open cells of an equivariant cell attachment

Let `B` be obtained from a closed `A ⊆ X` by attaching equivariant cells `G/K_j × Dⁿ`
(`TopComb.GCellAttachment`, T. tom Dieck, *Transformation Groups*, II(1.3)). The characteristic
map of the cell `j` descends to `G/K_j × Dⁿ → X` (`cellQuotMap`), which maps `G/K_j × int Dⁿ`
homeomorphically onto the open cell: its inverse `openCellCoord` is continuous on the open cell
(`continuousOn_openCellCoord`). In these coordinates one can move the `Dⁿ`-component of a point of
an open cell while keeping its `G/K_j`-component, which is how maps are pushed off the open cells
of fixed point sets (`TopComb.GCW.Compression`).

* the open cell is open in `B` (`isClosed_diff_openCell`), the part `{g • φ_j x | |x| ≤ r}` of a
  cell is closed for `r < 1` (`isClosed_cellPart`), and the part `{g • φ_j x | |x| < r}` is open in
  `B` (`isClosed_diff_cellBall`);
* `cellDeform`: a homotopy of the closed unit ball relative to its boundary sphere, applied in the
  cell `j` and the identity elsewhere, is a `G`-homotopy of `B` relative to `A`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v w

instance (n : ℕ) : Nonempty (CubeDisk n) := ⟨CubeDisk.center n⟩

instance {G : Type*} [Group G] (H : Subgroup G) : Nonempty (G ⧸ H) := ⟨((1 : G) : G ⧸ H)⟩

namespace GCellAttachment

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)

/-- The characteristic map of the cell `j` on `G/K_j × Dⁿ`, `(g K_j, x) ↦ g • φ_j x`. -/
def cellQuotMap (j : c.ι) (p : (G ⧸ c.isotropy j) × CubeDisk n) : X :=
  Quotient.liftOn' p.1 (fun g ↦ g • c.charMap j p.2) fun _ _ h ↦
    (c.cellMap_eq_of_inv_mul_mem (QuotientGroup.leftRel_apply.1 h) p.2).symm

@[simp] theorem cellQuotMap_mk (j : c.ι) (g : G) (x : CubeDisk n) :
    c.cellQuotMap j ((g : G ⧸ c.isotropy j), x) = g • c.charMap j x := rfl

theorem smul_cellQuotMap (j : c.ι) (g : G) (p : (G ⧸ c.isotropy j) × CubeDisk n) :
    g • c.cellQuotMap j p = c.cellQuotMap j (g • p.1, p.2) := by
  obtain ⟨q, x⟩ := p
  induction q using QuotientGroup.induction_on with
  | H g' => simp [mul_smul]

theorem cellQuotMap_mem (j : c.ι) (p : (G ⧸ c.isotropy j) × CubeDisk n) :
    c.cellQuotMap j p ∈ B := by
  obtain ⟨q, x⟩ := p
  induction q using QuotientGroup.induction_on with
  | H g => exact c.smul_charMap_mem j g x

/-- The interior of `G/K_j × Dⁿ`. -/
def interiorPart (j : c.ι) : Set ((G ⧸ c.isotropy j) × CubeDisk n) :=
  {p | ‖((p.2 : CubeDisk n) : Fin n → ℝ)‖ < 1}

theorem cellQuotMap_injOn (j : c.ι) : InjOn (c.cellQuotMap j) (c.interiorPart j) := by
  rintro ⟨q, x⟩ hx ⟨q', x'⟩ hx' h
  induction q using QuotientGroup.induction_on with
  | H g =>
  induction q' using QuotientGroup.induction_on with
  | H g' =>
  obtain ⟨-, rfl, hk⟩ := c.injective hx hx' h
  simp only [Prod.mk.injEq, and_true]
  exact QuotientGroup.eq.2 hk

theorem cellQuotMap_image_interiorPart (j : c.ι) :
    c.cellQuotMap j '' c.interiorPart j = c.openCell j := by
  ext y
  constructor
  · rintro ⟨⟨q, x⟩, hx, rfl⟩
    induction q using QuotientGroup.induction_on with
    | H g => exact c.smul_charMap_mem_openCell j g hx
  · rintro ⟨g, x, hx, rfl⟩
    exact ⟨((g : G ⧸ c.isotropy j), x), hx, rfl⟩

/-- The inverse of `cellQuotMap` on the open cell: the coordinates `(g K_j, x)` with `|x| < 1` of
a point `g • φ_j x` of the open cell. -/
def openCellCoord (j : c.ι) : X → (G ⧸ c.isotropy j) × CubeDisk n :=
  Function.invFunOn (c.cellQuotMap j) (c.interiorPart j)

theorem openCellCoord_mem_interiorPart {j : c.ι} {y : X} (hy : y ∈ c.openCell j) :
    c.openCellCoord j y ∈ c.interiorPart j :=
  Function.invFunOn_mem (by rwa [← c.cellQuotMap_image_interiorPart] at hy)

theorem cellQuotMap_openCellCoord {j : c.ι} {y : X} (hy : y ∈ c.openCell j) :
    c.cellQuotMap j (c.openCellCoord j y) = y :=
  Function.invFunOn_eq (by rwa [← c.cellQuotMap_image_interiorPart] at hy)

theorem openCellCoord_cellQuotMap {j : c.ι} {p : (G ⧸ c.isotropy j) × CubeDisk n}
    (hp : p ∈ c.interiorPart j) : c.openCellCoord j (c.cellQuotMap j p) = p :=
  c.cellQuotMap_injOn j (c.openCellCoord_mem_interiorPart
    (c.cellQuotMap_image_interiorPart j ▸ mem_image_of_mem _ hp))
    hp (c.cellQuotMap_openCellCoord (c.cellQuotMap_image_interiorPart j ▸ mem_image_of_mem _ hp))

theorem openCellCoord_smul {j : c.ι} {y : X} (hy : y ∈ c.openCell j) (g : G) :
    c.openCellCoord j (g • y) = (g • (c.openCellCoord j y).1, (c.openCellCoord j y).2) := by
  conv_lhs => rw [← c.cellQuotMap_openCellCoord hy, c.smul_cellQuotMap]
  exact c.openCellCoord_cellQuotMap (c.openCellCoord_mem_interiorPart hy)

/-- An element fixing a point of the open cell fixes its `G/K_j`-coordinate. -/
theorem smul_openCellCoord_fst_eq {j : c.ι} {y : X} (hy : y ∈ c.openCell j) {g : G}
    (hg : g • y = y) : g • (c.openCellCoord j y).1 = (c.openCellCoord j y).1 := by
  have := c.openCellCoord_smul hy g
  rw [hg] at this
  exact (congrArg Prod.fst this).symm

/-- Replacing the `Dⁿ`-coordinate of a point of the open cell `j` by `x`. -/
def cellMove (j : c.ι) (y : X) (x : CubeDisk n) : X :=
  c.cellQuotMap j ((c.openCellCoord j y).1, x)

theorem cellMove_self {j : c.ι} {y : X} (hy : y ∈ c.openCell j) :
    c.cellMove j y (c.openCellCoord j y).2 = y :=
  c.cellQuotMap_openCellCoord hy

theorem cellMove_mem (j : c.ι) (y : X) (x : CubeDisk n) : c.cellMove j y x ∈ B :=
  c.cellQuotMap_mem j _

theorem smul_cellMove_eq {j : c.ι} {y : X} (hy : y ∈ c.openCell j) {g : G} (hg : g • y = y)
    (x : CubeDisk n) : g • c.cellMove j y x = c.cellMove j y x := by
  rw [cellMove, c.smul_cellQuotMap, c.smul_openCellCoord_fst_eq hy hg]

theorem cellMove_mem_openCell (j : c.ι) (y : X) {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ < 1) : c.cellMove j y x ∈ c.openCell j := by
  rw [← c.cellQuotMap_image_interiorPart]
  exact mem_image_of_mem _ hx

theorem openCellCoord_cellMove (j : c.ι) (y : X) {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ < 1) : (c.openCellCoord j (c.cellMove j y x)).2 = x := by
  rw [cellMove, c.openCellCoord_cellQuotMap hx]

theorem cellMove_mem_base {j : c.ι} (y : X) {x : CubeDisk n} (hx : ‖(x : Fin n → ℝ)‖ = 1) :
    c.cellMove j y x ∈ A := by
  obtain ⟨q, -⟩ := c.openCellCoord j y
  rw [cellMove]
  generalize (c.openCellCoord j y).1 = q
  induction q using QuotientGroup.induction_on with
  | H g => exact c.smul_mem_base g _ (c.charMap_mem_base j x hx)

section Topology

variable [IsTopologicalGroup G] [ContinuousSMul G X]

theorem continuous_cellQuotMap (j : c.ι) : Continuous (c.cellQuotMap j) :=
  (QuotientGroup.isOpenQuotientMap_mk.prodMap (IsOpenQuotientMap.id (X := CubeDisk n))
    ).continuous_comp_iff.1 (c.continuous_cellMap j)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The open cell `j` is open in `B`. -/
theorem isClosed_diff_openCell (hA : IsClosed A) (j : c.ι) : IsClosed (B \ c.openCell j) := by
  classical
  let O : c.ι → Set (G × CubeDisk n) := fun j' ↦ {p | j' = j ∧ ‖(p.2 : Fin n → ℝ)‖ < 1}
  have hO : c.IsCellOpen O := by
    refine ⟨fun j' ↦ ?_, fun j' p hp ↦ hp.2, fun j' p hp _ _ ↦ hp⟩
    by_cases hj : j' = j
    · simpa [O, hj] using isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
        continuous_snd)) continuous_const
    · simp [O, hj]
  have : c.cellSet O = c.openCell j := by
    ext y
    constructor
    · rintro ⟨j', p, ⟨rfl, hp⟩, rfl⟩
      exact c.smul_charMap_mem_openCell j' p.1 hp
    · rintro ⟨g, x, hx, rfl⟩
      exact ⟨j, (g, x), ⟨rfl, hx⟩, rfl⟩
  rw [← this]
  exact hO.isClosed_diff hA

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The coordinates are continuous on the open cell. -/
theorem continuousOn_openCellCoord (hA : IsClosed A) (j : c.ι) :
    ContinuousOn (c.openCellCoord j) (c.openCell j) := by
  classical
  rw [continuousOn_iff']
  intro V hV
  let O : c.ι → Set (G × CubeDisk n) := fun j' ↦
    {p | ∃ h : j' = j, ‖(p.2 : Fin n → ℝ)‖ < 1 ∧
      ((p.1 : G ⧸ c.isotropy j), p.2) ∈ V}
  have hO : c.IsCellOpen O := by
    refine ⟨fun j' ↦ ?_, fun j' p hp ↦ hp.2.1, fun j' p hp h hh ↦ ?_⟩
    · by_cases hj : j' = j
      · subst hj
        simp only [O, exists_true_left]
        exact (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
          continuous_const).inter (hV.preimage ((QuotientGroup.continuous_mk.comp
            continuous_fst).prodMk continuous_snd))
      · simp [O, hj]
    · obtain ⟨rfl, h1, h2⟩ := hp
      exact ⟨rfl, h1, by simpa [QuotientGroup.mk_mul_of_mem _ hh] using h2⟩
  refine ⟨(B \ c.cellSet O)ᶜ, (hO.isClosed_diff hA).isOpen_compl, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_sdiff, not_and, not_not]
  constructor
  · rintro ⟨hyV, hy⟩
    refine ⟨fun _ ↦ ?_, hy⟩
    have hcoord := c.openCellCoord_mem_interiorPart hy
    have hmap := c.cellQuotMap_openCellCoord hy
    refine ⟨j, ((c.openCellCoord j y).1.out, (c.openCellCoord j y).2),
      ⟨rfl, hcoord, ?_⟩, ?_⟩
    · simpa using hyV
    · calc c.cellMap j _ = c.cellQuotMap j
            ((((c.openCellCoord j y).1.out : G) : G ⧸ c.isotropy j), (c.openCellCoord j y).2) :=
            rfl
        _ = c.cellQuotMap j (c.openCellCoord j y) := by rw [QuotientGroup.out_eq']
        _ = y := hmap
  · rintro ⟨hyO, hy⟩
    refine ⟨?_, hy⟩
    obtain ⟨j', p, ⟨rfl, hp1, hp2⟩, rfl⟩ := hyO (c.openCell_subset j hy)
    have : c.cellMap j' p = c.cellQuotMap j' ((p.1 : G ⧸ c.isotropy j'), p.2) := rfl
    rw [this, c.openCellCoord_cellQuotMap hp1]
    exact hp2

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The part `{g • φ_j x | |x| ≤ r}` of the cell `j` is closed, for `r < 1`. -/
theorem isClosed_cellPart (j : c.ι) {r : ℝ} (hr : r < 1) :
    IsClosed {y | ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ ≤ r ∧ g • c.charMap j x = y} := by
  classical
  refine c.isClosed_of _ (by rintro _ ⟨g, x, -, rfl⟩; exact c.smul_charMap_mem j g x) ?_
    fun j' ↦ ?_
  · convert isClosed_empty using 1
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨g, x, hx, rfl⟩, h⟩
    exact (hx.trans_lt hr).ne ((c.smul_charMap_mem_base_iff j g x).1 h)
  · by_cases hj : j' = j
    · subst hj
      convert isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const (f := fun p : G × CubeDisk n ↦ ‖((p.2 : CubeDisk n) : Fin n → ℝ)‖)
        (g := fun _ ↦ r) using 1
      ext ⟨g, x⟩
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨g', x', hx', h⟩
        rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
        · obtain ⟨-, rfl, -⟩ := c.injective (hx'.trans_lt hr) hx h
          exact hx'
        · refine absurd ((c.smul_charMap_mem_base_iff j' g x).2 hx) ?_
          rw [← h, c.smul_charMap_mem_base_iff]
          exact (hx'.trans_lt hr).ne
      · intro hx
        exact ⟨g, x, hx, rfl⟩
    · convert isClosed_empty using 1
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro ⟨g, x⟩ ⟨g', x', hx', h⟩
      rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
      · exact hj (c.injective (hx'.trans_lt hr) hx h).1.symm
      · refine absurd ((c.smul_charMap_mem_base_iff j' g x).2 hx) ?_
        rw [← h, c.smul_charMap_mem_base_iff]
        exact (hx'.trans_lt hr).ne

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The part `{g • φ_j x | |x| < r}` of the cell `j` is open in `B`, for `r ≤ 1`. -/
theorem isClosed_diff_cellBall (hA : IsClosed A) (j : c.ι) {r : ℝ} (hr : r ≤ 1) :
    IsClosed (B \ {y | ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ < r ∧
      g • c.charMap j x = y}) := by
  classical
  let O : c.ι → Set (G × CubeDisk n) := fun j' ↦ {p | j' = j ∧ ‖(p.2 : Fin n → ℝ)‖ < r}
  have hO : c.IsCellOpen O := by
    refine ⟨fun j' ↦ ?_, fun j' p hp ↦ hp.2.trans_le hr, fun j' p hp _ _ ↦ hp⟩
    by_cases hj : j' = j
    · simpa [O, hj] using isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
        continuous_snd)) continuous_const
    · simp [O, hj]
  convert hO.isClosed_diff hA using 2
  ext y
  constructor
  · rintro ⟨g, x, hx, rfl⟩
    exact ⟨j, (g, x), ⟨rfl, hx⟩, rfl⟩
  · rintro ⟨j', p, ⟨rfl, hp⟩, rfl⟩
    exact ⟨p.1, p.2, hp, rfl⟩

end Topology

/-! ### Deforming one cell -/

section Deform

variable [ContinuousSMul G X]

/-- **Deforming one cell.** A homotopy `Ψ` of the closed unit ball into itself relative to the
unit sphere, applied in the cell `j` (`g • φ_j x ↦ g • φ_j (Ψ (t, x))`) and the identity on `A`
and on the other cells, is a `G`-homotopy of `B`, starting at the identity, relative to `A`. -/
theorem exists_cellDeform (hA : IsClosed A) (j : c.ι) (Ψ : C(I × (Fin n → ℝ), Fin n → ℝ))
    (hΨ : ∀ t (x : Fin n → ℝ), ‖x‖ ≤ 1 → ‖Ψ (t, x)‖ ≤ 1)
    (hΨ0 : ∀ x, Ψ (0, x) = x) (hΨs : ∀ t (x : Fin n → ℝ), ‖x‖ = 1 → Ψ (t, x) = x) :
    ∃ D : I × X → X, ContinuousOn D (univ ×ˢ B) ∧
      (∀ (g : G) t, ∀ b ∈ B, D (t, g • b) = g • D (t, b)) ∧
      (∀ t, ∀ x ∈ A, D (t, x) = x) ∧ (∀ b ∈ B, D (0, b) = b) ∧
      (∀ t, ∀ b ∈ B, b ∉ c.openCell j → D (t, b) = b) ∧
      (∀ t (g : G) (x : CubeDisk n), D (t, g • c.charMap j x) =
        g • c.charMap j ⟨Ψ (t, x), mem_closedBall_zero_iff.2 (hΨ t x (CubeDisk.norm_le_one x))⟩) ∧
      ∀ t, ∀ b ∈ B, D (t, b) ∈ B := by
  classical
  let k : c.ι → C(I × CubeDisk n, X) := fun j' ↦
    if j' = j then ⟨fun p ↦ c.charMap j ⟨Ψ (p.1, p.2),
      mem_closedBall_zero_iff.2 (hΨ p.1 p.2 (CubeDisk.norm_le_one p.2))⟩,
      (c.charMap j).continuous.comp ((Ψ.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩
    else (c.charMap j').comp ContinuousMap.snd
  have hkj : ∀ p, k j p = c.charMap j ⟨Ψ (p.1, p.2),
      mem_closedBall_zero_iff.2 (hΨ p.1 p.2 (CubeDisk.norm_le_one p.2))⟩ := by
    intro p
    simp [k]
  have hkne : ∀ j', j' ≠ j → ∀ p, k j' p = c.charMap j' p.2 := by
    intro j' hj p
    simp [k, hj]
  obtain ⟨D, hDc, hDG, hDA, hDcell⟩ := c.exists_extend_prod hA (W := I) (fun p ↦ p.2)
    continuous_snd.continuousOn (fun _ _ _ _ ↦ rfl) k
    (fun j' h hh p ↦ by
      by_cases hj : j' = j
      · subst hj
        rw [hkj, c.smul_charMap j' h hh]
      · rw [hkne j' hj, c.smul_charMap j' h hh])
    (fun j' t x hx ↦ by
      by_cases hj : j' = j
      · subst hj
        rw [hkj]
        congr 1
        exact Subtype.ext (hΨs t x hx)
      · rw [hkne j' hj])
  have hD0 : ∀ b ∈ B, D (0, b) = b := by
    intro b hb
    by_cases hbA : b ∈ A
    · exact hDA 0 b hbA
    · obtain ⟨j', g, x, -, rfl⟩ := c.exists_eq b hb hbA
      rw [hDcell]
      by_cases hj : j' = j
      · subst hj
        rw [hkj]
        congr 2
        exact Subtype.ext (hΨ0 x)
      · rw [hkne j' hj]
  refine ⟨D, hDc, hDG, hDA, hD0, fun t b hb hbj ↦ ?_, fun t g x ↦ by rw [hDcell, hkj], ?_⟩
  · by_cases hbA : b ∈ A
    · exact hDA t b hbA
    · obtain ⟨j', g, x, hx, rfl⟩ := c.exists_eq b hb hbA
      have hj : j' ≠ j := fun h ↦ hbj (h ▸ c.smul_charMap_mem_openCell j' g hx)
      rw [hDcell, hkne j' hj]
  · intro t b hb
    by_cases hbA : b ∈ A
    · rw [hDA t b hbA]
      exact c.subset hbA
    · obtain ⟨j', g, x, -, rfl⟩ := c.exists_eq b hb hbA
      rw [hDcell]
      by_cases hj : j' = j
      · subst hj
        rw [hkj]
        exact c.smul_mem (c.charMap_mem j' _)
      · rw [hkne j' hj]
        exact c.smul_mem (c.charMap_mem j' _)

end Deform

end GCellAttachment

end TopComb
