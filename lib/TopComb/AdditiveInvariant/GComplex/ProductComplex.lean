module

public import TopComb.AdditiveInvariant.GComplex.OrbitProduct
public import TopComb.BurnsideRing.Basic
public import TopComb.GCW.ClassicalCW
public import TauCeti.Topology.CWComplex.Classical.Product

/-!
# Products of finite `G`-complexes for a discrete group

Let `G` be a discrete group. A `G`-complex `X` is a classical CW complex whose open cells are
permuted by `G`, and an element carrying an open cell onto itself fixes it pointwise
(`TopComb.RelGCWComplex.isCellularAction`); conversely such an action gives a `G`-complex. The
product of two finite complexes `X`, `Y` with this property, with the diagonal action, has it again,
and so `X × Y` is a finite `G`-complex (`TopComb.FiniteGComplex.prod`), with subcomplexes `A × B`
for subcomplexes `A ⊆ X` and `B ⊆ Y` (`TopComb.FiniteGComplex.isSubcomplex_setProd`).

For finite `G`, the combination `∑ (-1)ⁿ [G/K]` over the cells `G/K × Dⁿ` of `X`, in the Burnside
ring, has as its mark at `H` the sum of `(-1)ⁿ` over the ordinary `n`-cells which `H` carries to
themselves (`TopComb.RelGCWComplex.mark_cellSum`). Hence this combination is multiplicative
(`TopComb.FiniteGComplex.cellSum_prod`). These facts are used for the ring structure in
T. tom Dieck, *Transformation Groups*, IV(1.10).
-/

@[expose] public section

noncomputable section

open Set Topology Metric CategoryTheory
open Topology.RelCWComplex (cell openCell closedCell skeletonLT)
open scoped Pointwise

namespace TopComb

universe u v

/-! ### Ordinary cells invariant under a subgroup -/

section Classical

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The ordinary cells which the subgroup `H` carries to themselves. -/
def InvariantCell (H : Subgroup G) (C : Set X) [CWComplex C] : Type u :=
  Σ n, {i : cell C n // ∀ h ∈ H, h • openCell n i = openCell n i}

/-- The sum of `(-1)ⁿ` over the ordinary `n`-cells which `H` carries to themselves. -/
def invariantCellSum (H : Subgroup G) (C : Set X) [CWComplex C] : ℤ :=
  ∑ᶠ c : InvariantCell H C, (-1 : ℤ) ^ c.1

instance (H : Subgroup G) (C : Set X) [CWComplex C] [RelCWComplex.Finite C] :
    Finite (InvariantCell H C) :=
  have : Finite (Σ n, cell C n) := RelCWComplex.finite_cells_of_finite
  Finite.of_injective (fun c : InvariantCell H C ↦ (⟨c.1, c.2.1⟩ : Σ n, cell C n)) (by
    rintro ⟨n, i, hi⟩ ⟨m, j, hj⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    rfl)

omit [TopologicalSpace X] in
theorem smul_prod_set {Y : Type u} [MulAction G Y] (g : G) (s : Set X) (t : Set Y) :
    g • s ×ˢ t = (g • s) ×ˢ (g • t) := by
  ext ⟨x, y⟩
  simp only [mem_smul_set_iff_inv_smul_mem, mem_prod, Prod.smul_mk]

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {C : Set X} {D : Set Y} [CWComplex C]
  [CWComplex D] [RelCWComplex.Finite C] [RelCWComplex.Finite D]

/-- The product of two ordinary cells. -/
def prodCell (a : Σ n, cell C n) (b : Σ n, cell D n) : cell (C ×ˢ D) (a.1 + b.1) :=
  (TauCeti.cellProdEquiv _).symm ⟨⟨(a.1, b.1), Finset.mem_antidiagonal.2 rfl⟩, a.2, b.2⟩

omit [MulAction G X] [MulAction G Y] in
theorem openCell_prodCell (a : Σ n, cell C n) (b : Σ n, cell D n) :
    openCell _ (prodCell a b) = openCell a.1 a.2 ×ˢ openCell b.1 b.2 :=
  TauCeti.openCell_cellProdEquiv_symm _

theorem exists_prodCell {n : ℕ} (c : cell (C ×ˢ D) n) :
    ∃ (a : Σ n, cell C n) (b : Σ n, cell D n) (h : a.1 + b.1 = n), h ▸ prodCell a b = c := by
  obtain ⟨⟨⟨⟨p, q⟩, hpq⟩, i, j⟩, rfl⟩ := (TauCeti.cellProdEquiv n).symm.surjective c
  obtain rfl := Finset.mem_antidiagonal.1 hpq
  exact ⟨⟨p, i⟩, ⟨q, j⟩, rfl, rfl⟩

omit [RelCWComplex.Finite C] in
theorem openCell_nonempty' (a : Σ n, cell C n) : (openCell a.1 a.2).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩

omit [RelCWComplex.Finite C] in
theorem sigma_eq_of_openCell_eq {a b : Σ n, cell C n} (h : openCell a.1 a.2 = openCell b.1 b.2) :
    a = b := by
  obtain ⟨x, hx⟩ := openCell_nonempty' a
  by_contra hab
  exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hab) hx (h ▸ hx)

/-- The signed number of `H`-invariant cells is multiplicative. -/
theorem invariantCellSum_prod (H : Subgroup G) :
    invariantCellSum H (C ×ˢ D) = invariantCellSum H C * invariantCellSum H D := by
  have hinv : ∀ (a : Σ n, cell C n) (b : Σ n, cell D n),
      (∀ h ∈ H, h • openCell _ (prodCell a b) = openCell _ (prodCell a b)) ↔
        (∀ h ∈ H, h • openCell a.1 a.2 = openCell a.1 a.2) ∧
          ∀ h ∈ H, h • openCell b.1 b.2 = openCell b.1 b.2 := by
    intro a b
    rw [← forall₂_and]
    refine forall₂_congr fun h _ ↦ ?_
    rw [openCell_prodCell, smul_prod_set, prod_eq_prod_iff_of_nonempty
      (((openCell_nonempty' a).smul_set).prod (openCell_nonempty' b).smul_set)]
  let f : InvariantCell H C × InvariantCell H D → InvariantCell H (C ×ˢ D) := fun p ↦
    ⟨p.1.1 + p.2.1, prodCell ⟨p.1.1, p.1.2.1⟩ ⟨p.2.1, p.2.2.1⟩,
      (hinv ⟨p.1.1, p.1.2.1⟩ ⟨p.2.1, p.2.2.1⟩).2 ⟨p.1.2.2, p.2.2.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨n, i, hi⟩, ⟨m, j, hj⟩⟩ ⟨⟨n', i', hi'⟩, ⟨m', j', hj'⟩⟩ h
      have h1 : openCell _ (prodCell (C := C) (D := D) ⟨n, i⟩ ⟨m, j⟩) =
          openCell _ (prodCell (C := C) (D := D) ⟨n', i'⟩ ⟨m', j'⟩) :=
        congrArg (fun c : InvariantCell H (C ×ˢ D) ↦ openCell c.1 c.2.1) h
      rw [openCell_prodCell, openCell_prodCell, prod_eq_prod_iff_of_nonempty
        ((openCell_nonempty' (C := C) ⟨n, i⟩).prod (openCell_nonempty' (C := D) ⟨m, j⟩))] at h1
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (sigma_eq_of_openCell_eq h1.1)
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (sigma_eq_of_openCell_eq h1.2)
      obtain rfl := eq_of_heq h2
      obtain rfl := eq_of_heq h3
      rfl
    · rintro ⟨n, c, hc⟩
      obtain ⟨a, b, rfl, rfl⟩ := exists_prodCell c
      exact ⟨(⟨a.1, a.2, ((hinv a b).1 hc).1⟩, ⟨b.1, b.2, ((hinv a b).1 hc).2⟩), rfl⟩
  have := Fintype.ofFinite (InvariantCell H C)
  have := Fintype.ofFinite (InvariantCell H D)
  rw [invariantCellSum, ← finsum_eq_of_bijective f hf fun p ↦ rfl, invariantCellSum,
    invariantCellSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ pow_add _ _ _

/-- The product of two cellular actions is cellular. -/
theorem IsCellularAction.prod (hC : IsCellularAction G C) (hD : IsCellularAction G D) :
    IsCellularAction G (C ×ˢ D) where
  smul_openCell g n c := by
    obtain ⟨a, b, rfl, rfl⟩ := exists_prodCell c
    obtain ⟨a', ha⟩ := hC.smul_openCell g a.1 a.2
    obtain ⟨b', hb⟩ := hD.smul_openCell g b.1 b.2
    refine ⟨prodCell ⟨a.1, a'⟩ ⟨b.1, b'⟩, ?_⟩
    change g • openCell _ (prodCell a b) = _
    rw [openCell_prodCell, smul_prod_set, ha, hb]
    exact (openCell_prodCell (C := C) (D := D) ⟨a.1, a'⟩ ⟨b.1, b'⟩).symm
  eq_of_smul_openCell g n c := by
    obtain ⟨a, b, rfl, rfl⟩ := exists_prodCell c
    change g • openCell _ (prodCell a b) = openCell _ (prodCell a b) →
      ∀ x ∈ openCell _ (prodCell a b), _
    rw [openCell_prodCell, smul_prod_set, prod_eq_prod_iff_of_nonempty
      (((openCell_nonempty' a).smul_set).prod (openCell_nonempty' b).smul_set)]
    exact fun h x hx ↦ Prod.ext (hC.eq_of_smul_openCell g _ _ h.1 _ hx.1)
      (hD.eq_of_smul_openCell g _ _ h.2 _ hx.2)

end Classical

/-! ### Fixed point sets -/

section Fixed

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X] {C : Set X} [CWComplex C] [RelCWComplex.Finite C]

/-- For a cellular action, `C^H` is a finite CW complex, the union of the open cells which `H`
carries to themselves; its Euler characteristic is the signed number of these cells. -/
theorem IsCellularAction.exists_fixed_cwComplex (h : IsCellularAction G C) (H : Subgroup G) :
    ∃ _ : CWComplex {x ∈ C | ∀ g ∈ H, g • x = x},
      RelCWComplex.Finite {x ∈ C | ∀ g ∈ H, g • x = x} ∧
        TauCeti.cwEulerChar {x ∈ C | ∀ g ∈ H, g • x = x} = invariantCellSum H C := by
  let F : Set X := {x ∈ C | ∀ g ∈ H, g • x = x}
  let I : ∀ n, Set (cell C n) := fun n ↦ {i | ∀ g ∈ H, g • openCell n i = openCell n i}
  let E : RelCWComplex.Subcomplex C := CWComplex.Subcomplex.mk' C F I
    (fun n i x hx ↦ ⟨RelCWComplex.closedCell_subset_complex n i.1 hx,
      fun g hg ↦ h.smul_eq_of_mem_closedCell (i.2 g hg) hx⟩) (by
    ext x
    constructor
    · intro hx
      obtain ⟨n, i, hx⟩ := mem_iUnion₂.1 hx
      have hx' := RelCWComplex.openCell_subset_closedCell n i.1 hx
      exact ⟨RelCWComplex.closedCell_subset_complex n i.1 hx',
        fun g hg ↦ h.smul_eq_of_mem_closedCell (i.2 g hg) hx'⟩
    · rintro ⟨hx, hxH⟩
      rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
      obtain ⟨n, i, hx⟩ := mem_iUnion₂.1 hx
      refine mem_iUnion₂.2 ⟨n, ⟨i, fun g hg ↦ ?_⟩, hx⟩
      obtain ⟨j, hj⟩ := h.smul_openCell g n i
      rw [hj]
      by_contra hne
      refine disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (n := n) (m := n) (i := j)
        (j := i) fun h ↦ hne (by rw [eq_of_heq (Sigma.mk.inj_iff.1 h).2])) ?_ hx
      rw [← hj]
      exact ⟨x, hx, hxH g hg⟩)
  let R : CWComplex (E : Set X) := inferInstance
  have hfin : Finite (Σ n, I n) := inferInstanceAs (Finite (InvariantCell H C))
  have h2 : RelCWComplex.Finite (E : Set X) := RelCWComplex.finite_of_finite_cells hfin
  refine ⟨R, h2, ?_⟩
  change TauCeti.cwEulerChar (E : Set X) = _
  rw [TauCeti.cwEulerChar_def]
  refine (finsum_congr fun n ↦ ?_).trans ((finsum_neg_one_pow_mul_card (ι := fun n ↦ I n)
    (F := fun _ _ ↦ PUnit.{1})).trans (finsum_congr fun c ↦ ?_))
  · rw [Nat.card_congr (Equiv.sigmaPUnit (I n))]
    rfl
  · rw [Nat.card_unique, Nat.cast_one, mul_one]

end Fixed

/-! ### `G`-complexes as classical complexes -/

section Discrete

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

namespace RelGCWComplex

variable {C : Set X} (K : GCWComplex.{u, u} G C)

/-- The classical CW structure underlying a `G`-complex of a discrete group. -/
@[instance_reducible]
def toCWComplex : CWComplex C :=
  let _ : RelCWComplex C ∅ := K.toRelCWComplex
  RelCWComplex.toCWComplex C

/-- The ordinary open cells of a `G`-complex are the sets `g • φ_j (int Dⁿ)`. -/
theorem openCell_toCWComplex (n : ℕ) (j : K.cell n) (g : G) :
    letI := K.toCWComplex
    RelCWComplex.openCell (C := C) n (⟨j, (g : G ⧸ K.isotropy n j)⟩ : K.OrdCell n) =
      (fun x : CubeDisk n ↦ g • K.charMap n j x) '' {x | ‖(x : Fin n → ℝ)‖ < 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx,
      ((K.cells n).ordMap_mk j g ⟨x, ball_subset_closedBall hx⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_ball_zero_iff.2 hx, (K.cells n).ordMap_mk j g x⟩

/-- The group permutes the ordinary open cells, and the stabilizer of an open cell fixes it
pointwise. -/
theorem isCellularAction :
    letI := K.toCWComplex
    IsCellularAction G C := by
  let _ := K.toCWComplex
  have key : ∀ (g a : G) n (j : K.cell n),
      g • RelCWComplex.openCell (C := C) n (⟨j, (a : G ⧸ K.isotropy n j)⟩ : K.OrdCell n) =
        RelCWComplex.openCell (C := C) n
          (⟨j, ((g * a : G) : G ⧸ K.isotropy n j)⟩ : K.OrdCell n) := by
    intro g a n j
    rw [K.openCell_toCWComplex, K.openCell_toCWComplex, ← image_smul, image_image]
    simp only [mul_smul]
  refine ⟨fun g n i ↦ ?_, fun g n i hg x hx ↦ ?_⟩
  · obtain ⟨j, q⟩ := i
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨_, key g a n j⟩
  · obtain ⟨j, q⟩ := i
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 := RelCWComplex.openCell_congr n ((key g a n j).symm.trans hg)
    have h2 : ((g * a : G) : G ⧸ K.isotropy n j) = a := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    have hx' : x ∈ (fun x : CubeDisk n ↦ a • K.charMap n j x) '' {x | ‖(x : Fin n → ℝ)‖ < 1} :=
      K.openCell_toCWComplex n j a ▸ hx
    obtain ⟨z, hz, rfl⟩ := hx'
    refine ((K.cells n).smul_eq_self_iff j hz).2 ?_
    have h3 := QuotientGroup.eq.1 h2.symm
    rwa [← mul_assoc] at h3

theorem finite_toCWComplex [Finite G] [Finite K.Cells] :
    letI := K.toCWComplex
    RelCWComplex.Finite C := by
  let _ := K.toCWComplex
  refine RelCWComplex.finite_of_finite_cells ?_
  have : Finite (Σ p : K.Cells, G ⧸ K.isotropy p.1 p.2) := inferInstance
  exact Finite.of_equiv _ (Equiv.sigmaAssoc fun n (j : K.cell n) ↦ G ⧸ K.isotropy n j)

/-- A closed invariant set containing each ordinary open cell which it meets is a subcomplex of the
`G`-complex defined by a cellular action. -/
theorem _root_.TopComb.IsCellularAction.isSubcomplex [T2Space X] [CWComplex C]
    (h : IsCellularAction G C) {E : Set X} (hEC : E ⊆ C) (hE : IsClosed E)
    (hG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E)
    (hcell : ∀ n (i : RelCWComplex.cell C n), (RelCWComplex.openCell n i ∩ E).Nonempty →
      RelCWComplex.openCell n i ⊆ E) :
    h.toGCWComplex.IsSubcomplex E ∅ := by
  refine .of_openCell hEC hE (inter_empty _) hG fun p ⟨x, hx, hxE⟩ ↦ ?_
  obtain ⟨i, hi⟩ := (h.toGCWComplex.exists_openCell_eq_iff (h.gCells p.1) rfl rfl).1 p.2
  have hp : p.openCell = (h.gCells p.1).openCell i := hi.symm
  rw [hp] at hx ⊢
  obtain ⟨g, z, hz, rfl⟩ := hx
  have h1 : ∀ z : CubeDisk p.1, ‖(z : Fin p.1 → ℝ)‖ < 1 → (h.gCells p.1).charMap i z ∈ E := by
    intro w hw
    refine hcell p.1 (Quotient.out i) ⟨(h.gCells p.1).charMap i z,
      mem_image_of_mem _ (mem_ball_zero_iff.2 hz), ?_⟩ (mem_image_of_mem _ (mem_ball_zero_iff.2 hw))
    have := hG g⁻¹ _ hxE
    rwa [inv_smul_smul] at this
  rintro _ ⟨g', w, hw, rfl⟩
  exact hG g' _ (h1 w hw)

/-- An ordinary open cell which meets a subcomplex is contained in it. -/
theorem IsSubcomplex.openCell_toCWComplex_subset {E : Set X} (hE : K.IsSubcomplex E ∅) {n : ℕ}
    (i : letI := K.toCWComplex; RelCWComplex.cell C n) :
    letI := K.toCWComplex
    (RelCWComplex.openCell n i ∩ E).Nonempty → RelCWComplex.openCell n i ⊆ E := by
  let _ := K.toCWComplex
  obtain ⟨j, q⟩ := i
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have h : RelCWComplex.openCell (C := C) n (⟨j, (a : G ⧸ K.isotropy n j)⟩ : K.OrdCell n) ⊆
      K.openCell n j := by
    rw [K.openCell_toCWComplex]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨a, z, hz, rfl⟩
  exact fun ⟨x, hx, hxE⟩ ↦ h.trans (hE.openCell_subset ⟨x, h hx, hxE⟩)

end RelGCWComplex

/-- The marks of the combination `∑ (-1)ⁿ [G/K]` over the cells `G/K × Dⁿ`. -/
theorem IsCellularAction.mark_cellSum [Finite G] [T2Space X] {C : Set X} [CWComplex C]
    [RelCWComplex.Finite C] (h : IsCellularAction G C) (H : Subgroup G) :
    BurnsideRing.mark H (h.toGCWComplex.cellSum BurnsideRing.orbitClass) =
      invariantCellSum H C := by
  classical
  have hfin : Finite (Σ n, cell C n) := RelCWComplex.finite_cells_of_finite
  have hfin' : ∀ n, Finite (cell C n) := fun n ↦
    Finite.of_injective (Sigma.mk n) sigma_mk_injective
  let S : ∀ n, MulAction G (cell C n) := fun n ↦ TauCeti.cellMulAction h.smul_openCell n
  let Q : ℕ → Type u := fun n ↦ MulAction.orbitRel.Quotient G (cell C n)
  have hQ : Finite (Σ n, Q n) := Finite.of_surjective
    (fun p : Σ n, cell C n ↦ (⟨p.1, Quotient.mk _ p.2⟩ : Σ n, Q n)) (by
      rintro ⟨n, q⟩
      obtain ⟨i, rfl⟩ := Quotient.mk_surjective q
      exact ⟨⟨n, i⟩, rfl⟩)
  choose e he using fun n ↦ h.toGCWComplex.exists_cell_equiv (h.gCells n)
  let F : ∀ n, Q n → Type u := fun n α ↦
    MulAction.fixedPointsSet H (G ⧸ MulAction.stabilizer G (Quotient.out α))
  have h1 : BurnsideRing.mark H (h.toGCWComplex.cellSum BurnsideRing.orbitClass) =
      ∑ᶠ p : Σ n, Q n, (-1 : ℤ) ^ p.1 * Nat.card (F p.1 p.2) := by
    have : Finite (Σ n, (h.gCells n).ι) := hQ
    have : Finite h.toGCWComplex.Cells := Finite.of_equiv _ (Equiv.sigmaCongrRight e).symm
    change (BurnsideRing.mark H).toAddMonoidHom _ = _
    rw [RelGCWComplex.cellSum, AddMonoidHom.map_finsum (BurnsideRing.mark H).toAddMonoidHom
      (Set.toFinite _)]
    refine finsum_eq_of_bijective (Equiv.sigmaCongrRight e) (Equiv.bijective _) fun p ↦ ?_
    change BurnsideRing.mark H _ = _
    rw [map_zsmul, smul_eq_mul, RelGCWComplex.Cells.type, he, BurnsideRing.mark_orbitClass,
      show (h.gCells p.1).isotropy (e p.1 p.2) = MulAction.stabilizer G _ from rfl,
      BurnsideRing.markBasis_mk]
    rfl
  have h2 : ∀ n, Nat.card (Σ α, F n α) = Nat.card (MulAction.fixedPointsSet H (cell C n)) := by
    intro n
    have := Fintype.ofFinite (Q n)
    rw [← (orbitDecomposition G (cell C n)).card_fixedPointsSet H, card_fixedPointsSet_sigma,
      Nat.card_sigma]
  let R : ℕ → Type u := fun n ↦ {i : cell C n // ∀ h ∈ H, h • openCell n i = openCell n i}
  have h3 : ∀ n, Nat.card (MulAction.fixedPointsSet H (cell C n)) =
      Nat.card (Σ _ : R n, PUnit.{1}) := by
    intro n
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun i ↦ ?_).trans
      (Equiv.sigmaPUnit (R n)).symm)
    refine forall₂_congr fun g _ ↦ ?_
    rw [TauCeti.smul_openCell h.smul_openCell]
    exact ⟨fun h ↦ congrArg _ h, fun h ↦ RelCWComplex.openCell_congr n h⟩
  have hR : Finite (Σ n, R n) := inferInstanceAs (Finite (InvariantCell H C))
  rw [h1, ← finsum_neg_one_pow_mul_card]
  simp only [h2, h3]
  rw [finsum_neg_one_pow_mul_card (ι := R) (F := fun _ _ ↦ PUnit.{1})]
  simp only [Nat.card_unique, Nat.cast_one, mul_one]
  rfl

theorem RelGCWComplex.mark_cellSum [Finite G] [T2Space X] {C : Set X} (K : GCWComplex.{u, u} G C)
    [Finite K.Cells] (H : Subgroup G) :
    letI := K.toCWComplex
    BurnsideRing.mark H (K.cellSum BurnsideRing.orbitClass) = invariantCellSum H C := by
  let _ := K.toCWComplex
  have := K.finite_toCWComplex
  have h := K.isCellularAction
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv_of_skeletonLT_eq (K := h.toGCWComplex) K
    fun n ↦ (K.coe_skeletonLT_toRelCWComplex n).symm
  rw [← h.mark_cellSum, K.cellSum_congr e (fun p ↦ (he p).1) fun p ↦ (he p).2.1]

end Discrete

/-! ### The product of two finite `G`-complexes -/

namespace FiniteGComplex

attribute [local instance] FiniteGComplex.t2Space

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- The product of two finite `G`-complexes, with its classical CW structure, has a cellular action
of `G`. -/
theorem exists_prod_isCellularAction (X Y : FiniteGComplex G) :
    ∃ (_ : CWComplex (univ : Set (X.space × Y.space))) (h : IsCellularAction G
        (univ : Set (X.space × Y.space))),
      RelCWComplex.Finite (univ : Set (X.space × Y.space)) ∧
      (∀ {A : Set X.space} {B : Set Y.space}, X.complex.IsSubcomplex A ∅ →
        Y.complex.IsSubcomplex B ∅ → h.toGCWComplex.IsSubcomplex (A ×ˢ B) ∅) ∧
      ∀ H : Subgroup G, invariantCellSum H (univ : Set (X.space × Y.space)) =
        BurnsideRing.mark H (X.cellSum BurnsideRing.orbitClass) *
          BurnsideRing.mark H (Y.cellSum BurnsideRing.orbitClass) := by
  let _ := X.complex.toCWComplex
  let _ := Y.complex.toCWComplex
  have := X.complex.finite_toCWComplex
  have := Y.complex.finite_toCWComplex
  rw [← univ_prod_univ]
  have h := X.complex.isCellularAction.prod Y.complex.isCellularAction
  refine ⟨inferInstance, h, inferInstance, fun {A B} hA hB ↦ ?_, fun H ↦ ?_⟩
  · refine h.isSubcomplex (prod_mono (subset_univ _) (subset_univ _))
      (hA.isClosed.prod hB.isClosed)
      (fun g x hx ↦ ⟨hA.smul_mem g _ hx.1, hB.smul_mem g _ hx.2⟩) fun n c ↦ ?_
    obtain ⟨a, b, rfl, rfl⟩ := exists_prodCell c
    change (openCell _ (prodCell a b) ∩ _).Nonempty → openCell _ (prodCell a b) ⊆ _
    rw [openCell_prodCell]
    rintro ⟨x, hx, hxE⟩
    exact prod_mono (hA.openCell_toCWComplex_subset _ a.2 ⟨x.1, hx.1, hxE.1⟩)
      (hB.openCell_toCWComplex_subset _ b.2 ⟨x.2, hx.2, hxE.2⟩)
  · rw [invariantCellSum_prod, ← X.complex.mark_cellSum, ← Y.complex.mark_cellSum]
    rfl

variable (X Y : FiniteGComplex G)

/-- The product `X × Y` of two finite `G`-complexes of a finite group, with the diagonal action. -/
def prod : FiniteGComplex G where
  space := ⟨X.space × Y.space⟩
  complex :=
    let _ := (X.exists_prod_isCellularAction Y).choose
    (X.exists_prod_isCellularAction Y).choose_spec.choose.toGCWComplex
  finite := by
    let _ := (X.exists_prod_isCellularAction Y).choose
    have h := (X.exists_prod_isCellularAction Y).choose_spec.choose
    have := (X.exists_prod_isCellularAction Y).choose_spec.choose_spec.1
    have hfin : Finite (Σ n, cell (univ : Set (X.space × Y.space)) n) :=
      RelCWComplex.finite_cells_of_finite
    have : Finite (Σ n, (h.gCells n).ι) := Finite.of_surjective
      (fun p : Σ n, cell (univ : Set (X.space × Y.space)) n ↦
        (⟨p.1, Quotient.mk _ p.2⟩ : Σ n, (h.gCells n).ι)) (by
        rintro ⟨n, q⟩
        obtain ⟨i, rfl⟩ := Quotient.mk_surjective q
        exact ⟨⟨n, i⟩, rfl⟩)
    choose e he using fun n ↦ h.toGCWComplex.exists_cell_equiv (h.gCells n)
    exact Finite.of_equiv _ (Equiv.sigmaCongrRight e).symm

variable {X Y} in
/-- The product of two subcomplexes is a subcomplex of `X × Y`. -/
theorem isSubcomplex_setProd {A : Set X.space} {B : Set Y.space}
    (hA : X.complex.IsSubcomplex A ∅) (hB : Y.complex.IsSubcomplex B ∅) :
    (X.prod Y).complex.IsSubcomplex (A ×ˢ B) ∅ :=
  (X.exists_prod_isCellularAction Y).choose_spec.choose_spec.2.1 hA hB

/-- In the Burnside ring, the combination `∑ (-1)ⁿ [G/K]` over the cells `G/K × Dⁿ` is
multiplicative for products of finite `G`-complexes. -/
theorem cellSum_prod : (X.prod Y).cellSum BurnsideRing.orbitClass =
    X.cellSum BurnsideRing.orbitClass * Y.cellSum (BurnsideRing.orbitClass (G := G)) := by
  refine BurnsideRing.ext_mark fun H ↦ ?_
  let _ := (X.exists_prod_isCellularAction Y).choose
  have := (X.exists_prod_isCellularAction Y).choose_spec.choose_spec.1
  rw [map_mul, ← (X.exists_prod_isCellularAction Y).choose_spec.choose_spec.2.2 H]
  exact (X.exists_prod_isCellularAction Y).choose_spec.choose.mark_cellSum H

/-- **The mark of the class of `X` in the Burnside ring is `χ(X^H)`**; in particular `X^H` has the
homotopy type of a finite CW complex. -/
theorem finiteCWType_fixed_and_eulerChar (X : FiniteGComplex G) (H : Subgroup G) :
    ∃ _ : TauCeti.FiniteCWType (fixedSubMulAction H X.space),
      TauCeti.eulerChar (fixedSubMulAction H X.space) =
        BurnsideRing.mark H (X.cellSum BurnsideRing.orbitClass) := by
  let _ := X.complex.toCWComplex
  have := X.complex.finite_toCWComplex
  obtain ⟨_, h1, h2⟩ := X.complex.isCellularAction.exists_fixed_cwComplex H
  let e : fixedSubMulAction H X.space ≃ₜ {x ∈ (univ : Set X.space) | ∀ g ∈ H, g • x = x} :=
    Homeomorph.setCongr (by
      ext x
      exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩)
  have h3 : TauCeti.FiniteCWType (fixedSubMulAction H X.space) :=
    ⟨X.space, _, inferInstance, _, _, h1, ⟨e.toHomotopyEquiv⟩⟩
  refine ⟨h3, ?_⟩
  rw [TauCeti.eulerChar_eq_cwEulerChar e.toHomotopyEquiv, h2]
  exact (X.complex.mark_cellSum H).symm

theorem eulerChar_fixed (X : FiniteGComplex G) (H : Subgroup G)
    [TauCeti.FiniteCWType (fixedSubMulAction H X.space)] :
    TauCeti.eulerChar (fixedSubMulAction H X.space) =
      BurnsideRing.mark H (X.cellSum BurnsideRing.orbitClass) :=
  (X.finiteCWType_fixed_and_eulerChar H).choose_spec

end FiniteGComplex

end TopComb
