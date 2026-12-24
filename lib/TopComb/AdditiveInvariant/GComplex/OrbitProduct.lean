module

public import TopComb.AdditiveInvariant.GComplex.Mapping
public import TopComb.GCW.Discrete
public import TopComb.AdditiveInvariant.GComplex.OrbitEuler
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.Topology.CWComplex.Classical.Disk
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.Trans

/-!
# The `G`-complexes `G/H × C`

Let `H` be a closed subgroup of the topological group `G` with `G/H` locally compact, and let `C` be
a finite CW complex. Then `G/H × C`, with the action of `G` on the first factor, is a finite
`G`-complex with cells `G/H × e` for the cells `e` of `C` (`TopComb.exists_orbitProd`). For an
additive invariant `b` of finite `G`-complexes this gives

* `b(G/H × C) = χ(C) b(G/H)` (`TopComb.FiniteAdditiveInvariant.apply_orbitProd`),
* `b(G/H × S^{n-1}) = (1 - (-1)ⁿ) b(G/H)` for `n ≥ 0`
  (`TopComb.FiniteAdditiveInvariant.apply_orbitProd_sphere`; T. tom Dieck, *Transformation Groups*,
  IV(1.4)),
* `b(G/H × Dⁿ) = b(G/H)` (`TopComb.FiniteAdditiveInvariant.apply_orbitProd_disk`),

for every structure of a finite `G`-complex on these spaces.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric
open scoped unitInterval

namespace TopComb

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The product `G/H × E`, on which `G` acts by translation of the first factor. -/
def OrbitProd (H : Subgroup G) (E : Type u) : Type u := (G ⧸ H) × E

namespace OrbitProd

variable (H : Subgroup G) (E : Type u)

instance : MulAction G (OrbitProd H E) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul G p.1) rfl
  mul_smul g h p := Prod.ext (mul_smul g h p.1) rfl

variable [TopologicalSpace E]

instance : TopologicalSpace (OrbitProd H E) := inferInstanceAs (TopologicalSpace ((G ⧸ H) × E))

instance [IsTopologicalGroup G] : ContinuousSMul G (OrbitProd H E) :=
  ⟨(continuous_fst.smul continuous_snd.fst).prodMk continuous_snd.snd⟩

theorem continuous_fst : Continuous fun p : OrbitProd H E ↦ p.1 := _root_.continuous_fst

theorem continuous_snd : Continuous fun p : OrbitProd H E ↦ p.2 := _root_.continuous_snd

/-- The part of `G/H × E` over a subspace `C ⊆ E` is `G/H × C`. -/
def restrictHomeomorph (C : Set E) : {p : OrbitProd H E // p.2 ∈ C} ≃ₜ (G ⧸ H) × C where
  toFun y := (y.1.1, ⟨y.1.2, y.2⟩)
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst H E).comp continuous_subtype_val).prodMk
    (((continuous_snd H E).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := Continuous.subtype_mk (_root_.continuous_fst.prodMk
    (continuous_subtype_val.comp _root_.continuous_snd)) _

end OrbitProd

section Product

variable [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G))
  [LocallyCompactSpace (G ⧸ H)] {E : Type u} [TopologicalSpace E]

/-- The cells `G/H × e` of `G/H × B`, for `B` obtained from a closed set `A` by attaching cells
`e`. -/
def GCellAttachment.orbitProd {A B : Set E} {n : ℕ}
    (c : GCellAttachment.{u, u, w} PUnit.{u + 1} A B n) (hA : IsClosed A) :
    GCellAttachment.{u, u, w} G {p : OrbitProd H E | p.2 ∈ A} {p | p.2 ∈ B} n where
  ι := c.ι
  isotropy _ := H
  isClosed_isotropy _ := hH
  charMap j := ⟨fun x ↦ (((1 : G) : G ⧸ H), c.charMap j x),
    continuous_const.prodMk (c.charMap j).continuous⟩
  smul_charMap j h hh x := Prod.ext (QuotientGroup.eq.2 (by simpa using hh)) rfl
  subset _ hp := c.subset hp
  smul_mem_base _ _ hp := hp
  smul_charMap_mem j _ x := c.charMap_mem j x
  charMap_mem_base j x hx := c.charMap_mem_base j x hx
  charMap_notMem_base j x hx := c.charMap_notMem_base j x hx
  injective {_ _ g g' _ _} hx hy h := by
    obtain ⟨h1, h2, -⟩ := c.injective (g := 1) (g' := 1) hx hy (congrArg Prod.snd h)
    refine ⟨h1, h2, ?_⟩
    have h' : ((g * 1 : G) : G ⧸ H) = ((g' * 1 : G) : G ⧸ H) := congrArg Prod.fst h
    simpa using QuotientGroup.eq.1 h'
  exists_eq p hp hpA := by
    obtain ⟨j, _, x, hx, h⟩ := c.exists_eq p.2 hp hpA
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.1
    refine ⟨j, g, x, hx, Prod.ext ?_ h⟩
    change ((g * 1 : G) : G ⧸ H) = _
    rw [mul_one, hg]
  isClosed_of S hS hSA hS' := by
    have : ContinuousSMul PUnit.{u + 1} E := ⟨continuous_snd⟩
    refine c.isClosed_prod_of hA (W := G ⧸ H) (P := S) (fun p hp ↦ ⟨trivial, hS hp⟩) ?_ fun j ↦ ?_
    · have h' : S ∩ (univ : Set (G ⧸ H)) ×ˢ A = S ∩ {p | p.2 ∈ A} := by
        ext p
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, trivial, h.2⟩⟩
      exact (congrArg IsClosed h').mpr hSA
    · have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H)
          (id : PUnit.{u + 1} × CubeDisk n → _)) :=
        (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
      rw [← hq.isClosed_preimage]
      convert (hS' j).preimage (f := fun q : G × (PUnit.{u + 1} × CubeDisk n) ↦ (q.1, q.2.2))
        (by fun_prop) using 1
      ext ⟨g, z, x⟩
      change ((g : G ⧸ H), c.charMap j x) ∈ S ↔ (((g * 1 : G) : G ⧸ H), c.charMap j x) ∈ S
      rw [mul_one]

/-- The `G`-complex `G/H × C`, for a complex `C` of the trivial group. -/
@[simps]
def RelGCWComplex.orbitProd {C : Set E} (K : GCWComplex.{u, u} PUnit.{u + 1} C) :
    GCWComplex G {p : OrbitProd H E | p.2 ∈ C} where
  skeletonLT n := {p | p.2 ∈ K.skeletonLT n}
  skeletonLT_zero := by rw [K.skeletonLT_zero]; rfl
  isGCellAttachment n := ((K.cells n).orbitProd hH (K.isClosed_skeletonLT n)).isGCellAttachment
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := by
    ext p
    exact mem_iUnion.trans ((mem_iUnion (s := K.skeletonLT) (x := p.2)).symm.trans
      (Set.ext_iff.1 K.iUnion_skeletonLT p.2))
  isClosed_of_inter S hS h := by
    have : ContinuousSMul PUnit.{u + 1} E := ⟨continuous_snd⟩
    refine K.isClosed_prod_of_skeletonLT (W := G ⧸ H) (P := S) (fun p hp ↦ ⟨trivial, hS hp⟩)
      fun n ↦ ?_
    have h' : S ∩ (univ : Set (G ⧸ H)) ×ˢ K.skeletonLT n = S ∩ {p | p.2 ∈ K.skeletonLT n} := by
      ext p
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, trivial, h.2⟩⟩
    exact (congrArg IsClosed h').mpr (h n)

omit [LocallyCompactSpace (G ⧸ H)] [IsTopologicalGroup G] [TopologicalSpace E] in
/-- The cells of a complex, and their types, can be read off any presentation. -/
theorem RelGCWComplex.exists_cell_equiv {X : Type u} [TopologicalSpace X] [MulAction G X]
    {C D : Set X} (K : RelGCWComplex G C D) {n : ℕ}
    (c : GCellAttachment.{u, u, w} G (K.skeletonLT n) (K.skeletonLT (n + 1)) n) :
    ∃ e : K.cell n ≃ c.ι, ∀ j, OrbitType.mk (K.isotropy n j) = OrbitType.mk (c.isotropy (e j)) := by
  have hsub : ∀ i, c.openCell i ⊆ K.skeletonLT (n + 1) \ K.skeletonLT n := fun i x hx ↦
    ⟨c.openCell_subset i hx, disjoint_left.1 (c.openCell_disjoint_base i) hx⟩
  obtain ⟨e, he⟩ := c.exists_equiv (K.cells n) (K.isClosed_skeletonLT n) (K.isClosed_skeletonLT n)
    (f := id) (r := id) continuousOn_id continuousOn_id (fun _ _ _ ↦ rfl) (image_id _)
    (fun _ _ ↦ rfl) Subset.rfl (fun j _ ↦ hsub j)
  exact ⟨e.trans (Equiv.subtypeUnivEquiv hsub), fun j ↦ (he j).2⟩

open Topology in
include hH in
/-- **The finite `G`-complex `G/H × C`** for a finite CW complex `C`, with the cells `G/H × e`. -/
theorem exists_orbitProd [T2Space E] (C : Set E) [CWComplex C] [RelCWComplex.Finite C] :
    ∃ (Y : FiniteGComplex G) (e : Y.space ≃ₜ (G ⧸ H) × C),
      (∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2)) ∧
        ∀ {M : Type v} [AddCommGroup M] (o : OrbitType G → M),
          Y.cellSum o = TauCeti.cwEulerChar C • o (OrbitType.mk H) := by
  have : ContinuousSMul PUnit.{u + 1} E := ⟨continuous_snd⟩
  have h : IsCellularAction PUnit.{u + 1} C :=
    ⟨fun g n i ↦ ⟨i, Set.ext fun x ↦ ⟨fun ⟨y, hy, h⟩ ↦ (show y = x from h) ▸ hy,
      fun hx ↦ ⟨x, hx, rfl⟩⟩⟩, fun _ _ _ _ _ _ ↦ rfl⟩
  have hι : ∀ n, Nonempty ((h.gCells n).ι ≃ RelCWComplex.cell C n) := fun n ↦ by
    let _ := TauCeti.cellMulAction h.smul_openCell n
    exact ⟨(Equiv.ofBijective (Quotient.mk (MulAction.orbitRel PUnit.{u + 1}
      (RelCWComplex.cell C n))) ⟨fun a b hab ↦ by
        obtain ⟨g, hg⟩ := Quotient.exact hab
        exact hg.symm.trans (one_smul PUnit.{u + 1} b), Quotient.mk_surjective⟩).symm⟩
  let K := h.toGCWComplex
  let K' := K.orbitProd hH
  let c : ∀ n, GCellAttachment.{u, u, u} G (K'.skeletonLT n) (K'.skeletonLT (n + 1)) n := fun n ↦
    (h.gCells n).orbitProd hH (K.isClosed_skeletonLT n)
  choose e he using fun n ↦ K'.exists_cell_equiv (c n)
  let S : SubMulAction G (OrbitProd H E) := ⟨{p | p.2 ∈ C}, fun _ _ hp ↦ hp⟩
  let L : RelGCWComplex G (S : Set (OrbitProd H E)) ∅ := K'
  obtain ⟨e₁, he₁⟩ := L.exists_cellsEquiv_toSubtype
  have hfin₀ : Finite (Σ n, RelCWComplex.cell C n) := RelCWComplex.finite_cells_of_finite
  have e₂ : L.Cells ≃ Σ n, RelCWComplex.cell C n :=
    Equiv.sigmaCongrRight fun n ↦ (e n).trans (hι n).some
  have hfin : Finite L.Cells := Finite.of_equiv _ e₂.symm
  let Y : FiniteGComplex G :=
    { space := .ofSub (X := ⟨OrbitProd H E⟩) S
      complex := (RelGCWComplex.toSubtype L).copy rfl preimage_empty.symm
      finite := Finite.of_equiv _ e₁.symm }
  let f : Y.space ≃ₜ (G ⧸ H) × C := OrbitProd.restrictHomeomorph H E C
  refine ⟨Y, f, fun _ _ ↦ rfl, fun {M} _ o ↦ ?_⟩
  have h1 : Y.cellSum o = L.cellSum o :=
    RelGCWComplex.cellSum_congr (K := Y.complex) e₁ (fun p ↦ (he₁ p).1) (fun p ↦ (he₁ p).2.1) o
  have h2 : ∀ p : L.Cells, p.type = OrbitType.mk H := fun p ↦ he p.1 p.2
  have h3 : TauCeti.cwEulerChar C = ∑ᶠ p : L.Cells, (-1 : ℤ) ^ p.dim := by
    have h4 := finsum_neg_one_pow_mul_card (ι := K'.cell) (F := fun _ _ ↦ PUnit.{1})
    rw [TauCeti.cwEulerChar_def]
    refine (finsum_congr fun n ↦ ?_).trans (h4.trans (finsum_congr fun p ↦ ?_))
    · rw [Nat.card_congr (((e n).trans (hι n).some).symm.trans
        (Equiv.sigmaPUnit (K'.cell n)).symm)]
    · rw [Nat.card_unique, Nat.cast_one, mul_one]
  have := Fintype.ofFinite L.Cells
  rw [h1, h3, RelGCWComplex.cellSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h2]

open Topology TauCeti in
/-- The unit disk of `ℝⁿ` is a finite CW complex, with the cells of its boundary sphere and one
further `n`-cell (here `ℝⁿ` has its coordinates indexed by a type of the given universe). -/
theorem exists_disk_cwComplex (n : ℕ) :
    ∃ _ : CWComplex (closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1),
      RelCWComplex.Finite (closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) := by
  let i : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  let f : TopCat.disk.{u} n → EuclideanSpace ℝ (ULift.{u} (Fin n)) := fun x ↦ i x.down.1
  have hf : IsClosedEmbedding f := i.toHomeomorph.isClosedEmbedding.comp
    (isClosed_closedBall.isClosedEmbedding_subtypeVal.comp Homeomorph.ulift.isClosedEmbedding)
  have hC : f '' univ = closedBall 0 1 := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨⟨i.symm x, ?_⟩⟩, trivial, i.apply_symm_apply x⟩⟩
    · rintro ⟨y, -, rfl⟩
      simpa [f] using mem_closedBall_zero_iff.1 y.down.2
    · simpa using hx
  have hD : f '' range (TopCat.diskBoundaryInclusion.{u} n) = sphere 0 1 := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨_, ⟨⟨⟨i.symm x, ?_⟩⟩, rfl⟩, i.apply_symm_apply x⟩⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact mem_sphere_zero_iff_norm.2
        ((i.norm_map _).trans (mem_sphere_zero_iff_norm.1 y.down.2))
    · simpa using hx
  let _ := diskRelCWComplex.{u} n
  have := finite_diskRelCWComplex.{u} n
  let R := hf.relCWComplex hC hD
  have hR : ∀ m, Finite (@RelCWComplex.cell _ _ _ _ R m) := fun m ↦
    have : Finite (RelCWComplex.cell (univ : Set (TopCat.disk.{u} n)) m) :=
      RelCWComplex.FiniteType.finite_cell m
    .of_equiv _ (hf.relCWComplexCellEquiv hC hD m).symm
  have hR' : ∀ m, n < m → IsEmpty (@RelCWComplex.cell _ _ _ _ R m) := fun m hm ↦
    ⟨fun c ↦ hm.ne' (diskRelCWComplexCellEquiv n m (hf.relCWComplexCellEquiv hC hD m c)).down⟩
  cases n with
  | zero =>
    have h0 : sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 0))) 1 = ∅ :=
      sphere_eq_empty_of_subsingleton one_ne_zero
    let R₀ : RelCWComplex (closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin 0))) 1) ∅ :=
      hf.relCWComplex hC (hD.trans h0)
    let c := hf.relCWComplexCellEquiv hC (hD.trans h0)
    refine ⟨R₀.toCWComplex, { eventually_isEmpty_cell := ?_, finite_cell := fun m ↦ ?_ }⟩
    · exact Filter.eventually_atTop.2 ⟨1, fun m hm ↦
        ⟨fun d ↦ (Nat.succ_le_iff.1 hm).ne' (diskRelCWComplexCellEquiv 0 m (c m d)).down⟩⟩
    · have : Finite (RelCWComplex.cell (univ : Set (TopCat.disk.{u} 0)) m) :=
        RelCWComplex.FiniteType.finite_cell m
      exact .of_equiv _ (c m).symm
  | succ n =>
    have h : Fintype.card (ULift.{u} (Fin (n + 1))) = n + 1 := by simp
    let _ := sphereCWComplex h
    have := finite_sphereCWComplex h
    have hS := fun m ↦ isEmpty_cell_sphereCWComplex h (m := m)
    have hT : ∀ m (c : RelCWComplex.cell
        (closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) 1) m),
        RelCWComplex.cellFrontier m c ∩ sphere 0 1 ⊆
          RelCWComplex.skeletonLT (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) 1) m :=
      fun m c x hx ↦ by
        have hm : m = n + 1 := (diskRelCWComplexCellEquiv (n + 1) m
          (hf.relCWComplexCellEquiv hC hD m c)).down
        have hx' := hx.2
        rw [← CWComplex.union (C := sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) 1)]
          at hx'
        obtain ⟨k, l, hl⟩ := mem_iUnion₂.1 hx'
        refine RelCWComplex.skeletonLT_mono ?_ (RelCWComplex.closedCell_subset_skeletonLT k l hl)
        have : k < n + 1 := by
          by_contra hk
          exact (hS k (not_lt.1 hk)).false l
        exact_mod_cast hm ▸ this
    let c := relCWComplexTransCellEquiv hT
    let T : RelCWComplex (closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) 1) ∅ :=
      relCWComplexTrans _ (sphere 0 1) ∅ hT
    refine ⟨T.toCWComplex,
      { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨n + 2, fun m hm ↦ ?_⟩
        finite_cell := fun m ↦ ?_ }⟩
    · have := hS m (by omega)
      have := hR' m (by omega)
      exact (c m).isEmpty
    · have := hR m
      have : Finite (RelCWComplex.cell
        (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) 1) m) :=
        RelCWComplex.FiniteType.finite_cell m
      exact .of_equiv _ (c m).symm

include hH in
/-- **The finite `G`-complex `G/H × Dⁿ`.** -/
theorem exists_orbitProd_disk (n : ℕ) :
    ∃ (Y : FiniteGComplex G)
      (e : Y.space ≃ₜ (G ⧸ H) × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2) := by
  obtain ⟨_, _⟩ := exists_disk_cwComplex.{u} n
  obtain ⟨Y, e, he, -⟩ :=
    exists_orbitProd.{u, 0} hH (closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1)
  let i : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  let j : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1 :=
    i.toHomeomorph.subtype fun x ↦ by simp
  exact ⟨Y, e.trans ((Homeomorph.refl _).prodCongr j.symm), fun g y ↦ by simp [he]⟩

include hH in
/-- **The finite `G`-complex `G/H × S^{n-1}`**, for `n ≥ 0` (empty for `n = 0`). -/
theorem exists_orbitProd_sphere (n : ℕ) :
    ∃ (Y : FiniteGComplex G)
      (e : Y.space ≃ₜ (G ⧸ H) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2) := by
  have hC : ∃ _ : CWComplex (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1),
      Topology.RelCWComplex.Finite (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) := by
    cases n with
    | zero =>
      rw [sphere_eq_empty_of_subsingleton one_ne_zero]
      let R : CWComplex (∅ : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) :=
        .OfDiscreteClosed ⟨inferInstance⟩ isClosed_empty
      refine ⟨R, { eventually_isEmpty_cell := ?_, finite_cell := fun m ↦ ?_ }⟩
      · refine Filter.eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩
        cases m with
        | zero => exact absurd hm (by omega)
        | succ m => exact inferInstanceAs (IsEmpty PEmpty)
      · cases m with
        | zero => exact inferInstanceAs
            (Finite (∅ : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))))
        | succ m => exact inferInstanceAs (Finite PEmpty)
    | succ n =>
      have h : Fintype.card (ULift.{u} (Fin (n + 1))) = n + 1 := by simp
      exact ⟨TauCeti.sphereCWComplex h, TauCeti.finite_sphereCWComplex h⟩
  obtain ⟨_, _⟩ := hC
  obtain ⟨Y, e, he, -⟩ :=
    exists_orbitProd.{u, 0} hH (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1)
  let i : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  let j : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1 :=
    i.toHomeomorph.subtype fun x ↦ by simp
  exact ⟨Y, e.trans ((Homeomorph.refl _).prodCongr j.symm), fun g y ↦ by simp [he]⟩

end Product

/-! ### Values of additive invariants -/

namespace FiniteAdditiveInvariant

variable [IsTopologicalGroup G] [LocallyCompactSpace G] {M : Type v} [AddCommGroup M]
  (b : FiniteAdditiveInvariant G M) {H : Subgroup G} (hH : IsClosed (H : Set G))
include hH

/-- **`b(G/H × T) = χ(T) b(G/H)`** for a space `T` homeomorphic to a finite CW complex, and every
structure of a finite `G`-complex on `G/H × T`. -/
theorem apply_orbitProd {T : Type u} [TopologicalSpace T] [TauCeti.FiniteCWType T] {E : Type u}
    [TopologicalSpace E] [T2Space E] {C : Set E} [Topology.CWComplex C]
    [Topology.RelCWComplex.Finite C] (h : T ≃ₜ C) {Y : FiniteGComplex G}
    (e : Y.space ≃ₜ (G ⧸ H) × T) (he : ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2)) :
    b Y = TauCeti.eulerChar T • b (FiniteGComplex.orbit H hH) := by
  obtain ⟨Y', e', he', hY'⟩ := exists_orbitProd hH C
  have h1 : b Y = b Y' := b.congr (GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph
    ((e.trans ((Homeomorph.refl _).prodCongr h)).trans e'.symm) fun g y ↦ by
      rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq, he']
      simp [he])
  rw [h1, b.eq_cellSum, hY', pointed_orbitValue_mk, TauCeti.eulerChar_eq_cwEulerChar
    h.toHomotopyEquiv]

/-- **tom Dieck IV(1.4)**, with `n - 1` for `n`: `b(G/H × S^{n-1}) = (1 + (-1)^{n-1}) b(G/H)` for
`n ≥ 0`, where `S^{n-1}` is the unit sphere of `ℝⁿ`, for every structure of a finite `G`-complex on
`G/H × S^{n-1}`. -/
theorem apply_orbitProd_sphere {n : ℕ} {Y : FiniteGComplex G}
    (e : Y.space ≃ₜ (G ⧸ H) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (he : ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2)) :
    b Y = (1 - (-1 : ℤ) ^ n) • b (FiniteGComplex.orbit H hH) := by
  cases n with
  | zero =>
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun x ↦ by
      have := mem_sphere_zero_iff_norm.1 x.2
      rw [Subsingleton.elim x.1 0, norm_zero] at this
      exact zero_ne_one this⟩
    rw [b.empty' Y ⟨fun y ↦ this.false (e y).2⟩, pow_zero, sub_self, zero_smul]
  | succ n =>
    have h : Fintype.card (ULift.{u} (Fin (n + 1))) = n + 1 := by simp
    let _ := TauCeti.sphereCWComplex h
    have := TauCeti.finite_sphereCWComplex h
    let i : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin (n + 1))) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
    let j : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) 1 :=
      i.toHomeomorph.subtype fun x ↦ by simp
    rw [b.apply_orbitProd hH (Homeomorph.refl _) (e.trans ((Homeomorph.refl _).prodCongr j))
      (fun g y ↦ by simp [he]), TauCeti.eulerChar_cwComplex, TauCeti.cwEulerChar_sphereCWComplex,
      pow_succ, mul_neg_one, sub_neg_eq_add]

omit [LocallyCompactSpace G] in
/-- **`b(G/H × Dⁿ) = b(G/H)`**, for every structure of a finite `G`-complex on `G/H × Dⁿ`. -/
theorem apply_orbitProd_disk {n : ℕ} {Y : FiniteGComplex G}
    (e : Y.space ≃ₜ (G ⧸ H) × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (he : ∀ (g : G) y, e (g • y) = (g • (e y).1, (e y).2)) :
    b Y = b (FiniteGComplex.orbit H hH) := by
  let D := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  let o : D := ⟨0, mem_closedBall_self zero_le_one⟩
  let P := (FiniteGComplex.orbit H hH).space
  have hsymm : ∀ (g : G) q x, e.symm (g • q, x) = g • e.symm (q, x) := fun g q x ↦ by
    rw [Homeomorph.symm_apply_eq, he, e.apply_symm_apply]
  let f : Y.space ⟶ P := ⟨⟨fun y ↦ (e y).1, by fun_prop⟩, fun g y ↦ congrArg Prod.fst (he g y)⟩
  let k : P ⟶ Y.space := ⟨⟨fun q ↦ e.symm (q, o), by fun_prop⟩, fun g q ↦ hsymm g q o⟩
  have hkf : k ≫ f = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun q ↦ by
    change (e (e.symm (q, o))).1 = q
    rw [e.apply_symm_apply])
  -- the contraction `(t, x) ↦ t x` of the disk
  let c : C(I × D, D) := ⟨fun p ↦ ⟨(p.1 : ℝ) • (p.2 : EuclideanSpace ℝ (Fin n)), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1]
      exact (mul_le_mul p.1.2.2 (mem_closedBall_zero_iff.1 p.2.2) (norm_nonneg _)
        zero_le_one).trans (one_mul 1).le⟩, by fun_prop⟩
  let K : ContinuousMap.Homotopy (f ≫ k).toFun (𝟙 Y.space : Y.space ⟶ Y.space).toFun :=
    ⟨⟨fun p ↦ e.symm ((e p.2).1, c (p.1, (e p.2).2)), by fun_prop⟩, fun y ↦ by
      change e.symm ((e y).1, c (0, (e y).2)) = e.symm ((e y).1, o)
      rw [show c (0, (e y).2) = o from Subtype.ext (zero_smul ℝ _)], fun y ↦ by
      change e.symm ((e y).1, c (1, (e y).2)) = y
      rw [show c (1, (e y).2) = (e y).2 from Subtype.ext (one_smul ℝ _)]
      exact e.symm_apply_apply y⟩
  refine b.congr' f ⟨k, ⟨K, fun t g y ↦ ?_⟩, by rw [hkf]; exact GSpaceCat.gHomotopic_refl _⟩
  change e.symm ((e (g • y)).1, c (t, (e (g • y)).2)) = g • e.symm ((e y).1, c (t, (e y).2))
  rw [he, hsymm]

/-- **tom Dieck IV(1.3)**, in the form used for (1.2): if `Z` is obtained from the subcomplex `X` by
attaching one `n`-cell of type `(H)`, then `b(Z) = b(X) + (-1)ⁿ b(G/H)`. -/
theorem apply_attach {Z : FiniteGComplex G} {X : Set Z.space} (hX : Z.complex.IsSubcomplex X ∅)
    (p : Z.complex.Cells) (hp : ∀ q : Z.complex.Cells, q.openCell ⊆ Xᶜ ↔ q = p)
    (htype : p.type = OrbitType.mk H) :
    b Z = b (.sub hX) + (-1 : ℤ) ^ p.dim • b (FiniteGComplex.orbit H hH) := by
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv_quotient hX
  let _ : Unique (FiniteGComplex.collapse hX).complex.Cells :=
    ⟨⟨e.symm ⟨p, (hp p).2 rfl⟩⟩, fun q ↦
      (Equiv.eq_symm_apply e).2 (Subtype.ext ((hp _).1 (e q).2))⟩
  have h1 : ∀ q, (e q).1 = p := fun q ↦ (hp _).1 (e q).2
  rw [b.eq_cellSum, b.eq_cellSum, FiniteGComplex.cellSum_eq_add_collapse hX,
    ← b.pointed_orbitValue_mk hH, ← htype]
  congr 1
  refine (finsum_unique _).trans ?_
  have h2 := he (default : (FiniteGComplex.collapse hX).complex.Cells)
  have h3 := h1 (default : (FiniteGComplex.collapse hX).complex.Cells)
  exact congrArg₂ (fun i o ↦ (-1 : ℤ) ^ i • b.pointed.orbitValue o)
    (h2.1.symm.trans (congrArg _ h3)) (h2.2.1.symm.trans (congrArg _ h3))

/-- **tom Dieck IV(1.3)**: if `Z` is obtained from the subcomplex `X` by attaching one `n`-cell of
type `(H)`, then `b(Z) = b(X) + b(G/H × Dⁿ) - b(G/H × S^{n-1})`, for all structures of finite
`G`-complexes on `G/H × Dⁿ` and `G/H × S^{n-1}`. -/
theorem apply_attach_eq {Z : FiniteGComplex G} {X : Set Z.space}
    (hX : Z.complex.IsSubcomplex X ∅) (p : Z.complex.Cells)
    (hp : ∀ q : Z.complex.Cells, q.openCell ⊆ Xᶜ ↔ q = p) (htype : p.type = OrbitType.mk H)
    {D S : FiniteGComplex G}
    (d : D.space ≃ₜ (G ⧸ H) × closedBall (0 : EuclideanSpace ℝ (Fin p.dim)) 1)
    (hd : ∀ (g : G) y, d (g • y) = (g • (d y).1, (d y).2))
    (s : S.space ≃ₜ (G ⧸ H) × sphere (0 : EuclideanSpace ℝ (Fin p.dim)) 1)
    (hs : ∀ (g : G) y, s (g • y) = (g • (s y).1, (s y).2)) :
    b Z = b (.sub hX) + b D - b S := by
  rw [b.apply_attach hH hX p hp htype, b.apply_orbitProd_disk hH d hd,
    b.apply_orbitProd_sphere hH s hs, sub_smul, one_smul]
  abel

end FiniteAdditiveInvariant

end TopComb
