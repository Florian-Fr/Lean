module

public import TopComb.Smith.Chains
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

/-!
# The transfer of a regular action

Bredon, *Introduction to Compact Transformation Groups*, Section III.2 (pp. 118–121). Let `G` be
a finite group acting regularly on a simplicial complex `K`, `L ≤ K` an invariant subcomplex,
and orient the cells by an orbit-compatible order (`Smith.IsOrbitOrder`), so that `G` permutes
the cells of `(K, L)` and the orbit map `π : C(K, L) → C(K/G, L/G)` sends a cell to its image
cell without signs.

* `Smith.orbitCell`: the cell of `(K/G, L/G)` under a cell of `(K, L)`; the cells over one
  cell form an orbit (`Smith.exists_smul_eq_of_orbitCell_eq`) and every cell of
  `(K/G, L/G)` has one (`Smith.liftCell`), so `π` is onto (`Smith.quotientChainMap_surjective`).
* `Smith.normMap`: the norm `σ = ∑_{g ∈ G} g` on `C(K, L)`.
* Lemma III.2.1: `ker σ = ker π` when `|G|` is not a zero divisor of the coefficients
  (`Smith.ker_normMap_eq_ker_quotientChainMap`).
* `Smith.transferChainMap`: the chain map `μ : C(K/G, L/G) → C(K, L)`, `π c ↦ σ c` (p. 119),
  with `μ ∘ π = σ` and `π ∘ μ = |G|` on chains; `Smith.transfer`, the induced map `μ_*` in
  homology.
* (2.2): `π_* μ_* = |G|` and `μ_* π_* = ∑_g g_*` (`Smith.transfer_comp_quotientHomologyMap`,
  `Smith.quotientHomologyMap_comp_transfer`); (2.3): `μ_*` takes values in the invariants
  `H(K, L)^G` (`Smith.homologyRep`) and `μ_* π_* = |G|` on them.
* Theorem III.2.4: if `|G|` is a unit of the coefficients, `π_*` restricted to `H(K, L)^G` and
  `μ_* : H(K/G, L/G) → H(K, L)^G` are bijective and `ker π_* = ker σ_*`.
* (2.5), (2.6): for a subgroup `H`, the chain map `μ_{G/H} : C(K/G, L/G) → C(K/H, L/H)`,
  `π_G c ↦ π_H (∑ᵢ gᵢ c)` over representatives `gᵢ` of the right cosets `H gᵢ`
  (`Smith.subgroupTransferChainMap`), with `(π_{G/H})_* (μ_{G/H})_* = [G : H]`
  (`Smith.subgroupTransfer_comp_subgroupQuotientHomologyMap`).

Coefficients are any commutative ring `R`; for the ring `ℤ` these are the book's integral chains,
and the chains with coefficients in `R` are the integral chains tensored with `R`, as the book
defines `μ` for general coefficients (p. 119).
-/

noncomputable section

open Finset Finsupp CategoryTheory TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Cells

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {G : Type*} [Group G] [MulAction G ι] [IsRegularAction K G] [IsInvariant L G]
  [DecidableEq (MulAction.orbitRel.Quotient G ι)]
  (hLK : L ≤ K.toPreAbstractSimplicialComplex) {n : ℕ}

omit [IsInvariant L G] in
/-- Under (A′) the simplicial orbit map is injective on every face. -/
theorem injOn_quotientProjSimplicialMap {s : Finset ι} (hs : s ∈ K) :
    Set.InjOn (K.quotientProjSimplicialMap G) (s : Set ι) := fun _ hv _ hw h =>
  (IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hs hv hw (by simpa using h)

variable (G) in
include hLK in
/-- The cell of `(K/G, L/G)` under a cell of `(K, L)`: the image of its vertices in the orbit
space (Bredon, p. 117). -/
def orbitCell (c : RelCell K L n) : RelCell (K.quotient G) (preQuotient G L) n :=
  ⟨c.cell.map (K.quotientProjSimplicialMap G) (injOn_quotientProjSimplicialMap c.cell.1.2), by
    classical
    rw [RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
    exact fun h => c.notMem ((image_mem_preQuotient_iff hLK c.cell.1.2).mp h)⟩

/-- The vertices of the cell under `c`. -/
theorem orbitCell_cell_val (c : RelCell K L n) :
    (orbitCell G hLK c).cell.1.1 = c.cell.1.1.image (orbitQuotMk G) := by
  simp only [orbitCell, RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  rfl

/-- Translates of a cell lie over the same cell. -/
@[simp]
theorem orbitCell_smul (g : G) (c : RelCell K L n) :
    orbitCell G hLK (g • c) = orbitCell G hLK c := by
  classical
  refine RelCell.ext (RealizationCell.ext ?_)
  rw [orbitCell_cell_val, orbitCell_cell_val, RelCell.smul_cell_val, Finset.map_eq_image,
    Finset.image_image]
  congr 1
  funext v
  exact Quotient.sound (MulAction.mem_orbit v g)

/-- **The cells over one cell of `(K/G, L/G)` form an orbit** (Bredon, p. 117). -/
theorem exists_smul_eq_of_orbitCell_eq {c c' : RelCell K L n}
    (h : orbitCell G hLK c = orbitCell G hLK c') : ∃ g : G, g • c = c' := by
  classical
  have hst : c.cell.1.1.image (orbitQuotMk G) = c'.cell.1.1.image (orbitQuotMk G) := by
    rw [← orbitCell_cell_val hLK c, ← orbitCell_cell_val hLK c', h]
  obtain ⟨g, hg⟩ := (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq
    c.cell.1.2 c'.cell.1.2 hst
  refine ⟨g, RelCell.ext (RealizationCell.ext ?_)⟩
  rw [RelCell.smul_cell_val, Finset.map_eq_image]
  exact hg

/-- Every cell of `(K/G, L/G)` lies under a cell of `(K, L)`. -/
theorem exists_orbitCell_eq (d : RelCell (K.quotient G) (preQuotient G L) n) :
    ∃ c : RelCell K L n, orbitCell G hLK c = d := by
  classical
  obtain ⟨σ, hσ, hσd⟩ := mem_quotient_iff.mp d.cell.1.2
  have himage : σ.image (orbitQuotMk G) = d.cell.1.1 := by
    rw [← Finset.coe_inj, Finset.coe_image]; exact hσd
  have hcard : σ.card = n + 1 := by
    rw [← d.cell.2, ← himage, Finset.card_image_of_injOn
      ((IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hσ)]
  refine ⟨⟨⟨⟨σ, hσ⟩, hcard⟩, fun hσL => d.notMem ⟨σ, hσL, hσd⟩⟩, ?_⟩
  refine RelCell.ext (RealizationCell.ext ?_)
  rw [orbitCell_cell_val]
  exact himage

include hLK in
/-- A cell of `(K, L)` over a given cell of `(K/G, L/G)`. -/
def liftCell (d : RelCell (K.quotient G) (preQuotient G L) n) : RelCell K L n :=
  (exists_orbitCell_eq hLK d).choose

@[simp]
theorem orbitCell_liftCell (d : RelCell (K.quotient G) (preQuotient G L) n) :
    orbitCell G hLK (liftCell hLK d) = d :=
  (exists_orbitCell_eq hLK d).choose_spec

end Cells

section SumComp

variable {R : Type*} [Semiring R] {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid P] [Module R M] [Module R N] [Module R P] {J : Type*} (s : Finset J)

private theorem comp_finsetSum (f : N →ₗ[R] P) (g : J → M →ₗ[R] N) :
    f ∘ₗ ∑ j ∈ s, g j = ∑ j ∈ s, f ∘ₗ g j :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

private theorem finsetSum_comp (f : J → N →ₗ[R] P) (g : M →ₗ[R] N) :
    (∑ j ∈ s, f j) ∘ₗ g = ∑ j ∈ s, f j ∘ₗ g :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

end SumComp

section Norm

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] (R : Type v) [CommRing R] {n : ℕ}

/-- The norm `σ = ∑_{g ∈ G} g` acting on `C_n(K, L; R)` (Bredon, p. 118). -/
def normMap (n : ℕ) : RelChain K L R n →ₗ[R] RelChain K L R n :=
  ∑ g : G, chainRep R n g

theorem normMap_apply (x : RelChain K L R n) :
    normMap (G := G) R n x = ∑ g : G, chainRep R n g x := by
  simp [normMap]

/-- `σ ∘ g = σ`. -/
theorem normMap_comp_chainRep (g : G) :
    normMap (K := K) (L := L) (G := G) R n ∘ₗ chainRep R n g = normMap (G := G) R n := by
  rw [← Module.End.mul_eq_comp, normMap, Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => (map_mul (chainRep R n) k g).symm

/-- `g ∘ σ = σ`. -/
theorem chainRep_comp_normMap (g : G) :
    chainRep R n g ∘ₗ normMap (K := K) (L := L) (G := G) R n = normMap (G := G) R n := by
  rw [← Module.End.mul_eq_comp, normMap, Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => (map_mul (chainRep R n) g k).symm

/-- `σ` is a chain map. -/
theorem boundary_comp_normMap (n : ℕ) :
    RelChain.boundary R n ∘ₗ normMap (K := K) (L := L) (G := G) R (n + 1) =
      normMap (G := G) R n ∘ₗ RelChain.boundary R n := by
  simp only [normMap, comp_finsetSum, finsetSum_comp, boundary_comp_chainRep]

variable [LinearOrder (MulAction.orbitRel.Quotient G ι)]

/-- `π ∘ σ = |G| π` (Bredon, p. 119, from `π ∘ g = π`). -/
theorem quotientChainMap_comp_normMap :
    quotientChainMap (G := G) R n ∘ₗ normMap (K := K) (L := L) (G := G) R n =
      Fintype.card G • quotientChainMap R n := by
  simp only [normMap, comp_finsetSum, quotientChainMap_comp_chainRep, Finset.sum_const,
    Finset.card_univ]

end Norm

section Transfer

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type v) [CommRing R]
  {n : ℕ}

/-- `π` sends a cell to the cell under it. -/
theorem quotientChainMap_single_eq (c : RelCell K L n) (r : R) :
    quotientChainMap (G := G) R n (single c r) = single (orbitCell G hLK c) r :=
  quotientChainMap_single_of_regular R hLK c r

include hLK in
/-- `π : C(K, L) → C(K/G, L/G)` is onto (Bredon, p. 119). -/
theorem quotientChainMap_surjective (n : ℕ) :
    Function.Surjective (quotientChainMap (K := K) (L := L) (G := G) R n) := by
  intro y
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add y z hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ _ _⟩
  | single d r =>
    exact ⟨single (liftCell hLK d) r, by rw [quotientChainMap_single_eq hLK, orbitCell_liftCell]⟩

omit [IsRegularAction K G] [IsInvariant L G] [IsOrbitOrder G ι] in
/-- `π` commutes with the boundaries. -/
theorem boundary_comp_quotientChainMap (n : ℕ) :
    RelChain.boundary R n ∘ₗ quotientChainMap (K := K) (L := L) (G := G) R (n + 1) =
      quotientChainMap (G := G) R n ∘ₗ RelChain.boundary R n :=
  RelChain.boundary_comp_map _ _ n

variable (G) {R} in
/-- The linear map on `C_n(K/G, L/G)` induced by a `G`-invariant function on the cells of
`(K, L)`: a cell of `(K/G, L/G)` goes to the value at any cell over it. -/
def descendMap {M : Type*} [AddCommGroup M] [Module R M] (φ : RelCell K L n → M) :
    RelChain (K.quotient G) (preQuotient G L) R n →ₗ[R] M :=
  Finsupp.linearCombination R fun d => φ (liftCell hLK d)

variable {R} in
theorem descendMap_quotientChainMap {M : Type*} [AddCommGroup M] [Module R M]
    (φ : RelCell K L n → M) (hφ : ∀ (g : G) (c : RelCell K L n), φ (g • c) = φ c)
    (x : RelChain K L R n) :
    descendMap G hLK φ (quotientChainMap (G := G) R n x) =
      Finsupp.linearCombination R φ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single c r =>
    rw [quotientChainMap_single_eq hLK, descendMap, linearCombination_single,
      linearCombination_single]
    obtain ⟨g, hg⟩ := exists_smul_eq_of_orbitCell_eq hLK
      (orbitCell_liftCell hLK (orbitCell G hLK c)).symm
    rw [← hg, hφ]

variable [Fintype G]

/-- `σ` takes the same value on the cells of one orbit. -/
theorem normMap_single_smul (g : G) (c : RelCell K L n) (r : R) :
    normMap (G := G) R n (single (g • c) r) = normMap (G := G) R n (single c r) := by
  rw [← chainRep_single R IsRegularAction.conditionA' g c r]
  exact LinearMap.congr_fun (normMap_comp_chainRep R g) _

variable (G) in
/-- **The transfer on chains** `μ : C(K/G, L/G) → C(K, L)` (Bredon, p. 119): a cell of
`(K/G, L/G)` goes to `σ c` for any cell `c` over it, so that `μ (π c) = σ c`. The book defines
`μ` as the inverse of the isomorphism `σ C(K, L) → C(K/G, L/G)`, `σ c ↦ π c`, followed by the
inclusion; this is the same map. -/
def transferChainMap (n : ℕ) :
    RelChain (K.quotient G) (preQuotient G L) R n →ₗ[R] RelChain K L R n :=
  descendMap G hLK fun c => normMap (G := G) R n (single c 1)

/-- `μ (π c) = σ c` (Bredon, p. 119). -/
theorem transferChainMap_quotientChainMap (x : RelChain K L R n) :
    transferChainMap G hLK R n (quotientChainMap (G := G) R n x) = normMap (G := G) R n x := by
  rw [transferChainMap, descendMap_quotientChainMap hLK _ fun g c => normMap_single_smul R g c 1]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single c r => rw [linearCombination_single, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- `μ ∘ π = σ`. -/
theorem transferChainMap_comp_quotientChainMap :
    transferChainMap G hLK R n ∘ₗ quotientChainMap (G := G) R n = normMap (G := G) R n :=
  LinearMap.ext (transferChainMap_quotientChainMap hLK R)

/-- `π ∘ μ = |G|` (Bredon, p. 119). -/
theorem quotientChainMap_comp_transferChainMap :
    quotientChainMap (G := G) R n ∘ₗ transferChainMap G hLK R n =
      Fintype.card G • LinearMap.id := by
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R n), LinearMap.comp_assoc,
    transferChainMap_comp_quotientChainMap, quotientChainMap_comp_normMap, LinearMap.smul_comp,
    LinearMap.id_comp]

/-- The values of `μ` are invariant chains: `g ∘ μ = μ`. -/
theorem chainRep_comp_transferChainMap (g : G) :
    chainRep R n g ∘ₗ transferChainMap G hLK R n = transferChainMap G hLK R n := by
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R n), LinearMap.comp_assoc,
    transferChainMap_comp_quotientChainMap, chainRep_comp_normMap]

/-- `μ` is a chain map. -/
theorem boundary_comp_transferChainMap (n : ℕ) :
    RelChain.boundary R n ∘ₗ transferChainMap G hLK R (n + 1) =
      transferChainMap G hLK R n ∘ₗ RelChain.boundary R n := by
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R (n + 1)), LinearMap.comp_assoc,
    transferChainMap_comp_quotientChainMap, boundary_comp_normMap, LinearMap.comp_assoc,
    boundary_comp_quotientChainMap, ← LinearMap.comp_assoc,
    transferChainMap_comp_quotientChainMap]

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
/-- `σ` as a chain map `C(K, L) → C(K, L)`. -/
def normChainComplexMap : relChainComplex K L R ⟶ relChainComplex K L R where
  f n := ModuleCat.ofHom (normMap (G := G) R n)
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    apply ModuleCat.hom_ext
    simp only [relChainComplex_d]
    exact boundary_comp_normMap R j

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
@[simp]
theorem normChainComplexMap_f (n : ℕ) :
    (normChainComplexMap (K := K) (L := L) (G := G) R).f n =
      ModuleCat.ofHom (normMap (G := G) R n) :=
  rfl

variable (G) in
/-- The transfer `μ : C(K/G, L/G) → C(K, L)` as a chain map (Bredon, p. 119). -/
def transferChainComplexMap :
    relChainComplex (K.quotient G) (preQuotient G L) R ⟶ relChainComplex K L R where
  f n := ModuleCat.ofHom (transferChainMap G hLK R n)
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    apply ModuleCat.hom_ext
    simp only [relChainComplex_d]
    exact boundary_comp_transferChainMap hLK R j

@[simp]
theorem transferChainComplexMap_f (n : ℕ) :
    (transferChainComplexMap G hLK R).f n = ModuleCat.ofHom (transferChainMap G hLK R n) :=
  rfl

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
/-- `σ = ∑_g g` as chain maps. -/
theorem normChainComplexMap_eq_sum :
    normChainComplexMap (K := K) (L := L) (G := G) R = ∑ g : G, relChainComplexSmul R g := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  have h := (HomologicalComplex.eval _ (ComplexShape.down ℕ) n).map_sum
    (fun g : G => relChainComplexSmul (K := K) (L := L) R g) Finset.univ
  simp only [HomologicalComplex.eval_map] at h
  rw [h]
  ext1
  rw [ModuleCat.hom_sum]
  simp only [normChainComplexMap_f, relChainComplexSmul_f, normMap]
  rfl

/-- `π` followed by `μ` is `σ`, as chain maps. -/
theorem quotientChainComplexMap_comp_transferChainComplexMap :
    quotientChainComplexMap (G := G) R ≫ transferChainComplexMap G hLK R =
      normChainComplexMap (G := G) R := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact transferChainMap_comp_quotientChainMap hLK R

/-- `μ` followed by `π` is `|G|`, as chain maps. -/
theorem transferChainComplexMap_comp_quotientChainComplexMap :
    transferChainComplexMap G hLK R ≫ quotientChainComplexMap (G := G) R =
      Fintype.card G • 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact quotientChainMap_comp_transferChainMap hLK R

/-- `μ` followed by `g` is `μ`, as chain maps. -/
theorem transferChainComplexMap_comp_relChainComplexSmul (g : G) :
    transferChainComplexMap G hLK R ≫ relChainComplexSmul R g =
      transferChainComplexMap G hLK R := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact chainRep_comp_transferChainMap hLK R g

variable (G) in
/-- **The transfer** `μ_* : H_n(K/G, L/G; R) → H_n(K, L; R)` (Bredon, p. 119). -/
def transfer (n : ℕ) :
    (relChainComplex (K.quotient G) (preQuotient G L) R).homology n ⟶
      (relChainComplex K L R).homology n :=
  HomologicalComplex.homologyMap (transferChainComplexMap G hLK R) n

/-- **(2.2), first part** (Bredon, p. 119): `π_* μ_* = |G|` on `H(K/G, L/G)`. -/
theorem transfer_comp_quotientHomologyMap (n : ℕ) :
    transfer G hLK R n ≫ HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n =
      Fintype.card G • 𝟙 _ := by
  rw [transfer, ← HomologicalComplex.homologyMap_comp,
    transferChainComplexMap_comp_quotientChainComplexMap]
  change (HomologicalComplex.homologyFunctor _ _ n).map (Fintype.card G • 𝟙 _) = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

/-- **(2.2), second part** (Bredon, p. 119): `μ_* π_* = σ_* = ∑_g g_*` on `H(K, L)`. -/
theorem quotientHomologyMap_comp_transfer (n : ℕ) :
    HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) n ≫
      transfer G hLK R n = ∑ g : G, HomologicalComplex.homologyMap (relChainComplexSmul R g) n := by
  rw [transfer, ← HomologicalComplex.homologyMap_comp,
    quotientChainComplexMap_comp_transferChainComplexMap, normChainComplexMap_eq_sum]
  change (HomologicalComplex.homologyFunctor _ _ n).map (∑ g : G, _) = _
  rw [Functor.map_sum]
  rfl

/-- `μ_* π_* = σ_*`, with `σ_*` induced by the chain map `σ`. -/
theorem quotientHomologyMap_comp_transfer_eq_norm (n : ℕ) :
    HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) n ≫
      transfer G hLK R n = HomologicalComplex.homologyMap (normChainComplexMap (G := G) R) n := by
  rw [transfer, ← HomologicalComplex.homologyMap_comp,
    quotientChainComplexMap_comp_transferChainComplexMap]

end Transfer

section HomologyRep

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] (R : Type v) [CommRing R]

/-- The chain map of `1` is the identity. -/
theorem relChainComplexSmul_one :
    relChainComplexSmul (K := K) (L := L) R (1 : G) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  change chainRep R n 1 = LinearMap.id
  rw [map_one]
  rfl

/-- The chain map of `g h` is that of `h` followed by that of `g`. -/
theorem relChainComplexSmul_mul (g h : G) :
    relChainComplexSmul (K := K) (L := L) R (g * h) =
      relChainComplexSmul R h ≫ relChainComplexSmul R g := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  change chainRep R n (g * h) = chainRep R n g ∘ₗ chainRep R n h
  rw [map_mul]
  rfl

/-- The action of `G` on the homology `H_n(K, L; R)` (Bredon, p. 119). -/
def homologyRep (n : ℕ) : Representation R G ((relChainComplex K L R).homology n) where
  toFun g := (HomologicalComplex.homologyMap (relChainComplexSmul R g) n).hom
  map_one' := by
    rw [relChainComplexSmul_one, HomologicalComplex.homologyMap_id, ModuleCat.hom_id]
    rfl
  map_mul' g h := by
    rw [relChainComplexSmul_mul, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
    rfl

theorem homologyRep_apply (n : ℕ) (g : G) (x : (relChainComplex K L R).homology n) :
    homologyRep R n g x = (HomologicalComplex.homologyMap (relChainComplexSmul R g) n).hom x :=
  rfl

end HomologyRep

section Invariants

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type v) [CommRing R]
  {n : ℕ}

/-- The image of `μ_*` consists of invariant classes: `Im μ_* ⊆ H(K, L)^G` (Bredon, p. 119). -/
theorem transfer_mem_invariants
    (y : (relChainComplex (K.quotient G) (preQuotient G L) R).homology n) :
    (transfer G hLK R n).hom y ∈ (homologyRep (K := K) (L := L) (G := G) R n).invariants := by
  intro g
  rw [homologyRep_apply, ← ModuleCat.comp_apply, transfer,
    ← HomologicalComplex.homologyMap_comp, transferChainComplexMap_comp_relChainComplexSmul]

/-- **(2.3)** (Bredon, p. 119): `μ_* π_* = |G|` on the invariants `H(K, L)^G`. -/
theorem transfer_quotientHomologyMap_of_mem_invariants {x : (relChainComplex K L R).homology n}
    (hx : x ∈ (homologyRep (G := G) R n).invariants) :
    (transfer G hLK R n).hom
        ((HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom x) =
      Fintype.card G • x := by
  have h := congrArg (fun f => f.hom x) (quotientHomologyMap_comp_transfer (G := G) hLK R n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply] at h
  rw [h]
  simp only [← homologyRep_apply]
  rw [Finset.sum_congr rfl fun g _ => hx g, Finset.sum_const, Finset.card_univ]

end Invariants

section Kernel

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type v) [CommRing R]
  {n : ℕ}

include hLK in
/-- **Lemma III.2.1** (Bredon, p. 118, with the remark on p. 119): if `|G|` is not a zero divisor
of `R`, then `ker σ = ker π` on `C(K, L; R)`. -/
theorem ker_normMap_eq_ker_quotientChainMap (hG : (Fintype.card G : R) ∈ nonZeroDivisors R) :
    LinearMap.ker (normMap (K := K) (L := L) (G := G) R n) =
      LinearMap.ker (quotientChainMap (G := G) R n) := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    have h := congrArg (quotientChainMap (G := G) R n) hx
    rw [map_zero, ← LinearMap.comp_apply, quotientChainMap_comp_normMap, LinearMap.smul_apply]
      at h
    ext d
    have hd := congrArg (· d) h
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hd
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hG).mp hd
  · intro hx
    rw [← transferChainMap_quotientChainMap hLK, hx, map_zero]

end Kernel

section Field

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N]

/-- Two linear maps whose composites are both multiplication by a unit are bijective. -/
theorem bijective_of_comp_eq_smul_of_isUnit {c : R} (hc : IsUnit c) (f : M →ₗ[R] N)
    (g : N →ₗ[R] M) (hfg : ∀ y, f (g y) = c • y) (hgf : ∀ x, g (f x) = c • x) :
    Function.Bijective f := by
  obtain ⟨u, rfl⟩ := hc
  have key : ∀ z : M, (↑u⁻¹ : R) • ((u : R) • z) = z := fun z => by
    rw [smul_smul, Units.inv_mul, one_smul]
  refine ⟨fun x x' h => ?_, fun y => ⟨g ((↑u⁻¹ : R) • y), ?_⟩⟩
  · have h' := congrArg g h
    rw [hgf, hgf] at h'
    rw [← key x, h', key]
  · rw [map_smul, map_smul, hfg, smul_smul, Units.inv_mul, one_smul]

end Field

section Isomorphism

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type v) [CommRing R]

/-- (2.2), first part, on elements: `π_* (μ_* y) = |G| y`. -/
theorem quotientHomologyMap_transfer {n : ℕ}
    (y : (relChainComplex (K.quotient G) (preQuotient G L) R).homology n) :
    (HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom
      ((transfer G hLK R n).hom y) = (Fintype.card G : R) • y := by
  have h := congrArg (fun f => f.hom y) (transfer_comp_quotientHomologyMap (G := G) hLK R n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

variable {R}

include hLK in
/-- **Theorem III.2.4**, first part (Bredon, p. 120): if `|G|` is a unit of `R`, then `π_*`
restricted to the invariants `H_n(K, L; R)^G` is an isomorphism onto `H_n(K/G, L/G; R)`. -/
theorem bijective_quotientHomologyMap_invariants (hG : IsUnit (Fintype.card G : R)) (n : ℕ) :
    Function.Bijective
      ((HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom ∘ₗ
        (homologyRep (K := K) (L := L) (G := G) R n).invariants.subtype) :=
  bijective_of_comp_eq_smul_of_isUnit hG _
    ((transfer G hLK R n).hom.codRestrict _ (transfer_mem_invariants hLK R))
    (quotientHomologyMap_transfer hLK R)
    fun x => Subtype.ext <| by
      simpa [Nat.cast_smul_eq_nsmul] using transfer_quotientHomologyMap_of_mem_invariants hLK R x.2

/-- **Theorem III.2.4**, second part (Bredon, p. 120): if `|G|` is a unit of `R`, then
`μ_* : H_n(K/G, L/G; R) → H_n(K, L; R)^G` is an isomorphism. -/
theorem bijective_transfer_invariants (hG : IsUnit (Fintype.card G : R)) (n : ℕ) :
    Function.Bijective ((transfer G hLK R n).hom.codRestrict
      (homologyRep (K := K) (L := L) (G := G) R n).invariants (transfer_mem_invariants hLK R)) :=
  bijective_of_comp_eq_smul_of_isUnit hG _
    ((HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom ∘ₗ
        (homologyRep (K := K) (L := L) (G := G) R n).invariants.subtype)
    (fun x => Subtype.ext <| by
      simpa [Nat.cast_smul_eq_nsmul] using transfer_quotientHomologyMap_of_mem_invariants hLK R x.2)
    (quotientHomologyMap_transfer hLK R)

/-- If `|G|` is a unit of `R`, then `μ_*` is injective. -/
theorem injective_transfer (hG : IsUnit (Fintype.card G : R)) (n : ℕ) :
    Function.Injective (transfer G hLK R n).hom := by
  intro y y' h
  have h' := congrArg (HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom h
  rw [quotientHomologyMap_transfer, quotientHomologyMap_transfer] at h'
  exact hG.smul_left_cancel.mp h'

include hLK in
/-- **Theorem III.2.4**, third part (Bredon, p. 120): if `|G|` is a unit of `R`, then the kernel
of `π_*` on `H_n(K, L; R)` is the kernel of `σ_*`. -/
theorem ker_quotientHomologyMap_eq_ker_normHomologyMap (hG : IsUnit (Fintype.card G : R))
    (n : ℕ) :
    LinearMap.ker (HomologicalComplex.homologyMap
        (quotientChainComplexMap (K := K) (L := L) (G := G) R) n).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (normChainComplexMap (G := G) R) n).hom := by
  rw [← quotientHomologyMap_comp_transfer_eq_norm hLK, ModuleCat.hom_comp, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr (injective_transfer hLK hG n), Submodule.comap_bot]

end Isomorphism

section Subgroup

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {G : Type*} [Group G] [MulAction G ι]

/-- An invariant subcomplex is invariant under every subgroup. -/
instance IsInvariant.subgroup [IsInvariant L G] (H : Subgroup G) : IsInvariant L H :=
  ⟨fun h _ hs => IsInvariant.smul_mem (h : G) hs⟩

variable (G) in
/-- The map `K/H → K/G` on vertices: an `H`-orbit goes to the `G`-orbit containing it. -/
def subgroupOrbitMap (H : Subgroup G) :
    MulAction.orbitRel.Quotient H ι → MulAction.orbitRel.Quotient G ι :=
  Quotient.map' id fun _ _ ⟨h, hh⟩ => ⟨(h : G), hh⟩

@[simp]
theorem subgroupOrbitMap_mk (H : Subgroup G) (v : ι) :
    subgroupOrbitMap G H (orbitQuotMk H v) = orbitQuotMk G v :=
  rfl

variable (H : Subgroup G) [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient H ι)]

variable (K) in
/-- The simplicial map `π_{G/H} : K/H → K/G` (Bredon, p. 120). -/
def subgroupQuotientSimplicialMap :
    PreAbstractSimplicialComplex.SimplicialMap (K.quotient H).toPreAbstractSimplicialComplex
      (K.quotient G).toPreAbstractSimplicialComplex where
  toFun := subgroupOrbitMap G H
  map_face' s hs := by
    obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs
    refine mem_quotient_iff_image.mpr ⟨σ, hσ, ?_⟩
    rw [Finset.image_image]
    rfl

@[simp]
theorem subgroupQuotientSimplicialMap_apply (q : MulAction.orbitRel.Quotient H ι) :
    subgroupQuotientSimplicialMap K H q = subgroupOrbitMap G H q :=
  rfl

/-- `π_{G/H}` sends `L/H` into `L/G`. -/
theorem subgroupQuotientSimplicialMap_mapsTo :
    ∀ ⦃s : Finset (MulAction.orbitRel.Quotient H ι)⦄, s ∈ preQuotient H L →
      s.image (subgroupQuotientSimplicialMap K H) ∈ preQuotient G L := by
  rintro s ⟨σ, hσ, hσs⟩
  refine ⟨σ, hσ, ?_⟩
  rw [Finset.coe_image, ← hσs, Set.image_image]
  rfl

/-- `π_{G/H} ∘ π_H = π_G` as simplicial maps. -/
theorem subgroupQuotientSimplicialMap_comp :
    (subgroupQuotientSimplicialMap K H).comp (K.quotientProjSimplicialMap H) =
      K.quotientProjSimplicialMap G :=
  DFunLike.ext _ _ fun _ => by
    simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
      quotientProjSimplicialMap_apply, subgroupQuotientSimplicialMap_apply, subgroupOrbitMap_mk]

variable (R : Type v) [CommRing R] {n : ℕ}

/-- The chain map `π_{G/H} : C(K/H, L/H) → C(K/G, L/G)` (Bredon, p. 120). -/
def subgroupQuotientChainMap (n : ℕ) :
    RelChain (K.quotient H) (preQuotient H L) R n →ₗ[R]
      RelChain (K.quotient G) (preQuotient G L) R n :=
  RelChain.map R (subgroupQuotientSimplicialMap K H) (subgroupQuotientSimplicialMap_mapsTo H) n

/-- `π_{G/H} : C(K/H, L/H) → C(K/G, L/G)` as a chain map. -/
def subgroupQuotientChainComplexMap :
    relChainComplex (K.quotient H) (preQuotient H L) R ⟶
      relChainComplex (K.quotient G) (preQuotient G L) R :=
  relChainComplexMap R (subgroupQuotientSimplicialMap K H)
    (subgroupQuotientSimplicialMap_mapsTo H)

@[simp]
theorem subgroupQuotientChainComplexMap_f (n : ℕ) :
    (subgroupQuotientChainComplexMap (K := K) (L := L) H R).f n =
      ModuleCat.ofHom (subgroupQuotientChainMap H R n) :=
  rfl

variable [LinearOrder ι]

/-- `π_{G/H} ∘ π_H = π_G` on chains. -/
theorem subgroupQuotientChainMap_comp_quotientChainMap :
    subgroupQuotientChainMap (K := K) (L := L) H R n ∘ₗ quotientChainMap (G := H) R n =
      quotientChainMap (G := G) R n := by
  rw [subgroupQuotientChainMap, quotientChainMap, quotientChainMap,
    ← RelChain.map_comp _ _ _ _ (by
      rw [subgroupQuotientSimplicialMap_comp]; exact quotientProjSimplicialMap_mapsTo)]
  congr 1
  exact subgroupQuotientSimplicialMap_comp H

end Subgroup

section RightCosets

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] (H : Subgroup G)
  [LinearOrder (MulAction.orbitRel.Quotient H ι)] (R : Type v) [CommRing R] {n : ℕ}

omit [LinearOrder (MulAction.orbitRel.Quotient H ι)] in
/-- The action of an element of a subgroup on chains is the action of the element. -/
theorem chainRep_subgroup (h : H) :
    chainRep (K := K) (L := L) (G := H) R n h = chainRep (G := G) R n (h : G) :=
  rfl

/-- `π_H ∘ b = π_H ∘ a` if `a` and `b` lie in one right coset `H a = H b`. -/
theorem quotientChainMap_subgroup_comp_chainRep_eq {a b : G}
    (hab : QuotientGroup.rightRel H a b) :
    quotientChainMap (K := K) (L := L) (G := H) R n ∘ₗ chainRep R n b =
      quotientChainMap (G := H) R n ∘ₗ chainRep R n a := by
  have hmem : b * a⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp hab
  have hb : b = (b * a⁻¹) * a := by group
  rw [hb, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    show chainRep (K := K) (L := L) R n (b * a⁻¹) = chainRep (G := H) R n ⟨_, hmem⟩ from rfl,
    quotientChainMap_comp_chainRep]

variable (K L) in
/-- `c ↦ π_H(g c)` on a right coset `H g`. -/
def rightCosetQuotientMap (n : ℕ) (q : Quotient (QuotientGroup.rightRel H)) :
    RelChain K L R n →ₗ[R] RelChain (K.quotient H) (preQuotient H L) R n :=
  Quotient.lift (fun g : G => quotientChainMap (G := H) R n ∘ₗ chainRep R n g)
    (fun _ _ hab => (quotientChainMap_subgroup_comp_chainRep_eq H R hab).symm) q

@[simp]
theorem rightCosetQuotientMap_mk (g : G) :
    rightCosetQuotientMap K L H R n (Quotient.mk _ g) =
      quotientChainMap (G := H) R n ∘ₗ chainRep R n g :=
  rfl

variable [Finite G]

variable (K L) in
/-- The map `c ↦ π_H(∑ᵢ gᵢ c)` over representatives `gᵢ` of the right cosets `H gᵢ` of `H` in
`G` (Bredon, p. 120); it does not depend on the representatives
(`Smith.rightCosetSumMap_eq_sum`). -/
def rightCosetSumMap (n : ℕ) :
    RelChain K L R n →ₗ[R] RelChain (K.quotient H) (preQuotient H L) R n :=
  letI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  ∑ q, rightCosetQuotientMap K L H R n q

/-- **The chain `c' = ∑ᵢ gᵢ c` of the book** (p. 120): for any system of representatives `T` of
the right cosets of `H` in `G`, `Smith.rightCosetSumMap` is `c ↦ π_H(∑_{t ∈ T} t c)`. -/
theorem rightCosetSumMap_eq_sum (T : Finset G)
    (hT : Set.BijOn (Quotient.mk (QuotientGroup.rightRel H)) T Set.univ) :
    rightCosetSumMap K L H R n =
      quotientChainMap (G := H) R n ∘ₗ ∑ t ∈ T, chainRep (K := K) (L := L) R n t := by
  let _ := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  rw [comp_finsetSum, rightCosetSumMap]
  refine (Finset.sum_nbij (Quotient.mk _) (fun _ _ => Finset.mem_univ _) hT.injOn
    (by simpa using hT.surjOn) fun t _ => rfl).symm

/-- Reindexing the right cosets: `Smith.rightCosetSumMap` is invariant, `(∑ᵢ π_H gᵢ) ∘ k`
being the same sum over the representatives `gᵢ k`. -/
theorem rightCosetSumMap_comp_chainRep (k : G) :
    rightCosetSumMap K L H R n ∘ₗ chainRep R n k = rightCosetSumMap K L H R n := by
  let _ := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  let e : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
    Quotient.congr (Equiv.mulRight k) fun a b => by
      simp only [QuotientGroup.rightRel_apply, Equiv.coe_mulRight, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
  rw [rightCosetSumMap, finsetSum_comp]
  refine Fintype.sum_equiv e _ _ fun q => ?_
  induction q using Quotient.inductionOn with
  | h g =>
    -- `rw` rather than `simp` here: the kernel check of the `simp` proof of this step runs
    -- out of memory on replay (leanchecker), the `rw` proof checks in milliseconds.
    simp only [e, Quotient.congr_mk, Equiv.coe_mulRight]
    rw [rightCosetQuotientMap_mk, rightCosetQuotientMap_mk, map_mul, Module.End.mul_eq_comp,
      LinearMap.comp_assoc]

/-- `∑ᵢ π_H gᵢ` is a chain map. -/
theorem boundary_comp_rightCosetSumMap (n : ℕ) :
    RelChain.boundary R n ∘ₗ rightCosetSumMap K L H R (n + 1) =
      rightCosetSumMap K L H R n ∘ₗ RelChain.boundary R n := by
  let _ := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  rw [rightCosetSumMap, rightCosetSumMap, comp_finsetSum, finsetSum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h g =>
    rw [rightCosetQuotientMap_mk, rightCosetQuotientMap_mk, ← LinearMap.comp_assoc,
      boundary_comp_quotientChainMap, LinearMap.comp_assoc, boundary_comp_chainRep,
      LinearMap.comp_assoc]

variable [LinearOrder (MulAction.orbitRel.Quotient G ι)] in
/-- `π_{G/H} ∘ (∑ᵢ π_H gᵢ) = [G : H] π_G`. -/
theorem subgroupQuotientChainMap_comp_rightCosetSumMap :
    subgroupQuotientChainMap H R n ∘ₗ rightCosetSumMap K L H R n =
      H.index • quotientChainMap (G := G) R n := by
  let _ := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  rw [rightCosetSumMap, comp_finsetSum]
  have hq : ∀ q, subgroupQuotientChainMap H R n ∘ₗ rightCosetQuotientMap K L H R n q =
      quotientChainMap (G := G) R n := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [rightCosetQuotientMap_mk, ← LinearMap.comp_assoc,
        subgroupQuotientChainMap_comp_quotientChainMap, quotientChainMap_comp_chainRep]
  simp only [hq, Finset.sum_const, Finset.card_univ]
  congr 1
  rw [Fintype.card_eq_nat_card, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)]

end RightCosets

section SubgroupTransfer

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (H : Subgroup G)
  [LinearOrder (MulAction.orbitRel.Quotient H ι)] (R : Type v) [CommRing R] {n : ℕ}

/-- `∑ᵢ π_H gᵢ` takes the same value on the cells of one orbit. -/
theorem rightCosetSumMap_single_smul (g : G) (c : RelCell K L n) (r : R) :
    rightCosetSumMap K L H R n (single (g • c) r) = rightCosetSumMap K L H R n (single c r) := by
  rw [← chainRep_single R IsRegularAction.conditionA' g c r]
  exact LinearMap.congr_fun (rightCosetSumMap_comp_chainRep H R g) _

/-- **The transfer `μ_{G/H}`** on chains (Bredon, p. 120): the chain map
`C(K/G, L/G) → C(K/H, L/H)`, `π_G c ↦ π_H c'` with `c' = ∑ᵢ gᵢ c` over representatives `gᵢ` of
the right cosets of `H` in `G` (`Smith.subgroupTransferChainMap_quotientChainMap`,
`Smith.rightCosetSumMap_eq_sum`). -/
def subgroupTransferChainMap (n : ℕ) :
    RelChain (K.quotient G) (preQuotient G L) R n →ₗ[R]
      RelChain (K.quotient H) (preQuotient H L) R n :=
  descendMap G hLK fun c => rightCosetSumMap K L H R n (single c 1)

/-- `μ_{G/H}(π_G c) = π_H(∑ᵢ gᵢ c)` (Bredon, p. 120). -/
theorem subgroupTransferChainMap_quotientChainMap (x : RelChain K L R n) :
    subgroupTransferChainMap hLK H R n (quotientChainMap (G := G) R n x) =
      rightCosetSumMap K L H R n x := by
  rw [subgroupTransferChainMap,
    descendMap_quotientChainMap hLK _ fun g c => rightCosetSumMap_single_smul H R g c 1]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single c r => rw [linearCombination_single, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem subgroupTransferChainMap_comp_quotientChainMap :
    subgroupTransferChainMap hLK H R n ∘ₗ quotientChainMap (G := G) R n =
      rightCosetSumMap K L H R n :=
  LinearMap.ext (subgroupTransferChainMap_quotientChainMap hLK H R)

/-- **(2.6) on chains**: `π_{G/H} ∘ μ_{G/H} = [G : H]`. -/
theorem subgroupQuotientChainMap_comp_subgroupTransferChainMap :
    subgroupQuotientChainMap H R n ∘ₗ subgroupTransferChainMap hLK H R n =
      H.index • LinearMap.id := by
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R n), LinearMap.comp_assoc,
    subgroupTransferChainMap_comp_quotientChainMap,
    subgroupQuotientChainMap_comp_rightCosetSumMap, LinearMap.smul_comp, LinearMap.id_comp]

/-- `μ_{G/H}` is a chain map. -/
theorem boundary_comp_subgroupTransferChainMap (n : ℕ) :
    RelChain.boundary R n ∘ₗ subgroupTransferChainMap hLK H R (n + 1) =
      subgroupTransferChainMap hLK H R n ∘ₗ RelChain.boundary R n := by
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R (n + 1)),
    LinearMap.comp_assoc, subgroupTransferChainMap_comp_quotientChainMap,
    boundary_comp_rightCosetSumMap, LinearMap.comp_assoc, boundary_comp_quotientChainMap,
    ← LinearMap.comp_assoc, subgroupTransferChainMap_comp_quotientChainMap]

/-- `μ_{G/H} : C(K/G, L/G) → C(K/H, L/H)` as a chain map. -/
def subgroupTransferChainComplexMap :
    relChainComplex (K.quotient G) (preQuotient G L) R ⟶
      relChainComplex (K.quotient H) (preQuotient H L) R where
  f n := ModuleCat.ofHom (subgroupTransferChainMap hLK H R n)
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    apply ModuleCat.hom_ext
    simp only [relChainComplex_d]
    exact boundary_comp_subgroupTransferChainMap hLK H R j

@[simp]
theorem subgroupTransferChainComplexMap_f (n : ℕ) :
    (subgroupTransferChainComplexMap hLK H R).f n =
      ModuleCat.ofHom (subgroupTransferChainMap hLK H R n) :=
  rfl

theorem subgroupTransferChainComplexMap_comp_subgroupQuotientChainComplexMap :
    subgroupTransferChainComplexMap hLK H R ≫ subgroupQuotientChainComplexMap H R =
      H.index • 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact subgroupQuotientChainMap_comp_subgroupTransferChainMap hLK H R

/-- **The transfer (2.5)** `(μ_{G/H})_* : H_n(K/G, L/G; R) → H_n(K/H, L/H; R)` (Bredon, p. 120). -/
def subgroupTransfer (n : ℕ) :
    (relChainComplex (K.quotient G) (preQuotient G L) R).homology n ⟶
      (relChainComplex (K.quotient H) (preQuotient H L) R).homology n :=
  HomologicalComplex.homologyMap (subgroupTransferChainComplexMap hLK H R) n

/-- **(2.6)** (Bredon, p. 121): `(π_{G/H})_* (μ_{G/H})_* = [G : H] = |G|/|H|` on
`H(K/G, L/G)`. -/
theorem subgroupTransfer_comp_subgroupQuotientHomologyMap (n : ℕ) :
    subgroupTransfer hLK H R n ≫
        HomologicalComplex.homologyMap (subgroupQuotientChainComplexMap H R) n =
      H.index • 𝟙 _ := by
  rw [subgroupTransfer, ← HomologicalComplex.homologyMap_comp,
    subgroupTransferChainComplexMap_comp_subgroupQuotientChainComplexMap]
  change (HomologicalComplex.homologyFunctor _ _ n).map (H.index • 𝟙 _) = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

/-- (2.6) on elements. -/
theorem subgroupQuotientHomologyMap_subgroupTransfer {n : ℕ}
    (y : (relChainComplex (K.quotient G) (preQuotient G L) R).homology n) :
    (HomologicalComplex.homologyMap (subgroupQuotientChainComplexMap H R) n).hom
      ((subgroupTransfer hLK H R n).hom y) = (H.index : R) • y := by
  have h := congrArg (fun f => f.hom y)
    (subgroupTransfer_comp_subgroupQuotientHomologyMap hLK H R n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

variable {R}

include hLK in
/-- If `[G : H]` is a unit of `R` (for instance `H` a Sylow `p`-subgroup and `R = 𝔽_p`), then
`(π_{G/H})_* : H_n(K/H, L/H; R) → H_n(K/G, L/G; R)` is onto: by (2.6), `H_n(K/G, L/G; R)` is a
direct summand of `H_n(K/H, L/H; R)` (Bredon, p. 131). -/
theorem surjective_subgroupQuotientHomologyMap (hH : IsUnit (H.index : R)) (n : ℕ) :
    Function.Surjective
      (HomologicalComplex.homologyMap (subgroupQuotientChainComplexMap (K := K) (L := L) H R)
        n).hom := by
  obtain ⟨u, hu⟩ := hH
  intro y
  refine ⟨(subgroupTransfer hLK H R n).hom ((↑u⁻¹ : R) • y), ?_⟩
  rw [map_smul, map_smul, subgroupQuotientHomologyMap_subgroupTransfer, ← hu, smul_smul,
    Units.inv_mul, one_smul]

/-- If `[G : H]` is a unit of `R`, then `(μ_{G/H})_*` is injective. -/
theorem injective_subgroupTransfer (hH : IsUnit (H.index : R)) (n : ℕ) :
    Function.Injective (subgroupTransfer hLK H R n).hom := by
  intro y y' h
  have h' := congrArg
    (HomologicalComplex.homologyMap (subgroupQuotientChainComplexMap (K := K) (L := L) H R) n).hom h
  rw [subgroupQuotientHomologyMap_subgroupTransfer, subgroupQuotientHomologyMap_subgroupTransfer]
    at h'
  exact hH.smul_left_cancel.mp h'

end SubgroupTransfer

section Naturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {G : Type*} [Group G] [MulAction G ι] [MulAction G κ]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [LinearOrder (MulAction.orbitRel.Quotient G κ)]
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hfG : ∀ (g : G) (v : ι), f (g • v) = g • f v)

/-- The map of orbits induced by an equivariant map. -/
def quotientOrbitMap : MulAction.orbitRel.Quotient G ι → MulAction.orbitRel.Quotient G κ :=
  Quotient.map' f fun _ _ ⟨g, hg⟩ => ⟨g, by
    simp only at hg ⊢
    rw [← hg, hfG]⟩

omit [LinearOrder ι] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)] in
@[simp]
theorem quotientOrbitMap_mk (v : ι) :
    quotientOrbitMap f hfG (orbitQuotMk G v) = orbitQuotMk G (f v) :=
  rfl

/-- The simplicial map `f̄ : K/G → K'/G` induced by an equivariant simplicial map
`f : K → K'` (Bredon, p. 121). -/
def quotientSimplicialMap :
    PreAbstractSimplicialComplex.SimplicialMap (K.quotient G).toPreAbstractSimplicialComplex
      (K'.quotient G).toPreAbstractSimplicialComplex where
  toFun := quotientOrbitMap f hfG
  map_face' s hs := by
    obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs
    refine mem_quotient_iff_image.mpr ⟨σ.image f, f.map_face' hσ, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    rfl

omit [LinearOrder ι] in
/-- `f̄` sends `L/G` into `L'/G`. -/
theorem quotientSimplicialMap_mapsTo (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L') :
    ∀ ⦃s : Finset (MulAction.orbitRel.Quotient G ι)⦄, s ∈ preQuotient G L →
      s.image (quotientSimplicialMap f hfG) ∈ preQuotient G L' := by
  rintro s ⟨σ, hσ, hσs⟩
  refine ⟨σ.image f, hf hσ, ?_⟩
  rw [Finset.coe_image, Finset.coe_image, ← hσs, Set.image_image, Set.image_image]
  rfl

variable (R : Type v) [CommRing R] {n : ℕ}
  (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')

/-- `f̄ ∘ π = π' ∘ f` on chains. -/
theorem quotientChainMap_naturality :
    RelChain.map R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf) n ∘ₗ
        quotientChainMap (K := K) (L := L) (G := G) R n =
      quotientChainMap (K := K') (L := L') (G := G) R n ∘ₗ RelChain.map R f hf n := by
  have h : (quotientSimplicialMap f hfG).comp (K.quotientProjSimplicialMap G) =
      (K'.quotientProjSimplicialMap G).comp f := DFunLike.ext _ _ fun _ => by
    simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
      quotientProjSimplicialMap_apply]
    rfl
  have h1 : ∀ ⦃s : Finset ι⦄, s ∈ L →
      s.image ((quotientSimplicialMap f hfG).comp (K.quotientProjSimplicialMap G)) ∈
        preQuotient G L' := fun s hs => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
    exact quotientSimplicialMap_mapsTo f hfG hf (quotientProjSimplicialMap_mapsTo hs)
  have h2 : ∀ ⦃s : Finset ι⦄, s ∈ L →
      s.image ((K'.quotientProjSimplicialMap G).comp f) ∈ preQuotient G L' := fun s hs => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
    exact quotientProjSimplicialMap_mapsTo (hf hs)
  rw [quotientChainMap, quotientChainMap, ← RelChain.map_comp _ _ _ _ h1,
    ← RelChain.map_comp _ _ _ _ h2]
  congr 1

variable [K.IsSimplicialAction G] [K'.IsSimplicialAction G] [IsInvariant L G] [IsInvariant L' G]

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)] in
include hfG in
/-- An equivariant simplicial map commutes with the action on chains. -/
theorem relChainMap_comp_chainRep (g : G) :
    RelChain.map R f hf n ∘ₗ chainRep R n g = chainRep R n g ∘ₗ RelChain.map R f hf n := by
  have h : f.comp (K.smulSimplicialMap g) = (K'.smulSimplicialMap g).comp f :=
    DFunLike.ext _ _ fun v => by
      simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
        smulSimplicialMap_apply, hfG]
  have h1 : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image (f.comp (K.smulSimplicialMap g)) ∈ L' :=
    fun s hs => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
      exact hf (smulSimplicialMap_mapsTo g hs)
  have h2 : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image ((K'.smulSimplicialMap g).comp f) ∈ L' :=
    fun s hs => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
      exact smulSimplicialMap_mapsTo g (hf hs)
  rw [chainRep_apply, chainRep_apply, ← RelChain.map_comp _ _ _ _ h1,
    ← RelChain.map_comp _ _ _ _ h2]
  congr 1

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)] in
include hfG in
/-- An equivariant simplicial map commutes with the norms. -/
theorem relChainMap_comp_normMap [Fintype G] :
    RelChain.map R f hf n ∘ₗ normMap (K := K) (L := L) (G := G) R n =
      normMap (G := G) R n ∘ₗ RelChain.map R f hf n := by
  simp only [normMap, comp_finsetSum, finsetSum_comp, relChainMap_comp_chainRep f hfG R hf]

end Naturality

section TransferNaturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [MulAction G κ] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)]
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hfG : ∀ (g : G) (v : ι), f (g • v) = g • f v)
  (R : Type v) [CommRing R] {n : ℕ} (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  [IsRegularAction K G] [IsRegularAction K' G] [IsInvariant L G] [IsInvariant L' G]
  [IsOrbitOrder G ι] [IsOrbitOrder G κ] (hLK : L ≤ K.toPreAbstractSimplicialComplex)
  (hLK' : L' ≤ K'.toPreAbstractSimplicialComplex)

/-- **Naturality of the transfer on chains** (Bredon, p. 121): `μ' ∘ f̄ = f ∘ μ`. -/
theorem transferChainMap_naturality :
    transferChainMap G hLK' R n ∘ₗ
        RelChain.map R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf) n =
      RelChain.map R f hf n ∘ₗ transferChainMap G hLK R n := by
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R n), LinearMap.comp_assoc,
    quotientChainMap_naturality, ← LinearMap.comp_assoc, transferChainMap_comp_quotientChainMap,
    LinearMap.comp_assoc, transferChainMap_comp_quotientChainMap,
    relChainMap_comp_normMap f hfG R hf]

/-- **Naturality of the transfer** (Bredon, p. 121): for an equivariant simplicial map
`f : (K, L) → (K', L')` with induced `f̄ : (K/G, L/G) → (K'/G, L'/G)`, `μ_* f̄_* = f_* μ_*`. -/
theorem transfer_naturality (n : ℕ) :
    HomologicalComplex.homologyMap
        (relChainComplexMap R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf))
        n ≫ transfer G hLK' R n =
      transfer G hLK R n ≫ HomologicalComplex.homologyMap (relChainComplexMap R f hf) n := by
  rw [transfer, transfer, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  congr 1
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact transferChainMap_naturality f hfG R hf hLK hLK'

end TransferNaturality

end TopComb.Smith
