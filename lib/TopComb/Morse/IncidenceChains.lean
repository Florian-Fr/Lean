module

public import TopComb.Morse.AlgebraicComplex
public import TopComb.Morse.IncidenceMap
public import TopComb.SpectralSequence.CWCochains
public import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence
public import TauCeti.AlgebraicTopology.Cellular.Regular

@[expose] public section

/-!
# Incidence numbers and Morse maps

Let `C` be a CW complex and `R` a commutative ring. The incidence numbers of the cells of `C` are
the coefficients of the cellular boundary. This module writes them as a function
`CellPoset.incidence R a b` of two cells of any dimensions, which is `TauCeti.cellularIncidence` for
cells of consecutive dimensions and zero otherwise, and it computes the boundary operator of the
target of a Morse map (`TopComb.IsMorseMap`).

## Main definitions

* `TopComb.CellPoset.incidence`: the incidence number `[a : b]`.
* `TopComb.CellPoset.boundary`: the boundary operator on the free module on all cells.
* `TopComb.AlgebraicMorse.totalMap`: a chain map in the coordinates of two bases.
* `TopComb.IsMorseMap.criticalBasis`: the cellular basis of the target of a Morse map, indexed by
  the critical cells.

## Main results

* `TopComb.cellularChainComplexMap_cwBasis_eq_zero_of_skeletonLT`: a cell that is mapped to a
  skeleton of smaller dimension has the image zero in the cellular chains.
* `TopComb.CellPoset.IsRegularPair.isUnit_incidence`: the incidence number of a regular pair is a
  unit.
* `TopComb.IsMorseMap.totalDifferential_eq_morseDifferential`: the boundary operator of the target
  of a Morse map is the Morse differential of the boundary operator of `C`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 11.13.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2.
-/

noncomputable section

open Set Metric Topology Topology.RelCWComplex TauCeti CategoryTheory Module Finsupp

namespace TopComb

universe u

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-! ### Cells that are mapped to a smaller skeleton -/

section Vanishing

variable {D : Set X} {D' : Set Y} (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' D']
  (R : Type u) [CommRing R] {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

/-- If a cellular map sends the closed `n`-cell `i` to the skeleton of dimension smaller than `n`,
then it sends the cellular chain of `i` to zero. -/
theorem cellularChainGroupMap_cellularChainBasis_eq_zero {n : ℕ} {i : cell C n}
    (hi : ∀ x : C, (x : X) ∈ closedCell n i → (f x : Y) ∈ skeletonLT C' (n : ℕ∞)) :
    cellularChainGroupMap C C' hf (ModuleCat.of R R) n (cellularChainBasis C R n i) = 0 := by
  let g : TopCat.disk.{u} n ⟶ skeletonObj C' n := TopCat.ofHom
    ⟨fun p => ⟨f ⟨map n i (diskHomeomorphClosedBall n p), closedCell_subset_complex n i
      (mem_image_of_mem _ (diskHomeomorphClosedBall n p).2)⟩,
      hi _ (mem_image_of_mem _ (diskHomeomorphClosedBall n p).2)⟩, by
      have h : Continuous fun p : TopCat.disk.{u} n => map n i (diskHomeomorphClosedBall n p) :=
        (continuousOn n i).domRestrict.comp (diskHomeomorphClosedBall n).continuous
      exact (continuous_subtype_val.comp (f.hom.continuous.comp (h.subtype_mk _))).subtype_mk _⟩
  have key : Limits.Sigma.ι (fun _ : cell C n => ModuleCat.of R R) i ≫
      (cellularChainGroupIso C (ModuleCat.of R R) n).inv ≫
        cellularChainGroupMap C C' hf (ModuleCat.of R R) n = 0 := by
    rw [ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap_assoc,
      cellularChainGroupMap_def, ← TopPair.singularHomologyMap_comp,
      TopPair.singularHomologyMap_eq_zero_of_fac (g := g) (hg := ?_), Limits.comp_zero]
    refine TopCat.hom_ext (ContinuousMap.ext fun p => Subtype.ext ?_)
    simp only [MorphismProperty.Comma.comp_right, skeletonPairMap_fst]
    have key : ∀ (a b : X) (ha : a ∈ C) (hb : b ∈ C), a = b →
        (f ⟨a, ha⟩).1 = (f ⟨b, hb⟩).1 := by
      rintro a _ _ _ rfl
      rfl
    have hs (q : skeletonObj C (n + 1)) : ((skeletonMap C C' hf (n + 1)) q).1 =
        (f ⟨q.1, (skeletonLT C _).subset_complex q.2⟩).1 :=
      congrArg Subtype.val (skeletonMap_apply C C' hf (n + 1) q)
    refine Eq.trans ?_ (hs _).symm
    refine key _ _ _ _ (((coe_characteristicCellPairMap_fst_apply C i p).trans ?_).symm)
    exact (congrArg (map n i) (coe_diskHomeomorphClosedBall_apply p).symm)
  rw [cellularChainBasis_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, key]
  rfl

variable {R C C'} in
/-- The same for the cellular chain complex: a cell that is mapped to a smaller skeleton has the
image zero. -/
theorem cellularChainComplexMap_cwBasis_eq_zero_of_skeletonLT {n : ℕ} {i : cell C n}
    (hi : ∀ x : C, (x : X) ∈ closedCell n i → (f x : Y) ∈ skeletonLT C' (n : ℕ∞)) :
    (cellularChainComplexMap C C' hf (ModuleCat.of R R)).f n (cwBasis C R n i) = 0 := by
  have h := cellularChainGroupMap_cellularChainBasis_eq_zero C C' R hf hi
  rw [cwBasis_apply, cellularChainComplexMap_f, ← ConcreteCategory.comp_apply]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [ConcreteCategory.comp_apply, h, map_zero]

end Vanishing

namespace CellPoset

/-! ### Incidence numbers on the poset of cells -/

section Incidence

variable {C D : Set X} [RelCWComplex C D]

/-- The `n`-cells as the elements of dimension `n` of the poset of cells. -/
@[simps]
def cellEquiv (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :
    RelCWComplex.cell C n ≃ {x : CellPoset C // x.dim = n} where
  toFun i := ⟨⟨n, i⟩, rfl⟩
  invFun x := x.2 ▸ x.1.cell
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_, _⟩, rfl⟩
    rfl

/-- The cellular basis of the chains of degree `n`, indexed by the elements of dimension `n` of the
poset of cells. -/
def chainBasis (C : Set X) {D : Set X} [RelCWComplex C D] (R : Type u) [CommRing R] (n : ℕ) :
    Basis {x : CellPoset C // x.dim = n} R
      ((cellularChainComplex C (ModuleCat.of R R)).X n : ModuleCat R) :=
  (cwBasis C R n).reindex (cellEquiv C n)

/-- The basis element of a cell is its element of the cellular basis. -/
@[simp] theorem chainBasis_mk (R : Type u) [CommRing R] {n : ℕ} (i : RelCWComplex.cell C n) :
    chainBasis C R n ⟨⟨n, i⟩, rfl⟩ = cwBasis C R n i :=
  (Basis.reindex_apply _ _ _).trans (congrArg _ ((cellEquiv C n).symm_apply_apply i))

variable (R : Type u) [CommRing R]

/-- **The incidence number** `[a : b]` of two cells of a CW complex: the coefficient of `a` in the
cellular boundary of `b`. It is `TauCeti.cellularIncidence` if the dimension of `b` is one more than
that of `a` (`CellPoset.incidence_mk`), and zero otherwise (`CellPoset.incidence_eq_zero_of_dim`).
-/
def incidence (a b : CellPoset C) : R :=
  (cwBasis C R a.dim).repr ((cellularChainComplex C (ModuleCat.of R R)).d b.dim a.dim
    (cwBasis C R b.dim b.cell)) a.cell

/-- For cells of dimensions `n` and `n + 1` this is the cellular incidence number. -/
theorem incidence_mk {n : ℕ} (i : RelCWComplex.cell C n) (j : RelCWComplex.cell C (n + 1)) :
    incidence R (⟨n, i⟩ : CellPoset C) ⟨n + 1, j⟩ = cellularIncidence C R n i j := by
  rw [cellularIncidence_def]
  refine congrArg (fun v => (cellularChainBasis C R n).repr v i) ?_
  change eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n)
    ((cellularChainComplex C (ModuleCat.of R R)).d (n + 1) n (cwBasis C R (n + 1) j)) = _
  rw [cwBasis_apply, cellularChainComplex_d, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
    Category.id_comp]

/-- The incidence number is zero if the dimensions are not consecutive. -/
theorem incidence_eq_zero_of_dim {a b : CellPoset C} (h : b.dim ≠ a.dim + 1) :
    incidence R a b = 0 := by
  have h' : (cellularChainComplex C (ModuleCat.of R R)).d b.dim a.dim = 0 :=
    (cellularChainComplex C (ModuleCat.of R R)).shape _ _ fun hr => h hr.symm
  rw [incidence, h']
  exact congrArg (fun v => v a.cell) (map_zero (cwBasis C R a.dim).repr)

variable {R}

/-- If the incidence number `[a : b]` is not zero, then `a < b`. -/
theorem lt_of_incidence_ne_zero {a b : CellPoset C} (h : incidence R a b ≠ 0) : a < b := by
  have hd : b.dim = a.dim + 1 := by
    by_contra hd
    exact h (incidence_eq_zero_of_dim R hd)
  obtain ⟨n, i⟩ := a
  obtain ⟨m, j⟩ := b
  obtain rfl : m = n + 1 := hd
  rw [incidence_mk] at h
  obtain ⟨x, hx⟩ := RelCWComplex.openCell_nonempty n i
  refine lt_of_frontier ⟨x, hx, ?_⟩
  by_contra hx'
  exact h (cellularIncidence_eq_zero_of_not_mem_cellFrontier C R
    ⟨x, openCell_subset_skeletonLT n i hx⟩ hx j hx')

/-- If the incidence number `[a : b]` is not zero, then `b` covers `a`. -/
theorem covBy_of_incidence_ne_zero {a b : CellPoset C} (h : incidence R a b ≠ 0) : a ⋖ b := by
  have hd : b.dim = a.dim + 1 := by
    by_contra hd
    exact h (incidence_eq_zero_of_dim R hd)
  refine ⟨lt_of_incidence_ne_zero h, fun x hax hxb => ?_⟩
  have h₁ := dim_strictMono hax
  have h₂ := dim_strictMono hxb
  omega

/-- **The incidence number of a regular pair is a unit.** -/
theorem IsRegularPair.isUnit_incidence {a b : CellPoset C} (h : IsRegularPair a b) (hab : a ⋖ b) :
    IsUnit (incidence R a b) := by
  have hd := h.dim_eq hab
  obtain ⟨n, i⟩ := a
  obtain ⟨m, j⟩ := b
  obtain rfl : m = n + 1 := hd
  rw [incidence_mk]
  have hinj := cellAttachingMap_injective_of_injOn h.injOn_upper
  cases n with
  | zero => exact isUnit_cellularIncidence_zero_of_injective C R hinj h.openCell_subset
  | succ n => exact isUnit_cellularIncidence_of_injective C R hinj h.openCell_subset

end Incidence

/-! ### The chain map of a cellular map in coordinates -/

section Total

variable {C D : Set X} [RelCWComplex C D] (R : Type u) [CommRing R]

/-- The boundary operator of the cellular chains, on the free module on all cells. -/
def boundary (C : Set X) {D : Set X} [RelCWComplex C D] (R : Type u) [CommRing R] :
    Module.End R (CellPoset C →₀ R) :=
  AlgebraicMorse.totalDifferential (cellularChainComplex C (ModuleCat.of R R)) (chainBasis C R)

/-- The coefficients of the boundary operator are the incidence numbers. -/
@[simp] theorem weight_boundary (x y : CellPoset C) :
    AlgebraicMorse.weight (boundary C R) x y = incidence R y x := by
  refine (AlgebraicMorse.weight_totalDifferential _ (chainBasis C R)
    (⟨x, rfl⟩ : {z // dim z = x.dim}) (⟨y, rfl⟩ : {z // dim z = y.dim})).trans ?_
  rw [chainBasis_mk, chainBasis, Basis.repr_reindex_apply]
  rfl

/-- The boundary of the cellular chain complex lowers the dimension by one and has square zero. -/
theorem isDifferential_boundary :
    AlgebraicMorse.IsDifferential (ComplexShape.down ℕ) dim (boundary C R) :=
  AlgebraicMorse.isDifferential_totalDifferential _ _

end Total

end CellPoset

/-! ### Chain maps in coordinates -/

namespace AlgebraicMorse

universe v w

variable {R : Type v} [CommRing R] {I : Type*} {P Q : Type w} {c : ComplexShape I} {deg : P → I}
  {deg' : Q → I} {K K' : HomologicalComplex (ModuleCat.{max w v} R) c} (φ : K ⟶ K')
  (b : ∀ i, Basis {x // deg x = i} R (K.X i)) (b' : ∀ i, Basis {x // deg' x = i} R (K'.X i))

/-- A chain map between complexes with bases, as a linear map between the free modules on all basis
elements. -/
def totalMap : (P →₀ R) →ₗ[R] (Q →₀ R) :=
  Finsupp.linearCombination R fun x =>
    Finsupp.lmapDomain R R Subtype.val ((b' (deg x)).repr ((φ.f (deg x)).hom (b (deg x) ⟨x, rfl⟩)))

/-- The value of the total map on a basis element. -/
theorem totalMap_single (x : P) : totalMap φ b b' (single x 1) =
    Finsupp.lmapDomain R R Subtype.val
      ((b' (deg x)).repr ((φ.f (deg x)).hom (b (deg x) ⟨x, rfl⟩))) := by
  rw [totalMap, linearCombination_single, one_smul]

/-- The total map on the elements of one degree. -/
theorem totalMap_lmapDomain {i : I} (v : {x // deg x = i} →₀ R) :
    totalMap φ b b' (Finsupp.lmapDomain R R Subtype.val v) =
      Finsupp.lmapDomain R R Subtype.val ((b' i).repr ((φ.f i).hom ((b i).repr.symm v))) := by
  have h : totalMap φ b b' ∘ₗ Finsupp.lmapDomain R R Subtype.val =
      Finsupp.lmapDomain R R Subtype.val ∘ₗ (b' i).repr.toLinearMap ∘ₗ (φ.f i).hom ∘ₗ
        (b i).repr.symm.toLinearMap := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    obtain ⟨x, rfl⟩ := x
    simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single,
      LinearEquiv.coe_coe, Basis.repr_symm_single_one]
    exact totalMap_single φ b b' x
  exact LinearMap.congr_fun h v

/-- A chain map commutes with the total differentials. -/
theorem totalMap_totalDifferential (v : P →₀ R) :
    totalMap φ b b' (totalDifferential K b v) = totalDifferential K' b' (totalMap φ b b' v) := by
  have h : totalMap φ b b' ∘ₗ totalDifferential K b =
      totalDifferential K' b' ∘ₗ totalMap φ b b' := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    have hx : single x (1 : R) =
        Finsupp.lmapDomain R R Subtype.val (single (⟨x, rfl⟩ : {y // deg y = deg x}) 1) := by
      rw [lmapDomain_apply, mapDomain_single]
    simp only [LinearMap.comp_apply, lsingle_apply]
    rw [hx, totalDifferential_lmapDomain K b rfl, totalMap_lmapDomain, totalMap_lmapDomain,
      totalDifferential_lmapDomain K' b' rfl, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply (φ.f _).hom, ← ModuleCat.hom_comp,
      ← φ.comm, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact LinearMap.congr_fun h v

end AlgebraicMorse

/-! ### The path sum -/

namespace IsMorseMap

open AlgebraicMorse CellPoset

variable {C : Set X} [CWComplex C] {M : PosetMatching (CellPoset C)} {W : Type u}
  [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)] {h : C(C, W)}
  {j : ∀ c ∈ M.critical, RelCWComplex.cell (univ : Set W) c.dim} (hh : IsMorseMap M h j)
include hh

/-- A Morse map as a morphism to the CW complex `univ`. -/
theorem isCellular : IsCellular C (univ : Set W)
    (TopCat.ofHom ⟨fun x => ⟨h x, trivial⟩, by fun_prop⟩) :=
  fun n x hx => hh.cellular n x hx

/-- The bijection of the critical cells with the cells of the target of a Morse map. -/
def cellPosetEquiv : M.critical ≃ CellPoset (univ : Set W) := Equiv.ofBijective _ hh.bijective

/-- The cell of `W` that corresponds to a critical cell. -/
@[simp] theorem cellPosetEquiv_apply (s : M.critical) :
    hh.cellPosetEquiv s = ⟨(s : CellPoset C).dim, j s s.2⟩ := rfl

variable (R : Type u) [CommRing R]

/-- The cells of dimension `n` of the target of a Morse map correspond to the critical cells of
dimension `n`. -/
def dimEquiv (n : ℕ) : {x : CellPoset (univ : Set W) // x.dim = n} ≃
    {s : M.critical // (s : CellPoset C).dim = n} :=
  (hh.cellPosetEquiv.subtypeEquiv fun _ => Iff.rfl).symm

/-- The cellular basis of the target of a Morse map, indexed by the critical cells. -/
def criticalBasis (n : ℕ) : Basis {s : M.critical // (s : CellPoset C).dim = n} R
    ((cellularChainComplex (univ : Set W) (ModuleCat.of R R)).X n : ModuleCat R) :=
  (chainBasis (univ : Set W) R n).reindex (hh.dimEquiv n)

/-- The basis element of a critical cell `s` is that of the cell of `W` that corresponds to `s`. -/
theorem criticalBasis_mk (s : M.critical) :
    hh.criticalBasis R (s : CellPoset C).dim ⟨s, rfl⟩ =
      cwBasis (univ : Set W) R (s : CellPoset C).dim (j s s.2) :=
  (Basis.reindex_apply _ _ _).trans (chainBasis_mk R (j s s.2))

/-- The coefficients of the boundary operator of the target of a Morse map, on the free module on
the critical cells. -/
theorem weight_totalDifferential_criticalBasis (s t : M.critical) :
    weight (totalDifferential _ (hh.criticalBasis R)) s t =
      incidence R (hh.cellPosetEquiv t) (hh.cellPosetEquiv s) := by
  refine (weight_totalDifferential _ (hh.criticalBasis R)
    (⟨s, rfl⟩ : {z : M.critical // (z : CellPoset C).dim = (s : CellPoset C).dim})
    (⟨t, rfl⟩ : {z : M.critical // (z : CellPoset C).dim = (t : CellPoset C).dim})).trans ?_
  rw [criticalBasis_mk, criticalBasis, Basis.repr_reindex_apply, chainBasis,
    Basis.repr_reindex_apply]
  rfl

/-- **The boundary operator of the target of a Morse map is the Morse differential.** -/
theorem totalDifferential_eq_morseDifferential (hM : M.IsMorse (boundary C R)) :
    totalDifferential _ (hh.criticalBasis R) = M.morseDifferential (boundary C R) := by
  let φ := cellularChainComplexMap C (univ : Set W) hh.isCellular (ModuleCat.of R R)
  let π := totalMap φ (chainBasis C R) (hh.criticalBasis R)
  have hc : ∀ s : M.critical, π (single (s : CellPoset C) 1) = single s 1 := fun s => by
    have h1 : (φ.f (s : CellPoset C).dim).hom (chainBasis C R _ ⟨s, rfl⟩) =
        hh.criticalBasis R (s : CellPoset C).dim ⟨s, rfl⟩ := by
      rw [criticalBasis_mk, chainBasis_mk]
      exact cellularChainComplexMap_cwBasis _ fun x hx hxC => hh.map_eq s s.2 x hx hxC
    rw [totalMap_single, h1, Basis.repr_self, lmapDomain_apply, mapDomain_single]
  have hup : ∀ a ∈ M.lower, π (single (M.up a) 1) = 0 := fun a ha => by
    have h1 : (φ.f (M.up a).dim).hom (chainBasis C R _ ⟨M.up a, rfl⟩) = 0 := by
      rw [chainBasis_mk]
      exact cellularChainComplexMap_cwBasis_eq_zero_of_skeletonLT _ fun x hx =>
        hh.up_mem a ha (closedCell_subset_complex _ _) x hx
    rw [totalMap_single, h1, map_zero, map_zero]
  have hcomm : ∀ v, π (boundary C R v) = totalDifferential _ (hh.criticalBasis R) (π v) :=
    totalMap_totalDifferential _ _ _
  refine ext_weight fun s t => ?_
  rw [weight_def, weight_def, hM.morseDifferential_eq_of_proj
    (isDifferential_boundary R).comp_self hc hup
    (fun a ha => by rw [hcomm, hup a ha, map_zero]), hcomm, hc]

end IsMorseMap

end TopComb
