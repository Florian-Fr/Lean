module

public import TauCeti.AlgebraicTopology.Cellular.Augmentation
public import TauCeti.AlgebraicTopology.Cellular.LocalDegree
public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TopComb.TransformationGroups.OrbitSpaceContractible.IncidenceSystem

/-!
# The augmented incidence system of a CW complex

The cells of a CW complex `C` and the integral incidence numbers form an `IncidenceSystem`
(`cellularIncidenceSystem C`), shifted by one dimension: its `(n + 1)`-cells are the `n`-cells of
`C`, and it has one `0`-cell, which is the boundary of every vertex. Its chain complex is the
augmented cellular chain complex of `C` in the basis of the cells.

* `isExact_cellularIncidenceSystem`: the complex is exact if `C` is contractible;
* `isZero_singularHomology_of_isExact`: if the complex is exact, then the integral singular homology
  of `C` vanishes in positive degrees;
* `cellularIncidenceSystemHom`: a map of CW complexes that carries characteristic maps to
  characteristic maps defines a map of incidence systems;
* `exists_map_eq_of_mem_support`: every point of an open cell in the boundary of a cell `e` lies in
  the image of the boundary sphere of `e`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex Metric TauCeti

namespace TopComb

variable {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- The cells of the augmented incidence system of a CW complex. -/
abbrev AugmentedCell : ℕ → Type
  | 0 => Unit
  | n + 1 => cell C n

/-- The augmentation of a cellular `0`-chain is the sum of its coefficients. -/
theorem cellularAugmentation_eq_linearCombination
    (x : (cellularChainGroup C (ModuleCat.of ℤ ℤ) 0 : ModuleCat ℤ)) :
    cellularAugmentation C (ModuleCat.of ℤ ℤ) x =
      Finsupp.linearCombination ℤ (fun _ => (1 : ℤ)) ((cellularChainBasis C ℤ 0).repr x) := by
  have h : (cellularAugmentation C (ModuleCat.of ℤ ℤ)).hom =
      Finsupp.linearCombination ℤ (fun _ : cell C 0 => (1 : ℤ)) ∘ₗ
        (cellularChainBasis C ℤ 0).repr.toLinearMap := by
    refine (cellularChainBasis C ℤ 0).ext fun j => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
      Finsupp.linearCombination_single, one_smul, cellularChainBasis_apply]
    exact ConcreteCategory.congr_hom
      (ι_cellularChainGroupIso_inv_comp_cellularAugmentation C (ModuleCat.of ℤ ℤ) j) (1 : ℤ)
  exact LinearMap.congr_fun h x

/-- **The augmented incidence system of a CW complex**: the `(n + 1)`-cells are the `n`-cells of the
complex, with the integral incidence numbers, and there is one `0`-cell, the boundary of every
vertex. -/
abbrev cellularIncidenceSystem : IncidenceSystem.{0} where
  cell := AugmentedCell C
  boundary
    | 0 => fun _ => Finsupp.single () 1
    | n + 1 => cellularBoundaryColumn C ℤ n
  boundary_boundary
    | 0 => fun a => by
      have h := ConcreteCategory.congr_hom
        (cellularDifferential_comp_cellularAugmentation C (ModuleCat.of ℤ ℤ))
        (cellularChainBasis C ℤ 1 a)
      have h' := (cellularAugmentation_eq_linearCombination C
        (cellularDifferential C (ModuleCat.of ℤ ℤ) 0 (cellularChainBasis C ℤ 1 a))).symm.trans h
      rw [← cellularBoundaryColumn_def] at h'
      refine Finsupp.ext fun _ => ?_
      refine Eq.trans ?_ h'
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => by simp
    | n + 1 => fun a => cellularBoundaryColumn_sum_smul C ℤ n a

/-- The differential of the incidence system is the cellular differential, in the bases of the
cells. -/
theorem d_cellularIncidenceSystem_repr (n : ℕ)
    (x : (cellularChainGroup C (ModuleCat.of ℤ ℤ) (n + 1) : ModuleCat ℤ)) :
    (cellularIncidenceSystem C).d ℤ (n + 1) ((cellularChainBasis C ℤ (n + 1)).repr x) =
      (cellularChainBasis C ℤ n).repr (cellularDifferential C (ModuleCat.of ℤ ℤ) n x) := by
  rw [cellularChainBasis_repr_differential, IncidenceSystem.d, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (((cellularChainBasis C ℤ (n + 1)).repr x a) • ·)
      ((cellularIncidenceSystem C).castChain_int _ _)

/-- The differential in degree `0` of the incidence system is the augmentation. -/
theorem d_zero_cellularIncidenceSystem_repr
    (x : (cellularChainGroup C (ModuleCat.of ℤ ℤ) 0 : ModuleCat ℤ)) :
    (cellularIncidenceSystem C).d ℤ 0 ((cellularChainBasis C ℤ 0).repr x) =
      Finsupp.single () (cellularAugmentation C (ModuleCat.of ℤ ℤ) x : ℤ) := by
  rw [cellularAugmentation_eq_linearCombination, IncidenceSystem.d,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
  refine Finsupp.ext fun _ => ?_
  rw [Finsupp.finsetSum_apply, Finsupp.single_eq_same]
  exact Finset.sum_congr rfl fun a _ => by
    rw [IncidenceSystem.castChain_int]
    simp [cellularIncidenceSystem]

/-- Exactness of the cellular chain complex in a positive degree, in the bases of the cells. -/
theorem exactAt_cellularChainComplex_iff (n : ℕ) :
    (cellularChainComplex C (ModuleCat.of ℤ ℤ)).ExactAt (n + 1) ↔
      ∀ x ∈ (cellularIncidenceSystem C).cycles ℤ (n + 2),
        ∃ y, (cellularIncidenceSystem C).d ℤ (n + 2) y = x := by
  have hd := cellularDifferential_comp_cellularDifferential C (ModuleCat.of ℤ ℤ) n
  have h1 : (cellularChainComplex C (ModuleCat.of ℤ ℤ)).ExactAt (n + 1) ↔
      (ShortComplex.mk _ _ hd).Exact := by
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
    refine ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (eqToIso (cellularChainComplex_X C _ (n + 2))) (eqToIso (cellularChainComplex_X C _ (n + 1)))
      (eqToIso (cellularChainComplex_X C _ n)) ?_ ?_)
    · change _ = (cellularChainComplex C (ModuleCat.of ℤ ℤ)).d (n + 1 + 1) (n + 1) ≫ _
      rw [cellularChainComplex_d]
      simp
    · change _ = (cellularChainComplex C (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫ _
      rw [cellularChainComplex_d]
      simp
  rw [h1, ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h x hx
    obtain ⟨x, rfl⟩ := (cellularChainBasis C ℤ (n + 1)).repr.surjective x
    have hx' : (cellularIncidenceSystem C).d ℤ (n + 1) _ = 0 := hx
    rw [d_cellularIncidenceSystem_repr, LinearEquiv.map_eq_zero_iff] at hx'
    obtain ⟨y, hy⟩ := h x hx'
    exact ⟨(cellularChainBasis C ℤ (n + 1 + 1)).repr y, by
      rw [d_cellularIncidenceSystem_repr]
      exact congrArg _ hy⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := h ((cellularChainBasis C ℤ (n + 1)).repr x) (by
      change (cellularIncidenceSystem C).d ℤ (n + 1) _ = 0
      rw [d_cellularIncidenceSystem_repr]
      exact (congrArg _ hx).trans (map_zero _))
    obtain ⟨y, rfl⟩ := (cellularChainBasis C ℤ (n + 1 + 1)).repr.surjective y
    rw [d_cellularIncidenceSystem_repr] at hy
    exact ⟨y, (cellularChainBasis C ℤ (n + 1)).repr.injective hy⟩

/-- **The augmented integral chain complex of a contractible CW complex is exact.** -/
theorem isExact_cellularIncidenceSystem [ContractibleSpace C] :
    (cellularIncidenceSystem C).IsExact ℤ := by
  have hε : (cellularChainComplex C (ModuleCat.of ℤ ℤ)).d 1 0 ≫
      eqToHom (cellularChainComplex_X C (ModuleCat.of ℤ ℤ) 0) ≫
        cellularAugmentation C (ModuleCat.of ℤ ℤ) = 0 := by simp
  have hiso : IsIso ((cellularChainComplex C (ModuleCat.of ℤ ℤ)).descOpcycles _ 1 (by simp) hε) := by
    rw [descOpcycles_cellularAugmentation]
    infer_instance
  obtain ⟨hex, hepi⟩ := (ChainComplex.isIso_descOpcycles_iff _ _ _).1 hiso
  intro n x hx
  match n, x, hx with
  | 0, x, _ =>
    -- the augmentation is surjective
    have hepi' : Epi (cellularAugmentation C (ModuleCat.of ℤ ℤ)) :=
      epi_of_epi (eqToHom (cellularChainComplex_X C (ModuleCat.of ℤ ℤ) 0)) _
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 hepi' (x ())
    refine ⟨(cellularChainBasis C ℤ 0).repr y, ?_⟩
    rw [d_zero_cellularIncidenceSystem_repr, hy]
    exact Finsupp.ext fun _ => Finsupp.single_eq_same
  | 1, x, hx =>
    obtain ⟨x, rfl⟩ := (cellularChainBasis C ℤ 0).repr.surjective x
    have hx' : (cellularIncidenceSystem C).d ℤ 0 _ = 0 := hx
    rw [d_zero_cellularIncidenceSystem_repr, Finsupp.single_eq_zero] at hx'
    rw [ShortComplex.moduleCat_exact_iff] at hex
    obtain ⟨y, hy⟩ := hex (eqToHom (cellularChainComplex_X C (ModuleCat.of ℤ ℤ) 0).symm x) (by
      change (eqToHom (cellularChainComplex_X C (ModuleCat.of ℤ ℤ) 0) ≫
        cellularAugmentation C (ModuleCat.of ℤ ℤ))
          (eqToHom (cellularChainComplex_X C (ModuleCat.of ℤ ℤ) 0).symm x) = 0
      rw [← ConcreteCategory.comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact hx')
    refine ⟨(cellularChainBasis C ℤ 1).repr
      (eqToHom (cellularChainComplex_X C (ModuleCat.of ℤ ℤ) 1) y), ?_⟩
    rw [d_cellularIncidenceSystem_repr]
    congr 1
    change (cellularChainComplex C (ModuleCat.of ℤ ℤ)).d (0 + 1) 0 y = _ at hy
    have hy' := congrArg (eqToHom (cellularChainComplex_X C (ModuleCat.of ℤ ℤ) 0)) hy
    rw [cellularChainComplex_d, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      eqToHom_trans, eqToHom_refl, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, ConcreteCategory.comp_apply] at hy'
    exact hy'
  | n + 2, x, hx =>
    exact (exactAt_cellularChainComplex_iff C n).1
      (exactAt_cellularChainComplex_of_contractibleSpace C (ModuleCat.of ℤ ℤ) n) x hx

variable {C}

/-- If the augmented integral chain complex of a CW complex is exact, then its integral singular
homology vanishes in positive degrees. -/
theorem isZero_singularHomology_of_isExact (h : (cellularIncidenceSystem C).IsExact ℤ) (n : ℕ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of C)) := by
  have h1 := (exactAt_cellularChainComplex_iff C n).2 (h (n + 2))
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h1
  exact h1.of_iso (cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of ℤ ℤ) (n + 1)).symm

/-- A cell `b` occurs in the boundary of the cell `a` only if the attaching map of `a` meets every
point of the open cell `b`. -/
theorem exists_map_eq_of_mem_support {n : ℕ} {a : cell C (n + 1)} {b : cell C n}
    (hb : b ∈ (cellularBoundaryColumn C ℤ n a).support) {x : X} (hx : x ∈ openCell n b) :
    ∃ y ∈ sphere (0 : Fin (n + 1) → ℝ) 1, map (n + 1) a y = x := by
  by_contra hne
  have hx' : x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
    (openCell_subset_skeletonLT n b) hx
  exact Finsupp.mem_support_iff.1 hb ((cellularBoundaryColumn_apply C ℤ n b a).trans
    (cellularIncidence_eq_zero_of_not_mem_cellFrontier C ℤ (i := b) ⟨x, hx'⟩ hx a
      fun ⟨y, hy, hyx⟩ => hne ⟨y, hy, hyx⟩))

section Maps

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {C' : Set Y} [CWComplex C']
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  (φ : ∀ n, cell C n → cell C' n)
  (hφ : ∀ n i, ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ∀ hx : map n i x ∈ C,
    (f ⟨map n i x, hx⟩).1 = map n (φ n i) x)

include hf hφ in
/-- A cellular map that carries characteristic maps to characteristic maps is compatible with the
incidence numbers. -/
theorem cellularBoundaryColumn_map (n : ℕ) (a : cell C (n + 1)) :
    cellularBoundaryColumn C' ℤ n (φ (n + 1) a) =
      Finsupp.mapDomain (φ n) (cellularBoundaryColumn C ℤ n a) := by
  have hrepr : ∀ m (x : (cellularChainGroup C (ModuleCat.of ℤ ℤ) m : ModuleCat ℤ)),
      (cellularChainBasis C' ℤ m).repr (cellularChainGroupMap C C' hf (ModuleCat.of ℤ ℤ) m x) =
        Finsupp.mapDomain (φ m) ((cellularChainBasis C ℤ m).repr x) := by
    intro m x
    have : ((cellularChainBasis C' ℤ m).repr : _ →ₗ[ℤ] _) ∘ₗ
        (cellularChainGroupMap C C' hf (ModuleCat.of ℤ ℤ) m).hom =
          Finsupp.lmapDomain ℤ ℤ (φ m) ∘ₗ ((cellularChainBasis C ℤ m).repr : _ →ₗ[ℤ] _) := by
      refine (cellularChainBasis C ℤ m).ext fun i => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        Module.Basis.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact (congrArg _ (cellularChainGroupMap_cellularChainBasis C C' hf ℤ (hφ m i))).trans
        (Module.Basis.repr_self _ _)
    exact LinearMap.congr_fun this x
  rw [cellularBoundaryColumn_def, cellularBoundaryColumn_def, ← hrepr,
    ← cellularChainGroupMap_cellularChainBasis C C' hf ℤ (hφ (n + 1) a)]
  congr 1
  exact (ConcreteCategory.congr_hom (cellularChainGroupMap_comp_cellularDifferential C C' hf
    (ModuleCat.of ℤ ℤ) n) (cellularChainBasis C ℤ (n + 1) a))

/-- The map of augmented incidence systems of a cellular map that carries characteristic maps to
characteristic maps. -/
def cellularIncidenceSystemHom :
    IncidenceSystem.Hom (cellularIncidenceSystem C) (cellularIncidenceSystem C') where
  toFun
    | 0 => id
    | n + 1 => φ n
  map_boundary
    | 0 => fun _ => (Finsupp.mapDomain_id).symm
    | n + 1 => fun a => cellularBoundaryColumn_map hf φ hφ n a

end Maps

end TopComb
