module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Algebra.Homology.AcyclicModels
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
public import TopComb.CW.SubcomplexCover
public import TopComb.Hom.CWStructure
public import TopComb.Hom.CellAcyclic
public import TopComb.Homology.ExcisiveCoupleComparison

/-!
# Cellular and singular chains of a complex of products of simplices

Let `V` and `W` be finite linearly ordered sets, `R` a ring and `K` a complex of products of
simplices with factors indexed by `V` and vertices in `W`. The chain complex `cellChainComplex R K`
of the oriented cells computes the singular homology of the space `K.pointSet`.

* `ProductComplex.cellPresentation`: the functor of cellular chains on the poset of complexes is
  free on the closed cells.
* `ProductComplex.cellToSingularNat`, `ProductComplex.cellToSingular`: a chain map from the cellular
  chains to the singular chains of the space, natural for inclusions of complexes. It sends a vertex
  to the corresponding point, and it is unique up to homotopy.
* `ProductComplex.quasiIso_cellToSingular`: it is a quasi-isomorphism.
* `ProductComplex.cellHomologyIso`: the isomorphism on homology.

The chain map comes from the method of acyclic models, as closed cells are convex. It is a
quasi-isomorphism on closed cells, as both sides are acyclic, and in general by induction on the
number of cells with the Mayer–Vietoris sequences.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory Limits TauCeti TauCeti.AcyclicModels

namespace TopComb.ProductComplex

universe u

variable {V W : Type u} [Fintype V] [LinearOrder V]

/-! ### The two functors -/

section Functors

variable [LinearOrder W] (R : Type u) [Ring R]

section

variable {R} {K L M : ProductComplex V W} {n : ℕ}

omit [LinearOrder V] [LinearOrder W] in
theorem cellInclusionLin_refl (x : K.Cell n →₀ R) : cellInclusionLin R le_rfl n x = x := by
  suffices h : cellInclusionLin R (le_refl K) n = LinearMap.id from LinearMap.congr_fun h x
  exact cellChains_ext fun η => cellInclusionLin_single _ _ _

omit [LinearOrder V] [LinearOrder W] in
theorem cellInclusionLin_trans (h : K ≤ L) (h' : L ≤ M) (x : K.Cell n →₀ R) :
    cellInclusionLin R (h.trans h') n x = cellInclusionLin R h' n (cellInclusionLin R h n x) := by
  suffices h : cellInclusionLin R (h.trans h') n =
    cellInclusionLin R h' n ∘ₗ cellInclusionLin R h n from LinearMap.congr_fun h x
  refine cellChains_ext fun η => ?_
  rw [LinearMap.comp_apply, cellInclusionLin_single, cellInclusionLin_single,
    cellInclusionLin_single]

/-- A cell of `K`, as a cell together with the inclusion of its faces in `K`. -/
def cellModel (K : ProductComplex V W) (n : ℕ) (θ : K.Cell n) :
    Σ i : {η : V → NonemptyFinset W // dim η = n},
      ((LowerSet.Iic i.1 : ProductComplex V W) ⟶ K) :=
  ⟨⟨θ.1, θ.2.2⟩, homOfLE (LowerSet.Iic_le.2 θ.2.1)⟩

omit [LinearOrder V] [LinearOrder W] in
theorem mapDomain_cellModel (f : K ⟶ L) (x : K.Cell n →₀ R) :
    Finsupp.mapDomain (cellModel L n) (cellInclusionLin R (leOfHom f) n x) =
      Finsupp.mapDomain (fun p => ⟨p.1, p.2 ≫ f⟩) (Finsupp.mapDomain (cellModel K n) x) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ x) = _
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

omit [LinearOrder V] [LinearOrder W] in
theorem sum_mapDomain_cellModel (x : K.Cell n →₀ R) :
    (Finsupp.mapDomain (cellModel K n) x).sum (fun p a => a •
      cellInclusionLin R (leOfHom p.2) n (cellChain R (LowerSet.Iic p.1.1) n p.1.1)) = x := by
  suffices h : Finsupp.linearCombination R (fun p : Σ i : {η : V → NonemptyFinset W // dim η = n},
      ((LowerSet.Iic i.1 : ProductComplex V W) ⟶ K) =>
        cellInclusionLin R (leOfHom p.2) n (cellChain R (LowerSet.Iic p.1.1) n p.1.1)) ∘ₗ
      Finsupp.lmapDomain R R (cellModel K n) = LinearMap.id from LinearMap.congr_fun h x
  refine cellChains_ext fun θ => ?_
  rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearCombination_single, one_smul,
    cellInclusionLin_cellChain _ (LowerSet.mem_Iic_iff.2 le_rfl), LinearMap.id_apply]
  exact cellChain_coe θ

end

variable (V W)

/-- The cellular chains as a functor on the poset of complexes. -/
def cellChainFunctor : ProductComplex V W ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj K := cellChainComplex R K
  map f := cellInclusion R (leOfHom f)
  map_id K := by
    ext n x
    exact cellInclusionLin_refl x
  map_comp f g := by
    ext n x
    exact cellInclusionLin_trans (leOfHom f) (leOfHom g) x

omit [Fintype V] [LinearOrder V] [LinearOrder W] in
/-- The spaces of the complexes as a functor on the poset of complexes. -/
def pointFunctor [Fintype W] : ProductComplex V W ⥤ TopCat.{u} where
  obj K := TopCat.of K.pointSet
  map f := TopCat.ofHom (ContinuousMap.inclusion (pointSet_mono (leOfHom f)))

variable {V W}

/-- The cellular chain functor is free on the closed cells. -/
def cellPresentation : MultiModelPresentation (cellChainFunctor V W R)
    fun n => {η : V → NonemptyFinset W // dim η = n} where
  model _ η := LowerSet.Iic η.1
  gen n η := (cellChain R (LowerSet.Iic η.1) n η.1 : Cell (LowerSet.Iic η.1) n →₀ R)
  coord K n := Finsupp.lmapDomain R R (cellModel K n)
  coord_map f _ x := mapDomain_cellModel f x
  sum_coord _ _ x := sum_mapDomain_cellModel x

end Functors

/-! ### The chain map -/

section ChainMap

variable [Fintype W] [LinearOrder W] (R : Type u) [Ring R]

omit [Fintype V] [LinearOrder V] [LinearOrder W] in
/-- Closed cells are contractible. -/
theorem contractibleSpace_pointSet_Iic (η : V → NonemptyFinset W) :
    ContractibleSpace (pointSet (LowerSet.Iic η)) := by
  rw [pointSet_Iic]
  exact (convex_cellSet η).contractibleSpace (cellSet_nonempty η)

/-- Singular chains are acyclic on the closed cells. -/
theorem isAcyclicOnMulti_singular : IsAcyclicOnMulti (pointFunctor V W ⋙ singularChains R)
    (cellPresentation (V := V) (W := W) R).model
    fun K => singularAugment R (TopCat.of K.pointSet) where
  exists_d_eq_of_d_eq_zero _ η q z hz := by
    have : ContractibleSpace (TopCat.of (pointSet (LowerSet.Iic η.1))) :=
      contractibleSpace_pointSet_Iic η.1
    exact singularChains_exists_d_eq_of_d_eq_zero (TopCat.of (pointSet (LowerSet.Iic η.1))) q z hz
  exists_d_eq_of_augment_eq_zero _ η z hz := by
    have : ContractibleSpace (TopCat.of (pointSet (LowerSet.Iic η.1))) :=
      contractibleSpace_pointSet_Iic η.1
    exact singularChains_exists_d_eq_of_augment_eq_zero
      (TopCat.of (pointSet (LowerSet.Iic η.1))) z hz

omit [Fintype V] [LinearOrder V] [LinearOrder W] in
/-- The barycenter of a cell, a point of its closed cell. -/
def barycenter (η : V → NonemptyFinset W) : pointSet (LowerSet.Iic η) :=
  ⟨fun v => NonemptyFinset.uniform (η v), by
    rw [pointSet_Iic]
    exact openCellSet_subset_cellSet _ (uniform_mem_openCellSet η)⟩

/-- The map on vertices given by the barycenters preserves the augmentation. -/
theorem augment_extend_barycenter (K : ProductComplex V W)
    (x : ((cellChainFunctor V W R).obj K).X 0) :
    singularAugment R (TopCat.of K.pointSet)
      ((cellPresentation R).extend (G := pointFunctor V W ⋙ singularChains R)
        (fun η => pointChain R (X := TopCat.of (pointSet (LowerSet.Iic η.1))) (barycenter η.1))
        K x) = cellAugmentation R K x :=
  (cellPresentation R).augment_extend (G := pointFunctor V W ⋙ singularChains R)
    (εF := fun K => cellAugmentation R K) (εG := fun K => singularAugment R (TopCat.of K.pointSet))
    (fun f x => cellAugmentation_cellInclusionLin (leOfHom f) x)
    (fun f x => singularAugment_map ((pointFunctor V W).map f) x) _ (fun η =>
      (singularAugment_simplexChain _ _ _).trans
        (cellAugmentation_cellChain (LowerSet.mem_Iic_iff.2 le_rfl) η.2).symm) K x

variable (V W) in
/-- The chain map from the cellular to the singular chains, as a natural transformation. On a vertex
it is the corresponding point. -/
def cellToSingularNat : cellChainFunctor V W R ⟶ pointFunctor V W ⋙ singularChains R :=
  (cellPresentation R).chainMap (εF := fun K => cellAugmentation R K)
    (isAcyclicOnMulti_singular R)
    (fun K x => by
      change cellAugmentation R K (((cellChainComplex R K).d 1 0).hom x) = 0
      rw [cellChainComplex_d]
      exact cellAugmentation_cellBoundary x)
    (fun η => pointChain R (X := TopCat.of (pointSet (LowerSet.Iic η.1))) (barycenter η.1))
    (augment_extend_barycenter R)

/-- **The comparison map** from the cellular to the singular chains of the space of `K`. -/
def cellToSingular (K : ProductComplex V W) :
    cellChainComplex R K ⟶ (singularChains R).obj (TopCat.of K.pointSet) :=
  (cellToSingularNat V W R).app K

/-- The comparison map is natural for inclusions of complexes. -/
theorem cellInclusion_comp_cellToSingular {K L : ProductComplex V W} (h : K ≤ L) :
    cellInclusion R h ≫ cellToSingular R L = cellToSingular R K ≫
      (singularChains R).map (TopCat.ofHom (ContinuousMap.inclusion (pointSet_mono h))) :=
  (cellToSingularNat V W R).naturality (homOfLE h)

/-- The comparison map preserves the augmentation. -/
theorem singularAugment_cellToSingular (K : ProductComplex V W) (x : K.Cell 0 →₀ R) :
    singularAugment R (TopCat.of K.pointSet) ((cellToSingular R K).f 0 x) =
      cellAugmentation R K x :=
  (congrArg (singularAugment R (TopCat.of K.pointSet))
    ((cellPresentation R).chainMap_app_f_zero_apply _ _ _ _ K x)).trans
    (augment_extend_barycenter R K x)

private theorem extend_eq_of_coord_eq_single {C : Type*} [Category* C]
    {F G : C ⥤ ChainComplex (ModuleCat.{u} R) ℕ} {ι : ℕ → Type*} (B : MultiModelPresentation F ι)
    {m n : ℕ} (t : ∀ i : ι n, (G.obj (B.model n i)).X m) {X : C} {x : (F.obj X).X n}
    {p : Σ i : ι n, (B.model n i ⟶ X)} (h : B.coord X n x = Finsupp.single p 1) :
    B.extend t X x = (G.map p.2).f m (t p.1) := by
  simp [MultiModelPresentation.extend_apply, h]

/-- The comparison map sends a vertex to the corresponding point. -/
theorem cellToSingular_f_zero_single {K : ProductComplex V W} (θ : K.Cell 0) :
    (cellToSingular R K).f 0 (Finsupp.single θ 1 : K.Cell 0 →₀ R) =
      pointChain R (X := TopCat.of K.pointSet)
        (ContinuousMap.inclusion (pointSet_mono (LowerSet.Iic_le.2 θ.2.1)) (barycenter θ.1)) := by
  refine ((cellPresentation R).chainMap_app_f_zero_apply _ _ _ _ K _).trans
    ((extend_eq_of_coord_eq_single R (cellPresentation R) _ (p := cellModel K 0 θ)
      Finsupp.mapDomain_single).trans ?_)
  exact singularChains_map_f_simplexChain _ _ _

/-- **Uniqueness of the comparison map**: a natural chain map from the cellular to the singular
chains that preserves the augmentation is homotopic to `cellToSingular`. -/
def cellToSingularHomotopy (f : cellChainFunctor V W R ⟶ pointFunctor V W ⋙ singularChains R)
    (hf : ∀ (K : ProductComplex V W) (x : K.Cell 0 →₀ R),
      singularAugment R (TopCat.of K.pointSet) ((f.app K).f 0 x) = cellAugmentation R K x)
    (K : ProductComplex V W) : Homotopy (f.app K) (cellToSingular R K) :=
  (cellPresentation R).homotopy (isAcyclicOnMulti_singular R) f (cellToSingularNat V W R)
    (fun K x => (hf K x).trans (singularAugment_cellToSingular R K x).symm) K

end ChainMap

/-! ### Quasi-isomorphism on closed cells -/

section ClosedCell

variable [LinearOrder W] (R : Type u) [Ring R]

/-- The augmentation of the cellular chains, as a chain map to the complex `R` in degree `0`. -/
def cellAugmentationHom (K : ProductComplex V W) :
    cellChainComplex R K ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R) :=
  ((cellChainComplex R K).toSingle₀Equiv _).symm ⟨ModuleCat.ofHom (cellAugmentation R K), by
    rw [cellChainComplex_d]
    ext1
    exact LinearMap.ext fun x => cellAugmentation_cellBoundary x⟩

theorem cellAugmentationHom_f_zero (K : ProductComplex V W) :
    (cellAugmentationHom R K).f 0 = ModuleCat.ofHom (cellAugmentation R K) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The augmented cellular chain complex of a closed cell is exact. -/
theorem quasiIso_cellAugmentationHom (η : V → NonemptyFinset W) :
    QuasiIso (cellAugmentationHom R (LowerSet.Iic η)) where
  quasiIsoAt m := by
    cases m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ (by simp; rfl) rfl rfl]
      have hε : (cellChainComplex R (LowerSet.Iic η)).d 1 0 ≫
          ModuleCat.ofHom (cellAugmentation R (LowerSet.Iic η)) = 0 := by
        rw [cellChainComplex_d]
        ext1
        exact LinearMap.ext fun x => cellAugmentation_cellBoundary x
      have hex : (ShortComplex.mk _ _ hε).Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro z hz
        obtain ⟨y, hy⟩ := exists_cellBoundary_eq_of_cellAugmentation_eq_zero η z hz
        refine ⟨y, ?_⟩
        exact (cellChainComplex_d_apply y).trans hy
      refine ⟨(ShortComplex.exact_iff_of_iso ?_).1 hex, ?_⟩
      · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).symm (by simp)
          (by
            simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂, Iso.refl_hom,
              cellAugmentationHom_f_zero, ChainComplex.single₀ObjXSelf]
            exact (Category.comp_id _).symm)
      · rw [HomologicalComplex.shortComplexFunctor'_map_τ₂, cellAugmentationHom_f_zero]
        refine (ModuleCat.epi_iff_surjective _).2 fun (a : R) => ?_
        choose m hm using fun v => (η v).2
        have h : (fun v => ⟨{m v}, singleton_nonempty _⟩ : V → NonemptyFinset W) ∈
            (LowerSet.Iic η : ProductComplex V W) :=
          LowerSet.mem_Iic_iff.2 fun v => singleton_subset_iff.2 (hm v)
        exact ⟨(Finsupp.single ⟨_, h, by simp [dim]⟩ a : Cell (LowerSet.Iic η) 0 →₀ R),
          cellAugmentation_single R (LowerSet.Iic η) _ a⟩
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro z hz
      obtain ⟨y, hy⟩ := exists_cellBoundary_eq_of_cellBoundary_eq_zero η m z
        ((cellChainComplex_d_apply z).symm.trans hz)
      exact ⟨y, (cellChainComplex_d_apply y).trans hy⟩

variable [Fintype W]

theorem cellToSingular_comp_augmentation (K : ProductComplex V W) :
    cellToSingular R K ≫ singularChainsAugmentation R (TopCat.of K.pointSet) =
      cellAugmentationHom R K := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, singularChainsAugmentation_f_zero, cellAugmentationHom_f_zero]
  ext1
  exact LinearMap.ext fun x => singularAugment_cellToSingular R K x

theorem quasiIso_cellToSingular_Iic (η : V → NonemptyFinset W) :
    QuasiIso (cellToSingular R (LowerSet.Iic η)) := by
  have : ContractibleSpace (TopCat.of (pointSet (LowerSet.Iic η))) :=
    contractibleSpace_pointSet_Iic η
  have h : QuasiIso (cellToSingular R (LowerSet.Iic η) ≫
      singularChainsAugmentation R (TopCat.of (pointSet (LowerSet.Iic η)))) := by
    rw [cellToSingular_comp_augmentation]
    exact quasiIso_cellAugmentationHom R η
  exact quasiIso_of_comp_right _ (singularChainsAugmentation R _)

end ClosedCell

/-! ### The Mayer–Vietoris square of cellular chains -/

section Pushout

variable [LinearOrder W] (R : Type u) [Ring R] {A B : ProductComplex V W}

section

variable {R} {T : Type*} [AddCommGroup T] [Module R T] {n : ℕ}
  (f : (A.Cell n →₀ R) →ₗ[R] T) (g : (B.Cell n →₀ R) →ₗ[R] T)

/-- The linear map on the chains of a union given by linear maps on the chains of the two parts. -/
def supDesc : ((A ⊔ B).Cell n →₀ R) →ₗ[R] T :=
  open scoped Classical in Finsupp.linearCombination R fun θ =>
    if h : θ.1 ∈ A then f (Finsupp.single ⟨θ.1, h, θ.2.2⟩ 1) else
      g (Finsupp.single ⟨θ.1, (LowerSet.mem_sup_iff.1 θ.2.1).resolve_left h, θ.2.2⟩ 1)

omit [LinearOrder V] [LinearOrder W] in
theorem supDesc_left (x : A.Cell n →₀ R) :
    supDesc f g (cellInclusionLin R le_sup_left n x) = f x := by
  suffices h : supDesc f g ∘ₗ cellInclusionLin R le_sup_left n = f from LinearMap.congr_fun h x
  refine cellChains_ext fun θ => ?_
  rw [LinearMap.comp_apply, cellInclusionLin_single, supDesc, Finsupp.linearCombination_single,
    one_smul, dite_eq_left θ.2.1]

variable {f g} (hfg : ∀ x : (A ⊓ B).Cell n →₀ R,
  f (cellInclusionLin R inf_le_left n x) = g (cellInclusionLin R inf_le_right n x))

include hfg in
omit [LinearOrder V] [LinearOrder W] in
theorem supDesc_right (x : B.Cell n →₀ R) :
    supDesc f g (cellInclusionLin R le_sup_right n x) = g x := by
  suffices h : supDesc f g ∘ₗ cellInclusionLin R le_sup_right n = g from LinearMap.congr_fun h x
  refine cellChains_ext fun θ => ?_
  rw [LinearMap.comp_apply, cellInclusionLin_single, supDesc, Finsupp.linearCombination_single,
    one_smul]
  split_ifs with h
  · have := hfg (Finsupp.single ⟨θ.1, ⟨h, θ.2.1⟩, θ.2.2⟩ 1)
    rwa [cellInclusionLin_single, cellInclusionLin_single] at this
  · rfl

omit [LinearOrder V] [LinearOrder W] in
/-- Linear maps on the chains of a union agree if they agree on the two parts. -/
theorem sup_ext {f g : ((A ⊔ B).Cell n →₀ R) →ₗ[R] T}
    (h₁ : ∀ x : A.Cell n →₀ R, f (cellInclusionLin R le_sup_left n x) =
      g (cellInclusionLin R le_sup_left n x))
    (h₂ : ∀ x : B.Cell n →₀ R, f (cellInclusionLin R le_sup_right n x) =
      g (cellInclusionLin R le_sup_right n x)) : f = g := by
  refine cellChains_ext fun θ => ?_
  rcases LowerSet.mem_sup_iff.1 θ.2.1 with h | h
  · have := h₁ (Finsupp.single ⟨θ.1, h, θ.2.2⟩ 1)
    rwa [cellInclusionLin_single] at this
  · have := h₂ (Finsupp.single ⟨θ.1, h, θ.2.2⟩ 1)
    rwa [cellInclusionLin_single] at this

end

variable (A B) in
/-- The cellular chains of an intersection, of the two complexes, and of their union form a pushout
square. -/
theorem isPushout_cellInclusion :
    IsPushout (cellInclusion R (inf_le_left : A ⊓ B ≤ A)) (cellInclusion R inf_le_right)
      (cellInclusion R (le_sup_left : A ≤ A ⊔ B)) (cellInclusion R le_sup_right) where
  w := by
    ext n x
    exact (cellInclusionLin_trans inf_le_left le_sup_left x).symm.trans
      (cellInclusionLin_trans inf_le_right le_sup_right x)
  isColimit' := by
    have hw : ∀ (s : PushoutCocone (cellInclusion R (inf_le_left : A ⊓ B ≤ A))
        (cellInclusion R inf_le_right)) (n : ℕ) (x : (A ⊓ B).Cell n →₀ R),
        (s.inl.f n).hom (cellInclusionLin R inf_le_left n x) =
          (s.inr.f n).hom (cellInclusionLin R inf_le_right n x) := fun s n x =>
      congrArg (fun φ => (φ.f n).hom x) s.condition
    refine ⟨PushoutCocone.isColimitAux _ (fun s =>
      { f := fun n => ModuleCat.ofHom (supDesc (s.inl.f n).hom (s.inr.f n).hom)
        comm' := ?_ }) ?_ ?_ ?_⟩
    · rintro _ n rfl
      ext1
      refine sup_ext (fun x => ?_) fun x => ?_
      · have h : (s.pt.d (n + 1) n).hom ((s.inl.f (n + 1)).hom x) =
            (s.inl.f n).hom ((cellChainComplex R A).d (n + 1) n x) :=
          congrArg (fun φ => φ.hom x) (s.inl.comm (n + 1) n)
        refine (congrArg (s.pt.d (n + 1) n).hom (supDesc_left _ _ x)).trans (h.trans ?_)
        refine ((congrArg (supDesc _ _) ((cellChainComplex_d_apply _).trans
          (cellInclusionLin_cellBoundary _ x))).trans ((supDesc_left _ _ _).trans ?_)).symm
        exact congrArg (s.inl.f n).hom (cellChainComplex_d_apply x).symm
      · have h : (s.pt.d (n + 1) n).hom ((s.inr.f (n + 1)).hom x) =
            (s.inr.f n).hom ((cellChainComplex R B).d (n + 1) n x) :=
          congrArg (fun φ => φ.hom x) (s.inr.comm (n + 1) n)
        refine (congrArg (s.pt.d (n + 1) n).hom (supDesc_right (hw s _) x)).trans (h.trans ?_)
        refine ((congrArg (supDesc _ _) ((cellChainComplex_d_apply _).trans
          (cellInclusionLin_cellBoundary _ x))).trans ((supDesc_right (hw s _) _).trans ?_)).symm
        exact congrArg (s.inr.f n).hom (cellChainComplex_d_apply x).symm
    · intro s
      ext n x
      exact supDesc_left _ _ x
    · intro s
      ext n x
      exact supDesc_right (hw s n) x
    · intro s m h
      ext n : 1
      ext1
      refine sup_ext (fun x => ?_) fun x => ?_
      · exact (congrArg (fun φ => (φ.f n).hom x) (h WalkingSpan.left)).trans
          (supDesc_left _ _ x).symm
      · exact (congrArg (fun φ => (φ.f n).hom x) (h WalkingSpan.right)).trans
          (supDesc_right (hw s n) x).symm

theorem mono_cellInclusion (h : A ≤ B) : Mono (cellInclusion R h) := by
  have : ∀ n, Mono ((cellInclusion R h).f n) := fun n =>
    (ModuleCat.mono_iff_injective _).2 (cellInclusionLin_injective h n)
  exact HomologicalComplex.mono_of_mono_f _ this

end Pushout

/-! ### The quasi-isomorphism -/

section QuasiIso

variable [Fintype W] [LinearOrder W] (R : Type u) [Ring R]

omit [LinearOrder V] [LinearOrder W] in
/-- Two complexes form an excisive couple in the space of their union. -/
theorem isExcisiveCouple_pointSet (A B : ProductComplex V W) :
    IsExcisiveCouple (ModuleCat.of R R) (X := TopCat.of (pointSet (A ⊔ B)))
      (Subtype.val ⁻¹' A.pointSet) (Subtype.val ⁻¹' B.pointSet) := by
  suffices h : ∀ S : Set (V → W → ℝ), S = ((toSubcomplex (le_sup_left : A ≤ A ⊔ B) ⊔
      toSubcomplex (le_sup_right : B ≤ A ⊔ B) :
        Topology.RelCWComplex.Subcomplex (pointSet (A ⊔ B))) : Set (V → W → ℝ)) →
      IsExcisiveCouple (ModuleCat.of R R) (X := TopCat.of S) (Subtype.val ⁻¹' A.pointSet)
        (Subtype.val ⁻¹' B.pointSet) from
    h _ (pointSet_sup.trans (Topology.RelCWComplex.Subcomplex.coe_sup
      (toSubcomplex (le_sup_left : A ≤ A ⊔ B)) (toSubcomplex (le_sup_right : B ≤ A ⊔ B))).symm)
  rintro _ rfl
  exact isExcisiveCouple_sup (ModuleCat.of R R) (toSubcomplex (le_sup_left : A ≤ A ⊔ B))
    (toSubcomplex (le_sup_right : B ≤ A ⊔ B))

/-- A subset of a space, as a subset of a larger subset. -/
private def restrictHomeomorph {E : Type u} [TopologicalSpace E] {S Y : Set E} (T : Set Y)
    (hT : ∀ y : Y, y ∈ T ↔ y.1 ∈ S) (h : S ⊆ Y) : S ≃ₜ T where
  toFun x := ⟨⟨x.1, h x.2⟩, (hT _).2 x.2⟩
  invFun y := ⟨y.1.1, (hT _).1 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem quasiIso_comp_homeomorph {F : ChainComplex (ModuleCat.{u} R) ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : F ⟶ (singularChains R).obj (TopCat.of X))
    (e : X ≃ₜ Y) (h : QuasiIso φ) :
    QuasiIso (φ ≫ (singularChains R).map (TopCat.ofHom (e : C(X, Y)))) := by
  have : IsIso (TopCat.ofHom (e : C(X, Y))) := 
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).isIso_hom
  infer_instance

private theorem quasiIso_of_isPushout_singularChains {X : TopCat.{u}} {A B : Set X}
    (h : IsExcisiveCouple (ModuleCat.of R R) A B)
    {F₀ F₁ F₂ F₃ : ChainComplex (ModuleCat.{u} R) ℕ} {a : F₀ ⟶ F₁} {b : F₀ ⟶ F₂} {c : F₁ ⟶ F₃}
    {d : F₂ ⟶ F₃} (sq : IsPushout a b c d) [Mono a]
    {φ₀ : F₀ ⟶ (singularChains R).obj (TopCat.of ↥(A ∩ B))}
    {φ₁ : F₁ ⟶ (singularChains R).obj (TopCat.of A)}
    {φ₂ : F₂ ⟶ (singularChains R).obj (TopCat.of B)} {φ₃ : F₃ ⟶ (singularChains R).obj X}
    (ha : a ≫ φ₁ = φ₀ ≫ (singularChains R).map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
    (hb : b ≫ φ₂ = φ₀ ≫ (singularChains R).map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A)))))
    (hc : c ≫ φ₃ = φ₁ ≫ (singularChains R).map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
    (hd : d ≫ φ₃ = φ₂ ≫ (singularChains R).map (TopCat.ofHom (ContinuousMap.subtypeVal B)))
    (h₀ : QuasiIso φ₀) (h₁ : QuasiIso φ₁) (h₂ : QuasiIso φ₂) : QuasiIso φ₃ :=
  h.quasiIso_of_isPushout sq ha hb hc hd h₀ h₁ h₂

/-- The Mayer–Vietoris step: if the comparison map is a quasi-isomorphism for two complexes and
their intersection, then also for the union. -/
theorem quasiIso_cellToSingular_sup {A B : ProductComplex V W}
    (h₁ : QuasiIso (cellToSingular R A)) (h₂ : QuasiIso (cellToSingular R B))
    (h₀ : QuasiIso (cellToSingular R (A ⊓ B))) : QuasiIso (cellToSingular R (A ⊔ B)) := by
  have := mono_cellInclusion R (inf_le_left : A ⊓ B ≤ A)
  have key : ∀ {K L : ProductComplex V W} (h : K ≤ L) {X Y : TopCat.{u}}
      (i : TopCat.of K.pointSet ⟶ X) (j : TopCat.of L.pointSet ⟶ Y) (f : X ⟶ Y),
      TopCat.ofHom (ContinuousMap.inclusion (pointSet_mono h)) ≫ j = i ≫ f →
      cellInclusion R h ≫ cellToSingular R L ≫ (singularChains R).map j =
        (cellToSingular R K ≫ (singularChains R).map i) ≫ (singularChains R).map f := by
    intro K L h X Y i j f hij
    rw [← Category.assoc, cellInclusion_comp_cellToSingular, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hij]
  let T₁ : Set (pointSet (A ⊔ B)) := Subtype.val ⁻¹' A.pointSet
  let T₂ : Set (pointSet (A ⊔ B)) := Subtype.val ⁻¹' B.pointSet
  let e₁ := restrictHomeomorph (S := A.pointSet) T₁ (fun _ => Iff.rfl) (pointSet_mono le_sup_left)
  let e₂ := restrictHomeomorph (S := B.pointSet) T₂ (fun _ => Iff.rfl) (pointSet_mono le_sup_right)
  let e₀ := restrictHomeomorph (S := (A ⊓ B).pointSet) (T₁ ∩ T₂)
    (fun _ => by rw [pointSet_inf]; rfl) (pointSet_mono (inf_le_left.trans le_sup_left))
  have hc := key (le_sup_left : A ≤ A ⊔ B) (TopCat.ofHom (e₁ : C(_, _))) (𝟙 _)
    (TopCat.ofHom (ContinuousMap.subtypeVal T₁)) rfl
  have hd := key (le_sup_right : B ≤ A ⊔ B) (TopCat.ofHom (e₂ : C(_, _))) (𝟙 _)
    (TopCat.ofHom (ContinuousMap.subtypeVal T₂)) rfl
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hc hd
  have ha := key (inf_le_left : A ⊓ B ≤ A) (TopCat.ofHom (e₀ : C(_, _)))
    (TopCat.ofHom (e₁ : C(_, _)))
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := T₁) (t := T₂)))) rfl
  have hb := key (inf_le_right : A ⊓ B ≤ B) (TopCat.ofHom (e₀ : C(_, _)))
    (TopCat.ofHom (e₂ : C(_, _)))
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := T₁) (t := T₂)))) rfl
  exact quasiIso_of_isPushout_singularChains R (isExcisiveCouple_pointSet R A B)
    (isPushout_cellInclusion R A B) ha hb hc hd (quasiIso_comp_homeomorph R _ e₀ h₀)
    (quasiIso_comp_homeomorph R _ e₁ h₁) (quasiIso_comp_homeomorph R _ e₂ h₂)

/-- **The cellular chains compute the singular homology of the space**: the comparison map is a
quasi-isomorphism. -/
theorem quasiIso_cellToSingular (K : ProductComplex V W) : QuasiIso (cellToSingular R K) := by
  classical
  induction hn : Nat.card K using Nat.strong_induction_on generalizing K with
  | _ N ih =>
  subst hn
  have hlt : ∀ {L : ProductComplex V W}, L < K → Nat.card L < Nat.card K := fun h =>
    Set.ncard_lt_ncard h (Set.toFinite _)
  by_cases hK : (K : Set (V → NonemptyFinset W)).Nonempty
  · obtain ⟨η, hη⟩ := (Set.toFinite (K : Set (V → NonemptyFinset W))).exists_maximal hK
    let L : ProductComplex V W := ⟨{θ | θ ∈ K ∧ θ ≠ η}, fun θ θ' h hθ =>
      ⟨K.lower h hθ.1, fun h' => hθ.2 (le_antisymm (hη.2 hθ.1 (h'.ge.trans h)) (h'.ge.trans h))⟩⟩
    have hLK : L < K := lt_of_le_of_ne (fun _ h => h.1) fun h =>
      (show η ∈ L from h ▸ hη.1).2 rfl
    have hsup : L ⊔ LowerSet.Iic η = K := by
      refine le_antisymm (sup_le hLK.le (LowerSet.Iic_le.2 hη.1)) fun θ hθ => ?_
      by_cases h : θ = η
      · exact LowerSet.mem_sup_iff.2 (Or.inr (LowerSet.mem_Iic_iff.2 h.le))
      · exact LowerSet.mem_sup_iff.2 (Or.inl ⟨hθ, h⟩)
    rw [← hsup]
    exact quasiIso_cellToSingular_sup R (ih _ (hlt hLK) L rfl) (quasiIso_cellToSingular_Iic R η)
      (ih _ (hlt (inf_le_left.trans_lt hLK)) _ rfl)
  · have : IsEmpty K := ⟨fun θ => hK ⟨θ.1, θ.2⟩⟩
    have hK' : IsEmpty (TopCat.of K.pointSet) := ⟨fun x => by
      obtain ⟨η, hη, -⟩ := mem_pointSet_iff_exists_cellSet.1 x.2
      exact this.false ⟨η, hη⟩⟩
    have h₁ : IsZero (cellChainComplex R K) := by
      rw [IsZero.iff_id_eq_zero]
      ext n : 2
      exact cellChains_ext fun θ => (this.false ⟨θ.1, θ.2.1⟩).elim
    have h₂ : IsZero ((singularChains R).obj (TopCat.of K.pointSet)) := by
      rw [IsZero.iff_id_eq_zero]
      ext n : 2
      exact singularChains_linearMap_ext fun σ =>
        (hK'.false (TopCat.toSSetObjEquiv _ _ σ default)).elim
    have : IsIso (cellToSingular R K) := ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
    infer_instance

/-- **The homology of the cellular chains is the singular homology of the space.** -/
def cellHomologyIso (K : ProductComplex V W) (n : ℕ) :
    (cellChainComplex R K).homology n ≅
      ((singularChains R).obj (TopCat.of K.pointSet)).homology n :=
  have := quasiIso_cellToSingular R K
  isoOfQuasiIsoAt (cellToSingular R K) n

@[simp] theorem cellHomologyIso_hom (K : ProductComplex V W) (n : ℕ) :
    (cellHomologyIso R K n).hom = HomologicalComplex.homologyMap (cellToSingular R K) n := rfl

end QuasiIso

end TopComb.ProductComplex
