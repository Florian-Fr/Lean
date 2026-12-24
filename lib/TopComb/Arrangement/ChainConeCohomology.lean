module

public import TopComb.Arrangement.AugmentedCells
public import TopComb.Arrangement.ChainCone
public import TopComb.Cech.CircleProduct
public import TopComb.EquivariantRetracts.FiniteComplex
public import TopComb.EulerCharacteristic.SingularComparison
public import TopComb.GCW.LefschetzCompact.FixedPointSum
public import TopComb.GCW.SimplicialAction
public import TopComb.Shelling.Cohomology
public import TopComb.Trisp.OfComplex

/-!
# The cohomology with compact supports of the open cone over an order complex

Let `P` be a finite partially ordered set and `C(P)` the open cone over its order complex
(`TopComb.chainCone`). Its integral cohomology with compact supports is the reduced cohomology of
the order complex, with the degree shifted by one: `Ȟⁱ_c(C(P); ℤ) ≅ H̃^{i-1}(Δ(P); ℤ)` for all
`i ≥ 0` (`TopComb.nonempty_chainConeCohomologyEquiv`). For `P = ∅` the cone is a point, and the
right-hand side is `ℤ` for `i = 0`.

* `TopComb.isENR_realization_of_finite`: the realization of a finite simplicial complex is a
  Euclidean neighborhood retract.
* `TopComb.linkCohomologyEquiv`: the Čech cohomology of the base of the cone is the cohomology of
  the cellular cochains of the nerve of `P`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology AbstractSimplicialComplex Opposite SSet
open TauCeti.AbstractSimplicialComplex
open scoped OnePoint Simplicial

namespace TopComb

section Retract

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- **Finite simplicial complexes are Euclidean neighborhood retracts.** -/
theorem isENR_realization_of_finite {V : Type} [Finite V] (K : AbstractSimplicialComplex V) :
    IsENR K.Realization := by
  let G := Equiv.Perm (Fin 0)
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ : MulAction G V :=
    { smul := fun _ v => v, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : K.IsSimplicialAction G := ⟨fun g s hs => by
    convert hs using 1
    exact Finset.map_refl⟩
  have hfin : K.faces.Finite := Set.toFinite _
  have : CompactSpace K.Realization := K.compactSpace_realization_of_finite_faces hfin
  obtain ⟨L⟩ := nonempty_gCWComplex_realization K G fun _ _ _ _ _ _ => rfl
  have := K.continuousConstSMul_realization G
  have : ContinuousSMul G K.Realization :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  have : Finite L.Cells := by
    obtain ⟨I, hI⟩ := L.exists_finset_of_isCompact isCompact_univ subset_rfl
    refine Finite.of_surjective (fun i : I => (i.1 : L.Cells)) fun p => ?_
    obtain ⟨x, hx⟩ := p.openCell_nonempty
    rcases hI (mem_univ x) with h | h
    · exact absurd (L.skeletonLT_zero.symm.subset h)
        (disjoint_left.1 (L.disjoint_openCell_skeletonLT (Nat.zero_le p.1) p.2) hx)
    · obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 h
      exact ⟨⟨i, hi⟩, RelGCWComplex.Cells.eq_of_mem hx' hx⟩
  exact (L.isGENR_of_finite (isFiniteDimRealLieGroup_of_finite_discrete G)).isENR

end Retract

section Link

variable (P : Type) [PartialOrder P] [Fintype P]

/-- **The cohomology of the base of the cone**: the Čech cohomology of the space of the functions
`s ≥ 0` on `P` of sum `1` whose support is a chain is the cohomology of the cellular cochains of the
nerve of `P`. -/
def linkCohomologyEquiv (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) :
    Cech.cohomology PUnit.{1} ↥(coneLink P) ∅ (ModuleCat.of R M) n ≃ₗ[R]
      (cellCochains R M (nerve P) ⊥).homology n :=
  have := ((isENR_realization_of_finite (orderComplex P)).of_homeomorph
    (realizationHomeomorphConeLink P)).isIso_cechToSingular R (ModuleCat.of R M) n
  (asIso (Cech.cechToSingular (TopCat.of ↥(coneLink P)) R (ModuleCat.of R M) n)).toLinearEquiv ≪≫ₗ
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R M) n).mapIso
      (TopCat.isoOfHomeo ((posetNerveRealizationHomeomorph P).trans
        (realizationHomeomorphConeLink P))).op).toLinearEquiv ≪≫ₗ
    (cellCochainsHomologySingularEquiv R M (nerve P) n).symm

end Link

section Pair

variable {P : Type} [PartialOrder P] [Fintype P] {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- The compact cone has the cohomology of a point. -/
def coneBallEquiv (n : ℕ) : Cech.cohomology PUnit.{1} PUnit.{1} ∅ M n ≃ₗ[R]
    Cech.cohomology PUnit.{1} (coneBall P) ∅ M n :=
  (Cech.cohomologyIsoOfHomotopyEquiv .rel M n
    (ContractibleSpace.hequiv_unit (coneBall P)).some).toLinearEquiv

/-- The cohomology of the ball of the chain cone vanishes in positive degrees. -/
theorem subsingleton_cohomology_coneBall (n : ℕ) :
    Subsingleton (Cech.cohomology PUnit.{1} (coneBall P) ∅ M (n + 1)) :=
  have := ModuleCat.subsingleton_of_isZero (Cech.isZero_cohomology_point.{0} M n)
  (coneBallEquiv M (n + 1)).symm.injective.subsingleton

/-- In positive degrees the cohomology of the base of the cone is the cohomology of the pair in the
next degree. -/
def conePairEquiv (n : ℕ) : Cech.cohomology PUnit.{1} ↥(coneLink P) ∅ M (n + 1) ≃ₗ[R]
    Cech.cohomology PUnit.{1} (coneBall P) (coneLink P) M (n + 2) :=
  LinearEquiv.ofBijective (Cech.closedConnecting (coneLink P) M (n + 1) isClosed_coneLink).hom (by
    have h₁ := subsingleton_cohomology_coneBall (P := P) M n
    have h₂ := subsingleton_cohomology_coneBall (P := P) M (n + 1)
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨y, rfl⟩ := (Cech.exact_closedPair₂ (coneLink P) M (n + 1) isClosed_coneLink x).1 hx
      rw [Subsingleton.elim y 0, map_zero]
    · exact (Cech.exact_closedPair₃ (coneLink P) M (n + 1) isClosed_coneLink y).1
        (Subsingleton.elim _ _))

/-- The restriction from the compact cone over a nonempty order complex to its base has a left
inverse up to an isomorphism in degree zero. -/
theorem exists_leftInverse_restriction [h : Nonempty P] :
    ∃ l : Cech.cohomology PUnit.{1} ↥(coneLink P) ∅ M 0 →ₗ[R]
      Cech.cohomology PUnit.{1} (coneBall P) ∅ M 0,
      l ∘ₗ (Cech.cohomologyRestriction (coneLink P) M 0).hom = LinearMap.id := by
  classical
  obtain ⟨a⟩ := h
  have hs : Pi.single a (1 : ℝ) ∈ chainCone P := by
    refine ⟨fun b => ?_, fun b c hb hc => ?_⟩
    · by_cases h : b = a
      · subst h
        simp
      · simp [h]
    · have hb' : b = a := by
        by_contra h
        simp [h] at hb
      have hc' : c = a := by
        by_contra h
        simp [h] at hc
      exact Or.inl (hb'.trans hc'.symm).le
  have hsum : ∑ b, Pi.single a (1 : ℝ) b = 1 := by simp
  let p : coneLink P := ⟨⟨Pi.single a 1, hs, hsum.le⟩, hsum⟩
  let g : C(PUnit.{1}, coneBall P) := ContinuousMap.const _ p.1
  have hg : IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel M 0 g.continuous (fun _ _ => rfl)
      (empty_subset (g ⁻¹' (∅ : Set (coneBall P))))) := by
    let e : ContinuousMap.HomotopyEquiv PUnit.{1} (coneBall P) :=
      { toFun := g
        invFun := ContinuousMap.const _ PUnit.unit
        left_inv := by
          have : (ContinuousMap.const (coneBall P) PUnit.unit).comp g = ContinuousMap.id _ :=
            ContinuousMap.ext fun _ => rfl
          rw [this]
        right_inv := by
          obtain ⟨c, hc⟩ := id_nullhomotopic (coneBall P)
          exact (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined p.1 c)).trans
            hc.symm }
    have := (Cech.cohomologyIsoOfHomotopyEquiv .rel M 0 e).isIso_hom
    rwa [Cech.cohomologyIsoOfHomotopyEquiv_hom] at this
  let q : PUnit.{1} → coneLink P := fun _ => p
  refine ⟨(inv (Cech.cohomologyMap (G := PUnit.{1}) .rel M 0 g.continuous (fun _ _ => rfl)
      (empty_subset (g ⁻¹' (∅ : Set (coneBall P)))))).hom ∘ₗ
    (Cech.cohomologyMap (G := PUnit.{1}) .rel M 0 (f := q) continuous_const (fun _ _ => rfl)
      (empty_subset _)).hom, ?_⟩
  have key := Cech.cohomologyMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := 0)
    (f := q) (g := (Subtype.val : coneLink P → coneBall P))
    (A := ∅) (A' := ∅) (A'' := ∅)
    (h := g) continuous_const (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl)
    g.continuous (fun _ _ => rfl) (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
  rw [LinearMap.comp_assoc, ← ModuleCat.hom_comp]
  refine (congrArg (fun φ => (inv (Cech.cohomologyMap (G := PUnit.{1}) .rel M 0 g.continuous
    (fun _ _ => rfl) (empty_subset (g ⁻¹' (∅ : Set (coneBall P)))))).hom ∘ₗ
      ModuleCat.Hom.hom φ) key.symm).trans ?_
  rw [← ModuleCat.hom_comp, IsIso.hom_inv_id]
  rfl

/-- **The degrees zero and one**: for a nonempty order complex the cohomology in degree `0` of the
base of the cone is the product of the cohomology of the pair in degree `1` and the module of the
coefficients. -/
theorem nonempty_link_zero_equiv [Nonempty P] :
    Nonempty (Cech.cohomology PUnit.{1} ↥(coneLink P) ∅ M 0 ≃ₗ[R]
      Cech.cohomology PUnit.{1} (coneBall P) (coneLink P) M 1 × M) := by
  have h₁ := subsingleton_cohomology_coneBall (P := P) M 0
  obtain ⟨l, hl⟩ := exists_leftInverse_restriction (P := P) M
  have hg : Function.Surjective (Cech.closedConnecting (coneLink P) M 0 isClosed_coneLink).hom :=
    fun y => (Cech.exact_closedPair₃ (coneLink P) M 0 isClosed_coneLink y).1 (Subsingleton.elim _ _)
  exact ⟨((Cech.exact_closedPair₂ (coneLink P) M 0 isClosed_coneLink).splitInjectiveEquiv hg
    ⟨l, hl⟩).1 ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ (LinearEquiv.refl R _).prodCongr
      ((coneBallEquiv M 0).symm ≪≫ₗ Cech.pointEquiv M)⟩

/-- For a nonempty order complex the cohomology of the pair vanishes in degree zero. -/
theorem subsingleton_conePair_zero [Nonempty P] :
    Subsingleton (Cech.cohomology PUnit.{1} (coneBall P) (coneLink P) M 0) := by
  obtain ⟨l, hl⟩ := exists_leftInverse_restriction (P := P) M
  have hinj : Function.Injective (Cech.cohomologyRestriction (coneLink P) M 0).hom :=
    Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x
  refine subsingleton_of_forall_eq 0 fun x => ?_
  refine Cech.injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel (empty_subset _) M ?_
  rw [map_zero]
  refine hinj ?_
  rw [map_zero]
  exact (Cech.exact_closedPair₁ (coneLink P) M 0 isClosed_coneLink _).2 ⟨x, rfl⟩

end Pair

section Main

variable (P : Type) [PartialOrder P] [Fintype P]

/-- **The cohomology with compact supports of the open cone over an order complex**:
`Ȟⁱ_c(C(P); ℤ) ≅ H̃^{i-1}(Δ(P); ℤ)` for every finite partially ordered set `P` and all `i ≥ 0`. -/
theorem nonempty_chainConeCohomologyEquiv (i : ℕ) :
    Nonempty (Cech.cohomology PUnit.{1} (OnePoint (chainCone P)) {∞} (ModuleCat.of ℤ ℤ) i ≃ₗ[ℤ]
      augCellCohomology ℤ ℤ (nerve P) ((i : ℤ) - 1)) := by
  have hfin := finite_nerve_of_isAcyclicCat P
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : IsEmpty ↥(coneLink P) := ⟨fun z => by
      have := z.2
      simp [coneLink] at this⟩
    have hE : IsEmpty ((nerve P) _⦋0⦌) := ⟨fun σ => hP.elim (σ.obj 0)⟩
    have h₀ : coneLink P = ∅ := isEmpty_coe_sort.1 hS
    cases i with
    | zero =>
      refine ⟨chainConeEquiv _ 0 ≪≫ₗ ?_ ≪≫ₗ Cech.pointEquiv (ModuleCat.of ℤ ℤ) ≪≫ₗ
        (augCellCohomologyNegOneEquiv ℤ ℤ (nerve P)).symm ≪≫ₗ
          augCellCohomologyCongr ℤ ℤ (nerve P) (by simp)⟩
      rw [h₀]
      exact (coneBallEquiv _ 0).symm
    | succ i =>
      have h₁ : Subsingleton (Cech.cohomology PUnit.{1} (OnePoint (chainCone P)) {∞}
          (ModuleCat.of ℤ ℤ) (i + 1)) := by
        have : Subsingleton (Cech.cohomology PUnit.{1} (coneBall P) (coneLink P)
            (ModuleCat.of ℤ ℤ) (i + 1)) := by
          rw [h₀]
          exact subsingleton_cohomology_coneBall _ i
        exact (chainConeEquiv _ (i + 1)).injective.subsingleton
      have h₂ := subsingleton_augCellCohomology_of_isEmpty ℤ ℤ (nerve P)
        (d := ((i + 1 : ℕ) : ℤ) - 1) (by lia)
      exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  · have hV : Nonempty ((nerve P) _⦋0⦌) := hP.map fun a => nerveEquiv.symm a
    match i with
    | 0 =>
      have h₁ := subsingleton_conePair_zero (P := P) (ModuleCat.of ℤ ℤ)
      have h₂ := (chainConeEquiv (P := P) (ModuleCat.of ℤ ℤ) 0).injective.subsingleton
      have h₃ := subsingleton_augCellCohomology_neg_one ℤ ℤ (nerve P)
      have h₄ : Subsingleton (augCellCohomology ℤ ℤ (nerve P) (((0 : ℕ) : ℤ) - 1)) := h₃
      exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    | 1 =>
      obtain ⟨e⟩ := nonempty_link_zero_equiv (P := P) (ModuleCat.of ℤ ℤ)
      obtain ⟨e'⟩ := nonempty_cellCohomology_zero_equiv ℤ ℤ (nerve P)
      have : Module.Finite ℤ ((cellCochains ℤ ℤ (nerve P) ⊥).X 0) :=
        finite_cellCochains_X ℤ ℤ (⊥ : (nerve P).Subcomplex) 0
      have : Module.Free ℤ ((cellCochains ℤ ℤ (nerve P) ⊥).X 0) :=
        Module.Free.of_equiv (cellFunctionsEquiv ℤ ℤ (⊥ : (nerve P).Subcomplex) 0).symm
      have : Module.Free ℤ ((cellCochains ℤ ℤ (nerve P) ⊥).homology 0) :=
        HomologicalComplex.free_homology_of_d_eq_zero _ 0 fun j hj => by simp at hj
      obtain ⟨f⟩ := nonempty_linearEquiv_of_prod ((linkCohomologyEquiv P ℤ ℤ 0).symm ≪≫ₗ e) e'
      exact ⟨chainConeEquiv _ 1 ≪≫ₗ f ≪≫ₗ augCellCohomologyCongr ℤ ℤ (nerve P) (by simp)⟩
    | n + 2 =>
      exact ⟨chainConeEquiv _ (n + 2) ≪≫ₗ (conePairEquiv _ n).symm ≪≫ₗ
        linkCohomologyEquiv P ℤ ℤ (n + 1) ≪≫ₗ
          (augCellCohomologyEquivOfPos ℤ ℤ (nerve P) (n := n) (by push_cast; ring)).symm⟩

end Main

end TopComb
