module

public import TopComb.SerreCollapse.OneSkeleton
public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule
public import TopComb.BorelFreeModules.LerayHirschBasis

/-!
# Pairs that are totally non-homologous to zero in the Borel construction

Let `G` be a discrete group, `F` a `G`-space, `A ⊆ F` an invariant subset and `k` a field. The pair
`(F, A)` is *totally non-homologous to zero* in `(F_G, A_G)` if the restriction
`H*(F_G, A_G; k) → H*(F, A; k)` to the fibre is surjective. Let `Hᵖ(F, A; k)` be finite dimensional
for all `p`.

* `TopComb.surjective_fiber_iff_degenerates`: this is the case if and only if `G` acts trivially on
  `H*(F, A; k)` and the Serre spectral sequence of `(F_G, A_G) → BG` (`TopComb.borelTower`)
  degenerates.
* `TopComb.surjective_fiber_iff_columnDegenerates`: equivalently, `G` acts trivially and
  `E₂^{0,*}` consists of permanent cocycles.
* `TopComb.exists_basis_borelPair`: in this case classes that restrict to a basis of `H*(F, A; k)`
  form a basis of `H*(F_G, A_G; k)` as a module over `H*(BG; k)`.

References: T. tom Dieck, *Transformation Groups*, III.(1.16)–(1.18), p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology TauCeti AlgebraicTopology Module MonoidalCategory

namespace TopComb

section Equivalence

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {k : Type} [Field k]

theorem smulPairMap_borelPairFiberInclAt (g : G) (e : universalGSpace G) :
    smulPairMap A g ≫ borelPairFiberInclAt A e = borelPairFiberInclAt A (g⁻¹ • e) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    refine (congrArg (borelMk G e) (smulPairMap_fst_apply (F := F) A g f)).trans ?_
    exact borelMk_eq_borelMk_iff.2 ⟨g, smul_inv_smul g e, rfl⟩)

/-- Restrictions of classes of `(F_G, A_G)` to the fibre are invariant under `G`. -/
theorem isInvariantClass_fiber (e : universalGSpace G) {n : ℕ}
    (w : (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    IsInvariantClass A (TopPair.singularCohomologyMap (borelPairFiberInclAt A e) n w) := by
  intro g
  rw [← TopPair.singularCohomologyMap_comp_apply, smulPairMap_borelPairFiberInclAt,
    singularCohomologyMap_borelPairFiberInclAt_eq A (g⁻¹ • e) e]

/-- **Degeneration for pairs that are totally non-homologous to zero.** -/
theorem degenerates_borelTower
    (hfin : ∀ p, Module.Finite k ((TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)) (e : universalGSpace G)
    (h : ∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) :
    (borelTower A k).Degenerates := by
  let H (p : ℕ) := (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) p
  let β (p : ℕ) := Module.finBasis k (H p)
  choose r hr using h
  let c (p : ℕ) (i : Fin (finrank k (H p))) := TopPair.singularCohomologyMap (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) (borelRangeIso A).inv p (r p (β p i))
  choose W hWo hWe hWd using exists_isOpen_sheet (G := G)
  refine degenerates_preimageTower_of_localProduct (F := of F) (A := (A : Set F))
    (borelProjHom G F) (borelRange A) c (V := fun e ↦ classifyingSpaceProj G '' W e)
    (fun e ↦ (isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.isOpenMap _ (hWo e))
    (eq_univ_of_forall fun b ↦ ?_) (fun e₁ ↦ ?_) (monotone_skeletonStage (of (classifyingSpace G)))
    fun i j hij q a ↦ exists_extension_skeleton _ hij q a
  · obtain ⟨e, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).surjective b
    exact mem_iUnion.2 ⟨e, e, hWe e, rfl⟩
  · have hSo := (isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.isOpenMap _
      (hWo e₁)
    let C : PairChart (F := of F) (A : Set F) (borelProjHom G F) (borelRange A)
        (classifyingSpaceProj G '' W e₁) :=
      { base := of ↥(W e₁ ∩ classifyingSpaceProj G ⁻¹' (classifyingSpaceProj G '' W e₁))
        total := borelChartHomeomorph (hWd e₁) (hWo e₁) hSo subset_rfl
        baseHomeo := borelChartBaseHomeomorph (hWd e₁) (hWo e₁) hSo subset_rfl
        mem_iff := fun z ↦ borelMk_mem_range_subMulActionIncl_iff A z.1.1 z.2
        proj := fun z ↦ borelBaseProj_mk z.1.1 z.2 }
    refine ⟨C, fun x p ↦ ?_⟩
    have hx : C.fiber x ≫ (borelRangeIso A).inv = borelPairFiberInclAt A x.1 :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
        rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
        exact (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
          (TopPair.ofSubsetMap_fst_apply _ _ f))
    have h₁ : (fun j ↦ TopPair.singularCohomologyMap (C.fiber x) p (c p j)) = β p :=
      funext fun j ↦ by
        rw [← TopPair.singularCohomologyMap_comp_apply, hx,
          singularCohomologyMap_borelPairFiberInclAt_eq A x.1 e p]
        exact hr p (β p j)
    exact h₁ ▸ ⟨(β p).linearIndependent, (β p).span_eq.ge⟩

/-- If all classes of `(F, A)` are invariant and `E₂^{0,*}` consists of permanent cocycles, `(F, A)`
is totally non-homologous to zero. No finiteness is needed. -/
theorem surjective_fiber_of_columnDegenerates (e : universalGSpace G)
    (hG : ∀ p (u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p), IsInvariantClass A u)
    (hT : (borelTower A k).ColumnDegenerates 0) (p : ℕ) :
    Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p) := by
  intro u
  obtain ⟨w, hw⟩ := exists_extension_of_degenerates A hT (hG p u)
  refine ⟨w, ?_⟩
  rw [singularCohomologyMap_borelPairFiberInclAt_eq A e (universalGSpaceBasepoint G) p]
  refine hw _ ((classifyingSpaceProj_mem_skeletonStage_iff _ 0).2 ?_)
  rw [universalGSpaceBasepoint_val, Finsupp.support_single _ one_ne_zero, Finset.card_singleton]
  norm_num

/-- **Totally non-homologous to zero and the column `E₂^{0,*}`.** -/
theorem surjective_fiber_iff_columnDegenerates
    (hfin : ∀ p, Module.Finite k ((TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)) (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p), IsInvariantClass A u) ∧
        (borelTower A k).ColumnDegenerates 0 := by
  refine ⟨fun h ↦ ⟨fun p u ↦ ?_, (degenerates_borelTower A hfin e h).column 0⟩,
    fun h ↦ surjective_fiber_of_columnDegenerates A e h.1 h.2⟩
  obtain ⟨w, rfl⟩ := h p u
  exact isInvariantClass_fiber A e w

/-- **Totally non-homologous to zero and degeneration.** Let `Hᵖ(F, A; k)` be finite dimensional for
all `p`. The restriction `H*(F_G, A_G; k) → H*(F, A; k)` to the fibre is surjective if and only if
`G` acts trivially on `H*(F, A; k)` and the Serre spectral sequence of `(F_G, A_G) → BG`
degenerates. -/
theorem surjective_fiber_iff_degenerates
    (hfin : ∀ p, Module.Finite k ((TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)) (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p), IsInvariantClass A u) ∧
        (borelTower A k).Degenerates :=
  ⟨fun h ↦ ⟨((surjective_fiber_iff_columnDegenerates A hfin e).1 h).1,
    degenerates_borelTower A hfin e h⟩,
    fun h ↦ (surjective_fiber_iff_columnDegenerates A hfin e).2 ⟨h.1, h.2.column 0⟩⟩

end Equivalence

/-! ### Bases over the cohomology of the base -/

section Family

open PairCohomology

variable {K : Type} [Field K] {P : TopPair.{0}} {Y : TopCat.{0}} (g : P.fst ⟶ Y) {ι : ℕ → Type}
  (c : ∀ p, ι p → PairCohomology.Group K P p)

/-- The total cohomology `H*(P; K)` of a pair as a module over `H*(Y; K)` through a map `g` from the
ambient space to `Y`: `a · y = g^* a ⌣ y`. -/
abbrev pairPullbackModule : Module (CohomologyRing K Y) (Total K P) :=
  Module.compHom _ (cohomologyRingMap (K := K) g).toRingHom

/-- The Leray–Hirsch map `(a_{p,i}) ↦ ∑ g^* a_{p,i} · c p i` of a family of relative classes with
values in the total cohomology. -/
def familyPairLerayHirsch : ((Σ p, ι p) →₀ CohomologyRing K Y) →ₗ[K] Total K P :=
  Finsupp.lsum K fun s ↦
    (LinearMap.toSpanSingleton (CohomologyRing K P.fst) (Total K P) (of s.1 (c s.1 s.2))
      ).restrictScalars K ∘ₗ (cohomologyRingMap g).toLinearMap

theorem familyPairLerayHirsch_single (s : Σ p, ι p) (x : CohomologyRing K Y) :
    familyPairLerayHirsch g c (Finsupp.single s x) =
      cohomologyRingMap g x • of s.1 (c s.1 s.2) :=
  Finsupp.lsum_single K _ s x

variable [∀ p, Fintype (ι p)]

omit [∀ p, Fintype (ι p)] in
/-- The relative cup product with the right unitor as pairing of values is the product of the graded
module. -/
theorem pairSingularCup_rightUnitor_eq {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K P.fst p)
    (b : PairCohomology.Group K P q) :
    P.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (ρ_ (ModuleCat.of K K)).hom p q n h a b =
      cup h a b := by
  have h' : (ρ_ (𝟙_ (ModuleCat.{0} K))).hom = (λ_ (𝟙_ (ModuleCat.{0} K))).hom :=
    unitors_equal.symm
  exact congrArg (fun μ : 𝟙_ (ModuleCat.{0} K) ⊗ 𝟙_ (ModuleCat.{0} K) ⟶ 𝟙_ (ModuleCat.{0} K) ↦
    P.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv μ p q n h a b) h'

theorem pairLerayHirsch_single {m : ℕ} [DecidableEq (LHIndex ι m)] (j₀ : LHIndex ι m)
    (a : CohomologyGroup K Y j₀.1.1.2) :
    pairLerayHirsch (ModuleCat.of K K) P g c m (Pi.single j₀ a) =
      cup j₀.add_eq (cohomologyMap g j₀.1.1.2 a) (c j₀.1.1.1 j₀.2) := by
  rw [pairLerayHirsch_apply, Finset.sum_eq_single j₀ (fun b _ hb ↦ by
    rw [Pi.single_eq_of_ne hb, map_zero]) (by simp), Pi.single_eq_same, TopPair.pullbackCup_apply]
  exact pairSingularCup_rightUnitor_eq _ _ _

/-- The components of the Leray–Hirsch map of a family are the Leray–Hirsch maps in the single
degrees. -/
theorem familyPairLerayHirsch_apply (f : (Σ p, ι p) →₀ CohomologyRing K Y) (m : ℕ) :
    familyPairLerayHirsch g c f m = pairLerayHirsch (ModuleCat.of K K) P g c m
      (fun j ↦ f ⟨j.1.1.1, j.2⟩ j.1.1.2) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact (map_zero (pairLerayHirsch (ModuleCat.of K K) P g c m)).symm
  | add f f' hf hf' =>
    rw [map_add]
    refine (congrArg₂ (· + ·) hf hf').trans ?_
    exact (map_add (pairLerayHirsch (ModuleCat.of K K) P g c m) _ _).symm
  | single s x =>
    obtain ⟨p, i⟩ := s
    rw [familyPairLerayHirsch_single]
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero, zero_smul, Finsupp.single_zero]
      exact (map_zero (pairLerayHirsch (ModuleCat.of K K) P g c m)).symm
    | add x y hx hy =>
      rw [map_add, add_smul, Finsupp.single_add]
      refine (congrArg₂ (· + ·) hx hy).trans ?_
      exact (map_add (pairLerayHirsch (ModuleCat.of K K) P g c m) _ _).symm
    | of q a =>
      change (cohomologyRingMap g (cohomologyOf q a) • of p (c p i)) m = _
      rw [cohomologyRingMap_of, cohomologyOf_smul_of (n := q + p) rfl]
      by_cases hm : q + p = m
      · subst hm
        refine (DirectSum.of_eq_same _ _).trans ?_
        let j₀ : LHIndex ι (q + p) := ⟨⟨(p, q), add_comm p q⟩, i⟩
        have h : (fun j : LHIndex ι (q + p) ↦ (Finsupp.single (⟨p, i⟩ : Σ p, ι p)
            (cohomologyOf q a) : (Σ p, ι p) →₀ CohomologyRing K Y) ⟨j.1.1.1, j.2⟩ j.1.1.2) =
              Pi.single j₀ a := by
          funext j
          obtain ⟨⟨⟨p', q'⟩, hpq⟩, i'⟩ := j
          by_cases hp : (⟨p, i⟩ : Σ p, ι p) = ⟨p', i'⟩
          · cases hp
            obtain rfl : q' = q := by simp only at hpq; omega
            refine Eq.trans ?_ (Pi.single_eq_same (M := fun j : LHIndex ι (q' + p) ↦
              CohomologyGroup K Y j.1.1.2) j₀ a).symm
            simp only [Finsupp.single_eq_same]
            exact DirectSum.of_eq_same _ _
          · rw [Pi.single_eq_of_ne fun h ↦ hp
              (congrArg (fun j : LHIndex ι (q + p) ↦ (⟨j.1.1.1, j.2⟩ : Σ p, ι p)) h).symm]
            simp only [Finsupp.single_eq_of_ne' hp]
            rfl
        refine Eq.trans ?_ (congrArg _ h.symm)
        exact (pairLerayHirsch_single g c j₀ a).symm
      · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)).trans ?_
        refine Eq.trans (map_zero (pairLerayHirsch (ModuleCat.of K K) P g c m)).symm
          (congrArg _ (funext fun j ↦ ?_))
        obtain ⟨⟨⟨p', q'⟩, hpq⟩, i'⟩ := j
        by_cases hp : (⟨p, i⟩ : Σ p, ι p) = ⟨p', i'⟩
        · cases hp
          have hq : q' ≠ q := fun h ↦ hm (by simp only at hpq; omega)
          simp only [Finsupp.single_eq_same]
          exact (DirectSum.of_eq_of_ne q q' a hq).symm
        · simp only [Finsupp.single_eq_of_ne' hp]
          rfl

theorem bijective_familyPairLerayHirsch
    (h : ∀ m, Function.Bijective (pairLerayHirsch (ModuleCat.of K K) P g c m)) :
    Function.Bijective (familyPairLerayHirsch g c) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf ↦ Finsupp.ext fun s ↦ DFinsupp.ext fun q ↦ ?_
    obtain ⟨p, i⟩ := s
    have h₀ := (familyPairLerayHirsch_apply g c f (p + q)).symm.trans
      (congrArg (fun x : Total K P ↦ x (p + q)) hf)
    exact congrFun ((h (p + q)).1 (h₀.trans (map_zero _).symm)) ⟨⟨(p, q), rfl⟩, i⟩
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
    | of m b =>
      obtain ⟨a, rfl⟩ := (h m).2 b
      refine ⟨∑ j : LHIndex ι m, Finsupp.single ⟨j.1.1.1, j.2⟩ (cohomologyOf j.1.1.2 (a j)), ?_⟩
      rw [map_sum, pairLerayHirsch_apply]
      refine Eq.trans ?_ (map_sum (of m) _ _).symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [familyPairLerayHirsch_single, cohomologyRingMap_of, cohomologyOf_smul_of j.add_eq]
      refine congrArg _ (Eq.trans ?_ (TopPair.pullbackCup_apply _ _ _ _ _).symm)
      exact (pairSingularCup_rightUnitor_eq _ _ _).symm

/-- **The Leray–Hirsch theorem for pairs in terms of bases.** If the Leray–Hirsch maps of the
relative classes `c p i` are bijective in every degree, the classes form a basis of `H*(P; K)` over
`H*(Y; K)`. -/
theorem exists_basis_pairPullbackModule
    (h : ∀ m, Function.Bijective (pairLerayHirsch (ModuleCat.of K K) P g c m)) :
    letI := pairPullbackModule (K := K) g
    ∃ b : Basis (Σ p, ι p) (CohomologyRing K Y) (Total K P),
      ∀ s, b s = of s.1 (c s.1 s.2) := by
  let _ := pairPullbackModule (K := K) g
  let φ : ((Σ p, ι p) →₀ CohomologyRing K Y) →ₗ[CohomologyRing K Y] Total K P :=
    { toFun := familyPairLerayHirsch g c
      map_add' := map_add _
      map_smul' := fun a f ↦ by
        induction f using Finsupp.induction_linear with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add f f' hf hf' => rw [smul_add, map_add, hf, hf', map_add, smul_add]
        | single s x =>
          rw [Finsupp.smul_single, familyPairLerayHirsch_single, familyPairLerayHirsch_single,
            smul_eq_mul, map_mul, mul_smul]
          rfl }
  refine ⟨Basis.ofRepr (LinearEquiv.ofBijective φ (bijective_familyPairLerayHirsch g c h)).symm,
    fun s ↦ ?_⟩
  refine (familyPairLerayHirsch_single g c s 1).trans ?_
  rw [map_one, one_smul]

end Family

section BorelBasis

open PairCohomology

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {k : Type} [Field k]

/-- **Bases of the equivariant cohomology of a pair.** Classes `c p i ∈ Hᵖ(F_G, A_G; k)`, finitely
many in every degree, whose restrictions to the fibre form a basis of `Hᵖ(F, A; k)` for every `p`
are a basis of `H*(F_G, A_G; k)` over `H*(BG; k)`. -/
theorem exists_basis_borelPair {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (c : ∀ p, ι p → PairCohomology.Group k (borelPair A) p) (e : universalGSpace G)
    (hc : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i))) :
    letI := pairPullbackModule (K := k) (P := borelPair A) (Y := of (classifyingSpace G))
      (ofHom (borelBaseProj G F))
    ∃ b : Basis (Σ p, ι p) (CohomologyRing k (of (classifyingSpace G))) (Total k (borelPair A)),
      ∀ s, b s = PairCohomology.of s.1 (c s.1 s.2) :=
  exists_basis_pairPullbackModule (P := borelPair A) (Y := of (classifyingSpace G)) _ c
    (bijective_pairLerayHirsch_borelBaseProj A c e hc)

/-- If `Hᵖ(F, A; k)` is finite dimensional for all `p` and the restriction to the fibre is
surjective, there are classes `c p i ∈ Hᵖ(F_G, A_G; k)`, `i < dim Hᵖ(F, A; k)`, that restrict to a
basis of `H*(F, A; k)` and form a basis of `H*(F_G, A_G; k)` over `H*(BG; k)`. -/
theorem exists_basis_borelPair_of_surjective
    (hfin : ∀ p, Module.Finite k (PairCohomology.Group k
      (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)) (e : universalGSpace G)
    (h : ∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) :
    letI := pairPullbackModule (K := k) (P := borelPair A) (Y := of (classifyingSpace G))
      (ofHom (borelBaseProj G F))
    ∃ (c : ∀ p, Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)) →
            PairCohomology.Group k (borelPair A) p)
      (b : Basis (Σ p, Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)))
        (CohomologyRing k (of (classifyingSpace G))) (Total k (borelPair A))),
      (∀ s, b s = PairCohomology.of s.1 (c s.1 s.2)) ∧ ∀ p, ∃ β : Basis
        (Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p))) k
            (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p),
        ∀ i, β i = TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i) := by
  let β := fun p ↦ Module.finBasis k (PairCohomology.Group k
    (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)
  choose r hr using h
  have hrβ : ∀ p, (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p
      (r p (β p i))) = β p := fun p ↦ funext fun i ↦ hr p (β p i)
  obtain ⟨b, hb⟩ := exists_basis_borelPair A (fun p i ↦ r p (β p i)) e fun p ↦ by
    rw [hrβ p]
    exact ⟨(β p).linearIndependent, (β p).span_eq.ge⟩
  exact ⟨fun p i ↦ r p (β p i), b, hb, fun p ↦ ⟨β p, fun i ↦ (hr p (β p i)).symm⟩⟩

end BorelBasis

end TopComb
