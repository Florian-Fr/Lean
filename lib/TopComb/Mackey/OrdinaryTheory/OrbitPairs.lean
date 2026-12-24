module

public import TopComb.Mackey.OrdinaryTheory.ChainTheories
public import TopComb.Mackey.OrdinaryTheory.CoefficientChains
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.DiscretePair
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Pairs of orbit spaces and their singular homology

For a pair `(X, A)` of `G`-spaces, `(X/G, A/G)` is a pair of spaces, and
`(X, A) ↦ H_*(X/G, A/G; K)` is an equivariant homology theory satisfying the dimension axiom
(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, p. 165).

* `GSpacePair.orbitPair`: the functor `(X, A) ↦ (X/G, A/G)`;
* `GSpacePair.isEmbedding_orbitMap`: an equivariant embedding induces an embedding of the orbit
  spaces;
* `orbitSingularChains K`: the functor `(X, A) ↦ C_*(X/G, A/G; K)`, a homological functor
  (`homologicalFunctor_orbitSingularChains`);
* `orbitHomologyTheory K`: the homology theory `H_*(X/G, A/G; K)`, which satisfies the dimension
  axiom (`isOrdinary_orbitHomologyTheory`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial TopPair

namespace TopComb

universe u

variable {G : Type u} [Group G]

namespace GSpacePair

section Maps

variable {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

variable (G X) in
/-- The projection onto the orbit space is an open quotient map. -/
theorem isOpenQuotientMap_orbit :
    IsOpenQuotientMap (Quotient.mk (orbitRel G X)) :=
  ⟨Quot.mk_surjective, continuous_quot_mk, isOpenMap_quotient_mk'_mul⟩

/-- The map of orbit spaces induced by an equivariant map. -/
def orbitMap (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    orbitRel.Quotient G X → orbitRel.Quotient G Y :=
  Quotient.map f fun _ _ h => by
    obtain ⟨g, hg⟩ := h
    exact ⟨g, by rw [← hg, hf]⟩

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
theorem continuous_orbitMap {f : X → Y} (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hc : Continuous f) : Continuous (orbitMap f hf) :=
  (continuous_quot_mk.comp hc).quotient_lift _

omit [TopologicalSpace X] [ContinuousConstSMul G X] [TopologicalSpace Y]
  [ContinuousConstSMul G Y] in
theorem injective_orbitMap {f : X → Y} (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hi : Function.Injective f) : Function.Injective (orbitMap f hf) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Quotient.sound ⟨g, hi ((hf g y).trans hg)⟩

omit [ContinuousConstSMul G X] in
/-- An equivariant embedding induces an embedding of the orbit spaces. -/
theorem isEmbedding_orbitMap {f : X → Y} (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (he : Topology.IsEmbedding f) : Topology.IsEmbedding (orbitMap f hf) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (continuous_orbitMap hf he.continuous)) ?_⟩,
    injective_orbitMap hf he.injective⟩
  intro U hU
  obtain ⟨V, hV, hVU⟩ := he.isInducing.isOpen_iff.1 (hU.preimage continuous_quot_mk)
  refine isOpen_induced_iff.2 ⟨_, isOpenMap_quotient_mk'_mul V hV, ?_⟩
  ext x
  induction x using Quotient.inductionOn with
  | h x =>
    constructor
    · rintro ⟨v, hv, hvx⟩
      obtain ⟨g, hg⟩ := Quotient.exact hvx
      have hg : g • f x = v := hg
      have h1 : g • x ∈ f ⁻¹' V := by
        change f (g • x) ∈ V
        rw [hf, hg]
        exact hv
      rw [hVU] at h1
      have h2 : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk (orbitRel G X) x :=
        Quotient.sound ⟨g, rfl⟩
      have h3 : Quotient.mk (orbitRel G X) (g • x) ∈ U := h1
      rwa [h2] at h3
    · intro hx
      have h1 : x ∈ f ⁻¹' V := by
        rw [hVU]
        exact hx
      exact ⟨f x, h1, rfl⟩

end Maps

/-- The space `X/G` of a pair `(X, A)`. -/
abbrev orbitSpace (P : GSpacePair G) : TopCat.{u} :=
  TopCat.of (orbitRel.Quotient G P.carrier)

/-- **The pair `(X/G, A/G)`** of a pair of `G`-spaces. -/
def orbitPairObj (P : GSpacePair G) : TopPair.{u} :=
  TopPair.of (A := TopCat.of (orbitRel.Quotient G P.sub)) (X := P.orbitSpace)
    (TopCat.ofHom ⟨orbitMap (Subtype.val : P.sub → P.carrier) fun _ _ => rfl,
      continuous_orbitMap (fun _ _ => rfl) continuous_subtype_val⟩)
    (isEmbedding_orbitMap (fun _ _ => rfl) Topology.IsEmbedding.subtypeVal)

/-- The map `X/G → Y/G` of a `G`-map of pairs. -/
def orbitSpaceMap {P Q : GSpacePair G} (f : P ⟶ Q) : P.orbitSpace ⟶ Q.orbitSpace :=
  TopCat.ofHom ⟨orbitMap f.toMap f.map_smul, continuous_orbitMap _ f.toMap.continuous⟩

variable (G) in
/-- **The functor `(X, A) ↦ (X/G, A/G)`** from pairs of `G`-spaces to pairs of spaces. -/
def orbitPair : GSpacePair G ⥤ TopPair.{u} where
  obj := orbitPairObj
  map {P Q} f := TopPair.ofHom (X := orbitPairObj P) (Y := orbitPairObj Q) (orbitSpaceMap f)
    (orbitSpaceMap ((absSub G).map f)) (by
      ext x
      induction x using Quotient.inductionOn with
      | h x => rfl)
  map_id P := by
    refine MorphismProperty.Arrow.Hom.ext ?_ ?_ <;>
    · ext x
      induction x using Quotient.inductionOn with
      | h x => rfl
  map_comp f g := by
    refine MorphismProperty.Arrow.Hom.ext ?_ ?_ <;>
    · ext x
      induction x using Quotient.inductionOn with
      | h x => rfl

@[simp]
theorem orbitPair_map_fst {P Q : GSpacePair G} (f : P ⟶ Q) :
    TopPair.Hom.fst ((orbitPair G).map f) = orbitSpaceMap f :=
  rfl

theorem mem_range_orbitPair_map {P : GSpacePair G} (x : P.carrier) :
    (Quotient.mk (orbitRel G P.carrier) x) ∈ Set.range ((orbitPair G).obj P).map ↔ x ∈ P.sub := by
  constructor
  · rintro ⟨a, ha⟩
    induction a using Quotient.inductionOn with
    | h a =>
      obtain ⟨g, hg⟩ := Quotient.exact ha
      have h1 : g • x = a.1 := hg
      have h2 := P.smul_mem g⁻¹ a.2
      rwa [← h1, inv_smul_smul] at h2
  · intro hx
    exact ⟨Quotient.mk (orbitRel G P.sub) ⟨x, hx⟩, rfl⟩

/-- A `G`-homotopy of maps of pairs induces a homotopy of the maps of orbit pairs. -/
theorem GHomotopic.orbitPair_homotopic {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}
    (h : GHomotopic f₀ f₁) :
    Nonempty (TopPair.Homotopy ((orbitPair G).map f₀) ((orbitPair G).map f₁)) := by
  obtain ⟨F, rfl, rfl⟩ := h
  have key : ∀ {R S : GSpacePair G} (E : R.cylinder ⟶ S),
      ∃ H : C(unitInterval × R.orbitSpace, S.orbitSpace),
        ∀ t x, H (t, Quotient.mk (orbitRel G R.carrier) x) =
          Quotient.mk (orbitRel G S.carrier) (E.toMap (x, t)) := by
    intro R S E
    let H : unitInterval × R.orbitSpace → S.orbitSpace := fun p =>
      Quotient.lift (fun x : R.carrier => Quotient.mk (orbitRel G S.carrier) (E.toMap (x, p.1)))
        (fun x y hxy => by
          obtain ⟨g, hg⟩ := hxy
          refine Quotient.sound ⟨g, ?_⟩
          change g • E.toMap (y, p.1) = E.toMap (x, p.1)
          rw [← hg]
          exact (E.map_smul g (y, p.1)).symm) p.2
    refine ⟨⟨H, ?_⟩, fun _ _ => rfl⟩
    refine ((IsOpenQuotientMap.id (X := unitInterval)).prodMap
      (isOpenQuotientMap_orbit G R.carrier)).isQuotientMap.continuous_iff.2 ?_
    exact continuous_quot_mk.comp (E.toMap.continuous.comp
      (continuous_snd.prodMk continuous_fst))
  obtain ⟨H₁, h₁⟩ := key F
  let F' : ((absSub G).obj P).cylinder ⟶ (absSub G).obj Q :=
    ⟨⟨fun x => ⟨F.toMap (x.1.1, x.2), F.mapsTo x.1.2⟩, (F.toMap.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩,
      fun g x => Subtype.ext (F.map_smul g (x.1.1, x.2)), fun h => h.elim⟩
  obtain ⟨H₂, h₂⟩ := key F'
  refine ⟨⟨⟨H₁, ?_, ?_⟩, ⟨H₂, ?_, ?_⟩, ?_⟩⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact h₁ 0 x
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact h₁ 1 x
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact h₂ 0 x
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact h₂ 1 x
  · ext x
    obtain ⟨x, t⟩ := x
    induction x using Quotient.inductionOn with
    | h x =>
      exact (h₁ (TopCat.I.homeomorph t) x.1).trans
        (congrArg ((orbitPair G).obj Q).map (h₂ (TopCat.I.homeomorph t) x)).symm

end GSpacePair

open GSpacePair

variable (K : Type u) [AddCommGroup K]

variable (G) in
/-- **The singular chain complexes `C_*(X/G, A/G; K)`** of the orbit pairs. -/
def orbitSingularChains : GSpacePair G ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  orbitPair G ⋙ TopPair.toSSetPair ⋙
    (SSetPair.chainComplexFunctor (ModuleCat.{u} ℤ)).obj (coeffModule K)

theorem orbitSingularChains_obj (P : GSpacePair G) :
    (orbitSingularChains G K).obj P =
      ((orbitPair G).obj P).singularChainComplex (coeffModule K) :=
  rfl

/-- The homology groups of the chain complexes `C_*(X/G, A/G; K)` are the singular homology groups
of the orbit pairs. -/
theorem orbitSingularChains_homology (P : GSpacePair G) (n : ℕ) :
    ((orbitSingularChains G K).obj P).homology n =
      ((orbitPair G).obj P).singularHomology (coeffModule K) n :=
  rfl

instance isEmpty_orbitPair_absSub (P : GSpacePair G) :
    IsEmpty (TopPair.snd (X := (orbitPair G).obj ((absSub G).obj P))) :=
  ⟨fun x => (Quotient.exists_rep x).elim fun y _ => y.2⟩

instance isEmpty_orbitPair_absSpace (P : GSpacePair G) :
    IsEmpty (TopPair.snd (X := (orbitPair G).obj ((absSpace G).obj P))) :=
  ⟨fun x => (Quotient.exists_rep x).elim fun y _ => y.2⟩

theorem orbitSingularChains_comp_zero (P : GSpacePair G) :
    (orbitSingularChains G K).map P.inclMap ≫ (orbitSingularChains G K).map P.toPairMap = 0 := by
  rw [← Functor.map_comp]
  exact singularChainComplexMap_eq_zero_of_fac (f := (orbitPair G).map (P.inclMap ≫ P.toPairMap))
    (coeffModule K) (𝟙 _) (by
      ext x
      induction x using Quotient.inductionOn with
      | h x => rfl)

/-- The sequence of the singular chain complexes of the orbit pairs of `(A, ∅)`, `(X, ∅)` and
`(X, A)` is exact. -/
theorem shortExact_orbitSingularChains (P : GSpacePair G) :
    (ShortComplex.mk _ _ (orbitSingularChains_comp_zero K P)).ShortExact := by
  let Q := (orbitPair G).obj P
  let a := asIso (((orbitPair G).obj ((absSub G).obj P)).singularChainComplexπ (coeffModule K))
  let b := asIso (((orbitPair G).obj ((absSpace G).obj P)).singularChainComplexπ (coeffModule K))
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := Q.singularChainComplexShortComplex (coeffModule K)) a b (Iso.refl _) ?_ ?_)
    (Q.shortExact_singularChainComplexShortComplex (coeffModule K))
  · exact (singularChainComplexπ_pair_naturality ((orbitPair G).map P.inclMap) (coeffModule K)).symm
  · have h := singularChainComplexπ_pair_naturality ((orbitPair G).map P.toPairMap) (coeffModule K)
    have h1 : TopPair.Hom.fst ((orbitPair G).map P.toPairMap) = 𝟙 _ := by
      ext x
      induction x using Quotient.inductionOn with
      | h x => rfl
    rw [h1] at h
    refine h.symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine Eq.trans (congrArg (· ≫ Q.singularChainComplexπ (coeffModule K)) ?_)
      (Category.id_comp _)
    refine (congrArg (fun φ => SSet.chainComplexMap φ (coeffModule K))
      (TopCat.toSSet.map_id Q.fst)).trans ?_
    exact ((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj (coeffModule K)).map_id _

/-- `G`-homotopic maps of pairs induce the same homomorphisms in the homology of the orbit
pairs. -/
theorem homologyMap_orbitSingularChains_eq {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}
    (h : GHomotopic f₀ f₁) (n : ℕ) :
    HomologicalComplex.homologyMap ((orbitSingularChains G K).map f₀) n =
      HomologicalComplex.homologyMap ((orbitSingularChains G K).map f₁) n := by
  obtain ⟨H⟩ := h.orbitPair_homotopic
  exact H.congr_singularHomologyMap (coeffModule K) n

/-- Excision for the homology of the orbit pairs. -/
theorem isIso_orbitPair_excision (P : GSpacePair G) (A : Set P.carrier)
    (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (h : closure A ⊆ interior P.sub) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap ((orbitPair G).map (P.exciseIncl A hA))
      (coeffModule K) n) := by
  have hcl : ∀ (g : G), ∀ x ∈ closure A, g • x ∈ closure A := fun g x hx =>
    map_mem_closure (continuous_const_smul g) hx (hA g)
  refine TopPair.isIso_singularHomologyMap_of_open_cover (coeffModule K)
    ((orbitPair G).map (P.exciseIncl A hA)) ?_ ?_
    (fun b : Bool => Quotient.mk (orbitRel G P.carrier) ''
      (bif b then interior P.sub else (closure A)ᶜ)) ?_ ?_ ?_ n
  · exact isEmbedding_orbitMap (P.exciseIncl A hA).map_smul Topology.IsEmbedding.subtypeVal
  · intro x hx
    induction x using Quotient.inductionOn with
    | h x => exact (mem_range_orbitPair_map x).2 ((mem_range_orbitPair_map x.1).1 hx)
  · intro b
    refine isOpenMap_quotient_mk'_mul _ ?_
    cases b
    · exact isClosed_closure.isOpen_compl
    · exact isOpen_interior
  · rw [Set.eq_univ_iff_forall]
    intro x
    induction x using Quotient.inductionOn with
    | h x =>
      by_cases hx : x ∈ closure A
      · exact Set.mem_iUnion.2 ⟨true, x, h hx, rfl⟩
      · exact Set.mem_iUnion.2 ⟨false, x, hx, rfl⟩
  · intro b
    cases b
    · refine Or.inr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨Quotient.mk _ ⟨x, fun hA => hx (subset_closure hA)⟩, rfl⟩
    · refine Or.inl ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (mem_range_orbitPair_map x).2 (interior_subset hx)

variable (G) in
/-- **The singular chain complexes of the orbit pairs form a homological functor.** -/
theorem homologicalFunctor_orbitSingularChains :
    HomologicalFunctor (orbitSingularChains G K) where
  comp_zero := orbitSingularChains_comp_zero K
  shortExact := shortExact_orbitSingularChains K
  homotopy h n := homologyMap_orbitSingularChains_eq K h n
  excision P A hA h := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_orbitPair_excision K P A hA h n

variable (G) in
/-- **The homology theory `H_*(X/G, A/G; K)`** on pairs of `G`-spaces. -/
def orbitHomologyTheory : EquivariantHomologyTheory.{u, u} G :=
  EquivariantHomologyTheory.ofChains (homologicalFunctor_orbitSingularChains G K)

instance discreteTopology_orbitPair (P : GSpacePair G) [DiscreteTopology P.carrier] :
    DiscreteTopology (TopPair.fst (X := (orbitPair G).obj P)) :=
  discreteTopology_iff_forall_isOpen.2 fun _ =>
    (isOpenQuotientMap_orbit G P.carrier).isQuotientMap.isOpen_preimage.1 (isOpen_discrete _)

/-- The homology of the orbit pair of a discrete `G`-space vanishes in positive degrees. -/
theorem isZero_orbitPair_homology_discrete (P : GSpacePair G) [DiscreteTopology P.carrier]
    (n : ℕ) : IsZero (((orbitPair G).obj P).singularHomology (coeffModule K) (n + 1)) :=
  TopPair.isZero_singularHomology_of_totallyDisconnectedSpace _ _ n.succ_ne_zero

/-- **The theory `H_*(X/G, A/G; K)` satisfies the dimension axiom.** -/
theorem isOrdinary_orbitHomologyTheory : (orbitHomologyTheory G K).IsOrdinary := by
  intro q H hq
  match q with
  | Int.ofNat 0 => exact absurd rfl hq
  | Int.ofNat (n + 1) =>
    exact ModuleCat.subsingleton_of_isZero
      (isZero_orbitPair_homology_discrete K (discrete (G ⧸ H)) n)
  | Int.negSucc _ => exact subsingleton_punit

end TopComb
