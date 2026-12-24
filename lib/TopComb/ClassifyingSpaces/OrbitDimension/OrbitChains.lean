module

public import TopComb.Mackey.OrdinaryTheory.OrbitPairs
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# The singular chains of the orbit spaces of `E × X`

Let `E` be a `G`-space and `K` a commutative ring. The singular chain complexes
`C_*((E × X)/G, (E × A)/G; K)` define a homological functor on the pairs `(X, A)` of `G`-spaces, and
so do the chain complexes `C_*(X/G, A/G; K)`. The projections `(E × X)/G → X/G` form a natural
transformation, and the pairs on which it is a quasi-isomorphism form a class that is closed under
homotopy equivalence, excision and exact sequences.

* `TopComb.OrbitDimension.orbitChains`: the functor `(X, A) ↦ C_*(X/G, A/G; K)`;
* `TopComb.OrbitDimension.timesSpace`: the functor `(X, A) ↦ (E × X, E × A)`;
* `TopComb.OrbitDimension.excisiveClass_timesProj`: the closure properties.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction TopPair Topology

namespace TopComb.OrbitDimension

open GSpacePair

variable (K : Type) [CommRing K] (G : Type) [Group G]

/-! ### The chains of the orbit pairs -/

/-- **The singular chain complexes** `C_*(X/G, A/G; K)`, as complexes of `K`-modules. -/
def orbitChains : GSpacePair G ⥤ ChainComplex (ModuleCat.{0} K) ℕ :=
  orbitPair G ⋙ TopPair.toSSetPair ⋙
    (SSetPair.chainComplexFunctor (ModuleCat.{0} K)).obj (ModuleCat.of K K)

variable {G}

theorem orbitChains_comp_zero (P : GSpacePair G) :
    (orbitChains K G).map P.inclMap ≫ (orbitChains K G).map P.toPairMap = 0 := by
  rw [← Functor.map_comp]
  exact singularChainComplexMap_eq_zero_of_fac (f := (orbitPair G).map (P.inclMap ≫ P.toPairMap))
    (ModuleCat.of K K) (𝟙 _) (by
      ext x
      induction x using Quotient.inductionOn with
      | h x => rfl)

/-- The sequence of the chain complexes of `(A, ∅)`, `(X, ∅)` and `(X, A)` is exact. -/
theorem shortExact_orbitChains (P : GSpacePair G) :
    (ShortComplex.mk _ _ (orbitChains_comp_zero K P)).ShortExact := by
  let R := ModuleCat.of K K
  let Q := (orbitPair G).obj P
  let a := asIso (((orbitPair G).obj ((absSub G).obj P)).singularChainComplexπ R)
  let b := asIso (((orbitPair G).obj ((absSpace G).obj P)).singularChainComplexπ R)
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := Q.singularChainComplexShortComplex R) a b (Iso.refl _) ?_ ?_)
    (Q.shortExact_singularChainComplexShortComplex R)
  · exact (singularChainComplexπ_pair_naturality ((orbitPair G).map P.inclMap) R).symm
  · have h := singularChainComplexπ_pair_naturality ((orbitPair G).map P.toPairMap) R
    have h1 : TopPair.Hom.fst ((orbitPair G).map P.toPairMap) = 𝟙 _ := by
      ext x
      induction x using Quotient.inductionOn with
      | h x => rfl
    rw [h1] at h
    refine h.symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine Eq.trans (congrArg (· ≫ Q.singularChainComplexπ R) ?_) (Category.id_comp _)
    refine (congrArg (fun φ => SSet.chainComplexMap φ R) (TopCat.toSSet.map_id Q.fst)).trans ?_
    exact ((SSet.chainComplexFunctor (ModuleCat.{0} K)).obj R).map_id _

/-- Homotopic equivariant maps of pairs induce the same homomorphisms in homology. -/
theorem homologyMap_orbitChains_eq {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}
    (h : GHomotopic f₀ f₁) (n : ℕ) :
    HomologicalComplex.homologyMap ((orbitChains K G).map f₀) n =
      HomologicalComplex.homologyMap ((orbitChains K G).map f₁) n := by
  obtain ⟨H⟩ := h.orbitPair_homotopic
  exact H.congr_singularHomologyMap (ModuleCat.of K K) n

/-- Excision for the homology of the orbit pairs. -/
theorem quasiIso_orbitChains_excision (P : GSpacePair G) (A : Set P.carrier)
    (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (h : closure A ⊆ interior P.sub) :
    QuasiIso ((orbitChains K G).map (P.exciseIncl A hA)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine TopPair.isIso_singularHomologyMap_of_open_cover (ModuleCat.of K K)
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

/-- The restriction of scalars from `K` to the integers. -/
abbrev toInt : ModuleCat.{0} K ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom K)

/-- The complexes `C_*(X/G, A/G; K)` as complexes of abelian groups. -/
abbrev orbitChainsInt (G : Type) [Group G] : GSpacePair G ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  orbitChains K G ⋙ (toInt K).mapHomologicalComplex (ComplexShape.down ℕ)

/-- **The chain complexes of the orbit pairs form a homological functor.** -/
theorem homologicalFunctor_orbitChainsInt : HomologicalFunctor (orbitChainsInt K G) := by
  let U := toInt K
  let U' := U.mapHomologicalComplex (ComplexShape.down ℕ)
  have h0 : ∀ P : GSpacePair G,
      (orbitChainsInt K G).map P.inclMap ≫ (orbitChainsInt K G).map P.toPairMap = 0 := fun P => by
    have h := congrArg U'.map (orbitChains_comp_zero K P)
    rw [Functor.map_comp, Functor.map_zero] at h
    exact h
  refine ⟨h0, fun P => ?_, fun {P Q f₀ f₁} h n => ?_, fun P A hA h => ?_⟩
  · refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
    exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (shortExact_orbitChains K P) n).map_of_exact U
  · have h1 : ∀ f : P ⟶ Q, HomologicalComplex.homologyMap ((orbitChainsInt K G).map f) n =
        (((((orbitChains K G).obj P).sc n).mapHomologyIso U).hom ≫
          U.map (HomologicalComplex.homologyMap ((orbitChains K G).map f) n)) ≫
            ((((orbitChains K G).obj Q).sc n).mapHomologyIso U).inv := fun f => by
      rw [Iso.eq_comp_inv]
      exact ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor _ _ n).map ((orbitChains K G).map f)) U
    rw [h1, h1, homologyMap_orbitChains_eq K h]
  · have := quasiIso_orbitChains_excision K P A hA h
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _ U

/-! ### Products with a `G`-space -/

section Times

variable (E : Type) [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]

/-- **The functor** `(X, A) ↦ (E × X, E × A)`, with the diagonal action. -/
def timesSpace : GSpacePair G ⥤ GSpacePair G where
  obj P :=
    { carrier := E × P.carrier
      sub := {z | z.2 ∈ P.sub}
      smul_mem := fun g _ hz => P.smul_mem g hz }
  map f := ⟨(ContinuousMap.id E).prodMap f.toMap, fun g x => Prod.ext rfl (f.map_smul g x.2),
    fun hx => f.mapsTo hx⟩

/-- The projections `(E × X, E × A) → (X, A)`. -/
def timesProj : timesSpace E ⟶ 𝟭 (GSpacePair G) where
  app P := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl, fun hx => hx⟩

/-- The spaces `E × (A, ∅)` and `(E × A, ∅)`. -/
def timesSubIso (P : GSpacePair G) :
    (timesSpace E).obj ((absSub G).obj P) ≅ (absSub G).obj ((timesSpace E).obj P) where
  hom := ⟨⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩, (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩, fun _ _ => rfl, fun hx => hx⟩
  inv := ⟨⟨fun x : {z : E × P.carrier // z.2 ∈ P.sub} => (x.1.1, ⟨x.1.2, x.2⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩, fun _ _ => rfl, fun hx => hx⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The spaces `E × (X, ∅)` and `(E × X, ∅)`. -/
def timesSpaceIso (P : GSpacePair G) :
    (timesSpace E).obj ((absSpace G).obj P) ≅ (absSpace G).obj ((timesSpace E).obj P) where
  hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun hx => hx⟩
  inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun hx => hx⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **The composite of a homological functor with the product with** `E` is homological. -/
theorem homologicalFunctor_times {F : GSpacePair G ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (hF : HomologicalFunctor F) : HomologicalFunctor (timesSpace E ⋙ F) := by
  have e1 (P : GSpacePair G) : (timesSpace E ⋙ F).map P.inclMap ≫ F.map (timesSpaceIso E P).hom =
      F.map (timesSubIso E P).hom ≫ F.map ((timesSpace E).obj P).inclMap := by
    rw [Functor.comp_map, ← F.map_comp, ← F.map_comp]
    rfl
  have e2 (P : GSpacePair G) : (timesSpace E ⋙ F).map P.toPairMap =
      F.map (timesSpaceIso E P).hom ≫ F.map ((timesSpace E).obj P).toPairMap := by
    rw [Functor.comp_map, ← F.map_comp]
    rfl
  have h0 (P : GSpacePair G) :
      (timesSpace E ⋙ F).map P.inclMap ≫ (timesSpace E ⋙ F).map P.toPairMap = 0 := by
    rw [e2, ← Category.assoc, e1, Category.assoc, hF.comp_zero, comp_zero]
  refine ⟨h0, fun P => ?_, fun {P Q f₀ f₁} h n => ?_, fun P A hA h => ?_⟩
  · refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (S₁ := ShortComplex.mk _ _ (hF.comp_zero ((timesSpace E).obj P)))
      (F.mapIso (timesSubIso E P).symm) (F.mapIso (timesSpaceIso E P).symm) (Iso.refl _) ?_ ?_)
      (hF.shortExact ((timesSpace E).obj P))
    · refine (cancel_mono (F.map (timesSpaceIso E P).hom)).1 ?_
      change (F.map (timesSubIso E P).inv ≫ (timesSpace E ⋙ F).map P.inclMap) ≫ _ =
        (F.map _ ≫ F.map (timesSpaceIso E P).inv) ≫ _
      rw [Category.assoc, e1, Category.assoc, ← F.map_comp (timesSpaceIso E P).inv,
        (timesSpaceIso E P).inv_hom_id, F.map_id, Category.comp_id, ← Category.assoc, ← F.map_comp,
        (timesSubIso E P).inv_hom_id, F.map_id, Category.id_comp]
    · change F.map (timesSpaceIso E P).inv ≫ (timesSpace E ⋙ F).map P.toPairMap = _ ≫ 𝟙 _
      rw [e2, ← Category.assoc, ← F.map_comp, (timesSpaceIso E P).inv_hom_id, F.map_id,
        Category.id_comp, Category.comp_id]
  · refine hF.homotopy ?_ n
    obtain ⟨H, h0, h1⟩ := h
    let H' : ((timesSpace E).obj P).cylinder ⟶ (timesSpace E).obj Q :=
      ⟨⟨fun z => (z.1.1, H.toMap (z.1.2, z.2)), (continuous_fst.comp continuous_fst).prodMk
        (H.toMap.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩,
        fun g z => Prod.ext rfl (H.map_smul g (z.1.2, z.2)), fun {z} hz => H.mapsTo hz⟩
    exact ⟨H', hom_ext fun x => Prod.ext rfl (congrArg (fun φ => Hom.toMap φ x.2) h0),
      hom_ext fun x => Prod.ext rfl (congrArg (fun φ => Hom.toMap φ x.2) h1)⟩
  · let Q := (timesSpace E).obj P
    let A' : Set Q.carrier := {z | z.2 ∈ A}
    have hA' : ∀ (g : G), ∀ x ∈ A', g • x ∈ A' := fun g x hx => hA g x.2 hx
    let e : (timesSpace E).obj (P.excise A hA) ≅ Q.excise A' hA' :=
      { hom := ⟨⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩, (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩, fun _ _ => rfl,
            fun hx => hx⟩
        inv := ⟨⟨fun x : {z : E × P.carrier // z.2 ∉ A} => (x.1.1, ⟨x.1.2, x.2⟩),
            (continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp
              continuous_subtype_val).subtype_mk _)⟩, fun _ _ => rfl, fun hx => hx⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
    have hcl : closure A' ⊆ interior Q.sub := by
      refine (continuous_snd.closure_preimage_subset A).trans fun z hz => ?_
      exact preimage_interior_subset_interior_preimage continuous_snd (h hz)
    have := hF.excision Q A' hA' hcl
    have h2 : (timesSpace E ⋙ F).map (P.exciseIncl A hA) = F.map e.hom ≫
        F.map (Q.exciseIncl A' hA') := by
      rw [Functor.comp_map, ← F.map_comp]
      rfl
    rw [h2]
    have : IsIso (F.map e.hom) := (F.mapIso e).isIso_hom
    exact quasiIso_comp _ _

/-- **The pairs** `(X, A)` for which `C_*((E × X)/G, (E × A)/G; K) → C_*(X/G, A/G; K)` is a
quasi-isomorphism form a class closed under homotopy equivalence, excision and exact sequences. -/
theorem excisiveClass_timesProj :
    ExcisiveClass fun P : GSpacePair G =>
      QuasiIso ((orbitChains K G).map ((timesProj E).app P)) := by
  have h := HomologicalFunctor.quasiIsoClass
    (homologicalFunctor_times E (homologicalFunctor_orbitChainsInt K (G := G)))
    (homologicalFunctor_orbitChainsInt K) (Functor.whiskerRight (timesProj E) (orbitChainsInt K G))
  have h1 (P : GSpacePair G) : QuasiIso ((Functor.whiskerRight (timesProj E)
      (orbitChainsInt K G)).app P) ↔ QuasiIso ((orbitChains K G).map ((timesProj E).app P)) :=
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (toInt K)
  simpa only [h1] using h

end Times

end TopComb.OrbitDimension
