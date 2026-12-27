module

public import TopComb.SerreSecondPageNatural.BorelLocalPages
public import TopComb.SerreSecondPageNatural.LocalPageProducts
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing

/-!
# Cochains on `BG` with local coefficients as equivariant functions

Let `G` be a topological group, `EG → BG` the orbit map of Milnor's countable join and `M` a
representation of the group of components of `G`. A cochain `c` on `BG` with values in the system of
local coefficients given by `M` assigns to every singular simplex `e` of `EG` an element of `M`, the
value of `c` on the image of `e` in `BG`, evaluated at the initial vertex of `e`
(`TopComb.JoinBorel.liftValue`). In these terms

* the coboundary is the alternating sum over the faces of `e`
  (`TopComb.JoinBorel.liftValue_d`);
* the product with a cochain `a` of `BG` with values in `k` is the usual product by front and back
  faces (`TopComb.JoinBorel.liftValue_cochainProduct`);
* for a discrete group `G` the cochains correspond to the functions `f` on the singular simplices of
  `EG` with `f (g e) = g f(e)` (`TopComb.JoinBorel.exists_liftValue`).

Moreover, for an exact sequence `N → M → Q` of representations with `N → M` injective and `M → Q`
surjective the sequence `Hᵖ(BG; N) → Hᵖ(BG; M) → Hᵖ(BG; Q)` is exact
(`TopComb.JoinBorel.exists_cohomologyCoefficientMap_eq`).

References: K. S. Brown, *Cohomology of Groups*, Sections III.1 and III.6; A. Hatcher, *Algebraic
Topology*, Section 3.H.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity TauCeti.LocalCoefficientSystem

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-- The singular simplices of `EG`. -/
abbrev joinSimplices (G : Type) [TopologicalSpace G] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of (MilnorJoin G))

/-- The operation of a group element on the singular simplices of `EG`. -/
def joinSmul (g : G) : joinSimplices G ⟶ joinSimplices G :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fun e ↦ g • e, continuous_const_smul g⟩)

theorem singularSimplex_joinSmul (g : G) {p : ℕ} (e : (joinSimplices G) _⦋p⦌) (t : TopSimplex p) :
    singularSimplex ((joinSmul g).app _ e) t = g • singularSimplex e t := rfl

theorem singularQuotient_joinSmul (g : G) {p : ℕ} (e : (joinSimplices G) _⦋p⦌) :
    (singularQuotient G).app _ ((joinSmul g).app _ e) = (singularQuotient G).app _ e :=
  singularSimplex.injective (ContinuousMap.ext fun _ ↦
    Quotient.sound (s := MulAction.orbitRel G (MilnorJoin G)) ⟨g, rfl⟩)

theorem initialPoint_joinSmul (g : G) {p : ℕ} (e : (joinSimplices G) _⦋p⦌) :
    initialPoint ((joinSmul g).app _ e) = g • initialPoint e := by
  rw [initialPoint_eq, initialPoint_eq, singularSimplex_joinSmul]

/-- Every singular simplex of `BG` lifts to `EG`. -/
theorem surjective_singularQuotient (p : ℕ) :
    Function.Surjective ((singularQuotient G).app (op ⦋p⦌)) := fun σ ↦ by
  obtain ⟨e, he⟩ := exists_lift (K := TopSimplex p) (G := G) (singularSimplex σ)
  refine ⟨singularSimplex.symm e, singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)⟩
  exact he t

/-- For a discrete group two lifts of a singular simplex of `BG` differ by an element of the
group. -/
theorem exists_joinSmul_eq [DiscreteTopology G] {p : ℕ} {e e' : (joinSimplices G) _⦋p⦌}
    (h : (singularQuotient G).app _ e = (singularQuotient G).app _ e') :
    ∃ g : G, (joinSmul g).app _ e = e' := by
  obtain ⟨γ, hγ⟩ := exists_continuous_smul_eq (singularSimplex e) (singularSimplex e')
    fun t ↦ DFunLike.congr_fun (congrArg singularSimplex h) t
  refine ⟨γ (StdSimplex.single 0), singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)⟩
  rw [singularSimplex_joinSmul, ← hγ t]
  exact congrArg (· • singularSimplex e t) (γ.continuous.isConst_of_preconnectedSpace _ _)

section Values

variable {M : Type} [AddCommGroup M] [Module k M]
  (ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M)

/-- **The value of a cochain on a singular simplex of `EG`**: the value on the image of `e` in `BG`,
evaluated at the initial vertex of `e`. -/
def liftValue {p : ℕ} (e : (joinSimplices G) _⦋p⦌) : (cochainComplex (componentSystem ρ)).X p →ₗ[k]
    M :=
  (fibreEval ρ (initialPoint e) (mk_initialPoint e)).toLinearMap ∘ₗ
    cochainComplexEval (componentSystem ρ) p ((singularQuotient G).app _ e)

theorem liftValue_apply {p : ℕ} (e : (joinSimplices G) _⦋p⦌)
    (c : (cochainComplex (componentSystem ρ)).X p) :
    liftValue ρ e c = fibreEval ρ (initialPoint e) (mk_initialPoint e)
      (cochainComplexEval (componentSystem ρ) p ((singularQuotient G).app _ e) c) := rfl

/-- A cochain is determined by its values on the singular simplices of `EG`. -/
theorem liftValue_ext {p : ℕ} {c c' : (cochainComplex (componentSystem ρ)).X p}
    (h : ∀ e, liftValue ρ e c = liftValue ρ e c') : c = c' := by
  refine cochainComplex_ext _ fun σ ↦ ?_
  obtain ⟨e, rfl⟩ := surjective_singularQuotient p σ
  exact (fibreEval ρ (initialPoint e) (mk_initialPoint e)).injective (h e)

/-- The values are equivariant. -/
theorem liftValue_joinSmul (g : G) {p : ℕ} (e : (joinSimplices G) _⦋p⦌)
    (c : (cochainComplex (componentSystem ρ)).X p) :
    liftValue ρ ((joinSmul g).app _ e) c = ρ (QuotientGroup.mk g) (liftValue ρ e c) := by
  have key : ∀ (σ : (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) _⦋p⦌)
      (h : (singularQuotient G).app _ e = σ)
      (h₁ : Quotient.mk _ (initialPoint ((joinSmul g).app _ e)) = (initialVertex σ).as),
      fibreEval ρ (initialPoint ((joinSmul g).app _ e)) h₁
          (cochainComplexEval (componentSystem ρ) p σ c) =
        ρ (QuotientGroup.mk g) (liftValue ρ e c) := by
    rintro _ rfl h₁
    exact fibreEval_smul ρ _ _ (mk_initialPoint e) h₁ (initialPoint_joinSmul g e) _
  exact key _ (singularQuotient_joinSmul g e).symm _

/-- The value on a face, transported to the initial vertex. -/
theorem fibreEval_localFace {m p : ℕ} (α : ⦋m⦌ ⟶ ⦋p⦌) (e : (joinSimplices G) _⦋p⦌)
    (c : (cochainComplex (componentSystem ρ)).X m) :
    fibreEval ρ (initialPoint e) (mk_initialPoint e)
      (localFace (componentSystem ρ) α ((singularQuotient G).app _ e) c) =
        liftValue ρ ((joinSimplices G).map α.op e) c := by
  have h₁ : inv (vertexTransport α.op ((singularQuotient G).app (op ⦋p⦌) e)) =
      (FundamentalGroupoid.map (⟨Quotient.mk _, continuous_quotient_mk'⟩ :
        C(MilnorJoin G, MilnorJoin.Base G))).map (inv (vertexTransport α.op e)) := by
    rw [Functor.map_inv]
    refine congrArg (fun f ↦ inv f) ?_
    exact (map_vertexTransport (TopCat.ofHom (⟨Quotient.mk _, continuous_quotient_mk'⟩ :
      C(MilnorJoin G, MilnorJoin.Base G))) α.op e).symm
  refine (congrArg (fun f ↦ fibreEval ρ (initialPoint e) rfl ((componentSystem ρ).map f
    (cochainComplexEval (componentSystem ρ) m
      ((TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))).map α.op
        ((singularQuotient G).app _ e)) c))) h₁).trans ?_
  exact fibreEval_componentSystem_map ρ _ _

/-- **The coboundary** in terms of the values on the singular simplices of `EG`. -/
theorem liftValue_d {p : ℕ} (c : (cochainComplex (componentSystem ρ)).X p)
    (e : (joinSimplices G) _⦋p + 1⦌) :
    liftValue ρ e ((cochainComplex (componentSystem ρ)).d p (p + 1) c) =
      moduleCobd (joinSimplices G) (ModuleCat.of k M) p (fun e ↦ liftValue ρ e c) e := by
  let E : (componentSystem ρ).obj (initialVertex ((singularQuotient G).app _ e)) →ₗ[k] M :=
    (fibreEval ρ (initialPoint e) (mk_initialPoint e)).toLinearMap
  have h₁ := (localFace_id (componentSystem ρ) ((singularQuotient G).app _ e)
    ((cochainComplex (componentSystem ρ)).d p (p + 1) c)).symm.trans
      (localFace_d (componentSystem ρ) (𝟙 _) ((singularQuotient G).app _ e) c)
  refine (congrArg E h₁).trans ((map_sum E _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ ↦ (map_zsmul E _ _).trans (congrArg _ ?_)
  rw [Category.comp_id]
  exact fibreEval_localFace ρ (SimplexCategory.δ i) e c

/-- **The product with a cochain of `BG`** in terms of the values on the singular simplices of
`EG`. -/
theorem liftValue_localCup {s q n : ℕ} (h : s + q = n)
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s)
    (c : (cochainComplex (componentSystem ρ)).X q) (e : (joinSimplices G) _⦋n⦌) :
    liftValue ρ e (localCup (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
        (λ_ (componentSystem ρ)).hom h (constantCocycle _ a).1 c) =
      (show k from a.1 ((singularQuotient G).app _ (simplexFront s (by omega) e))) •
        liftValue ρ (simplexBack s q h.le e) c := by
  have h₁ : localFace ((constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
      (SimplexCategory.subinterval 0 s (by omega)) ((singularQuotient G).app _ e)
        (constantCocycle _ a).1 = a.1 ((singularQuotient G).app _ (simplexFront s (by omega) e)) :=
    (cochainComplexEval_constantCocycle _ a _).trans
      (congrArg a.1 (NatTrans.naturality_apply (singularQuotient G) _ e).symm)
  let E : (componentSystem ρ).obj (initialVertex ((singularQuotient G).app _ e)) →ₗ[k] M :=
    (fibreEval ρ (initialPoint e) (mk_initialPoint e)).toLinearMap
  have h₂ := cochainComplexEval_localCup
    (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
    (λ_ (componentSystem ρ)).hom h (constantCocycle _ a).1 c ((singularQuotient G).app _ e)
  refine (congrArg E h₂).trans ?_
  refine (congrArg (fun z ↦ E (fibrePairing
    (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
      (λ_ (componentSystem ρ)).hom _ z _)) h₁).trans ?_
  exact (map_smul E _ _).trans (congrArg _ (fibreEval_localFace ρ _ e c))

/-- **Cochains from equivariant functions.** For a discrete group `G` every function `f` on the
singular simplices of `EG` with `f (g e) = g f(e)` is the function of values of a cochain. -/
theorem exists_liftValue [DiscreteTopology G] {p : ℕ} (f : (joinSimplices G) _⦋p⦌ → M)
    (hf : ∀ g e, f ((joinSmul g).app _ e) = ρ (QuotientGroup.mk g) (f e)) :
    ∃ c : (cochainComplex (componentSystem ρ)).X p, ∀ e, liftValue ρ e c = f e := by
  choose l hl using surjective_singularQuotient (G := G) p
  let c := (cochainComplexXIso (componentSystem ρ) p).inv fun σ ↦
    (fibreEval ρ (initialPoint (l σ))
      ((mk_initialPoint (l σ)).trans (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ)))).symm
        (f (l σ))
  have hc (σ) : liftValue ρ (l σ) c = f (l σ) := by
    have key : ∀ τ (h : τ = σ) (h₁ : Quotient.mk _ (initialPoint (l σ)) = (initialVertex τ).as),
        fibreEval ρ (initialPoint (l σ)) h₁ (cochainComplexEval (componentSystem ρ) p τ c) =
          f (l σ) := by
      rintro _ rfl h₁
      refine (congrArg (fibreEval ρ (initialPoint (l _)) h₁)
        (cochainComplexXIso_inv_eval (componentSystem ρ) p _ _)).trans ?_
      exact LinearEquiv.apply_symm_apply _ _
    exact key _ (hl σ) _
  refine ⟨c, fun e ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_joinSmul_eq (hl ((singularQuotient G).app _ e))
  rw [← hg, liftValue_joinSmul, hc, hf]

/-- The product of a cocycle of `BG` with values in `k` and a cochain with values in `M`. -/
def cochainProduct {s q : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s)
    (c : (cochainComplex (componentSystem ρ)).X q) :
    (cochainComplex (componentSystem ρ)).X (s + q) :=
  localCup (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
    (λ_ (componentSystem ρ)).hom rfl (constantCocycle _ a).1 c

theorem liftValue_cochainProduct {s q : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s)
    (c : (cochainComplex (componentSystem ρ)).X q) (e : (joinSimplices G) _⦋s + q⦌) :
    liftValue ρ e (cochainProduct ρ a c) =
      (show k from a.1 ((singularQuotient G).app _ (simplexFront s (by omega) e))) •
        liftValue ρ (simplexBack s q le_rfl e) c :=
  liftValue_localCup ρ rfl a c e

theorem d_cochainProduct {s q : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s)
    {c : (cochainComplex (componentSystem ρ)).X q}
    (hc : (cochainComplex (componentSystem ρ)).d q (q + 1) c = 0) :
    (cochainComplex (componentSystem ρ)).d (s + q) (s + q + 1) (cochainProduct ρ a c) = 0 :=
  d_localCup_eq_zero _ rfl (constantCocycle _ a).2.2 hc

/-- **The product** of a class `ξ ∈ Hˢ(BG; k)` and the classes of `H^q(BG; M)`. -/
def coefficientProduct {s : ℕ} (ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) (q : ℕ) :
    (componentSystem ρ).cohomology q →ₗ[k] (componentSystem ρ).cohomology (s + q) :=
  localCupProduct (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
    (λ_ (componentSystem ρ)).hom rfl (constantCohomologyEquiv _ kk s ξ)

/-- The product of the classes of two cocycles is the class of their product. -/
theorem coefficientProduct_kerClass {s q : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s)
    (c : (cochainComplex (componentSystem ρ)).X q)
    (hc : (cochainComplex (componentSystem ρ)).d q (q + 1) c = 0) :
    coefficientProduct ρ (normalizedClass _ kk s a) q (kerClass c hc) =
      kerClass (cochainProduct ρ a c) (d_cochainProduct ρ a hc) := by
  refine (congrArg (fun z ↦ localCupProduct (λ_ (componentSystem ρ)).hom rfl z (kerClass c hc))
    (constantCohomologyEquiv_normalizedClass _ a)).trans ?_
  exact localCupProduct_kerClass _ rfl _ (constantCocycle _ a).2.2 c hc

end Values

/-! ### Homomorphisms of representations -/

section Maps

variable {N M Q : Type} [AddCommGroup N] [Module k N] [AddCommGroup M] [Module k M]
  [AddCommGroup Q] [Module k Q]
  {τ : Representation k (G ⧸ Subgroup.pathComponentOne G) N}
  {ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M}
  {σ : Representation k (G ⧸ Subgroup.pathComponentOne G) Q}
  (η : M →ₗ[k] Q) (hη : ∀ a m, η (ρ a m) = σ a (η m))
  (ι : N →ₗ[k] M) (hι : ∀ a m, ι (τ a m) = ρ a (ι m))

theorem liftValue_coefficientMap {p : ℕ} (c : (cochainComplex (componentSystem ρ)).X p)
    (e : (joinSimplices G) _⦋p⦌) :
    liftValue σ e ((cochainComplexCoefficientMap (componentSystemMap η hη)).f p c) =
      η (liftValue ρ e c) :=
  congrArg (fibreEval σ (initialPoint e) (mk_initialPoint e))
    (cochainComplexCoefficientMap_eval (componentSystemMap η hη) p c _)

theorem surjective_cochainComplexCoefficientMap (h : Function.Surjective η) (p : ℕ) :
    Function.Surjective ((cochainComplexCoefficientMap (componentSystemMap η hη)).f p) := by
  intro w
  choose l hl using surjective_singularQuotient (G := G) p
  choose m hm using fun σ' ↦ h (fibreEval σ (initialPoint (l σ'))
    ((mk_initialPoint (l σ')).trans (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ')))
      (cochainComplexEval (componentSystem σ) p σ' w))
  refine ⟨(cochainComplexXIso (componentSystem ρ) p).inv fun σ' ↦ (fibreEval ρ (initialPoint (l σ'))
    ((mk_initialPoint (l σ')).trans (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ')))).symm (m σ'),
      cochainComplex_ext _ fun σ' ↦ ?_⟩
  refine (fibreEval σ (initialPoint (l σ')) ((mk_initialPoint (l σ')).trans
    (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ')))).injective ?_
  refine Eq.trans ?_ (hm σ')
  refine (congrArg (fibreEval σ (initialPoint (l σ')) _)
    ((cochainComplexCoefficientMap_eval (componentSystemMap η hη) p _ σ').trans
      (congrArg _ (cochainComplexXIso_inv_eval (componentSystem ρ) p _ σ')))).trans ?_
  exact congrArg η (LinearEquiv.apply_symm_apply (fibreEval ρ (initialPoint (l σ')) _) _)

theorem injective_cochainComplexCoefficientMap (h : Function.Injective ι) (p : ℕ) :
    Function.Injective ((cochainComplexCoefficientMap (componentSystemMap ι hι)).f p) :=
  fun c c' hc ↦ liftValue_ext τ fun e ↦ h (by
    rw [← liftValue_coefficientMap ι hι, ← liftValue_coefficientMap ι hι, hc])

/-- A cochain whose image is zero comes from a cochain with values in the kernel. -/
theorem exists_cochainComplexCoefficientMap_eq (h : ∀ m, η m = 0 → m ∈ ι.range) {p : ℕ}
    (c : (cochainComplex (componentSystem ρ)).X p)
    (hc : (cochainComplexCoefficientMap (componentSystemMap η hη)).f p c = 0) :
    ∃ y, (cochainComplexCoefficientMap (componentSystemMap ι hι)).f p y = c := by
  choose l hl using surjective_singularQuotient (G := G) p
  have h₁ (σ' : (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) _⦋p⦌) :
      ∃ n, ι n = fibreEval ρ (initialPoint (l σ'))
        ((mk_initialPoint (l σ')).trans (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ')))
          (cochainComplexEval (componentSystem ρ) p σ' c) := by
    refine h _ ?_
    have h₂ := (cochainComplexCoefficientMap_eval (componentSystemMap η hη) p c σ').symm.trans
      ((congrArg _ hc).trans (map_zero _))
    exact (congrArg (fibreEval σ (initialPoint (l σ')) ((mk_initialPoint (l σ')).trans
      (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ')))) h₂).trans (map_zero _)
  choose n hn using h₁
  refine ⟨(cochainComplexXIso (componentSystem τ) p).inv fun σ' ↦ (fibreEval τ (initialPoint (l σ'))
    ((mk_initialPoint (l σ')).trans (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ')))).symm (n σ'),
      cochainComplex_ext _ fun σ' ↦ ?_⟩
  refine (fibreEval ρ (initialPoint (l σ')) ((mk_initialPoint (l σ')).trans
    (congrArg (fun σ ↦ (initialVertex σ).as) (hl σ')))).injective ?_
  refine Eq.trans ?_ (hn σ')
  refine (congrArg (fibreEval ρ (initialPoint (l σ')) _)
    ((cochainComplexCoefficientMap_eval (componentSystemMap ι hι) p _ σ').trans
      (congrArg _ (cochainComplexXIso_inv_eval (componentSystem τ) p _ σ')))).trans ?_
  exact congrArg ι (LinearEquiv.apply_symm_apply (fibreEval τ (initialPoint (l σ')) _) _)

theorem cohomologyCoefficientMap_kerClass {p : ℕ} (c : (cochainComplex (componentSystem ρ)).X p)
    (hc : (cochainComplex (componentSystem ρ)).d p (p + 1) c = 0) :
    cohomologyCoefficientMap (componentSystemMap η hη) p (kerClass c hc) =
      kerClass ((cochainComplexCoefficientMap (componentSystemMap η hη)).f p c)
        (d_f_eq_zero _ hc) := by
  rw [cohomologyCoefficientMap_eq]
  exact homologyMap_kerClass _ c hc

/-- **Exactness of the cohomology with local coefficients.** Let `N → M → Q` be an exact sequence of
representations with `N → M` injective and `M → Q` surjective. A class of `Hᵖ(BG; M)` with image
zero in `Hᵖ(BG; Q)` is the image of a class of `Hᵖ(BG; N)`. -/
theorem exists_cohomologyCoefficientMap_eq (hs : Function.Surjective η)
    (hi : Function.Injective ι) (h : ∀ m, η m = 0 ↔ m ∈ ι.range) {p : ℕ}
    (u : (componentSystem ρ).cohomology p)
    (hu : cohomologyCoefficientMap (componentSystemMap η hη) p u = 0) :
    ∃ v, cohomologyCoefficientMap (componentSystemMap ι hι) p v = u := by
  obtain ⟨c, hc, rfl⟩ := exists_kerClass u
  let F := cochainComplexCoefficientMap (componentSystemMap η hη)
  let I := cochainComplexCoefficientMap (componentSystemMap ι hι)
  obtain ⟨w, hw⟩ := (kerClass_eq_zero_iff _ _).1
    ((cohomologyCoefficientMap_kerClass η hη c hc).symm.trans hu)
  obtain ⟨w, rfl⟩ := surjective_cochainComplexCoefficientMap η hη hs _ w
  let c' := c - (cochainComplex (componentSystem ρ)).d (p - 1) p w
  have hc' : F.f p c' = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hw.symm.trans (ConcreteCategory.congr_hom (F.comm (p - 1) p) w)
  obtain ⟨y, hy⟩ := exists_cochainComplexCoefficientMap_eq η hη ι hι (fun m ↦ (h m).1) c' hc'
  have hdd : (cochainComplex (componentSystem ρ)).d p (p + 1)
      ((cochainComplex (componentSystem ρ)).d (p - 1) p w) = 0 :=
    ConcreteCategory.congr_hom ((cochainComplex (componentSystem ρ)).d_comp_d (p - 1) p (p + 1)) w
  have hd' : (cochainComplex (componentSystem ρ)).d p (p + 1) c' = 0 := by
    rw [map_sub, hc, hdd, sub_zero]
  have hd : (cochainComplex (componentSystem τ)).d p (p + 1) y = 0 := by
    refine injective_cochainComplexCoefficientMap ι hι hi (p + 1) ?_
    refine (ConcreteCategory.congr_hom (I.comm p (p + 1)) y).symm.trans ?_
    exact ((congrArg _ hy).trans hd').trans (map_zero _).symm
  refine ⟨kerClass y hd, (cohomologyCoefficientMap_kerClass ι hι y hd).trans
    ((kerClass_eq_iff _ _).2 ⟨-w, ?_⟩)⟩
  rw [map_neg]
  exact ((congrArg (· - c) hy).trans (sub_sub_cancel_left c _)).symm

/-- **The product with a class of `BG`** is natural in the coefficients. -/
theorem cohomologyCoefficientMap_coefficientProduct {s : ℕ}
    (ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) {q : ℕ}
    (u : (componentSystem ρ).cohomology q) :
    cohomologyCoefficientMap (componentSystemMap η hη) (s + q) (coefficientProduct ρ ξ q u) =
      coefficientProduct σ ξ q (cohomologyCoefficientMap (componentSystemMap η hη) q u) := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass ξ
  obtain ⟨c, hc, rfl⟩ := exists_kerClass u
  let F := cochainComplexCoefficientMap (componentSystemMap η hη)
  have h₁ : cohomologyCoefficientMap (componentSystemMap η hη) q (kerClass c hc) =
      kerClass (F.f q c) (d_f_eq_zero F hc) := cohomologyCoefficientMap_kerClass η hη c hc
  rw [h₁, coefficientProduct_kerClass, coefficientProduct_kerClass]
  refine (cohomologyCoefficientMap_kerClass η hη _ _).trans
    (kerClass_congr (liftValue_ext σ fun e ↦ ?_) _)
  refine (liftValue_coefficientMap η hη _ e).trans ?_
  refine (congrArg η (liftValue_cochainProduct ρ a c e)).trans ((map_smul η _ _).trans ?_)
  refine Eq.trans ?_ (liftValue_cochainProduct σ a _ e).symm
  exact congrArg _ (liftValue_coefficientMap η hη c _).symm

end Maps

end TopComb.JoinBorel
