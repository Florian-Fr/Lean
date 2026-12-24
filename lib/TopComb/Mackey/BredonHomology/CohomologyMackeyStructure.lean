module

public import TopComb.Mackey.BredonHomology.MackeyStructure
public import TopComb.Mackey.BredonHomology.CochainTransfer

/-!
# The Mackey structure on Bredon cohomology

For a Mackey functor `M` of a finite group `G`, the transfers on cochains make the Bredon
cohomology theory into a theory with a Mackey structure (T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, II (9.6), p. 163): `MackeyFunctor.bredonCohomologyMackeyStructure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u w

variable {G : Type u} [Group G]

open GSpacePair FinGSet

section NatTrans

variable {E : Type*} [Category* E] (H : (GSpacePair G)ᵒᵖ ⥤ E) {S T U : Action FintypeCat.{u} G}

/-- A natural transformation `H(S × (X, A)) → H(T × (X, A))` of contravariant functors of the pair
`(X, A)`, given by its components. -/
def prodNatTrans (t : ∀ P : GSpacePair G, H.obj (op (prodObj S P)) ⟶ H.obj (op (prodObj T P)))
    (ht : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 S) h).op ≫ t P = t Q ≫ H.map (prodMap (𝟙 T) h).op) :
    (setProd.obj S).op ⋙ H ⟶ (setProd.obj T).op ⋙ H where
  app X := t X.unop
  naturality _ _ h := ht h.unop

theorem prodNatTrans_eq_id
    (t : ∀ P : GSpacePair G, H.obj (op (prodObj S P)) ⟶ H.obj (op (prodObj S P)))
    (ht : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 S) h).op ≫ t P = t Q ≫ H.map (prodMap (𝟙 S) h).op)
    (h : ∀ P, t P = 𝟙 _) : prodNatTrans H t ht = 𝟙 _ :=
  NatTrans.ext (funext fun X => h X.unop)

theorem prodNatTrans_eq_comp
    (t : ∀ P : GSpacePair G, H.obj (op (prodObj S P)) ⟶ H.obj (op (prodObj T P)))
    (ht : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 S) h).op ≫ t P = t Q ≫ H.map (prodMap (𝟙 T) h).op)
    (t' : ∀ P : GSpacePair G, H.obj (op (prodObj T P)) ⟶ H.obj (op (prodObj U P)))
    (ht' : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 T) h).op ≫ t' P = t' Q ≫ H.map (prodMap (𝟙 U) h).op)
    (t'' : ∀ P : GSpacePair G, H.obj (op (prodObj S P)) ⟶ H.obj (op (prodObj U P)))
    (ht'' : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 S) h).op ≫ t'' P = t'' Q ≫ H.map (prodMap (𝟙 U) h).op)
    (h : ∀ P, t'' P = t P ≫ t' P) :
    prodNatTrans H t'' ht'' = prodNatTrans H t ht ≫ prodNatTrans H t' ht' :=
  NatTrans.ext (funext fun X => h X.unop)

/-- The map of sequences `H(S × X, S × A) → H(S × X, ∅) → H(S × A, ∅)` induced by a natural
transformation. -/
def prodCosequenceMap [HasZeroMorphisms E]
    (t : ∀ P : GSpacePair G, H.obj (op (prodObj S P)) ⟶ H.obj (op (prodObj T P)))
    (ht : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 S) h).op ≫ t P = t Q ≫ H.map (prodMap (𝟙 T) h).op) (P : GSpacePair G)
    (zS : H.map (prodObj S P).toPairMap.op ≫ H.map (prodObj S P).inclMap.op = 0)
    (zT : H.map (prodObj T P).toPairMap.op ≫ H.map (prodObj T P).inclMap.op = 0) :
    ShortComplex.mk _ _ zS ⟶ ShortComplex.mk _ _ zT where
  τ₁ := t P
  τ₂ := t ((absSpace G).obj P)
  τ₃ := H.map (prodAbsSubIso S P).inv.op ≫ t ((absSub G).obj P) ≫
    H.map (prodAbsSubIso T P).hom.op
  comm₁₂ := (ht ((spaceToPair G).app P)).symm
  comm₂₃ := by
    have h1 : H.map (prodObj S P).inclMap.op ≫ H.map (prodAbsSubIso S P).inv.op =
        H.map (prodMap (𝟙 S) ((subToSpace G).app P)).op := (H.map_comp _ _).symm
    have h2 : H.map (prodMap (𝟙 T) ((subToSpace G).app P)).op ≫
        H.map (prodAbsSubIso T P).hom.op = H.map (prodObj T P).inclMap.op :=
      (H.map_comp _ _).symm
    have h3 := ht ((subToSpace G).app P)
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).symm
    refine (congrArg (_ ≫ ·) h2.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3.symm).trans
      (Category.assoc _ _ _))

/-- Cancellation of an isomorphism in a composite, in the form used for the connecting
homomorphisms of cohomology. -/
theorem comp_cancel_iso' {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ C₁ C₂ : C} {t : A₁ ⟶ A₂}
    {d₁ : B₁ ⟶ C₁} {d₂ : B₂ ⟶ C₂} {e₁ : A₁ ⟶ B₁} {f₁ : B₁ ⟶ A₁} {e₂ : A₂ ⟶ B₂} {t' : C₁ ⟶ C₂}
    (h : d₁ ≫ t' = (f₁ ≫ t ≫ e₂) ≫ d₂) (he : e₁ ≫ f₁ = 𝟙 _) :
    t ≫ e₂ ≫ d₂ = (e₁ ≫ d₁) ≫ t' := by
  rw [Category.assoc, h]
  simp only [Category.assoc, reassoc_of% he]

/-- The compatibility of a natural transformation with connecting homomorphisms, deduced from the
naturality of the connecting homomorphisms for the map `prodCosequenceMap`. -/
theorem prodCosequenceMap_comp [HasZeroMorphisms E]
    (t : ∀ P : GSpacePair G, H.obj (op (prodObj S P)) ⟶ H.obj (op (prodObj T P)))
    (ht : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 S) h).op ≫ t P = t Q ≫ H.map (prodMap (𝟙 T) h).op) (P : GSpacePair G)
    (zS : H.map (prodObj S P).toPairMap.op ≫ H.map (prodObj S P).inclMap.op = 0)
    (zT : H.map (prodObj T P).toPairMap.op ≫ H.map (prodObj T P).inclMap.op = 0)
    {D : Type*} [Category* D] (h₀ h₁ : E ⥤ D)
    (dS : h₀.obj (H.obj (op ((absSub G).obj (prodObj S P)))) ⟶ h₁.obj (H.obj (op (prodObj S P))))
    (dT : h₀.obj (H.obj (op ((absSub G).obj (prodObj T P)))) ⟶ h₁.obj (H.obj (op (prodObj T P))))
    (hd : dS ≫ h₁.map (prodCosequenceMap H t ht P zS zT).τ₁ =
      h₀.map (prodCosequenceMap H t ht P zS zT).τ₃ ≫ dT) :
    h₀.map (t ((absSub G).obj P)) ≫ h₀.map (H.map (prodAbsSubIso T P).hom.op) ≫ dT =
      (h₀.map (H.map (prodAbsSubIso S P).hom.op) ≫ dS) ≫ h₁.map (t P) := by
  have h1 : H.map (prodAbsSubIso S P).hom.op ≫ H.map (prodAbsSubIso S P).inv.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  have h2 : h₀.map (prodCosequenceMap H t ht P zS zT).τ₃ =
      h₀.map (H.map (prodAbsSubIso S P).inv.op) ≫ h₀.map (t ((absSub G).obj P)) ≫
        h₀.map (H.map (prodAbsSubIso T P).hom.op) :=
    (h₀.map_comp _ _).trans (congrArg (_ ≫ ·) (h₀.map_comp _ _))
  exact comp_cancel_iso' (hd.trans (congrArg (· ≫ dT) h2))
    ((h₀.map_comp _ _).symm.trans ((congrArg h₀.map h1).trans (h₀.map_id _)))

/-- The Mackey axiom for natural transformations given by their components. -/
theorem prodNatTrans_mackey {U V : Action FintypeCat.{u} G} {K : U ⟶ T} {k : S ⟶ V}
    (t : ∀ P : GSpacePair G, H.obj (op (prodObj U P)) ⟶ H.obj (op (prodObj S P)))
    (ht : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 U) h).op ≫ t P = t Q ≫ H.map (prodMap (𝟙 S) h).op)
    (t' : ∀ P : GSpacePair G, H.obj (op (prodObj T P)) ⟶ H.obj (op (prodObj V P)))
    (ht' : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 T) h).op ≫ t' P = t' Q ≫ H.map (prodMap (𝟙 V) h).op) (P : GSpacePair G)
    (h : H.map (prodMap K (𝟙 P)).op ≫ t P = t' P ≫ H.map (prodMap k (𝟙 P)).op) :
    H.map ((setProd.map K).app P).op ≫ (prodNatTrans H t ht).app (op P) =
      (prodNatTrans H t' ht').app (op P) ≫ H.map ((setProd.map k).app P).op :=
  h

/-- The compatibility with connecting homomorphisms, for natural transformations given by their
components. -/
theorem prodNatTrans_δ (K : (GSpacePair G)ᵒᵖ ⥤ E) (d : (absSub G).op ⋙ H ⟶ K)
    (t : ∀ P : GSpacePair G, H.obj (op (prodObj S P)) ⟶ H.obj (op (prodObj T P)))
    (ht : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      H.map (prodMap (𝟙 S) h).op ≫ t P = t Q ≫ H.map (prodMap (𝟙 T) h).op)
    (t' : ∀ P : GSpacePair G, K.obj (op (prodObj S P)) ⟶ K.obj (op (prodObj T P)))
    (ht' : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      K.map (prodMap (𝟙 S) h).op ≫ t' P = t' Q ≫ K.map (prodMap (𝟙 T) h).op) (P : GSpacePair G)
    (h : t ((absSub G).obj P) ≫ H.map (prodAbsSubIso T P).hom.op ≫ d.app (op (prodObj T P)) =
      (H.map (prodAbsSubIso S P).hom.op ≫ d.app (op (prodObj S P))) ≫ t' P) :
    (prodNatTrans H t ht).app (op ((absSub G).obj P)) ≫ H.map (prodAbsSubIso T P).hom.op ≫
        d.app (op ((setProd.obj T).obj P)) =
      (H.map (prodAbsSubIso S P).hom.op ≫ d.app (op ((setProd.obj S).obj P))) ≫
        (prodNatTrans K t' ht').app (op P) :=
  h

theorem bijective_setProd_map (H : (GSpacePair G)ᵒᵖ ⥤ ModuleCat.{w} ℤ)
    {S T V : Action FintypeCat.{u} G} (i : S ⟶ V) (j : T ⟶ V) (P : GSpacePair G)
    (h : Function.Bijective fun x : H.obj (op (prodObj V P)) =>
      (H.map (prodMap i (𝟙 P)).op x, H.map (prodMap j (𝟙 P)).op x)) :
    Function.Bijective fun x : H.obj (op ((setProd.obj V).obj P)) =>
      (H.map ((setProd.map i).app P).op x, H.map ((setProd.map j).app P).op x) :=
  h

end NatTrans

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G) {S T U V : Action FintypeCat.{u} G}

/-- The transfer as a cochain map. -/
def cochainTransferHom (p : S ⟶ T) (P : GSpacePair G) :
    M.bredonCochains.obj (op (prodObj S P)) ⟶ M.bredonCochains.obj (op (prodObj T P)) where
  f n := ModuleCat.ofHom (M.cochainTransfer p P n).toIntLinearMap
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    exact ModuleCat.hom_ext (LinearMap.ext fun x => M.cochainTransfer_d p P i x)

theorem cochainTransferHom_id (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    M.cochainTransferHom (𝟙 S) P = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (M.cochainTransfer_id S P n) x)

theorem cochainTransferHom_comp (p : S ⟶ T) (q : T ⟶ U) (P : GSpacePair G) :
    M.cochainTransferHom (p ≫ q) P = M.cochainTransferHom p P ≫ M.cochainTransferHom q P :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (M.cochainTransfer_comp p q P n) x)

theorem cochainTransferHom_natural (p : S ⟶ T) {P Q : GSpacePair G} (h : P ⟶ Q) :
    M.bredonCochains.map (prodMap (𝟙 S) h).op ≫ M.cochainTransferHom p P =
      M.cochainTransferHom p Q ≫ M.bredonCochains.map (prodMap (𝟙 T) h).op :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    M.cochainTransfer_natural p h n x)

theorem cochainTransferHom_mackey {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hp : IsPullback F H h f) (P : GSpacePair G) :
    M.bredonCochains.map (prodMap H (𝟙 P)).op ≫ M.cochainTransferHom F P =
      M.cochainTransferHom f P ≫ M.bredonCochains.map (prodMap h (𝟙 P)).op :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    M.cochainTransfer_mackey hp P n x)

/-- The transfer `p_! : H^n(S × X, S × A; M) → H^n(T × X, T × A; M)` for a fixed pair. -/
def cohomologyTransferApp (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    (M.bredonCohomology n).obj (op (prodObj S P)) ⟶
      (M.bredonCohomology n).obj (op (prodObj T P)) :=
  (HomologicalComplex.homologyFunctor _ _ n).map (M.cochainTransferHom p P)

theorem cohomologyTransferApp_natural (p : S ⟶ T) {P Q : GSpacePair G} (h : P ⟶ Q) (n : ℕ) :
    (M.bredonCohomology n).map (prodMap (𝟙 S) h).op ≫ M.cohomologyTransferApp p P n =
      M.cohomologyTransferApp p Q n ≫ (M.bredonCohomology n).map (prodMap (𝟙 T) h).op :=
  map_comp_eq_map_comp (HomologicalComplex.homologyFunctor _ _ n) (M.cochainTransferHom_natural p h)

theorem cohomologyTransferApp_id (S : Action FintypeCat.{u} G) (P : GSpacePair G) (n : ℕ) :
    M.cohomologyTransferApp (𝟙 S) P n = 𝟙 _ :=
  (congrArg (HomologicalComplex.homologyFunctor _ _ n).map (M.cochainTransferHom_id S P)).trans
    ((HomologicalComplex.homologyFunctor _ _ n).map_id _)

theorem cohomologyTransferApp_comp (p : S ⟶ T) (q : T ⟶ U) (P : GSpacePair G) (n : ℕ) :
    M.cohomologyTransferApp (p ≫ q) P n =
      M.cohomologyTransferApp p P n ≫ M.cohomologyTransferApp q P n :=
  (congrArg (HomologicalComplex.homologyFunctor _ _ n).map (M.cochainTransferHom_comp p q P)).trans
    ((HomologicalComplex.homologyFunctor _ _ n).map_comp _ _)

theorem cohomologyTransferApp_mackey {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hp : IsPullback F H h f) (P : GSpacePair G) (n : ℕ) :
    (M.bredonCohomology n).map (prodMap H (𝟙 P)).op ≫ M.cohomologyTransferApp F P n =
      M.cohomologyTransferApp f P n ≫ (M.bredonCohomology n).map (prodMap h (𝟙 P)).op :=
  map_comp_eq_map_comp (HomologicalComplex.homologyFunctor _ _ n)
    (M.cochainTransferHom_mackey hp P)

/-- **The transfer `p_! : H^n(S × X, S × A; M) → H^n(T × X, T × A; M)`**, natural in `(X, A)`. -/
def cohomologyTransfer (p : S ⟶ T) (n : ℕ) :
    (setProd.obj S).op ⋙ M.bredonCohomology n ⟶ (setProd.obj T).op ⋙ M.bredonCohomology n :=
  prodNatTrans (M.bredonCohomology n) (fun P => M.cohomologyTransferApp p P n)
    fun h => M.cohomologyTransferApp_natural p h n

theorem cohomologyTransfer_id (S : Action FintypeCat.{u} G) (n : ℕ) :
    M.cohomologyTransfer (𝟙 S) n = 𝟙 _ :=
  prodNatTrans_eq_id (M.bredonCohomology n) (fun P => M.cohomologyTransferApp (𝟙 S) P n)
    (fun h => M.cohomologyTransferApp_natural (𝟙 S) h n) fun P => M.cohomologyTransferApp_id S P n

theorem cohomologyTransfer_comp (p : S ⟶ T) (q : T ⟶ U) (n : ℕ) :
    M.cohomologyTransfer (p ≫ q) n = M.cohomologyTransfer p n ≫ M.cohomologyTransfer q n :=
  prodNatTrans_eq_comp (M.bredonCohomology n) (fun P => M.cohomologyTransferApp p P n)
    (fun h => M.cohomologyTransferApp_natural p h n) (fun P => M.cohomologyTransferApp q P n)
    (fun h => M.cohomologyTransferApp_natural q h n)
    (fun P => M.cohomologyTransferApp (p ≫ q) P n)
    (fun h => M.cohomologyTransferApp_natural (p ≫ q) h n)
    fun P => M.cohomologyTransferApp_comp p q P n

/-- The transfer as a map of the short exact sequences of cochain complexes of the pairs
`(S × X, S × A)` and `(T × X, T × A)`. -/
def transferCosequenceMap (p : S ⟶ T) (P : GSpacePair G) :
    M.bredonCosequence (prodObj S P) ⟶ M.bredonCosequence (prodObj T P) :=
  prodCosequenceMap M.bredonCochains (fun P => M.cochainTransferHom p P)
    (fun h => M.cochainTransferHom_natural p h) P (M.bredonCosequence (prodObj S P)).zero
    (M.bredonCosequence (prodObj T P)).zero

theorem cohomologyTransfer_δ_aux (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    (M.shortExact_bredonCosequence (prodObj S P)).δ n (n + 1) rfl ≫
        (HomologicalComplex.homologyFunctor _ _ (n + 1)).map (M.transferCosequenceMap p P).τ₁ =
      (HomologicalComplex.homologyFunctor _ _ n).map (M.transferCosequenceMap p P).τ₃ ≫
        (M.shortExact_bredonCosequence (prodObj T P)).δ n (n + 1) rfl :=
  HomologicalComplex.HomologySequence.δ_naturality (M.transferCosequenceMap p P)
    (M.shortExact_bredonCosequence _) (M.shortExact_bredonCosequence _) n (n + 1) rfl

/-- The transfer commutes with the connecting homomorphisms. -/
theorem cohomologyTransfer_δ (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    M.cohomologyTransferApp p ((absSub G).obj P) n ≫
        (M.bredonCohomology n).map (prodAbsSubIso T P).hom.op ≫
          (M.shortExact_bredonCosequence (prodObj T P)).δ n (n + 1) rfl =
      ((M.bredonCohomology n).map (prodAbsSubIso S P).hom.op ≫
        (M.shortExact_bredonCosequence (prodObj S P)).δ n (n + 1) rfl) ≫
          M.cohomologyTransferApp p P (n + 1) :=
  prodCosequenceMap_comp M.bredonCochains (fun P => M.cochainTransferHom p P)
    (fun h => M.cochainTransferHom_natural p h) P (M.bredonCosequence (prodObj S P)).zero
    (M.bredonCosequence (prodObj T P)).zero (HomologicalComplex.homologyFunctor _ _ n)
    (HomologicalComplex.homologyFunctor _ _ (n + 1))
    ((M.shortExact_bredonCosequence (prodObj S P)).δ n (n + 1) rfl)
    ((M.shortExact_bredonCosequence (prodObj T P)).δ n (n + 1) rfl)
    (M.cohomologyTransfer_δ_aux p P n)

theorem cohomologyTransfer_additive [Finite G] (c : BinaryCofan S T) (hc : IsColimit c)
    (P : GSpacePair G) (n : ℕ) :
    Function.Bijective fun x : (M.bredonCohomology n).obj (op (prodObj c.pt P)) =>
      ((M.bredonCohomology n).map (prodMap c.inl (𝟙 P)).op x,
        (M.bredonCohomology n).map (prodMap c.inr (𝟙 P)).op x) := by
  obtain ⟨hi, hj, hcompl⟩ := injective_isCompl_of_isColimit c hc
  have : Mono c.inl := injective_toHom_of_mono hi
  have : Mono c.inr := injective_toHom_of_mono hj
  have hd : ∀ s t, BurnsideCat.toHom c.inl s ≠ BurnsideCat.toHom c.inr t := fun s t =>
    Set.disjoint_iff_forall_ne.1 hcompl.disjoint ⟨s, rfl⟩ ⟨t, rfl⟩
  refine bijective_pair_of_relations _ _
    (M.cohomologyTransferApp c.inl P n)
    (M.cohomologyTransferApp c.inr P n) ?_ ?_ ?_ ?_ ?_
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_id _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.map_cochainTransfer_of_mono c.inl P k x)
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_id _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.map_cochainTransfer_of_mono c.inr P k x)
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_zero _ _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.map_cochainTransfer_of_disjoint c.inl c.inr hd P k x)
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_zero _ _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.map_cochainTransfer_of_disjoint c.inr c.inl (fun s t => (hd t s).symm) P k x)
  · refine (congrArg₂ (· + ·) (HomologicalComplex.homologyMap_comp _ _ n).symm
      (HomologicalComplex.homologyMap_comp _ _ n).symm).trans
        ((HomologicalComplex.homologyMap_add _ _ n).symm.trans (Eq.trans (congrArg
          (fun φ => HomologicalComplex.homologyMap φ n) ?_)
            (HomologicalComplex.homologyMap_id _ n)))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.cochainTransfer_map_add c.inl c.inr hi hj hcompl P k x)

theorem cohomologyTransfer_mackey {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hp : IsPullback F H h f) (P : GSpacePair G) (n : ℕ) :
    (M.bredonCohomology n).map ((setProd.map H).app P).op ≫
        (M.cohomologyTransfer F n).app (op P) =
      (M.cohomologyTransfer f n).app (op P) ≫
        (M.bredonCohomology n).map ((setProd.map h).app P).op :=
  prodNatTrans_mackey (M.bredonCohomology n) (fun P => M.cohomologyTransferApp F P n)
    (fun h => M.cohomologyTransferApp_natural F h n) (fun P => M.cohomologyTransferApp f P n)
    (fun h => M.cohomologyTransferApp_natural f h n) P (M.cohomologyTransferApp_mackey hp P n)

theorem cohomologyTransfer_bredonCoδ (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    (M.cohomologyTransfer p n).app (op ((absSub G).obj P)) ≫
        (M.bredonCohomology n).map (prodAbsSubIso T P).hom.op ≫
          (M.bredonCoδ n).app (op ((setProd.obj T).obj P)) =
      ((M.bredonCohomology n).map (prodAbsSubIso S P).hom.op ≫
        (M.bredonCoδ n).app (op ((setProd.obj S).obj P))) ≫
          (M.cohomologyTransfer p (n + 1)).app (op P) :=
  prodNatTrans_δ (M.bredonCohomology n) (M.bredonCohomology (n + 1)) (M.bredonCoδ n)
    (fun P => M.cohomologyTransferApp p P n) (fun h => M.cohomologyTransferApp_natural p h n)
    (fun P => M.cohomologyTransferApp p P (n + 1))
    (fun h => M.cohomologyTransferApp_natural p h (n + 1)) P (M.cohomologyTransfer_δ p P n)

/-- The transfers on Bredon cohomology in all integral degrees. -/
def cohomologyTransferInt : ∀ (q : ℤ) {S T : Action FintypeCat.{u} G}, (S ⟶ T) →
    ((setProd.obj S).op ⋙ extendFunctorsByZero M.bredonCohomology q ⟶
      (setProd.obj T).op ⋙ extendFunctorsByZero M.bredonCohomology q)
  | Int.ofNat n, _, _, p => M.cohomologyTransfer p n
  | Int.negSucc _, _, _, _ => 0

variable [Finite G]

/-- **The Mackey structure on Bredon cohomology** (tom Dieck, *Transformation Groups*,
II (9.6)). -/
def bredonCohomologyMackeyStructure : M.bredonCohomologyTheory.MackeyStructure where
  transfer := M.cohomologyTransferInt
  transfer_id q S := match q with
    | Int.ofNat n => M.cohomologyTransfer_id S n
    | Int.negSucc _ => rfl
  transfer_comp q _ _ _ f g := match q with
    | Int.ofNat n => M.cohomologyTransfer_comp f g n
    | Int.negSucc _ => rfl
  transfer_δ q _ _ f P := match q with
    | Int.ofNat n => M.cohomologyTransfer_bredonCoδ f P n
    | Int.negSucc _ => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain rfl : x = 0 := Subsingleton.elim (α := PUnit) _ _
      exact (map_zero _).trans (map_zero _).symm
  mackey q _ _ _ _ _ _ _ _ h P := match q with
    | Int.ofNat n => M.cohomologyTransfer_mackey h P n
    | Int.negSucc _ => rfl
  additive q _ _ c hc P := match q with
    | Int.ofNat n => bijective_setProd_map (M.bredonCohomology n) c.inl c.inr P
        (M.cohomologyTransfer_additive c hc P n)
    | Int.negSucc _ => ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

end MackeyFunctor

end TopComb
