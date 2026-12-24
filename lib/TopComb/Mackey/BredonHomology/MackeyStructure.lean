module

public import TopComb.Mackey.BredonHomology.BredonTheory
public import TopComb.Mackey.BredonHomology.ChainTransfer

/-!
# The Mackey structure on Bredon homology

For a Mackey functor `M` of a finite group `G`, the transfers on chains make the Bredon homology
theory into a theory with a Mackey structure (T. tom Dieck, *Transformation Groups*, de Gruyter
1987, II (9.6), p. 163): `MackeyFunctor.bredonHomologyMackeyStructure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u w

/-- The relations of a direct sum decomposition of an abelian group. -/
theorem bijective_pair_of_relations {X A B : ModuleCat.{w} ℤ} (a : X ⟶ A) (b : X ⟶ B) (a' : A ⟶ X)
    (b' : B ⟶ X) (h₁ : a' ≫ a = 𝟙 A) (h₂ : b' ≫ b = 𝟙 B) (h₃ : a' ≫ b = 0) (h₄ : b' ≫ a = 0)
    (h₅ : a ≫ a' + b ≫ b' = 𝟙 X) : Function.Bijective fun x : X => (a x, b x) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => a' y.1 + b' y.2,
    fun x => ConcreteCategory.congr_hom h₅ x, fun y => Prod.ext ?_ ?_⟩
  · refine (map_add a.hom _ _).trans ((congrArg₂ (· + ·) (ConcreteCategory.congr_hom h₁ y.1)
      (ConcreteCategory.congr_hom h₄ y.2)).trans (add_zero _))
  · refine (map_add b.hom _ _).trans ((congrArg₂ (· + ·) (ConcreteCategory.congr_hom h₃ y.1)
      (ConcreteCategory.congr_hom h₂ y.2)).trans (zero_add _))

variable {G : Type u} [Group G]

open GSpacePair FinGSet

/-- The summands of a coproduct of finite `G`-sets are complementary subsets. -/
theorem injective_isCompl_of_isColimit [Finite G] {S T : Action FintypeCat.{u} G}
    (c : BinaryCofan S T) (hc : IsColimit c) :
    Function.Injective (BurnsideCat.toHom c.inl) ∧ Function.Injective (BurnsideCat.toHom c.inr) ∧
      IsCompl (Set.range (BurnsideCat.toHom c.inl)) (Set.range (BurnsideCat.toHom c.inr)) := by
  have : PreservesColimitsOfShape (Discrete WalkingPair) (forget (Action FintypeCat.{u} G)) := by
    change PreservesColimitsOfShape _ (Action.forget FintypeCat G ⋙ FintypeCat.incl)
    infer_instance
  have hcc := isColimitMapCoconeBinaryCofanEquiv (forget (Action FintypeCat.{u} G)) c.inl c.inr
    (isColimitOfPreserves (forget (Action FintypeCat.{u} G))
      (hc.ofIsoColimit (BinaryCofan.ext (Iso.refl _) (by simp) (by simp))))
  exact (Types.binaryCofan_isColimit_iff _).1 ⟨hcc⟩

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G) {S T U V : Action FintypeCat.{u} G}

/-- The transfer as a chain map. -/
def chainTransferHom (p : S ⟶ T) (P : GSpacePair G) :
    M.bredonChains.obj (prodObj T P) ⟶ M.bredonChains.obj (prodObj S P) where
  f n := ModuleCat.ofHom (M.chainTransfer p P n).toIntLinearMap
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    exact ModuleCat.hom_ext (LinearMap.ext fun x => M.chainTransfer_d p P j x)

theorem chainTransferHom_id (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    M.chainTransferHom (𝟙 S) P = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (M.chainTransfer_id S P n) x)

theorem chainTransferHom_comp (p : S ⟶ T) (q : T ⟶ U) (P : GSpacePair G) :
    M.chainTransferHom (p ≫ q) P = M.chainTransferHom q P ≫ M.chainTransferHom p P :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (M.chainTransfer_comp p q P n) x)

theorem chainTransferHom_natural (p : S ⟶ T) {P Q : GSpacePair G} (h : P ⟶ Q) :
    M.bredonChains.map (prodMap (𝟙 T) h) ≫ M.chainTransferHom p Q =
      M.chainTransferHom p P ≫ M.bredonChains.map (prodMap (𝟙 S) h) :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    M.chainTransfer_natural p h n x)

theorem chainTransferHom_mackey {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hp : IsPullback F H h f) (P : GSpacePair G) :
    M.chainTransferHom H P ≫ M.bredonChains.map (prodMap F (𝟙 P)) =
      M.bredonChains.map (prodMap f (𝟙 P)) ≫ M.chainTransferHom h P :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    M.chainTransfer_mackey hp P n x)

/-- **The transfer `p^! : H_n(T × X, T × A; M) → H_n(S × X, S × A; M)`**, natural in `(X, A)`. -/
def homologyTransfer (p : S ⟶ T) (n : ℕ) :
    setProd.obj T ⋙ M.bredonHomology n ⟶ setProd.obj S ⋙ M.bredonHomology n where
  app P := HomologicalComplex.homologyMap (M.chainTransferHom p P) n
  naturality P Q h := by
    have := congrArg (fun φ => HomologicalComplex.homologyMap φ n) (M.chainTransferHom_natural p h)
    simp only [HomologicalComplex.homologyMap_comp] at this
    exact this

theorem homologyTransfer_id (S : Action FintypeCat.{u} G) (n : ℕ) :
    M.homologyTransfer (𝟙 S) n = 𝟙 _ :=
  NatTrans.ext (funext fun P => (congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (M.chainTransferHom_id S P)).trans (HomologicalComplex.homologyMap_id _ n))

theorem homologyTransfer_comp (p : S ⟶ T) (q : T ⟶ U) (n : ℕ) :
    M.homologyTransfer (p ≫ q) n = M.homologyTransfer q n ≫ M.homologyTransfer p n :=
  NatTrans.ext (funext fun P => (congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (M.chainTransferHom_comp p q P)).trans (HomologicalComplex.homologyMap_comp _ _ n))

theorem homologyTransfer_mackey {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hp : IsPullback F H h f) (P : GSpacePair G) (n : ℕ) :
    (M.homologyTransfer H n).app P ≫ (M.bredonHomology n).map ((setProd.map F).app P) =
      (M.bredonHomology n).map ((setProd.map f).app P) ≫ (M.homologyTransfer h n).app P := by
  have := congrArg (fun φ => HomologicalComplex.homologyMap φ n) (M.chainTransferHom_mackey hp P)
  simp only [HomologicalComplex.homologyMap_comp] at this
  exact this

/-- The transfer as a map of the short exact sequences of the pairs `(T × X, T × A)` and
`(S × X, S × A)`. -/
def transferSequenceMap (p : S ⟶ T) (P : GSpacePair G) :
    M.bredonSequence (prodObj T P) ⟶ M.bredonSequence (prodObj S P) where
  τ₁ := M.bredonChains.map (prodAbsSubIso T P).hom ≫ M.chainTransferHom p ((absSub G).obj P) ≫
    M.bredonChains.map (prodAbsSubIso S P).inv
  τ₂ := M.chainTransferHom p ((absSpace G).obj P)
  τ₃ := M.chainTransferHom p P
  comm₁₂ := by
    have h1 : M.bredonChains.map (prodAbsSubIso S P).inv ≫ M.bredonChains.map
        (prodObj S P).inclMap = M.bredonChains.map (prodMap (𝟙 S) ((subToSpace G).app P)) :=
      (M.bredonChains.map_comp _ _).symm
    have h2 : M.bredonChains.map (prodAbsSubIso T P).hom ≫ M.bredonChains.map
        (prodMap (𝟙 T) ((subToSpace G).app P)) = M.bredonChains.map (prodObj T P).inclMap :=
      (M.bredonChains.map_comp _ _).symm
    have h3 := M.chainTransferHom_natural p ((subToSpace G).app P)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
      h3.symm))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)
  comm₂₃ := (M.chainTransferHom_natural p ((spaceToPair G).app P)).symm

/-- The map on homology of the first components of `transferSequenceMap`. -/
theorem homologyMap_transferSequenceMap (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    HomologicalComplex.homologyMap (M.transferSequenceMap p P).τ₁ n =
      (M.bredonHomology n).map (prodAbsSubIso T P).hom ≫
        HomologicalComplex.homologyMap (M.chainTransferHom p ((absSub G).obj P)) n ≫
          (M.bredonHomology n).map (prodAbsSubIso S P).inv := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).trans ?_
  exact congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n)

theorem homologyTransfer_δ_aux (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    (M.shortExact_bredonSequence (prodObj T P)).δ (n + 1) n rfl ≫
        HomologicalComplex.homologyMap (M.transferSequenceMap p P).τ₁ n =
      HomologicalComplex.homologyMap (M.chainTransferHom p P) (n + 1) ≫
        (M.shortExact_bredonSequence (prodObj S P)).δ (n + 1) n rfl :=
  HomologicalComplex.HomologySequence.δ_naturality (M.transferSequenceMap p P)
    (M.shortExact_bredonSequence _) (M.shortExact_bredonSequence _) (n + 1) n rfl

/-- Cancellation of an isomorphism in a composite, in the form used for the connecting
homomorphisms. -/
theorem comp_cancel_iso {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ C₁ C₂ : C} {t : A₁ ⟶ A₂}
    {d₁ : A₁ ⟶ B₁} {d₂ : A₂ ⟶ B₂} {e₁ : B₁ ⟶ C₁} {e₂ : B₂ ⟶ C₂} {f₂ : C₂ ⟶ B₂} {t' : C₁ ⟶ C₂}
    (h : d₁ ≫ e₁ ≫ t' ≫ f₂ = t ≫ d₂) (he : f₂ ≫ e₂ = 𝟙 _) :
    t ≫ d₂ ≫ e₂ = (d₁ ≫ e₁) ≫ t' := by
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, he, Category.comp_id]

theorem bredonHomology_map_inv_hom {P Q : GSpacePair G} (e : P ≅ Q) (n : ℕ) :
    (M.bredonHomology n).map e.inv ≫ (M.bredonHomology n).map e.hom = 𝟙 _ := by
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- The transfer commutes with the connecting homomorphisms. -/
theorem homologyTransfer_δ (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    HomologicalComplex.homologyMap (M.chainTransferHom p P) (n + 1) ≫
        (M.shortExact_bredonSequence (prodObj S P)).δ (n + 1) n rfl ≫
          (M.bredonHomology n).map (prodAbsSubIso S P).hom =
      ((M.shortExact_bredonSequence (prodObj T P)).δ (n + 1) n rfl ≫
        (M.bredonHomology n).map (prodAbsSubIso T P).hom) ≫
          HomologicalComplex.homologyMap (M.chainTransferHom p ((absSub G).obj P)) n :=
  comp_cancel_iso ((congrArg (_ ≫ ·) (M.homologyMap_transferSequenceMap p P n)).symm.trans
    (M.homologyTransfer_δ_aux p P n)) (M.bredonHomology_map_inv_hom (prodAbsSubIso S P) n)

theorem homologyTransfer_additive [Finite G] (c : BinaryCofan S T) (hc : IsColimit c)
    (P : GSpacePair G) (n : ℕ) :
    Function.Bijective fun x : (M.bredonHomology n).obj (prodObj c.pt P) =>
      ((M.homologyTransfer c.inl n).app P x, (M.homologyTransfer c.inr n).app P x) := by
  obtain ⟨hi, hj, hcompl⟩ := injective_isCompl_of_isColimit c hc
  have : Mono c.inl := injective_toHom_of_mono hi
  have : Mono c.inr := injective_toHom_of_mono hj
  have hd : ∀ s t, BurnsideCat.toHom c.inl s ≠ BurnsideCat.toHom c.inr t := fun s t =>
    Set.disjoint_iff_forall_ne.1 hcompl.disjoint ⟨s, rfl⟩ ⟨t, rfl⟩
  refine bijective_pair_of_relations _ _
    ((M.bredonHomology n).map (prodMap c.inl (𝟙 P)))
    ((M.bredonHomology n).map (prodMap c.inr (𝟙 P))) ?_ ?_ ?_ ?_ ?_
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_id _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.chainTransfer_map_of_mono c.inl P k x)
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_id _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.chainTransfer_map_of_mono c.inr P k x)
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_zero _ _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.chainTransfer_map_of_disjoint c.inl c.inr hd P k x)
  · refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (Eq.trans (congrArg
      (fun φ => HomologicalComplex.homologyMap φ n) ?_) (HomologicalComplex.homologyMap_zero _ _ n))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.chainTransfer_map_of_disjoint c.inr c.inl (fun s t => (hd t s).symm) P k x)
  · refine (congrArg₂ (· + ·) (HomologicalComplex.homologyMap_comp _ _ n).symm
      (HomologicalComplex.homologyMap_comp _ _ n).symm).trans
        ((HomologicalComplex.homologyMap_add _ _ n).symm.trans (Eq.trans (congrArg
          (fun φ => HomologicalComplex.homologyMap φ n) ?_)
            (HomologicalComplex.homologyMap_id _ n)))
    exact HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      M.map_chainTransfer_add c.inl c.inr hi hj hcompl P k x)

/-- The transfers on Bredon homology in all integral degrees. -/
def homologyTransferInt : ∀ (q : ℤ) {S T : Action FintypeCat.{u} G}, (S ⟶ T) →
    (setProd.obj T ⋙ extendFunctorsByZero M.bredonHomology q ⟶
      setProd.obj S ⋙ extendFunctorsByZero M.bredonHomology q)
  | Int.ofNat n, _, _, p => M.homologyTransfer p n
  | Int.negSucc _, _, _, _ => 0

variable [Finite G]

/-- **The Mackey structure on Bredon homology** (tom Dieck, *Transformation Groups*, II (9.6)). -/
def bredonHomologyMackeyStructure : M.bredonHomologyTheory.MackeyStructure where
  transfer := M.homologyTransferInt
  transfer_id q S := match q with
    | Int.ofNat n => M.homologyTransfer_id S n
    | Int.negSucc _ => rfl
  transfer_comp q _ _ _ f g := match q with
    | Int.ofNat n => M.homologyTransfer_comp f g n
    | Int.negSucc _ => rfl
  transfer_δ q _ _ f P := match q with
    | Int.ofNat n => M.homologyTransfer_δ f P n
    | Int.negSucc _ => rfl
  mackey q _ _ _ _ _ _ _ _ h P := match q with
    | Int.ofNat n => M.homologyTransfer_mackey h P n
    | Int.negSucc _ => rfl
  additive q _ _ c hc P := match q with
    | Int.ofNat n => M.homologyTransfer_additive c hc P n
    | Int.negSucc _ => ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

end MackeyFunctor

end TopComb
