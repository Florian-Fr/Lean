module

public import TopComb.Cech.MayerVietoris

/-!
# The Mayer–Vietoris connecting map and maps that exchange the two pieces

Let `X = C₁ ∪ C₂` and `X' = C₁' ∪ C₂'` be unions of closed sets and `f : X' → X` a map with
`f(C₁') ⊆ C₂` and `f(C₂') ⊆ C₁`. Then `f^* δ = -δ' f₁₂^*` for the connecting maps and the
restriction `f₁₂ : C₁' ∩ C₂' → C₁ ∩ C₂` of `f` (`TopComb.Cech.mvConnecting_naturality_swap`). On the
level of chains, the exchange of the pieces is the map `(c₁, c₂) ↦ (c₂, c₁)` of the sum, which
changes the sign of the inclusion `c ↦ (c, -c)` of the intersection
(`TopComb.Smith.MVQuad.connecting_swap`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u v

namespace TopComb.Smith

/-- `(ψ, -φ) ∘ (-1) = s ∘ (φ, -ψ)` for the exchange `s` of the factors. -/
theorem neg_comp_prodLift {R : Type v} [Ring R] {C D E : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : E ⟶ C) (ψ : E ⟶ D) : (-𝟙 E) ≫ prodLift ψ (-φ) =
      prodLift φ (-ψ) ≫ prodLift (prodSnd C D) (prodFst C D) := by
  rw [comp_prodLift, comp_prodLift, prodLift_snd, prodLift_fst]
  simp

/-- `(ψ + φ) ∘ s = φ + ψ` for the exchange `s` of the factors. -/
theorem prodLift_snd_fst_comp {R : Type v} [Ring R] {C D E : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : C ⟶ E) (ψ : D ⟶ E) :
    prodLift (prodSnd C D) (prodFst C D) ≫ prodDesc ψ φ = prodDesc φ ψ ≫ 𝟙 _ := by
  rw [Category.comp_id]
  ext n x
  exact add_comm ((ψ.f n).hom x.2) ((φ.f n).hom x.1)

namespace MVQuad

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (Q : MVQuad K)

omit [LinearOrder ι] in
/-- **The quadruple with the two pieces exchanged.** -/
def swap : MVQuad K where
  L₀ := Q.L₀
  L₀' := Q.L₀'
  L₁ := Q.L₂
  L₁' := Q.L₂'
  L₂ := Q.L₁
  L₂' := Q.L₁'
  L₃ := Q.L₃
  L₃' := Q.L₃'
  le₀ := Q.le₀
  le₁ := Q.le₂
  le₂ := Q.le₁
  le₃ := Q.le₃
  le₃₁ := Q.le₃₂
  le₃₁' := Q.le₃₂'
  le₃₂ := Q.le₃₁
  le₃₂' := Q.le₃₁'
  le₁₀ := Q.le₂₀
  le₁₀' := Q.le₂₀'
  le₂₀ := Q.le₁₀
  le₂₀' := Q.le₁₀'
  cover s hs := (Q.cover s hs).symm
  sep₁ := Q.sep₂
  sep₂ := Q.sep₁
  sep₃ s h₁ h₂ := Q.sep₃ s h₂ h₁
  sep₄ _ h₁ h₂ := Q.sep₅ h₁ h₂

variable (R : Type v) [CommRing R]

/-- The exchange of the pieces on the Mayer–Vietoris sequence of chains. -/
def swapMap : Q.shortComplex R ⟶ Q.swap.shortComplex R where
  τ₁ := -𝟙 (Q.T₃ R)
  τ₂ := prodLift (prodSnd (Q.T₁ R) (Q.T₂ R)) (prodFst (Q.T₁ R) (Q.T₂ R))
  τ₃ := 𝟙 (Q.T₀ R)
  comm₁₂ := neg_comp_prodLift (Q.ι₁ R) (Q.ι₂ R)
  comm₂₃ := prodLift_snd_fst_comp (Q.j₁ R) (Q.j₂ R)

variable {R} (A : ModuleCat.{max u v} R)

/-- **The connecting map of the exchanged quadruple** is `-δ`. -/
theorem connecting_swap (n : ℕ) : Q.swap.connecting A n = -Q.connecting A n := by
  have h : Q.swap.connecting A n ≫ cohomologyMap (𝟙 (Q.T₀ R)) A (n + 1) =
      cohomologyMap (-𝟙 (Q.T₃ R)) A n ≫ Q.connecting A n :=
    cohomology_δ_naturality A (Q.swapMap R) (Q.cochainShortExact A) (Q.swap.cochainShortExact A) n
  rw [cohomologyMap_neg, cohomologyMap_id, cohomologyMap_id, Preadditive.neg_comp] at h
  exact (Category.comp_id _).symm.trans (h.trans (congrArg _ (Category.id_comp _)))

end MVQuad

end TopComb.Smith

namespace TopComb.Cech

open GCovering

variable {X X' : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
  [TopologicalSpace X'] [ParacompactSpace X'] [T2Space X'] {A C₁ C₂ : Set X}
  {A' C₁' C₂' : Set X'} (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
  (hA' : IsClosed A') (hC₁' : IsClosed C₁') (hC₂' : IsClosed C₂') {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ) {f : X' → X} (hf : Continuous f) (hfA : A' ⊆ f ⁻¹' A)

theorem comp_neg_comp {W₁ W₂ W₃ W₄ : ModuleCat.{max u v} R} (a : W₁ ⟶ W₂) (b : W₂ ⟶ W₃)
    (c : W₃ ⟶ W₄) :
    (a ≫ (-b)) ≫ c = -((a ≫ b) ≫ c) := by
  rw [Preadditive.comp_neg, Preadditive.neg_comp]

omit [ParacompactSpace X] [T2Space X] [ParacompactSpace X'] [T2Space X'] in
/-- **Projections along maps that exchange the pieces** are maps from the exchanged quadruple. -/
theorem mapsTo_mvQuad_swap (h₁ : C₁' ⊆ f ⁻¹' C₂) (h₂ : C₂' ⊆ f ⁻¹' C₁) (hfA : A' ⊆ f ⁻¹' A)
    {𝒱 : Covering X'} {𝒰 : Covering X} (hcov' : C₁' ∪ C₂' = univ) (hcov : C₁ ∪ C₂ = univ)
    (h𝒱 : 𝒱.IsCentered {A', C₁', C₂'}) (h𝒰 : 𝒰.IsCentered {A, C₁, C₂})
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p) :
    Smith.MVQuad.MapsTo (𝒱.mvQuad hcov' h𝒱).swap (𝒰.mvQuad hcov h𝒰) hp.simplicialMap where
  h₀ _ hs := hp.image_mem_subnerve hfA hs
  h₀' _ hs := hp.image_mem_subnerve (show (univ : Set X') ⊆ f ⁻¹' univ from fun _ _ => trivial) hs
  h₁ _ hs := hp.image_mem_subnerve (inter_subset_inter hfA h₂) hs
  h₁' _ hs := hp.image_mem_subnerve h₂ hs
  h₂ _ hs := hp.image_mem_subnerve (inter_subset_inter hfA h₁) hs
  h₂' _ hs := hp.image_mem_subnerve h₁ hs
  h₃ _ hs := hp.image_mem_subnerve (show A' ∩ (C₁' ∩ C₂') ⊆ f ⁻¹' (A ∩ (C₁ ∩ C₂)) from
    fun _ h => ⟨hfA h.1, h₂ h.2.2, h₁ h.2.1⟩) hs
  h₃' _ hs := hp.image_mem_subnerve (show C₁' ∩ C₂' ⊆ f ⁻¹' (C₁ ∩ C₂) from
    fun _ h => ⟨h₂ h.2, h₁ h.1⟩) hs

variable (hcov : C₁ ∪ C₂ = univ) (hcov' : C₁' ∪ C₂' = univ)

/-- **The Mayer–Vietoris connecting map and maps that exchange the pieces**: for a map
`f : X' → X` with `f(A') ⊆ A`, `f(C₁') ⊆ C₂` and `f(C₂') ⊆ C₁`, `f^* δ = -δ' f₁₂^*`, where
`f₁₂ : C₁' ∩ C₂' → C₁ ∩ C₂` is the restriction of `f`. -/
theorem mvConnecting_naturality_swap (hf₁ : MapsTo f C₁' C₂) (hf₂ : MapsTo f C₂' C₁)
    (hf₃ : MapsTo f (C₁' ∩ C₂') (C₁ ∩ C₂)) :
    mvConnecting hA hC₁ hC₂ hcov M n ≫ cohomologyMap .rel M (n + 1) hf (fun _ _ => rfl) hfA =
      -(cohomologyMap .rel M n (hf.restrict hf₃) (fun _ _ => rfl)
          (preimage_val_subset_preimage_restrict hf₃ hfA) ≫
        mvConnecting hA' hC₁' hC₂' hcov' M n) := by
  refine (cancel_epi (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).hom).1 ?_
  refine colimit.hom_ext fun 𝒰 => ?_
  obtain ⟨𝒱, h𝒱, href⟩ := isCofinal_mvIndex hA' hC₁' hC₂' (𝒰.1.comap f hf (fun _ _ => rfl))
  have hp := (isProjectionAlong_comapProjection hf (fun _ _ => rfl) 𝒰.1).comp_isProjection
    (show 𝒱.Refines _ from href).isProjection_projection
  have key := (Smith.MVQuad.connecting_naturality
    (mapsTo_mvQuad_swap hf₁ hf₂ hfA hcov' hcov h𝒱 𝒰.2 hp) R M n).trans
      (congrArg (_ ≫ ·) (Smith.MVQuad.connecting_swap _ M n))
  have hL := ι_mvTotalIso_hom_cohomologyMap hA hC₁ hC₂ hA' hC₁' hC₂' M (n + 1) hf hfA 𝒰
    ⟨𝒱, h𝒱⟩ hp
  have hR := congrArg (· ≫ ((mvPieceIso hA' hC₁' hC₂' M n (hC₁'.inter hC₂')).inv ≫
      colimMap (mvConnectingNat M n hcov') ≫ (mvTotalIso hA' hC₁' hC₂' M (n + 1)).hom))
    (ι_mvPieceIso_hom_cohomologyMap hA hC₁ hC₂ hA' hC₁' hC₂' M n hf hfA (hC₁.inter hC₂)
      (hC₁'.inter hC₂') hf₃ 𝒰 ⟨𝒱, h𝒱⟩ hp)
  simp only [mvConnecting, Category.assoc, Iso.hom_inv_id_assoc]
  refine (ι_colimMap_assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hL).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
  rw [Preadditive.comp_neg, Preadditive.comp_neg]
  refine (comp_neg_comp _ _ _).trans (congrArg Neg.neg ?_)
  refine Eq.trans ?_ hR.symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _).symm)
  exact (ι_colimMap_assoc (mvConnectingNat M n hcov') ⟨𝒱, h𝒱⟩ _).symm

end TopComb.Cech
