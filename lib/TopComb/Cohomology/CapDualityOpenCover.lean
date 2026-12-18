module

public import TopComb.Cohomology.CapDualityMayerVietorisGlobal
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

@[expose] public section

/-! # Compact-support cap duality on a binary open cover -/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory TauCeti
  TopCat Topology TopologicalSpace

namespace TopComb

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Squares

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (F : ModuleCat.{0} ℤ)

/-- The cap-duality map on an open subset with the pulled-back orientation. -/
abbrev dualityMapOnOpen (U : Opens (TopCat.of M)) [ChartedSpace E U]
    (p q : ℕ) (h : p + q = n) :=
  (o.comap (j := ContinuousMap.subtypeVal (U : Set (TopCat.of M)))
    U.isOpen.isOpenEmbedding_subtypeVal).dualityMap hn F p q h

/-- The duality maps on two ambient opens commute with extension by zero and
homological pushforward along their inclusion. -/
theorem compactSupportCohomologyExtend_dualityMapOnOpen
    {U V : Opens (TopCat.of M)} [ChartedSpace E U] [ChartedSpace E V]
    (hUV : U ≤ V) (p q : ℕ) (h : p + q = n) :
    compactSupportCohomologyExtend (R := ℤ₀) (k := ℤ) (M := F)
        (Opens.isOpenEmbedding_toTopCat_map (homOfLE hUV)) p ≫ dualityMapOnOpen o hn F V p q h =
      dualityMapOnOpen o hn F U p q h ≫ SSet.homologyMap
        (toSSet.map ((Opens.toTopCat (TopCat.of M)).map (homOfLE hUV))) F q := by
  let j : C(U, V) := ContinuousMap.inclusion hUV
  have hj : IsOpenEmbedding j := Opens.isOpenEmbedding_toTopCat_map (homOfLE hUV)
  let oV := o.comap (j := ContinuousMap.subtypeVal (V : Set (TopCat.of M)))
    V.isOpen.isOpenEmbedding_subtypeVal
  have hor : oV.comap hj = o.comap (j := ContinuousMap.subtypeVal (U : Set (TopCat.of M)))
      U.isOpen.isOpenEmbedding_subtypeVal :=
    o.comap_comap_of_comp_eq V.isOpen.isOpenEmbedding_subtypeVal hj U.isOpen.isOpenEmbedding_subtypeVal rfl
  have hnat := oV.compactSupportCohomologyExtend_dualityMap hn F hj p q h
  rw [hor] at hnat
  exact hnat

set_option backward.isDefEq.respectTransparency false in
/-- Cap duality intertwines the first cohomological and homological
Mayer–Vietoris maps, including the minus sign on the second inclusion. -/
theorem dualityMapOnOpen_mayerVietorisToBiprod
    (U V : Opens (TopCat.of M)) [ChartedSpace E U] [ChartedSpace E V] [ChartedSpace E ↥(U ⊓ V)]
    (p q : ℕ) (h : p + q = n) :
    compactSupportCohomologyMayerVietorisToBiprod ℤ₀ ℤ F U V p ≫
        biprod.map (dualityMapOnOpen o hn F U p q h) (dualityMapOnOpen o hn F V p q h) =
      dualityMapOnOpen o hn F (U ⊓ V) p q h ≫
        SSet.mayerVietorisToBiprod F
          (toSSet.map (ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left : (U : Set (TopCat.of M)) ∩ V ⊆ U))))
          (toSSet.map (ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right : (U : Set (TopCat.of M)) ∩ V ⊆ V)))) q := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, compactSupportCohomologyMayerVietorisToBiprod_fst_assoc]
    exact (compactSupportCohomologyExtend_dualityMapOnOpen o hn F (inf_le_left : U ⊓ V ≤ U) p q h).trans
      (congrArg (dualityMapOnOpen o hn F (U ⊓ V) p q h ≫ ·)
        (SSet.mayerVietorisToBiprod_fst F (toSSet.map (ofHom (ContinuousMap.inclusion
          (Set.inter_subset_left : (U : Set (TopCat.of M)) ∩ V ⊆ U))))
          (toSSet.map (ofHom (ContinuousMap.inclusion
          (Set.inter_subset_right : (U : Set (TopCat.of M)) ∩ V ⊆ V)))) q)).symm
  · simp only [Category.assoc, biprod.map_snd, compactSupportCohomologyMayerVietorisToBiprod_snd_assoc]
    exact (Preadditive.neg_comp _ _).trans <|
      (congrArg Neg.neg (compactSupportCohomologyExtend_dualityMapOnOpen o hn F
        (inf_le_right : U ⊓ V ≤ V) p q h)).trans <| (Preadditive.comp_neg _ _).symm.trans <|
        (congrArg (dualityMapOnOpen o hn F (U ⊓ V) p q h ≫ ·)
          (SSet.mayerVietorisToBiprod_snd F (toSSet.map (ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left : (U : Set (TopCat.of M)) ∩ V ⊆ U))))
            (toSSet.map (ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right : (U : Set (TopCat.of M)) ∩ V ⊆ V)))) q)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Cap duality intertwines the sums of the two extensions by zero and of the
two homological pushforwards in Mayer–Vietoris. -/
theorem dualityMapOnOpen_mayerVietorisFromBiprod
    (U V : Opens (TopCat.of M)) [ChartedSpace E U] [ChartedSpace E V]
    (p q : ℕ) (h : p + q = n) :
    compactSupportCohomologyMayerVietorisFromBiprod ℤ₀ ℤ F U V p ≫ o.dualityMap hn F p q h =
      biprod.map (dualityMapOnOpen o hn F U p q h) (dualityMapOnOpen o hn F V p q h) ≫
        SSet.mayerVietorisFromBiprod F
          (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set (TopCat.of M)))))
          (toSSet.map (ofHom (ContinuousMap.subtypeVal (V : Set (TopCat.of M))))) q := by
  apply biprod.hom_ext'
  · rw [inl_compactSupportCohomologyMayerVietorisFromBiprod_assoc,
      biprod.inl_map_assoc, SSet.inl_mayerVietorisFromBiprod]
    exact o.compactSupportCohomologyExtend_dualityMap hn F
      (j := ContinuousMap.subtypeVal (U : Set (TopCat.of M))) U.isOpenEmbedding p q h
  · rw [inr_compactSupportCohomologyMayerVietorisFromBiprod_assoc,
      biprod.inr_map_assoc, SSet.inr_mayerVietorisFromBiprod]
    exact o.compactSupportCohomologyExtend_dualityMap hn F
      (j := ContinuousMap.subtypeVal (V : Set (TopCat.of M))) V.isOpenEmbedding p q h

end Squares

private theorem exact_mk₄_of_three {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B D E G : C} {f : A ⟶ B} {g : B ⟶ D} {h : D ⟶ E} {i : E ⟶ G}
    {w₁ : f ≫ g = 0} {w₂ : g ≫ h = 0} {w₃ : h ≫ i = 0}
    (h₁ : (ShortComplex.mk f g w₁).Exact) (h₂ : (ShortComplex.mk g h w₂).Exact)
    (h₃ : (ShortComplex.mk h i w₃).Exact) :
    (ComposableArrows.mk₄ f g h i).Exact :=
  ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _ w₁ h₁)
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _ w₂ h₂)
      (ComposableArrows.exact₂_mk _ w₃ h₃))

private theorem isIso_zsmul_of_square_one {C : Type*} [Category C] [Preadditive C]
    {X Y : C} (f : X ⟶ Y) [IsIso f] (a : ℤ) (ha : a * a = 1) : IsIso (a • f) := by
  refine ⟨⟨a • inv f, ?_, ?_⟩⟩
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ha, one_smul, IsIso.hom_inv_id]
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ha, one_smul, IsIso.inv_hom_id]

section Gluing

open ComposableArrows

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (F : ModuleCat.{0} ℤ)
  (U V : Opens (TopCat.of M)) [ChartedSpace E U] [ChartedSpace E V] [ChartedSpace E ↥(U ⊓ V)]
  (hUV : U ⊔ V = ⊤)

include hUV in
/-- Vanishing of compactly supported cohomology above a given dimension is
preserved by binary open covers when it also holds on the intersection. -/
theorem isZero_compactSupportCohomology_of_open_cover (n : ℕ)
    (hU : ∀ p, n < p → IsZero ((of ↥U).compactSupportCohomology ℤ₀ ℤ F p))
    (hV : ∀ p, n < p → IsZero ((of ↥V).compactSupportCohomology ℤ₀ ℤ F p))
    (hW : ∀ p, n < p → IsZero ((of ↥(U ⊓ V)).compactSupportCohomology ℤ₀ ℤ F p))
    (p : ℕ) (hp : n < p) : IsZero ((TopCat.of M).compactSupportCohomology ℤ₀ ℤ F p) := by
  apply (compactSupportCohomologyMayerVietoris_exact₃ ℤ₀ ℤ F U V hUV p (p + 1) rfl).isZero_X₂
  · apply biprod.hom_ext'
    · exact (hU p hp).eq_of_src _ _
    · exact (hV p hp).eq_of_src _ _
  · exact (hW (p + 1) (by omega)).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
include hUV in
/-- Cap duality on the two members of a binary open cover and on their
intersection implies cap duality on the union. Vanishing just above the
dimension on the intersection supplies the degree-zero endpoint. -/
theorem isIso_dualityMap_of_open_cover
    (hU : ∀ p q (h : p + q = n), IsIso (dualityMapOnOpen o hn F U p q h))
    (hV : ∀ p q (h : p + q = n), IsIso (dualityMapOnOpen o hn F V p q h))
    (hW : ∀ p q (h : p + q = n), IsIso (dualityMapOnOpen o hn F (U ⊓ V) p q h))
    (hWt : IsZero ((of ↥(U ⊓ V)).compactSupportCohomology ℤ₀ ℤ F (n + 1)))
    (p q : ℕ) (h : p + q = n) : IsIso (o.dualityMap hn F p q h) := by
  let X := TopCat.of M
  have hUV' : (U : Set X) ∪ V = Set.univ :=
    congrArg (fun i : Opens X => (i : Set X)) hUV
  let rU := toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set X)))
  let rV := toSSet.map (ofHom (ContinuousMap.subtypeVal (V : Set X)))
  let iU := toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left : (U : Set X) ∩ V ⊆ U)))
  let iV := toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right : (U : Set X) ∩ V ⊆ V)))
  let cTo := compactSupportCohomologyMayerVietorisToBiprod ℤ₀ ℤ F U V
  let cFrom := compactSupportCohomologyMayerVietorisFromBiprod ℤ₀ ℤ F U V
  let sTo := SSet.mayerVietorisToBiprod F iU iV
  let sFrom := SSet.mayerVietorisFromBiprod F rU rV
  have hC₂ := compactSupportCohomologyMayerVietoris_exact₂ ℤ₀ ℤ F U V hUV p
  have hS₂ := TopCat.mayerVietoris_exact₂ F U.isOpen V.isOpen hUV' q
  let dB := biprod.map (dualityMapOnOpen o hn F U p q h) (dualityMapOnOpen o hn F V p q h)
  let dW := dualityMapOnOpen o hn F (U ⊓ V) p q h
  let dX := o.dualityMap hn F p q h
  have hto : cTo p ≫ dB = dW ≫ sTo q :=
    dualityMapOnOpen_mayerVietorisToBiprod o hn F U V p q h
  have hfrom : cFrom p ≫ dX = dB ≫ sFrom q :=
    dualityMapOnOpen_mayerVietorisFromBiprod o hn F U V p q h
  have hB₀ : IsIso dB := by
    have := hU p q h
    have := hV p q h
    exact (biprod.mapIso (asIso (dualityMapOnOpen o hn F U p q h))
      (asIso (dualityMapOnOpen o hn F V p q h))).isIso_hom
  have hW₀ : IsIso dW := hW p q h
  cases q with
  | zero =>
    have hp : p = n := by omega
    let φ : mk₂ (cTo p) (cFrom p) ⟶ mk₂ (sTo 0) (sFrom 0) :=
      homMk₂ dW dB dX hto hfrom
    have hc : (mk₂ (cTo p) (cFrom p)).Exact := exact₂_mk _ _ hC₂
    have hs : (mk₂ (sTo 0) (sFrom 0)).Exact := exact₂_mk _ _ hS₂
    have hEpiC : Epi (cFrom p) :=
      (compactSupportCohomologyMayerVietoris_exact₃ ℤ₀ ℤ F U V hUV p (p + 1) rfl).epi_f
        ((hp.symm ▸ hWt).eq_of_tgt _ _)
    have hEpiS : Epi (sFrom 0) := TopCat.epi_mayerVietorisFromBiprod_zero F hUV'
    have h₀ : Epi (app' φ 0) := inferInstanceAs (Epi dW)
    exact Abelian.isIso_of_epi_of_isIso φ hc hs hEpiC hEpiS h₀ hB₀
  | succ q =>
    let cδ := compactSupportCohomologyMayerVietorisδ ℤ₀ ℤ F U V hUV p (p + 1) rfl
    let sδ := TopCat.mayerVietorisδ F U.isOpen V.isOpen hUV' (q + 1) q rfl
    have hpq : p + 1 + q = n := by omega
    let dW' := dualityMapOnOpen o hn F (U ⊓ V) (p + 1) q hpq
    let dB' := biprod.map (dualityMapOnOpen o hn F U (p + 1) q hpq)
      (dualityMapOnOpen o hn F V (p + 1) q hpq)
    let a : ℤ := -((-1) ^ p)
    have ha : a * a = 1 := by
      dsimp only [a]
      rw [neg_mul_neg, ← mul_pow]
      norm_num
    have hδ : cδ ≫ (a • dW') = dX ≫ sδ := by
      apply ConcreteCategory.ext_apply
      intro z
      have hn' : n = p + q + 1 := by omega
      subst hn'
      have hz := dualityMap_mayerVietorisδ_apply U V hUV F p q o hn z
      exact hz.symm
    have hto' : cTo (p + 1) ≫ (a • dB') = (a • dW') ≫ sTo q := by
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      exact congrArg (a • ·) (dualityMapOnOpen_mayerVietorisToBiprod o hn F U V (p + 1) q hpq)
    let φ : mk₄ (cTo p) (cFrom p) cδ (cTo (p + 1)) ⟶
        mk₄ (sTo (q + 1)) (sFrom (q + 1)) sδ (sTo q) :=
      homMk₄ dW dB dX (a • dW') (a • dB') hto hfrom hδ hto'
    have hc : (mk₄ (cTo p) (cFrom p) cδ (cTo (p + 1))).Exact :=
      exact_mk₄_of_three hC₂
        (compactSupportCohomologyMayerVietoris_exact₃ ℤ₀ ℤ F U V hUV p (p + 1) rfl)
        (compactSupportCohomologyMayerVietoris_exact₁ ℤ₀ ℤ F U V hUV p (p + 1) rfl)
    have hs : (mk₄ (sTo (q + 1)) (sFrom (q + 1)) sδ (sTo q)).Exact :=
      exact_mk₄_of_three hS₂
        (TopCat.mayerVietoris_exact₃ F U.isOpen V.isOpen hUV' (q + 1) q rfl)
        (TopCat.mayerVietoris_exact₁ F U.isOpen V.isOpen hUV' (q + 1) q rfl)
    have : IsIso dW' := hW (p + 1) q hpq
    have : IsIso dB' := by
      have := hU (p + 1) q hpq
      have := hV (p + 1) q hpq
      exact (biprod.mapIso (asIso (dualityMapOnOpen o hn F U (p + 1) q hpq))
        (asIso (dualityMapOnOpen o hn F V (p + 1) q hpq))).isIso_hom
    have h₀ : Epi (app' φ 0) := inferInstanceAs (Epi dW)
    have h₃ : IsIso (app' φ 3) := isIso_zsmul_of_square_one dW' a ha
    have h₄ : Mono (app' φ 4) := by
      have := isIso_zsmul_of_square_one dB' a ha
      exact inferInstanceAs (Mono (a • dB'))
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hc hs φ h₀ hB₀ h₃ h₄

end Gluing

end TopComb
