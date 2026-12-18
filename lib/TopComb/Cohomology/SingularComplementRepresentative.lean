module

public import TopComb.Cohomology.SingularComplementSplit
public import TopComb.Cohomology.SmallPairExcision

@[expose] public section

/-!
# Representatives of the singular complement boundary

The two open complements split an absolute cocycle representing a relative
class. The coboundary of the first summand represents the connecting class
on the small singular pair. This description restricts to any subspace.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex Simplicial TopCat

universe w v u

namespace TopComb

/-- Pulling back a relative cocycle and viewing it as an ambient cochain
commutes with the pullback of the ambient cochain. -/
theorem chainComplexπ_cochainCycle_pullback
    {k : Type u} [CommRing k] {P Q : SSetPair.{w}} (f : P ⟶ Q) (R M : ModuleCat.{max w v} k)
    (n : ℕ) (z : ((Q.chainComplex R).linearYonedaObj k M).cycles n) :
    (P.chainComplexπ R).f n ≫ (((P.chainComplex R).linearYonedaObj k M).iCycles n).hom
        ((cyclesMap (SSetPair.cochainComplexMap f) n).hom z) =
      (SSet.chainComplexMap f.right R).f n ≫ (Q.chainComplexπ R).f n ≫
        (((Q.chainComplex R).linearYonedaObj k M).iCycles n).hom z := by
  let QC := (Q.chainComplex R).linearYonedaObj k M
  let PC := (P.chainComplex R).linearYonedaObj k M
  let g : QC ⟶ PC := SSetPair.cochainComplexMap f
  have hπ := congrArg (fun m => m.f n) (SSetPair.chainComplexπ_naturality R f)
  have hc : (PC.iCycles n).hom ((cyclesMap g n).hom z) =
      (SSetPair.chainComplexMap f R).f n ≫ (QC.iCycles n).hom z :=
    QC.moduleCat_iCycles_cyclesMap_apply n g z
  rw [show (((P.chainComplex R).linearYonedaObj k M).iCycles n).hom
    ((cyclesMap (SSetPair.cochainComplexMap f) n).hom z) = _ from hc]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (QC.iCycles n).hom z) hπ.symm).trans (Category.assoc _ _ _))


/-- Restriction to the small singular pair and pullback of the relative
cohomology class commute with an ambient preimage. -/
theorem homologyMap_smallSingularPairToComplement_preimage_naturality
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
    {X Y : TopCat.{0}} (f : X ⟶ Y) {A B D : Set Y}
    (h : A ∪ B ⊆ Dᶜ) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    let hpre : f ⁻¹' A ∪ f ⁻¹' B ⊆ (f ⁻¹' D)ᶜ := fun _ hx => h (hx.elim Or.inl Or.inr)
    homologyMap (SSetPair.cochainComplexMap (R := R) (k := k) (M := M)
        (smallSingularPairToComplement h)) n ≫
      homologyMap (SSetPair.cochainComplexMap (smallSingularPairPreimageMap f A B)) n =
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap f (Set.mapsTo_preimage f Dᶜ)) n ≫
      homologyMap (SSetPair.cochainComplexMap
        (smallSingularPairToComplement (X := X) (A := f ⁻¹' A) (B := f ⁻¹' B) (K := f ⁻¹' D) hpre)) n := by
  intro hpre
  simpa only [SSetPair.cochainComplexMap_comp, homologyMap_comp, TopPair.singularCohomologyMap_eq] using
    congrArg (fun e => homologyMap (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) e) n)
      (smallSingularPairToComplement_preimage_naturality f h)


private theorem chainMap_smallSingular_f_comp_eq_zero
    {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    (R M : C) {ι : Type*} (U : ι → Set X) {n : ℕ}
    (φ : ((toSSet.obj X).chainComplex R).X n ⟶ M)
    (hφ : ∀ i, (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (U i)))) R).f n ≫ φ = 0) :
    (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f n ≫ φ = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X U σ.val).1 σ.property
  obtain ⟨τ, hτ⟩ := (mem_range_toSSet_subtypeVal_iff (U i) _ σ.val).2 hi
  rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
  change (toSSet.obj X).ιChainComplex σ.val ≫ φ = 0
  rw [← hτ, ← SSet.ι_chainComplexMap_f_assoc, hφ, comp_zero]

/-- Splitting an absolute cocycle that is relative to the intersection of two subspaces
produces cochains relative to each subspace. Its first coboundary is relative to the
small singular chains of the cover by the two subspaces. -/
theorem exists_singular_cocycle_decomposition_of_inter
    {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    (R M : C) (A B : Set X) {n : ℕ}
    (φ : ((toSSet.obj X).chainComplex R).X n ⟶ M)
    (hφ : (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (A ∩ B)))) R).f n ≫ φ = 0)
    (hc : ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ φ = 0) :
    ∃ α β : ((toSSet.obj X).chainComplex R).X n ⟶ M,
      α + β = φ ∧
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal A))) R).f n ≫ α = 0 ∧
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal B))) R).f n ≫ β = 0 ∧
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R).f (n + 1) ≫
        ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ α = 0 := by
  let SA := X.smallSingularSubcomplex (fun _ : Unit => A)
  let SB := X.smallSingularSubcomplex (fun _ : Unit => B)
  have hInter : SA ⊓ SB = X.smallSingularSubcomplex (fun _ : Unit => A ∩ B) := by
    ext j σ
    change (σ ∈ SA.obj j ∧ σ ∈ SB.obj j) ↔ _
    simp [SA, SB, Set.subset_inter_iff]
  have hSup : SA ⊔ SB = X.smallSingularSubcomplex ![A, B] := by
    ext j σ
    change (σ ∈ SA.obj j ∨ σ ∈ SB.obj j) ↔ _
    simp [SA, SB, Fin.exists_fin_two]
  have hzero : (SSet.chainComplexMap (SA ⊓ SB).ι R).f n ≫ φ = 0 := by
    rw [hInter]
    exact chainMap_smallSingular_f_comp_eq_zero R M _ φ fun _ => hφ
  obtain ⟨α, β, hab, ha, hb, hd⟩ := exists_cocycle_decomposition_of_inf φ hzero hc
  have hsub (D : Set X) (f : ((toSSet.obj X).chainComplex R).X n ⟶ M)
      (hf : (SSet.chainComplexMap (X.smallSingularSubcomplex (fun _ : Unit => D)).ι R).f n ≫ f = 0) :
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal D))) R).f n ≫ f = 0 := by
    have e := toSmallSingularSubcomplex_ι (fun _ : Unit => D) (i := ()) (show D ⊆ D from fun _ h => h)
    rw [← e, ← SSet.chainComplexMap_f_comp, Category.assoc, hf, comp_zero]
  exact ⟨α, β, hab, hsub A α ha, hsub B β hb, hSup ▸ hd⟩

/-- A closed-support cohomology class admits a split cocycle representative. On a subspace
`W`, the pullback of the first summand's coboundary represents the restriction of the
singular complement connecting class to the small pair of the two complements. -/
theorem exists_singularCohomologyComplMayerVietorisδ_small_representative
    {X : TopCat.{0}} {k : Type u} [CommRing k] (R M : ModuleCat.{v} k)
    {S T : Set X} (hS : IsClosed S) (hT : IsClosed T) (W : Set X) (n : ℕ)
    (a : (TopPair.ofSubset (S ∪ T)ᶜ).singularCohomology R k M n) :
    let P := TopPair.ofSubset (S ∪ T)ᶜ
    let j := ofHom (ContinuousMap.subtypeVal W)
    let A : Set W := j ⁻¹' Sᶜ
    let B : Set W := j ⁻¹' Tᶜ
    let D : Set W := j ⁻¹' (S ∩ T)
    let Q := ((of W).smallSingularSubcomplex ![A, B]).pair
    let hAB : A ∪ B ⊆ Dᶜ := fun _ hx => hx.elim (fun h hz => h hz.1) (fun h hz => h hz.2)
    let w := smallSingularPairToComplement (X := of W) (A := A) (B := B) (K := D) hAB
    ∃ (z : (P.singularCochainComplex R k M).cycles n)
      (α β : ((toSSet.obj X).chainComplex R).X n ⟶ M),
      ((P.singularCochainComplex R k M).homologyπ n).hom z = a ∧
      α + β = ((TopPair.toSSetPair.obj P).chainComplexπ R).f n ≫
        ((P.singularCochainComplex R k M).iCycles n).hom z ∧
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Sᶜ))) R).f n ≫ α = 0 ∧
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Tᶜ))) R).f n ≫ β = 0 ∧
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).ι R).f (n + 1) ≫
        ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ α = 0 ∧
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).ι R).f (n + 1) ≫
        ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ β = 0 ∧
      ∃ z' : ((Q.chainComplex R).linearYonedaObj k M).cycles (n + 1),
        (Q.chainComplexπ R).f (n + 1) ≫
          (((Q.chainComplex R).linearYonedaObj k M).iCycles (n + 1)).hom z' =
          (SSet.chainComplexMap (toSSet.map j) R).f (n + 1) ≫
            ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ α ∧
        (homologyMap (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) w) (n + 1)).hom
          ((TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
            (TopPair.excisionMap W (S ∩ T)ᶜ) (n + 1)).hom
              ((singularCohomologyComplMayerVietorisδ R k M hS hT n (n + 1) rfl).hom a)) =
          (((Q.chainComplex R).linearYonedaObj k M).homologyπ (n + 1)).hom z' := by
  intro P j A B D Q hAB w
  let I := TopPair.ofSubset (Sᶜ ∩ Tᶜ)
  let P' := TopPair.toSSetPair.obj I
  let PC := I.singularCochainComplex R k M
  let f := singularComplementPairInclusion (Set.compl_union S T).ge
  let gA := SSetPair.cochainComplexMap (R := R) (k := k) (M := M) f
  obtain ⟨zA, hzA⟩ := (P.singularCochainComplex R k M).moduleCat_homologyπ_surjective n a
  let z := (cyclesMap gA n).hom zA
  have hz : (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 X) (Set.compl_union S T).ge) n).hom a = (PC.homologyπ n).hom z := by
    have hz' := ConcreteCategory.congr_hom (homologyπ_naturality gA n) zA
    change (homologyMap gA n).hom (((P.singularCochainComplex R k M).homologyπ n).hom zA) = _ at hz'
    rw [hzA] at hz'
    exact hz'
  let φ := (P'.chainComplexπ R).f n ≫ (PC.iCycles n).hom z
  let φA : ((toSSet.obj X).chainComplex R).X n ⟶ M :=
    ((TopPair.toSSetPair.obj P).chainComplexπ R).f n ≫ ((P.singularCochainComplex R k M).iCycles n).hom zA
  have hφlift : φ = φA := by
    dsimp only [φ, z, gA, PC, P']
    rw [chainComplexπ_cochainCycle_pullback f R M n zA, singularComplementPairInclusion_right]
    change (SSet.chainComplexMap (𝟙 (toSSet.obj X)) R).f n ≫ φA = φA
    rw [show SSet.chainComplexMap (𝟙 (toSSet.obj X)) R = 𝟙 _ from CategoryTheory.Functor.map_id _ _,
      HomologicalComplex.id_f, Category.id_comp]
  have hφ : (SSet.chainComplexMap
      (toSSet.map (ofHom (ContinuousMap.subtypeVal (Sᶜ ∩ Tᶜ)))) R).f n ≫ φ = 0 := by
    change (SSet.chainComplexMap P'.hom R).f n ≫ φ = 0
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (PC.iCycles n).hom z) (P'.chainComplex_condition_f R n)).trans zero_comp)
  have hc : ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ φ = 0 := by
    let c : (P'.chainComplex R).X n ⟶ M := (PC.iCycles n).hom z
    have hd : (P'.chainComplex R).d (n + 1) n ≫ c = 0 :=
      TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z
    have hcomm := ((P'.chainComplexπ R).comm (n + 1) n).symm
    change (P'.right.chainComplex R).d (n + 1) n ≫ (P'.chainComplexπ R).f n ≫ c = 0
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) hcomm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd).trans comp_zero)))
  obtain ⟨α, β, hab, ha, hb, hda⟩ := exists_singular_cocycle_decomposition_of_inter R M Sᶜ Tᶜ φ hφ hc
  have hdb : (SSet.chainComplexMap (X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).ι R).f (n + 1) ≫
      ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ β = 0 := by
    have hd := congrArg ((SSet.chainComplexMap (X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).ι R).f (n + 1) ≫
      ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ ·) hab
    rwa [Preadditive.comp_add, Preadditive.comp_add, hda, zero_add, hc, comp_zero] at hd
  obtain ⟨z₀, hz₀, hclass⟩ := singularCohomologyComplMayerVietorisδ_homologyπ_of_split
    R M hS hT n a z hz α β hab ha hb hda
  let g := smallSingularPairPreimageMap j Sᶜ Tᶜ
  let F := SSetPair.cochainComplexMap (R := R) (k := k) (M := M) g
  let z' := (cyclesMap F (n + 1)).hom z₀
  refine ⟨zA, α, β, hzA, hab.trans hφlift, ha, hb, hda, hdb, z', ?_, ?_⟩
  · have hg : g.right = toSSet.map j := smallSingularSubcomplexPairMap_right j _ _
    rw [chainComplexπ_cochainCycle_pullback g R M (n + 1) z₀, hz₀, hg]
    rfl
  · let hST : Sᶜ ∪ Tᶜ ⊆ (S ∩ T)ᶜ := (Set.compl_inter S T).ge
    let δ := singularCohomologyComplMayerVietorisδ R k M hS hT n (n + 1) rfl
    let g₀ := homologyMap (SSetPair.cochainComplexMap (R := R) (k := k) (M := M)
      (smallSingularPairToComplement (X := X) (A := Sᶜ) (B := Tᶜ) (K := S ∩ T) hST)) (n + 1)
    have hclass' : g₀.hom (δ.hom a) =
        ((((X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).pair.chainComplex R).linearYonedaObj k M).homologyπ
          (n + 1)).hom z₀ := by
      rw [← ModuleCat.comp_apply]
      dsimp only [g₀, smallSingularPairToComplement]
      rw [SSetPair.cochainComplexMap_comp, homologyMap_comp]
      exact hclass
    have he : TopPair.ofSubsetMap j (Set.mapsTo_preimage j (S ∩ T)ᶜ) =
        TopPair.excisionMap W (S ∩ T)ᶜ := by
      apply TopPair.hom_ext_of_fst
      refine (TopPair.ofSubsetMap_fst _ _).trans ?_
      ext x
      exact (TopPair.excisionMap_fst_apply W (S ∩ T)ᶜ x).symm
    have hf := homologyMap_smallSingularPairToComplement_preimage_naturality j hST R k M (n + 1)
    change g₀ ≫ homologyMap F (n + 1) =
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopPair.ofSubsetMap j (Set.mapsTo_preimage j (S ∩ T)ᶜ)) (n + 1) ≫
        homologyMap (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) w) (n + 1) at hf
    rw [he] at hf
    have hz' := ConcreteCategory.congr_hom hf.symm (δ.hom a)
    refine hz'.trans ?_
    change (homologyMap F (n + 1)).hom (g₀.hom (δ.hom a)) = _
    rw [hclass']
    exact ConcreteCategory.congr_hom (homologyπ_naturality F (n + 1)) z₀

end TopComb
