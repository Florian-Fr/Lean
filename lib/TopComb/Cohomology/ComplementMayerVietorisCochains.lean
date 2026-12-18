module

public import TopComb.Cohomology.DualityCochainSupports
public import TopComb.Cohomology.DualityMayerVietorisChains
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

@[expose] public section

/-!
# The complement Mayer–Vietoris boundary on simplicial cochains

For two subcomplexes of the same ambient simplicial set, a relative cocycle
for their intersection can be split into cochains vanishing on each
subcomplex separately. The relative Mayer–Vietoris boundary is represented
by the coboundary of the first summand, descended to the chains relative
to the union.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex Simplicial

universe w v u

namespace TopComb

/-- Enlarging a subcomplex induces a map of pairs that fixes the ambient simplicial set. -/
abbrev simplicialSubcomplexPairInclusion {X : SSet.{w}} {A B : X.Subcomplex} (h : A ≤ B) :
    A.pair ⟶ B.pair :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE h) (𝟙 X)
    ((SSet.Subcomplex.homOfLE_ι h).trans (Category.comp_id _).symm)

instance {X : SSet.{w}} {A B : X.Subcomplex} (h : A ≤ B) :
    Mono (simplicialSubcomplexPairInclusion h).left :=
  inferInstanceAs (Mono (SSet.Subcomplex.homOfLE h))

instance {X : SSet.{w}} {A B : X.Subcomplex} (h : A ≤ B) :
    Mono (simplicialSubcomplexPairInclusion h).right :=
  inferInstanceAs (Mono (𝟙 X))

variable {k : Type u} [CommRing k]

private def cochainDesc (P : SSetPair.{w}) (R M : ModuleCat.{max w v} k) (n : ℕ)
    (φ : (P.right.chainComplex R).X n ⟶ M) (hφ : (SSet.chainComplexMap P.hom R).f n ≫ φ = 0) :
    (P.chainComplex R).X n ⟶ M :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplexX R n) φ hφ).1

@[reassoc]
private theorem chainComplexπ_cochainDesc (P : SSetPair.{w}) (R M : ModuleCat.{max w v} k) (n : ℕ)
    (φ : (P.right.chainComplex R).X n ⟶ M) (hφ : (SSet.chainComplexMap P.hom R).f n ≫ φ = 0) :
    (P.chainComplexπ R).f n ≫ cochainDesc P R M n φ hφ = φ :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplexX R n) φ hφ).2

@[reassoc]
private theorem chainComplexπ_chainComplexMap_of_right_eq_id
    {X I A : SSet.{w}} {i : I ⟶ X} {a : A ⟶ X} [Mono i] [Mono a]
    (t : SSetPair.of i ⟶ SSetPair.of a) (ht : t.right = 𝟙 X)
    (R : ModuleCat.{max w v} k) (n : ℕ) :
    ((SSetPair.of i).chainComplexπ R).f n ≫ (SSetPair.chainComplexMap t R).f n =
      ((SSetPair.of a).chainComplexπ R).f n := by
  have hπ := congrArg (fun f => f.f n) (SSetPair.chainComplexπ_naturality R t)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hπ
  refine hπ.symm.trans ?_
  rw [ht]
  change (SSet.chainComplexMap (𝟙 X) R).f n ≫ _ = _
  rw [show SSet.chainComplexMap (𝟙 X) R = 𝟙 _ from CategoryTheory.Functor.map_id _ _,
    HomologicalComplex.id_f]
  exact Category.id_comp _

/-- The relative cochain connecting morphism of the intersection and the union of two
subcomplexes with a common ambient simplicial set. -/
def simplicialComplementMayerVietorisδ {X : SSet.{w}} (A B : X.Subcomplex)
    (R M : ModuleCat.{max w v} k) (n : ℕ) :
    (((A ⊓ B).pair.chainComplex R).linearYonedaObj k M).homology n ⟶
      (((A ⊔ B).pair.chainComplex R).linearYonedaObj k M).homology (n + 1) :=
  SSetPair.mayerVietorisCochainδ R k M
    (t := simplicialSubcomplexPairInclusion (inf_le_left : A ⊓ B ≤ A))
    (l := simplicialSubcomplexPairInclusion (inf_le_right : A ⊓ B ≤ B))
    (r := simplicialSubcomplexPairInclusion (le_sup_left : A ≤ A ⊔ B))
    (b := simplicialSubcomplexPairInclusion (le_sup_right : B ≤ A ⊔ B))
    (SSet.Subcomplex.BicartSq.isPushout (show SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) from
      ⟨rfl, rfl⟩)) (IsPushout.of_id_fst (f := 𝟙 X)) n (n + 1) rfl

/-- In a square of simplicial pairs over a fixed ambient simplicial set, the
Mayer–Vietoris boundary of a split cocycle is represented by the coboundary
of its first summand. The four maps of the square are the identity on the
ambient simplicial set. -/
theorem mayerVietorisCochainδ_homologyπ_of_same_ambient_split
    {X I A B U : SSet.{w}} {i : I ⟶ X} {a : A ⟶ X} {b : B ⟶ X} {u : U ⟶ X}
    [Mono i] [Mono a] [Mono b] [Mono u]
    {top : SSetPair.of i ⟶ SSetPair.of a} {left : SSetPair.of i ⟶ SSetPair.of b}
    {right : SSetPair.of a ⟶ SSetPair.of u} {bottom : SSetPair.of b ⟶ SSetPair.of u}
    (sqL : IsPushout top.left left.left right.left bottom.left) [Mono top.left]
    (sqR : IsPushout top.right left.right right.right bottom.right) [Mono top.right]
    (ht : top.right = 𝟙 X) (hl : left.right = 𝟙 X)
    (hr : right.right = 𝟙 X) (hbSub : bottom.right = 𝟙 X)
    (R M : ModuleCat.{max w v} k) (n : ℕ)
    (z : (((SSetPair.of i).chainComplex R).linearYonedaObj k M).cycles n)
    (α β : (X.chainComplex R).X n ⟶ M)
    (hab : α + β = ((SSetPair.of i).chainComplexπ R).f n ≫
      ((((SSetPair.of i).chainComplex R).linearYonedaObj k M).iCycles n).hom z)
    (ha : (SSet.chainComplexMap a R).f n ≫ α = 0)
    (hb : (SSet.chainComplexMap b R).f n ≫ β = 0)
    (hda : (SSet.chainComplexMap u R).f (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ α = 0) :
    ∃ z' : (((SSetPair.of u).chainComplex R).linearYonedaObj k M).cycles (n + 1),
      ((SSetPair.of u).chainComplexπ R).f (n + 1) ≫
        ((((SSetPair.of u).chainComplex R).linearYonedaObj k M).iCycles (n + 1)).hom z' =
        (X.chainComplex R).d (n + 1) n ≫ α ∧
      (SSetPair.mayerVietorisCochainδ R k M sqL sqR n (n + 1) rfl).hom
        (((((SSetPair.of i).chainComplex R).linearYonedaObj k M).homologyπ n).hom z) =
        ((((SSetPair.of u).chainComplex R).linearYonedaObj k M).homologyπ (n + 1)).hom z' := by
  let PAC := ((SSetPair.of a).chainComplex R).linearYonedaObj k M
  let PBC := ((SSetPair.of b).chainComplex R).linearYonedaObj k M
  let PIC := ((SSetPair.of i).chainComplex R).linearYonedaObj k M
  let PUC := ((SSetPair.of u).chainComplex R).linearYonedaObj k M
  let α' : ((SSetPair.of a).chainComplex R).X n ⟶ M := cochainDesc (SSetPair.of a) R M n α ha
  let β' : ((SSetPair.of b).chainComplex R).X n ⟶ M := cochainDesc (SSetPair.of b) R M n β hb
  let γ : ((SSetPair.of u).chainComplex R).X (n + 1) ⟶ M :=
    cochainDesc (SSetPair.of u) R M (n + 1) ((X.chainComplex R).d (n + 1) n ≫ α) hda
  have ha' : ((SSetPair.of a).chainComplexπ R).f n ≫ (α' : ((SSetPair.of a).chainComplex R).X n ⟶ M) = α :=
    chainComplexπ_cochainDesc (SSetPair.of a) R M n α ha
  have hb' : ((SSetPair.of b).chainComplexπ R).f n ≫ (β' : ((SSetPair.of b).chainComplex R).X n ⟶ M) = β :=
    chainComplexπ_cochainDesc (SSetPair.of b) R M n β hb
  have hγ : ((SSetPair.of u).chainComplexπ R).f (n + 1) ≫
      (γ : ((SSetPair.of u).chainComplex R).X (n + 1) ⟶ M) = (X.chainComplex R).d (n + 1) n ≫ α :=
    chainComplexπ_cochainDesc (SSetPair.of u) R M (n + 1) _ hda
  have hγcycle : (PUC.d (n + 1) (n + 2)).hom γ = 0 := by
    change ((SSetPair.of u).chainComplex R).d (n + 2) (n + 1) ≫ γ = 0
    apply (cancel_epi (((SSetPair.of u).chainComplexπ R).f (n + 2))).mp
    rw [HomologicalComplex.Hom.comm_assoc, hγ]
    change (X.chainComplex R).d (n + 2) (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ α = _
    simp only [HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
    rfl
  let z' := PUC.moduleCatCyclesMk γ (n + 2) (by simp) hγcycle
  have hz' : (PUC.iCycles (n + 1)).hom z' = γ := PUC.iCycles_moduleCatCyclesMk _ _ _ _ _
  refine ⟨z', ?_, ?_⟩
  · rw [show ((((SSetPair.of u).chainComplex R).linearYonedaObj k M).iCycles (n + 1)).hom z' = γ from hz']
    exact hγ
  · refine mayerVietorisCochainδ_homologyπ_of_cochains R M sqL sqR rfl z z' α' (-β') ?_ ?_ ?_
    · change (SSetPair.chainComplexMap top R).f n ≫ α' - (SSetPair.chainComplexMap left R).f n ≫ (-β') =
        (PIC.iCycles n).hom z
      apply (cancel_epi (((SSetPair.of i).chainComplexπ R).f n)).mp
      rw [Preadditive.comp_sub]
      exact (congrArg₂ (fun (s t : (X.chainComplex R).X n ⟶ M) => s - t)
        ((chainComplexπ_chainComplexMap_of_right_eq_id_assoc top ht R n α').trans ha')
        ((chainComplexπ_chainComplexMap_of_right_eq_id_assoc left hl R n (-β')).trans
            ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg hb')))).trans
        ((sub_neg_eq_add _ _).trans hab)
    · rw [show ((((SSetPair.of u).chainComplex R).linearYonedaObj k M).iCycles (n + 1)).hom z' = γ from hz']
      change ((SSetPair.of a).chainComplex R).d (n + 1) n ≫ α' = (SSetPair.chainComplexMap right R).f (n + 1) ≫ γ
      apply (cancel_epi (((SSetPair.of a).chainComplexπ R).f (n + 1))).mp
      rw [HomologicalComplex.Hom.comm_assoc, ha', chainComplexπ_chainComplexMap_of_right_eq_id_assoc _ hr]
      exact hγ.symm
    · rw [show ((((SSetPair.of u).chainComplex R).linearYonedaObj k M).iCycles (n + 1)).hom z' = γ from hz']
      change ((SSetPair.of b).chainComplex R).d (n + 1) n ≫ (-(β' : ((SSetPair.of b).chainComplex R).X n ⟶ M)) =
        (SSetPair.chainComplexMap bottom R).f (n + 1) ≫ γ
      apply (cancel_epi (((SSetPair.of b).chainComplexπ R).f (n + 1))).mp
      have hclosed : (X.chainComplex R).d (n + 1) n ≫ (α + β) = 0 := by
        let c : ((SSetPair.of i).chainComplex R).X n ⟶ M := (PIC.iCycles n).hom z
        have hc : ((SSetPair.of i).chainComplex R).d (n + 1) n ≫ c = 0 :=
          TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z
        have hcomm : (X.chainComplex R).d (n + 1) n ≫ ((SSetPair.of i).chainComplexπ R).f n =
            ((SSetPair.of i).chainComplexπ R).f (n + 1) ≫ ((SSetPair.of i).chainComplex R).d (n + 1) n :=
          (((SSetPair.of i).chainComplexπ R).comm (n + 1) n).symm
        refine (congrArg ((X.chainComplex R).d (n + 1) n ≫ ·) hab).trans ?_
        change (X.chainComplex R).d (n + 1) n ≫ ((SSetPair.of i).chainComplexπ R).f n ≫ c = 0
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) hcomm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans comp_zero)))
      rw [Preadditive.comp_add] at hclosed
      have hBcomm : ((SSetPair.of b).chainComplexπ R).f (n + 1) ≫ ((SSetPair.of b).chainComplex R).d (n + 1) n =
          (X.chainComplex R).d (n + 1) n ≫ ((SSetPair.of b).chainComplexπ R).f n :=
        ((SSetPair.of b).chainComplexπ R).comm (n + 1) n
      have hbneg : ((SSetPair.of b).chainComplexπ R).f n ≫ (-β') = -β :=
        (Preadditive.comp_neg _ _).trans (congrArg Neg.neg hb')
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (-β')) hBcomm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hbneg).trans ?_)))
      exact (Preadditive.comp_neg _ _).trans ((eq_neg_of_add_eq_zero_left hclosed).symm.trans (hγ.symm.trans
        (chainComplexπ_chainComplexMap_of_right_eq_id_assoc bottom hbSub R (n + 1) γ).symm)
        )


/-- The Mayer–Vietoris boundary of a relative cocycle is represented by the coboundary
of its first summand under a split with the two relative support conditions. -/
theorem simplicialComplementMayerVietorisδ_homologyπ_of_split {X : SSet.{w}} (A B : X.Subcomplex)
    (R M : ModuleCat.{max w v} k) (n : ℕ)
    (z : (((A ⊓ B).pair.chainComplex R).linearYonedaObj k M).cycles n)
    (α β : (X.chainComplex R).X n ⟶ M)
    (hab : α + β = ((A ⊓ B).pair.chainComplexπ R).f n ≫
      ((((A ⊓ B).pair.chainComplex R).linearYonedaObj k M).iCycles n).hom z)
    (ha : (SSet.chainComplexMap A.ι R).f n ≫ α = 0)
    (hb : (SSet.chainComplexMap B.ι R).f n ≫ β = 0)
    (hda : (SSet.chainComplexMap (A ⊔ B).ι R).f (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ α = 0) :
    ∃ z' : (((A ⊔ B).pair.chainComplex R).linearYonedaObj k M).cycles (n + 1),
      ((A ⊔ B).pair.chainComplexπ R).f (n + 1) ≫
        ((((A ⊔ B).pair.chainComplex R).linearYonedaObj k M).iCycles (n + 1)).hom z' =
        (X.chainComplex R).d (n + 1) n ≫ α ∧
      (simplicialComplementMayerVietorisδ A B R M n).hom
        (((((A ⊓ B).pair.chainComplex R).linearYonedaObj k M).homologyπ n).hom z) =
        ((((A ⊔ B).pair.chainComplex R).linearYonedaObj k M).homologyπ (n + 1)).hom z' := by
  exact mayerVietorisCochainδ_homologyπ_of_same_ambient_split
    (top := simplicialSubcomplexPairInclusion (inf_le_left : A ⊓ B ≤ A))
    (left := simplicialSubcomplexPairInclusion (inf_le_right : A ⊓ B ≤ B))
    (right := simplicialSubcomplexPairInclusion (le_sup_left : A ≤ A ⊔ B))
    (bottom := simplicialSubcomplexPairInclusion (le_sup_right : B ≤ A ⊔ B))
    (SSet.Subcomplex.BicartSq.isPushout (show SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) from
      ⟨rfl, rfl⟩)) (IsPushout.of_id_fst (f := 𝟙 X)) rfl rfl rfl rfl R M n z α β hab ha hb hda

end TopComb
