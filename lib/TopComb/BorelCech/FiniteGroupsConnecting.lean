module

public import TopComb.BorelCech.FiniteGroups
public import TopComb.CechBorel.InvariantSubspace

/-!
# The comparison for finite groups and the connecting maps

For a finite group `G`, a paracompact Hausdorff `G`-space `X` and a closed invariant subspace `A`
the comparison `BorelCech.comparison` of the equivariant cohomology of invariant coverings with the
Čech cohomology of `EG ×_G X` commutes with the connecting maps of the pair `(X, A)`:

`Ȟⁿ_G(A; M) → Ȟⁿ⁺¹_G(X, A; M)`.

In the theory of invariant coverings the source of the connecting map is formed by the coverings of
`X`, restricted to `A`; `BorelCech.restrictSubspace` identifies it with the cohomology of the
`G`-space `A` (`CechBorel.isIso_restrictSubspace`).

* `BorelCech.restrictSubspace`, `BorelCech.bijective_restrictSubspace`: this identification;
* `BorelCech.orbitsOver_connectingOver`: the connecting maps and the projections of `E × X`, for any
  Hausdorff `G`-space `E`;
* `BorelCech.comparison_connecting`: **the comparison commutes with the connecting maps**.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology MulAction TopComb.CechBorel
open scoped Pointwise

namespace TopComb.BorelCech

universe u v

section Over

variable {G : Type} [Group G] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **The restriction to an invariant subspace** `S`, from the group of the coverings of `X`
restricted to `S` to the group of the `G`-space `S`. -/
def restrictSubspace (S : SubMulAction G X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyIn (S : Set X) ∅ (trivialCoeff G M) n ⟶
      CechBorel.cohomology (G := G) (∅ : Set S) (trivialCoeff G M) n :=
  cohomologyInMap (X := S) (Y := X) (MonoidHom.id G) (f := Subtype.val) continuous_subtype_val
    (fun _ _ => rfl) (A := univ) (A' := (S : Set X)) (B := ∅) (B' := ∅) (fun a _ => a.2)
    (empty_subset _) (CoeffHom.id _) n

/-- **The restriction to a closed invariant subspace is an isomorphism** for a finite group. -/
theorem bijective_restrictSubspace [Finite G] [ContinuousConstSMul G X] [T2Space X]
    {S : SubMulAction G X} (hS : IsClosed (S : Set X)) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Bijective (restrictSubspace S M n).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_restrictSubspace S hS ∅ (empty_subset _) (trivialCoeff G M) n)

variable (E) in
/-- The invariant subset `E × S` of `E × X`. -/
def prodSub (S : SubMulAction G X) : SubMulAction G (E × X) where
  carrier := Prod.snd ⁻¹' S
  smul_mem' g _ hp := S.smul_mem g hp

/-- The restriction along `E × S → E × X` is injective. -/
theorem injective_restrict_prod [Finite G] [ContinuousConstSMul G E] [ContinuousConstSMul G X]
    [T2Space E] [T2Space X] {S : SubMulAction G X} (hS : IsClosed (S : Set X))
    {j : E × S → E × X} (hj : j = Prod.map id Subtype.val) (hjc : Continuous j)
    (hje : ∀ (g : G) p, j (g • p) = MonoidHom.id G g • j p)
    (hj₁ : univ ⊆ j ⁻¹' (Prod.snd ⁻¹' S)) (hj₂ : (∅ : Set (E × S)) ⊆ j ⁻¹' ∅) :
    Injective (cohomologyInMap (MonoidHom.id G) hjc hje hj₁ hj₂
      (CoeffHom.id (trivialCoeff G M)) n).hom := by
  subst hj
  let e : prodSub E S → E × S := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
  have he : Continuous e := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_snd.comp continuous_subtype_val
  refine Injective.of_comp (f := (cohomologyInMap (MonoidHom.id G) (f := e) he (fun _ _ => rfl)
    (subset_univ univ) (empty_subset (e ⁻¹' ∅)) (CoeffHom.id (trivialCoeff G M)) n).hom) ?_
  refine (congrArg Injective (funext fun x => ?_)).mp (bijective_restrictSubspace
    (S := prodSub E S) (hS.preimage continuous_snd) M n).1
  exact (cohomologyInMap_cohomologyInMap (f := e) (g := (Prod.map id Subtype.val : E × S → E × X))
    (h := (Subtype.val : prodSub E S → E × X)) (MonoidHom.comp_id _) rfl he (fun _ _ => rfl) hjc hje
    continuous_subtype_val (fun _ _ => rfl) (subset_univ univ) (empty_subset _) hj₁ hj₂
    (fun a _ => a.2) (empty_subset _) (CoeffHom.id _) (CoeffHom.id _) (CoeffHom.id _) rfl x).symm

variable (E) in
/-- **The connecting maps and the projections of `E × X`.** If a class `y` of `E ×_G S` and a class
`z` of `S` have the same pullback to `E × S`, then `δ y` and `δ z` have the same pullback to
`(E × X, E × S)`. -/
theorem orbitsOver_connectingOver [Finite G] [ContinuousConstSMul G E] [ContinuousConstSMul G X]
    [T2Space E] [T2Space X] {S : SubMulAction G X} (hS : IsClosed (S : Set X))
    (y : cohomologyOver G E S ∅ M n) (z : cohomologyIn (S : Set X) ∅ (trivialCoeff G M) n)
    (h : (orbitsOver E ∅ M n).hom y =
      (pullOver E ∅ M n).hom ((restrictSubspace S M n).hom z)) :
    (orbitsOver E (S : Set X) M (n + 1)).hom ((connectingOver E hS M n).hom y) =
      (pullOver E (S : Set X) M (n + 1)).hom ((cohomologyInConnecting (trivialCoeff G M)
        (subset_univ (S : Set X)) (empty_subset _) (smul_coe_subset S) n).hom z) := by
  let q : E × X → AssocSpace G E X := Quotient.mk (orbitRel G (E × X))
  let j : E × S → E × X := Prod.map id Subtype.val
  have hj : Continuous j := by fun_prop
  have hr := range_assocIncl (E := E) S
  have hi := isClosedEmbedding_assocIncl (E := E) hS
  obtain ⟨y, rfl⟩ := (trivialGroupIso (orbitSet G E (∅ : Set S)) M n).toLinearEquiv.surjective y
  obtain ⟨w, hw⟩ := (Cech.embeddingEquiv M n hi hr).surjective
    ((Cech.cohomologyMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl)
      (empty_subset (id ⁻¹' orbitSet G E (∅ : Set S)))).hom
        ((trivialGroupIso (orbitSet G E (∅ : Set S)) M n).hom.hom y))
  have hδ : (connectingOver E hS M n).hom
      ((trivialGroupIso (orbitSet G E (∅ : Set S)) M n).hom.hom y) =
        (trivialGroupIso (orbitSet G E (S : Set X)) M (n + 1)).hom.hom
          ((Cech.tupleConnecting (orbitSet G E (S : Set X)) M n).hom w) :=
    (congrArg (Cech.embeddingConnecting M n hi hr) hw.symm).trans
      (Cech.embeddingConnecting_embeddingEquiv hi hr w)
  refine (congrArg (orbitsOver E (S : Set X) M (n + 1)).hom hδ).trans ?_
  refine (orbitsOver_trivialGroupIso _).trans ?_
  have hqe : ∀ (g : G) p, q (g • p) = (1 : G →* PUnit.{1}) g • q p := fun g _ =>
    Quotient.sound ⟨g, rfl⟩
  have hq : (Prod.snd ⁻¹' S : Set (E × X)) ⊆ q ⁻¹' orbitSet G E (S : Set X) :=
    subset_preimage_image _ _
  have hS' : ∀ g : G, g • (Prod.snd ⁻¹' S : Set (E × X)) ⊆ Prod.snd ⁻¹' S :=
    smul_preimage_snd_subset (smul_coe_subset S)
  let v : cohomologyIn (Prod.snd ⁻¹' S : Set (E × X)) ∅ (trivialCoeff G M) n :=
    (cohomologyInMap (1 : G →* PUnit.{1}) (f := q) continuous_quotient_mk' hqe hq (empty_subset _)
      (CoeffHom.ofTrivial _ LinearMap.id) n).hom w
  let v' : cohomologyIn (Prod.snd ⁻¹' S : Set (E × X)) ∅ (trivialCoeff G M) n :=
    (cohomologyInMap (MonoidHom.id G) (f := (Prod.snd : E × X → X)) continuous_snd (fun _ _ => rfl)
      (A' := (S : Set X)) subset_rfl (empty_subset _) (CoeffHom.id _) n).hom z
  have hv : v = v' := by
    refine injective_restrict_prod hS (j := j) rfl hj (fun _ _ => rfl) (fun p _ => p.2.2)
      (empty_subset _) ?_
    refine Eq.trans ?_ (Eq.trans h ?_)
    · have hw' : (Cech.tupleMap (A := ∅) (B := ∅) (D := univ) (D' := orbitSet G E (S : Set X))
          (assocIncl E S) M n (fun p _ => hr.subset ⟨p, rfl⟩) (empty_subset _)).hom w =
          (Cech.tupleMap (A := ∅) (B := orbitSet G E (∅ : Set S)) (D := univ) (D' := univ)
            (.id _) M n (subset_univ _) (empty_subset _)).hom y :=
        (trivialGroupIso (∅ : Set (AssocSpace G E S)) M n).toLinearEquiv.injective
          (hw.trans (Cech.trivialGroupIso_tupleMap (.id _) (empty_subset _) y).symm)
      let qS : E × S → AssocSpace G E S := Quotient.mk (orbitRel G (E × S))
      have hqS : ∀ (g : G) p, qS (g • p) = (1 : G →* PUnit.{1}) g • qS p := fun g _ =>
        Quotient.sound ⟨g, rfl⟩
      have hc : Continuous qS := continuous_quotient_mk'
      have h₃ := congrArg (cohomologyInMap (1 : G →* PUnit.{1}) hc hqS (subset_univ univ)
        (empty_subset (qS ⁻¹' ∅)) (CoeffHom.ofTrivial (1 : G →* PUnit.{1})
          (LinearMap.id (R := R) (M := M))) n).hom hw'
      refine Eq.trans ?_ (h₃.trans ?_)
      · refine (cohomologyInMap_cohomologyInMap (f := j) (g := q) (h := q ∘ j)
          (γ := (1 : G →* PUnit.{1})) (MonoidHom.ext fun _ => rfl) rfl hj _ continuous_quotient_mk'
          hqe (continuous_quotient_mk'.comp hj) (fun g p => hqe g (j p)) _ _ hq _
          (fun p _ => hq p.2.2) (empty_subset _) _ _ (CoeffHom.ofTrivial _ LinearMap.id) rfl
          w).trans ?_
        exact (cohomologyInMap_cohomologyInMap (f := qS) (g := assocIncl E S) (h := q ∘ j)
          (γ := (1 : G →* PUnit.{1})) (MonoidHom.ext fun _ => rfl) rfl hc hqS _ _
          (continuous_quotient_mk'.comp hj) (fun g p => hqe g (j p)) _ _ _ _
          (fun p _ => hq p.2.2) (empty_subset _) _ _ (CoeffHom.ofTrivial _ LinearMap.id) rfl
          w).symm
      · refine (cohomologyInMap_cohomologyInMap (f := qS) (g := id) (h := qS)
          (γ := (1 : G →* PUnit.{1})) (MonoidHom.ext fun _ => rfl) rfl hc hqS _ _ hc hqS _ _ _ _
          (subset_univ _) (empty_subset _) _ _ (CoeffHom.ofTrivial _ LinearMap.id) rfl y).trans ?_
        exact (orbitsOver_trivialGroupIso y).symm
    · exact (cohomologyInMap_cohomologyInMap (f := (Prod.snd : E × S → S)) (g := Subtype.val)
        (h := (Prod.snd : E × X → X) ∘ j) (MonoidHom.comp_id _) rfl continuous_snd (fun _ _ => rfl)
        continuous_subtype_val (fun _ _ => rfl) (continuous_snd.comp hj) (fun _ _ => rfl) _ _
        (fun a _ => a.2) (empty_subset _) (fun p _ => p.2.2) (empty_subset _) (CoeffHom.id _)
        (CoeffHom.id _) (CoeffHom.id _) rfl z).trans
        (cohomologyInMap_cohomologyInMap (f := j) (g := (Prod.snd : E × X → X))
          (A' := Prod.snd ⁻¹' (S : Set X)) (B' := ∅)
          (h := (Prod.snd : E × X → X) ∘ j) (MonoidHom.comp_id _) rfl hj (fun _ _ => rfl)
          continuous_snd (fun _ _ => rfl) (continuous_snd.comp hj) (fun _ _ => rfl)
          (fun p _ => p.2.2) (empty_subset _) subset_rfl (empty_subset _) (fun p _ => p.2.2)
          (empty_subset _) (CoeffHom.id _) (CoeffHom.id _) (CoeffHom.id _) rfl z).symm
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInConnecting_naturality
    (α := (1 : G →* PUnit.{1})) (f := q) continuous_quotient_mk' hqe (subset_univ univ) hq
    (empty_subset _) (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id (R := R) (M := M)))
    (subset_univ _) (empty_subset _) hS' (subset_univ _) (empty_subset _)
    (smul_subset_of_subsingleton (orbitSet G E (S : Set X))) n)) w
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInConnecting_naturality
    (α := MonoidHom.id G) (f := (Prod.snd : E × X → X)) continuous_snd (fun _ _ => rfl)
    (subset_univ univ) (B' := (S : Set X)) subset_rfl (empty_subset _)
    (CoeffHom.id (trivialCoeff G M)) (subset_univ _) (empty_subset _) hS' (subset_univ _)
    (empty_subset _) (smul_coe_subset S) n)) z
  exact h₁.trans ((congrArg (cohomologyInConnecting (trivialCoeff G M) (subset_univ _)
    (empty_subset _) hS' n).hom hv).trans h₂.symm)

end Over

section Comparison

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]
  {R : Type v} [CommRing R] {S : SubMulAction G X} {M : ModuleCat.{v} R} {n : ℕ}

/-- **The comparison commutes with the connecting maps**: for a closed invariant subspace `S` of a
paracompact Hausdorff space `X` with an action of a finite group the comparisons for `S` and for
`(X, S)` commute with `δ : Ȟⁿ_G(S; M) → Ȟⁿ⁺¹_G(X, S; M)`. The left side is formed with the coverings
of `X`; `restrictSubspace` is the isomorphism with the cohomology of the `G`-space `S`. -/
theorem comparison_connecting (hS : IsClosed (S : Set X))
    (z : cohomologyIn.{0, v} (S : Set X) ∅ (trivialCoeff G M) n) :
    haveI : ParacompactSpace S := hS.isClosedEmbedding_subtypeVal.paracompactSpace
    comparison hS (smul_coe_subset S) M (n + 1) ((cohomologyInConnecting (trivialCoeff G M)
        (subset_univ (S : Set X)) (empty_subset _) (smul_coe_subset S) n).hom z) =
      (connecting hS M n).hom
        (comparison isClosed_empty invariant_empty M n ((restrictSubspace S M n).hom z)) := by
  have := Lashof.t2_join G
  have : ParacompactSpace S := hS.isClosedEmbedding_subtypeVal.paracompactSpace
  rw [comparison_eq_iff]
  exact orbitsOver_connectingOver (MilnorJoin G) hS _ z (orbitsOver_comparison _ _ _)

end Comparison

end TopComb.BorelCech
