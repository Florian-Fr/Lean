module

public import TopComb.CechBorel.FixedPointModules.InducedPairs
public import TopComb.CechBorel.FixedPointModules.SignCover
public import TopComb.CechBorel.FixedPointModules.TransferPeriodicity
public import TopComb.SerreGeneralGroups.CupProducts

/-!
# The transfer sequence of a Borel pair and a character of order two

Let `χ : G → {1, -1}` be a homomorphism and `(X, A)` a pair of `G`-spaces. The double cover of Borel
pairs defined by `χ` has a characteristic class that is the pull-back of a class `w ∈ H¹(BG; 𝔽₂)`
(`TopComb.FixedPointModules.signClass`), and the transfer is linear over `H*(BG; 𝔽₂)`
(`TopComb.FixedPointModules.transfer_baseProduct`). For a class `u ∈ H⁴(BG; 𝔽₂)` this gives a
transfer sequence with operators of degree four
(`TopComb.FixedPointModules.signTransferSequence`):

`Hⁿ_G(X, A) → Hⁿ_G({1, -1} × (X, A)) → Hⁿ_G(X, A) → Hⁿ⁺¹_G(X, A) → Hⁿ⁺¹_G({1, -1} × (X, A))`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology Opposite Simplicial SSet
open HomologicalComplex

namespace TopComb.FixedPointModules

open Height.DoubleCover (chosenLabel w₁ cocycle edge_cocycle)

variable {G : Type} [Group G] (χ : G →* ℤˣ)

/-! ### The characteristic class -/

/-- The projection `EG ×_G pt → BG` is a homeomorphism. -/
def pointHomeomorph (G : Type) [Group G] : borelSpace G (OnePoint G) ≃ₜ classifyingSpace G :=
  let q : C(universalGSpace G, classifyingSpace G) :=
    ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  let j : C(universalGSpace G, borelSpace G (OnePoint G)) :=
    ⟨fun e ↦ borelMk G e PUnit.unit, (isOpenQuotientMap_borelMk (G := G)).continuous.comp
      (continuous_id.prodMk continuous_const)⟩
  have hj : Function.FactorsThrough j q := fun e e' h ↦ by
    obtain ⟨g, rfl⟩ := classifyingSpaceProj_eq_iff.1 h
    exact borelMk_smul_diag g e' (show OnePoint G from PUnit.unit)
  let r : C(classifyingSpace G, borelSpace G (OnePoint G)) :=
    IsQuotientMap.lift (f := q) (isQuotientMap_classifyingSpaceProj G) j hj
  have hr (e : universalGSpace G) : r (classifyingSpaceProj G e) = borelMk G e PUnit.unit :=
    DFunLike.congr_fun (g := j) (IsQuotientMap.lift_comp (f := q)
      (isQuotientMap_classifyingSpaceProj G) j hj) e
  { toFun := borelBaseProj G (OnePoint G)
    invFun := r
    left_inv := fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      exact (congrArg r (borelBaseProj_mk e x)).trans (hr e)
    right_inv := fun z ↦ by
      obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G z
      exact (congrArg (borelBaseProj G (OnePoint G)) (hr e)).trans (borelBaseProj_mk e _) }

/-- The characteristic class of the cover `EG ×_G {1, -1} → EG ×_G pt`. -/
def pointClass : CohomologyGroup (ZMod 2) (TopCat.of (borelSpace G (OnePoint G))) 1 :=
  let := borelInvolutionAction (smul_units_comm χ (OnePoint G))
  w₁ (isQuotientCoveringMap_pointCover χ)

/-- The characteristic class is the class of the function `pointEdge`. -/
theorem isClassOfValues_pointEdge : IsClassOfValues (pointClass χ) (pointEdge χ) := by
  let := borelInvolutionAction (smul_units_comm χ (OnePoint G))
  let hp := isQuotientCoveringMap_pointCover χ
  let z := cocycle hp (chosenLabel hp)
  let K := Height.Cx (Height.Sing (borelSpace G (OnePoint G)))
  have hz : K.d 1 (1 + 1) (K.iCycles 1 z) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d 1 (1 + 1)) z
  exact ⟨K.iCycles 1 z, hz, funext fun s ↦ edge_cocycle hp (chosenLabel hp) s,
    (homologyπ_eq_kerClass z hz).symm⟩

/-- **The characteristic class** `w ∈ H¹(BG; 𝔽₂)` of a character `χ : G → {1, -1}`. -/
theorem exists_signClass : ∃ w : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 1,
    cohomologyMap (TopCat.ofHom (borelBaseProj G (OnePoint G))) 1 w = pointClass χ :=
  (bijective_singularCohomologyMap_homeomorph (ZMod 2) (pointHomeomorph G) 1).2 _

/-- **The characteristic class** `w ∈ H¹(BG; 𝔽₂)` of a character `χ : G → {1, -1}`. -/
def signClass : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 1 :=
  (exists_signClass χ).choose

/-- The pull-back of the characteristic class to `EG ×_G pt`. -/
theorem cohomologyMap_signClass :
    cohomologyMap (TopCat.ofHom (borelBaseProj G (OnePoint G))) 1 (signClass χ) = pointClass χ :=
  (exists_signClass χ).choose_spec

section Pair

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (A : SubMulAction G X)

/-- The product with the pull-back of a class along a map from the ambient space of the pair. -/
private theorem cup_eq_pullbackCup {Z : TopCat.{0}} (g : (borelPair A).fst ⟶ Z) {p q n : ℕ}
    (h : p + q = n) (b : CohomologyGroup (ZMod 2) Z p)
    (x : PairCohomology.Group (ZMod 2) (borelPair A) q) :
    PairCohomology.cup (P := borelPair A) h (cohomologyMap g p b) x =
      (borelPair A).pullbackCup (ModuleCat.of (ZMod 2) (ZMod 2)) g q p n h x b := by
  rw [TopPair.pullbackCup_apply]
  exact (SerrePages.pairSingularCup_rightUnitor_eq _ _ _).symm

/-- The product of a class of `BG` with the class of a relative cocycle. -/
theorem baseCup_relClass {p q n : ℕ} (h : p + q = n)
    {b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) p}
    {a : (TopCat.toSSet.obj (TopCat.of (classifyingSpace G))) _⦋p⦌ → ZMod 2}
    (hb : IsClassOfValues b a) (ha : simplexCobd _ p a = 0)
    (φ : relCocycles (ZMod 2) (TopPair.toSSetPair.obj (borelPair A)) q) :
    baseCup A h b (relClass (ZMod 2) _ q φ) = relClass (ZMod 2) _ n
      ⟨_, baseProduct_mem_relCocycles (P := TopPair.toSSetPair.obj (borelPair A))
        (π := TopCat.toSSet.map (TopCat.ofHom (borelBaseProj G X))) h ha φ.2⟩ :=
  (cup_eq_pullbackCup A (TopCat.ofHom (borelBaseProj G X)) h b _).trans
    (pullbackCup_relClass (P := borelPair A) (TopCat.ofHom (borelBaseProj G X)) h hb ha φ)

/-- The function `ω` is a cocycle. -/
theorem simplexCobd_pointEdge : simplexCobd _ 1 (pointEdge χ) = 0 := by
  obtain ⟨x, hx, h, -⟩ := isClassOfValues_pointEdge χ
  rw [← h, ← values_singularCochain_d, hx]
  exact map_zero (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) _ (1 + 1))

/-- **The product with the characteristic class** `w` is given by the function `ω`. -/
theorem relClass_edgeProduct {n : ℕ}
    (φ : relCocycles (ZMod 2) (TopPair.toSSetPair.obj (borelPair A)) n) :
    relClass (ZMod 2) _ (n + 1) ⟨_, (signDoubleLabel χ A).edgeProduct_mem_relCocycles φ.2⟩ =
      baseCup A (add_comm 1 n) (signClass χ) (relClass (ZMod 2) _ n φ) := by
  let g : TopCat.of (borelSpace G X) ⟶ TopCat.of (borelSpace G (OnePoint G)) :=
    TopCat.ofHom (borelMap (toOnePoint G X))
  have h₁ : cohomologyMap (TopCat.ofHom (borelBaseProj G X)) 1 (signClass χ) =
      cohomologyMap g 1 (pointClass χ) := by
    rw [← cohomologyMap_signClass, ← cohomologyMap_comp]
    exact congrArg (fun f ↦ cohomologyMap f 1 (signClass χ))
      (TopCat.ext fun z ↦ (borelBaseProj_borelMap (toOnePoint G X) z).symm)
  refine Eq.symm (Eq.trans (congrArg (fun c ↦ PairCohomology.cup (P := borelPair A)
    (add_comm 1 n) c (relClass (ZMod 2) _ n φ)) h₁) ?_)
  refine (cup_eq_pullbackCup A g (add_comm 1 n) (pointClass χ) _).trans ?_
  exact pullbackCup_relClass (P := borelPair A) g (add_comm 1 n) (isClassOfValues_pointEdge χ)
    (simplexCobd_pointEdge χ) φ

/-- The pull-back of the double cover is the map of Borel pairs. -/
theorem signDoubleLabel_pull {n : ℕ} (x : PairCohomology.Group (ZMod 2) (borelPair A) n) :
    (signDoubleLabel χ A).pull n x =
      PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (signPairProj χ A) n x := rfl

/-- The transfer `Hⁿ_G({1, -1} × (X, A); 𝔽₂) → Hⁿ_G(X, A; 𝔽₂)`. -/
abbrev signTransfer (n : ℕ) : PairCohomology.Group (ZMod 2) (borelPair (signPart χ A)) n →ₗ[ZMod 2]
    PairCohomology.Group (ZMod 2) (borelPair A) n :=
  (signDoubleLabel χ A).transfer n

/-- **The transfer is linear** over `H*(BG; 𝔽₂)`. -/
theorem signTransfer_baseCup {p q n : ℕ} (h : p + q = n)
    (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) p)
    (y : PairCohomology.Group (ZMod 2) (borelPair (signPart χ A)) q) :
    signTransfer χ A n (baseCup (signPart χ A) h b y) = baseCup A h b (signTransfer χ A q y) := by
  obtain ⟨a, -, ha, hb⟩ := exists_values_of_class b
  obtain ⟨φ, rfl⟩ := surjective_relClass y
  let D := signDoubleLabel χ A
  refine (congrArg (D.transfer n) (baseCup_relClass (signPart χ A) h hb ha φ)).trans ?_
  refine (D.transfer_relClass _).trans ?_
  refine Eq.trans ?_ (congrArg (baseCup A h b) (D.transfer_relClass φ)).symm
  refine Eq.trans ?_ (baseCup_relClass A h hb ha _).symm
  refine congrArg _ (Subtype.ext (D.ext_proj fun σ ↦ ?_))
  let π := TopCat.toSSet.map (TopCat.ofHom (borelBaseProj G X))
  let π' := TopCat.toSSet.map (TopCat.ofHom (borelBaseProj G (SignProduct χ X)))
  have h₁ : π.app (op ⦋n⦌) (D.proj n σ) = π'.app (op ⦋n⦌) σ :=
    congrArg (fun f ↦ (TopCat.toSSet.map f).app (op ⦋n⦌) σ)
      (show TopPair.Hom.fst (signPairProj χ A) ≫ TopCat.ofHom (borelBaseProj G X) =
        TopCat.ofHom (borelBaseProj G (SignProduct χ X)) from
          TopCat.ext (borelBaseProj_borelMap (signProj χ X)))
  have h₂ : π'.app (op ⦋n⦌) (D.flip n σ) = π'.app (op ⦋n⦌) σ :=
    congrArg (fun f ↦ (TopCat.toSSet.map f).app (op ⦋n⦌) σ)
      (show TopPair.Hom.fst (signPairMove χ A (-1)) ≫
          TopCat.ofHom (borelBaseProj G (SignProduct χ X)) =
        TopCat.ofHom (borelBaseProj G (SignProduct χ X)) from
          TopCat.ext (borelBaseProj_borelMap (signMove χ X (-1))))
  have h₃ : simplexBack p q h.le (D.flip n σ) = D.flip q (simplexBack p q h.le σ) :=
    (NatTrans.naturality_apply (D.cover.act (-1)).right
      (SimplexCategory.subinterval p q h.le).op σ).symm
  have h₄ : simplexBack p q h.le (D.proj n σ) = D.proj q (simplexBack p q h.le σ) :=
    (NatTrans.naturality_apply D.cover.proj.right
      (SimplexCategory.subinterval p q h.le).op σ).symm
  refine (D.transferValues_proj _ σ).trans ?_
  change a (simplexFront p (by omega) (π'.app (op ⦋n⦌) σ)) * φ.1 (simplexBack p q h.le σ) +
    a (simplexFront p (by omega) (π'.app (op ⦋n⦌) (D.flip n σ))) *
      φ.1 (simplexBack p q h.le (D.flip n σ)) =
    a (simplexFront p (by omega) (π.app (op ⦋n⦌) (D.proj n σ))) *
      D.transferValues q φ.1 (simplexBack p q h.le (D.proj n σ))
  rw [h₁, h₂, h₃, h₄, D.transferValues_proj, mul_add]

/-- The pull-back is linear over `H*(BG; 𝔽₂)`. -/
theorem rel_signPairProj_baseCup {p q n : ℕ} (h : p + q = n)
    (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) p)
    (x : PairCohomology.Group (ZMod 2) (borelPair A) q) :
    PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (signPairProj χ A) n (baseCup A h b x) =
      baseCup (signPart χ A) h b
        (PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (signPairProj χ A) q x) := by
  refine DirectSum.of_injective
    (β := PairCohomology.Group (ZMod 2) (borelPair (signPart χ A))) n ?_
  have h₁ := pairPullback_pairAction (ZMod 2) (A := A) (B := signPart χ A) (signProj χ X)
    (fun _ h ↦ h) (cohomologyOf p b) (PairCohomology.of q x)
  rw [pairAction_of_eq (ZMod 2) A h, PairCohomology.map_of, PairCohomology.map_of,
    pairAction_of_eq (ZMod 2) (signPart χ A) h] at h₁
  exact h₁

/-- The products with a class of degree four and with a class of degree one commute. -/
theorem baseCup_comm {n : ℕ} (u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4)
    (w : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 1)
    (x : PairCohomology.Group (ZMod 2) (borelPair A) n) :
    baseCup A (add_comm 1 (n + 4)) w (baseCup A (add_comm 4 n) u x) =
      baseCup A (show 4 + (n + 1) = n + 4 + 1 by omega) u (baseCup A (add_comm 1 n) w x) := by
  refine DirectSum.of_injective (β := PairCohomology.Group (ZMod 2) (borelPair A)) (n + 4 + 1) ?_
  have h₁ := congrArg (fun T : Module.End (ZMod 2) (PairTotal (ZMod 2) A) ↦
    T (PairCohomology.of n x)) (commute_pairAction (ZMod 2) A (by decide : Even 4) u
      (cohomologyOf 1 w)).eq
  change pairAction (ZMod 2) A (cohomologyOf 4 u) (pairAction (ZMod 2) A (cohomologyOf 1 w) _) =
    pairAction (ZMod 2) A (cohomologyOf 1 w) (pairAction (ZMod 2) A (cohomologyOf 4 u) _) at h₁
  rw [pairAction_of_eq (ZMod 2) A (add_comm 1 n), pairAction_of_eq (ZMod 2) A (add_comm 4 n),
    pairAction_of_eq (ZMod 2) A (add_comm 1 (n + 4)),
    pairAction_of_eq (ZMod 2) A (show 4 + (n + 1) = n + 4 + 1 by omega)] at h₁
  exact h₁.symm

/-- **The transfer sequence of a Borel pair** for a character `χ : G → {1, -1}` and a class
`u ∈ H⁴(BG; 𝔽₂)`: restriction to `{1, -1} × (X, A)`, transfer, product with the characteristic class
of `χ`, and products with `u`. -/
def signTransferSequence
    (u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4) :
    TransferSequence (fun n ↦ PairCohomology.Group (ZMod 2) (borelPair A) n)
      (fun n ↦ PairCohomology.Group (ZMod 2) (borelPair (signPart χ A)) n) where
  res n := (PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2))
    (signPairProj χ A) n).toAddMonoidHom
  tr n := (signTransfer χ A n).toAddMonoidHom
  w n := (PairCohomology.cup (P := borelPair A) (add_comm 1 n)
    (cohomologyMap (TopCat.ofHom (borelBaseProj G X)) 1 (signClass χ))).toAddMonoidHom
  u n := (PairCohomology.cup (P := borelPair A) (add_comm 4 n)
    (cohomologyMap (TopCat.ofHom (borelBaseProj G X)) 4 u)).toAddMonoidHom
  v n := (PairCohomology.cup (P := borelPair (signPart χ A)) (add_comm 4 n)
    (cohomologyMap (TopCat.ofHom (borelBaseProj G (SignProduct χ X))) 4 u)).toAddMonoidHom
  res_u n x := rel_signPairProj_baseCup χ A (add_comm 4 n) u x
  tr_v n y := signTransfer_baseCup χ A (add_comm 4 n) u y
  w_u n x := baseCup_comm A u (signClass χ) x
  tr_res n x := (signDoubleLabel χ A).transfer_pull x
  res_w n x := by
    obtain ⟨φ, rfl⟩ := surjective_relClass x
    exact (congrArg ((signDoubleLabel χ A).pull (n + 1)) (relClass_edgeProduct χ A φ)).symm.trans
      ((signDoubleLabel χ A).pull_edgeProduct φ)
  exists_tr n x h := by
    obtain ⟨φ, rfl⟩ := surjective_relClass x
    exact (signDoubleLabel χ A).exists_transfer_eq φ ((relClass_edgeProduct χ A φ).trans h)
  exists_w n x h := by
    obtain ⟨φ, hφ⟩ := (signDoubleLabel χ A).exists_product_eq x h
    exact ⟨_, (relClass_edgeProduct χ A φ).symm.trans hφ⟩
  exists_res n y h := (signDoubleLabel χ A).exists_pull_eq y h

end Pair

end TopComb.FixedPointModules
