import SphericalRips.RipsStackRelTriv

/-!
# The relative groups of the stack bundle (`eq:stackrel`)

Manuscript, proof of `prop:Y9hom`, equation `eq:stackrel`: for the pair
`(Y^{(9)}, Y^{(9)}_0)`, where `Y^{(9)} = Y^{(9)}_0 ∪_{f_s} D_s` is obtained by attaching the stack
bundle `D_s = SO(3) ×_{C₃} P_s` along its boundary sphere bundle `S_s`,

`Hⱼ(Y^{(9)}, Y^{(9)}_0) ≅ Hⱼ(D_s, S_s) ≅ H_{j-3}(SO(3)/C₃)`,

so the relative groups are `ℤ/6` in degree `4`, `0` in degree `5`, `ℤ` in degree `6` and `0` in
degrees `≥ 7`. The steps:

* excision for the attachment (`SphericalRips.AttHom.isIso_attach_attPair`):
  `Hⱼ(D_s, S_s) ≅ Hⱼ(Y^{(9)}, Y^{(9)}_0)` (`stackRelIso`);
* the trivialization `(D_s, S_s) ≅ SO(3)/C₃ × (D³, S²)`
  (`SphericalRips.StackRel.stackPairIso`);
* the product Thom isomorphism `H_{k+3}(B × (D³, S²)) ≅ Hₖ(B)` (TauCeti's
  `prodThomPairSingularHomologyIso`, through `SphericalRips.AttHom.isIso_toThom`)
  (`dStackIso`);
* the homology of `SO(3)/C₃` (`SphericalRips.StackRel.hOneAqEquiv` and its companions).

Results: **`stackRelFour : StackRelFour`** and **`stackRelHigh : StackRelHigh`**, the two inputs
of `SphericalRips.S2Hom.Y9_homology` and `SphericalRips.S2Hom.thm_main_s2_changes` on the stack
bundle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti

namespace SphericalRips.StackRel

open SphericalRips.Attach SphericalRips.AttHom SphericalRips.Marked SphericalRips.S2Hom
open SphericalRips.ModelHom (Aq HS)

/-- The pair `(D_s, S_s)`. -/
abbrev dsPair : TopPair :=
  attPair (attGrp stack) (pRep attData_stack.inj) (pGauge_pRep attData_stack.inj)

/-- **Excision**: `Hⱼ(D_s, S_s) ≅ Hⱼ(Y^{(9)}, Y^{(9)}_0)`. -/
def stackRelIso (n : ℕ) : stackRel n ≅ Hr dsPair n :=
  have := Marked.finite_attGrp_of bandParam_nine attData_stack
  have := isIso_attach_attPair (attGrp stack) (pRep attData_stack.inj)
    (pGauge_pRep attData_stack.inj) isDiskGauge_μs (isAttachment_attSp' attData_stack fStackZero)
    Rz n
  (asIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap _
    (isAttachment_attSp' attData_stack fStackZero).mapsTo) Rz n)).symm

/-- **The Thom isomorphism of the trivial stack bundle**:
`H_{k+3}(D_s, S_s) ≅ H_{k+3}(SO(3)/C₃ × (D³, S²)) ≅ Hₖ(SO(3)/C₃)`. -/
def dStackIso (k : ℕ) : Hr dsPair (k + 3) ≅ HS (TopCat.of Aq) k :=
  have := isIso_toThom isDiskGauge_nrm Aq Rz (k + 3)
  TopPair.singularHomologyMapIso Rz stackPairIso (k + 3) ≪≫
    asIso (TopPair.singularHomologyMap (toThom isDiskGauge_nrm Aq) Rz (k + 3)) ≪≫
    prodThomPairSingularHomologyIso Rz Aq (Eu 3) k (k + 3) (by rw [finrank_euclideanSpace_fin])

/-- **`Hⱼ(Y^{(9)}, Y^{(9)}_0) ≅ H_{j-3}(SO(3)/C₃)`** (`eq:stackrel`). -/
def stackRelShiftIso (k : ℕ) : stackRel (k + 3) ≅ HS (TopCat.of Aq) k :=
  stackRelIso (k + 3) ≪≫ dStackIso k

/-- **`H₄(Y^{(9)}, Y^{(9)}_0) ≅ H₁(SO(3)/C₃) ≅ ℤ/6`** (`eq:stackrel`). -/
theorem stackRelFour : StackRelFour :=
  ⟨(stackRelShiftIso 1).toLinearEquiv.toAddEquiv.trans hOneAqEquiv⟩

/-- **The relative groups of the stack bundle in degrees at least five** (`eq:stackrel`):
`H₅(Y^{(9)}, Y^{(9)}_0) ≅ H₂(SO(3)/C₃) = 0`, `H₆ ≅ H₃(SO(3)/C₃) ≅ ℤ`, `Hⱼ = 0` for `j ≥ 7`. -/
theorem stackRelHigh : StackRelHigh where
  five := isZero_Aq_two.of_iso (stackRelShiftIso 2)
  six := by
    obtain ⟨e⟩ := Aq_three_equiv
    exact ⟨(stackRelShiftIso 3).toLinearEquiv.toAddEquiv.trans e⟩
  high j hj := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    exact (isZero_Aq_of_four_le (by omega)).of_iso (stackRelShiftIso k)

end SphericalRips.StackRel
