import SphericalRips.RipsMarkLadderSq
import SphericalRips.RipsS2HomModels
import SphericalRips.RipsCircBunAttFive

/-!
# Theorem `thm:marked` in homology from the marked ladders

Manuscript, Section `sec:marked` (Theorem `thm:marked`) and Section `sec:s2hom` (Proposition
`prop:Wpmodels`). A `MarkedLadder` consists of the three maps of pairs

`Λ₅ : (M₅, M⁰₅) → (B₅, B⁰₅)`, `Λ₇ : (M₇, M⁰₇) → (B₇, B⁰₇)`, `Λ₉ : (M₉, M⁰₉) → (B₉, B⁰₉)`

(the associated marked lifts), each inducing isomorphisms on relative homology, together with
the square of the absolute comparisons at `p = 5`, commuting up to homotopy in the subspace:
`Λ₅ ∘ a ≃ q ∘ forget` as maps `A → B⁰₅` (`a : A → M⁰₅` the triangle circle, `q : Q₃ → B⁰₅` the
regular tetrahedra). The squares `Λ₇ ∘ m ≃ b ∘ Λ₅` (maps `M₅ → B⁰₇`) and `Λ₉ ∘ m ≃ b ∘ Λ₇` (maps
`M₇ → B⁰₉`) are the parameter homotopies of `RipsMarkLadderSq`.

From it, using the ladder algebra of `RipsMarkLadderChase`:

* `MarkedLadder.s2WIdent`: `S2WIdent`, with the models of `T_p = C_p(u_p)` (`wModelData_circ`);
* `MarkedLadder.s2WIdentFive`: `S2WIdentFive` (with `triangleDegree_five`);
* `MarkedLadder.tetraGeneratesSeven`: `TetraGeneratesSeven`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory Topology Real

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.Marked
open SphericalRips.CircLaw SphericalRips.S2Hom

/-- **The marked ladders** (Theorem `thm:marked`): the three marked lifts
`Λ_p : (M_p, M⁰_p) → (B_p, B⁰_p)` (described by the keys of their values: `[g, μ] ↦ g L_{a_p}(μ)`)
with isomorphisms on relative homology, and the homotopy of the tetrahedral square at `p = 5`. -/
structure MarkedLadder where
  /-- `Λ₅ : M₅ → B₅`. -/
  lam5 : C(MP 5, BFive)
  key5 : ∀ g t, (lam5 (Bun.mk g t)).key = liftKeyRot (aP 5) g t.key
  mapsTo5 : Set.MapsTo lam5 (M0P 5) B0Five
  rel5 : ∀ k, IsIso (rl (pairMap lam5 mapsTo5) k)
  sq5 : ((resMap lam5 mapsTo5).comp aFive).Homotopic (qFive.comp forgetApex)
  /-- `Λ₇ : M₇ → B₇`. -/
  lam7 : C(MP 7, BSeven)
  key7 : ∀ g t, (lam7 (Bun.mk g t)).key = liftKeyRot (aP 7) g t.key
  mapsTo7 : Set.MapsTo lam7 (M0P 7) B0Seven
  rel7 : ∀ k, IsIso (rl (pairMap lam7 mapsTo7) k)
  /-- `Λ₉ : M₉ → B₉`. -/
  lam9 : C(MP 9, BNine)
  key9 : ∀ g t, (lam9 (Bun.mk g t)).key = liftKeyRot (aP 9) g t.key
  mapsTo9 : Set.MapsTo lam9 (M0P 9) B0Nine
  rel9 : ∀ k, IsIso (rl (pairMap lam9 mapsTo9) k)

namespace MarkedLadder

variable (L : MarkedLadder)

/-- The ladder square of `B₅`. -/
theorem ladder5 : IsLadderSq (triP 5 (by norm_num)) (triP_fixed 5 (by norm_num)) BFive L.lam5
    ((valMap B0Five).comp qFive) :=
  isLadderSq_base _ _ L.lam5 L.mapsTo5 L.rel5 aFive bijective_aFive val_comp_aFive qFive
    bijective_qFive L.sq5

/-- The ladder square of `B₇`. -/
theorem ladder7 : IsLadderSq (triP 7 (by norm_num)) (triP_fixed 7 (by norm_num)) BSeven L.lam7
    ((valMap B0Seven).comp (bSeven.comp ((valMap B0Five).comp qFive))) :=
  isLadderSq_step _ _ L.ladder5 _ _ L.lam7 L.mapsTo7 L.rel7 mSeven bijective_mSeven
    mSeven_triangle bSeven bijective_bSeven (sq_seven L.lam5 L.key5 L.lam7 L.key7 L.mapsTo7)

/-- The ladder square of `B₉`. -/
theorem ladder9 : IsLadderSq (triP 9 (by norm_num)) (triP_fixed 9 (by norm_num)) BNine L.lam9
    ((valMap B0Nine).comp (bNine.comp ((valMap B0Seven).comp
      (bSeven.comp ((valMap B0Five).comp qFive))))) :=
  isLadderSq_step _ _ L.ladder7 _ _ L.lam9 L.mapsTo9 L.rel9 mNine bijective_mNine
    mNine_triangle bNine bijective_bNine (sq_nine L.lam7 L.key7 L.lam9 L.key9 L.mapsTo9)

end MarkedLadder

/-- Transport of the homology identification along a homotopy equivalence `B ≃ Y`. -/
theorem wModelIdent_of {m : ℕ} {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B]
    (D : WModelData m) (e : ContinuousMap.HomotopyEquiv B Y)
    (h : ∀ k, 3 ≤ k → Nonempty (HS (TopCat.of B) k ≅ HS (TopCat.of D.W) k)) :
    WModelIdent Y D := fun k hk =>
  ⟨(hsIsoOfHEq e.symm k) ≪≫ Classical.choice (h k hk)⟩

/-- The model data of `T₅ = C₅(u₅)`. -/
abbrev dFive : WModelData 3 := wModelData_circ 5 (by decide) le_rfl 5 le_rfl

/-- The model data of `T₇ = C₇(u₇)`. -/
abbrev dSeven : WModelData 5 := wModelData_circ 7 (by decide) (by norm_num) 7 le_rfl

/-- The model data of `T₉ = C₉(u₉)`. -/
abbrev dNine : WModelData 7 := wModelData_circ 9 (by decide) (by norm_num) 9 le_rfl

namespace MarkedLadder

variable (L : MarkedLadder)
include L

theorem ident5 : WModelIdent Y5 dFive := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_Yd (k := 1) le_rfl (N := 6) le_rfl
  exact wModelIdent_of dFive e fun k hk => nonempty_iso_wmodel _ _ L.ladder5 hk

theorem ident7 : WModelIdent Y7 dSeven := by
  obtain ⟨e, -⟩ := exists_hequiv_Y7
  exact wModelIdent_of dSeven e fun k hk => nonempty_iso_wmodel _ _ L.ladder7 hk

theorem ident9 : WModelIdent Y9zero dNine := by
  obtain ⟨e, -⟩ := exists_hequiv_Y9zero
  exact wModelIdent_of dNine e fun k hk => nonempty_iso_wmodel _ _ L.ladder9 hk

/-- **The homology form of `thm:marked`** (`S2WIdent`). -/
theorem s2WIdent : S2WIdent := ⟨⟨_, L.ident5⟩, ⟨_, L.ident7⟩, ⟨_, L.ident9⟩⟩

/-- **The pentagonal identification with its triangle degree** (`S2WIdentFive`). -/
theorem s2WIdentFive : S2WIdentFive := ⟨dFive, L.ident5, CircBunAtt.triangleDegree_five⟩

/-- **The regular-tetrahedron class generates `H₃(B₈(r₇)) ≅ ℤ/4`** (`TetraGeneratesSeven`). -/
theorem tetraGeneratesSeven : TetraGeneratesSeven := by
  have h := surjective_w_three _ _ L.ladder7 (hasSphereHomology_circ 7 (by decide) (by norm_num) 7
    le_rfl) (by norm_num)
  rw [tetra_eq] at h
  refine ⟨h, ?_⟩
  obtain ⟨h3, -⟩ := Wpmodels_seven (triP 7 (by norm_num)) (triP_fixed 7 (by norm_num))
    (hasSphereHomology_circ 7 (by decide) (by norm_num) 7 le_rfl)
  exact S2Hom.nonempty_addEquiv_of (nonempty_iso_wmodel _ _ L.ladder7 le_rfl) h3

end MarkedLadder

end SphericalRips.MarkLadder
