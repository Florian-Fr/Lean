import SphericalRips.RipsS2HomLow
import SphericalRips.RipsModelHomW

/-!
# Integral homology of `Y^{(5)}`, `Y^{(7)}` and `Y^{(9)}_0` (`prop:Wpmodels`)

Manuscript, Section `sec:s2hom`. The groups in degrees `≥ 3` of `Y^{(5)} = Y_3`, `Y^{(7)}` and
`Y^{(9)}_0` are read off from the marked-apex models `W_p = M_p ∪^h_A Q₃` (Theorem `thm:marked`),
whose homology is computed in `SphericalRips.ModelHom` (`Wpmodels_five`, `Wpmodels_seven`,
`Wpmodels_nine`).

## Inputs, stated as named propositions
* `WModelData m`: a `K`-space `T` (`K ≅ SO(2)` the rotations about the pole) with the integral
  homology of `S^m` and a point `t₀` fixed by `C₃` (the circle law space `T_p = C_N(u_p)`,
  `m = p - 2`, with its regular triangle law). `WModelIdent Y D`: `Hₖ(Y) ≅ Hₖ(W)` for `k ≥ 3`,
  `W = Wmodel D.T D.t₀ D.fix`. `S2WIdent`: these identifications for `Y^{(5)}`, `Y^{(7)}` and
  `Y^{(9)}_0` with models of sphere dimension `3, 5, 7` (the homology form of `thm:marked`).
  `S2WIdentFive`: the identification for `Y^{(5)}` with a model whose triangle map `A → M₅` has
  degree `≡ 2 (mod 4)` on `H₃` (the manuscript shows `±10`).

## Results
* `Y5_homology`, `Y5_homology_three`, `Y7_homology`, `Y9zero_homology` (`prop:Wpmodels`, with `H₁`,
  `H₂` from the attachments, `RipsS2HomLow`). The groups of `Y^{(9)}` (`prop:Y9hom`) are in
  `RipsS2HomNine`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti
open SphericalRips.Attach SphericalRips.AttHom SphericalRips.Conn SphericalRips.Marked
open SphericalRips.ModelHom

namespace SphericalRips.S2Hom

/-! ### The identification with the marked-apex models -/

/-- **Data of a marked-apex model**: a space `T` with an action of the rotations `K ≅ SO(2)` about
the pole, with the integral homology of `S^m`, and a point `t₀ ∈ T` fixed by `C₃` (for the circle
law space `T_p = C_N(u_p)`, `m = p - 2`, and its regular triangle law). -/
structure WModelData (m : ℕ) where
  /-- The fibre space. -/
  T : Type
  [top : TopologicalSpace T]
  [act : MulAction K T]
  [cont : ContinuousSMul K T]
  /-- The regular triangle law. -/
  t₀ : T
  fix : ∀ c ∈ C3, c • t₀ = t₀
  sphere : HasSphereHomology T m

attribute [instance] WModelData.top WModelData.act WModelData.cont

/-- The model `W = SO(3) ×_K T ∪^h_A Q₃`. -/
abbrev WModelData.W {m : ℕ} (D : WModelData m) : Type := Wmodel D.T D.t₀ D.fix

/-- `Y` has the integral homology of the model `W` in degrees `k ≥ 3`. -/
def WModelIdent {m : ℕ} (Y : Type) [TopologicalSpace Y] (D : WModelData m) : Prop :=
  ∀ k, 3 ≤ k → Nonempty (HS (TopCat.of Y) k ≅ HS (TopCat.of D.W) k)

/-- **The homology form of `thm:marked`**: `Y^{(5)}`, `Y^{(7)}` and `Y^{(9)}_0` have, in degrees at
least three, the integral homology of marked-apex models `W₅`, `W₇`, `W₉` whose fibres have the
homology of `S³`, `S⁵`, `S⁷`. -/
structure S2WIdent : Prop where
  five : ∃ D : WModelData 3, WModelIdent Y5 D
  seven : ∃ D : WModelData 5, WModelIdent Y7 D
  nine : ∃ D : WModelData 7, WModelIdent Y9zero D

/-- The triangle map `A → M = SO(3) ×_K T` has degree `≡ 2 (mod 4)` on `H₃ ≅ ℤ`. -/
def TriangleDegree (D : WModelData 3) : Prop :=
  ∃ (gM : HS (TopCat.of (Bun D.T)) 3) (n : ℤ), (∀ y, ∃ c : ℤ, c • gM = y) ∧ n % 4 = 2 ∧
    (hs (TopCat.ofHom (triangleMap D.t₀ D.fix)) 3).hom genA = n • gM

/-- The identification of `Y^{(5)}` with a pentagonal model whose triangle map has degree
`≡ 2 (mod 4)` on `H₃` (`thm:marked` and the proof of `prop:Wpmodels`). -/
def S2WIdentFive : Prop := ∃ D : WModelData 3, WModelIdent Y5 D ∧ TriangleDegree D

/-! ### Isomorphisms of `ℤ`-modules -/

theorem isZero_of_iso_nonempty {A B : ModuleCat.{0} ℤ} (e : Nonempty (A ≅ B)) (hB : IsZero B) :
    IsZero A := hB.of_iso (Classical.choice e)

/-- Composition of an isomorphism with an additive equivalence. -/
theorem nonempty_addEquiv_of {A B : ModuleCat.{0} ℤ} {G : Type*} [AddCommGroup G]
    (e : Nonempty (A ≅ B)) (f : Nonempty (B ≃+ G)) : Nonempty (A ≃+ G) :=
  ⟨(addEquivOfIso (Classical.choice e)).trans (Classical.choice f)⟩

theorem nonempty_addEquiv_int {A B : ModuleCat.{0} ℤ} (e : Nonempty (A ≅ B))
    (f : Nonempty (B ≅ ModelHom.Rz)) : Nonempty (A ≃+ ℤ) :=
  ⟨(addEquivOfIso (Classical.choice e ≪≫ Classical.choice f))⟩

/-! ### `prop:Wpmodels` for `Y^{(5)}`, `Y^{(7)}` and `Y^{(9)}_0` -/

/-- **`prop:Wpmodels`, first row**: `H₁(Y^{(5)}) = 0`, `H₂ ≅ ℤ`, `H₃ ≅ ℤ ⊕ ℤ/2` (given the
pentagonal identification with its triangle degree), `H₄ = 0`, `H₅ ≅ ℤ`, `Hₖ = 0` for `k ≥ 6`. -/
theorem Y5_homology_three (h : S2WIdentFive) : Nonempty (Hz Y5 3 ≃+ ℤ × ZMod 2) := by
  obtain ⟨D, hD, gM, n, hgM, hn, hdeg⟩ := h
  exact nonempty_addEquiv_of (hD 3 le_rfl)
    (Wmodel_HThree_equiv_five D.t₀ D.fix D.sphere hgM hn hdeg)

theorem Y5_homology (h : S2WIdent) :
    IsZero (Hz Y5 1) ∧ Nonempty (Hz Y5 2 ≃+ ℤ) ∧ IsZero (Hz Y5 4) ∧
      Nonempty (Hz Y5 5 ≃+ ℤ) ∧ ∀ k, 6 ≤ k → IsZero (Hz Y5 k) := by
  obtain ⟨D, hD⟩ := h.five
  obtain ⟨e2, -⟩ := Yd.exists_Yd_two_int
  refine ⟨isZero_Y5_one, ⟨e2⟩, ?_, ?_, fun k hk => ?_⟩
  · exact isZero_of_iso_nonempty (hD 4 (by norm_num))
      (isZero_Wmodel_four D.t₀ D.fix D.sphere le_rfl (by norm_num))
  · exact nonempty_addEquiv_int (hD 5 (by norm_num))
      (nonempty_Wmodel_top_iso D.t₀ D.fix D.sphere le_rfl)
  · exact isZero_of_iso_nonempty (hD k (by omega))
      (isZero_Wmodel_high D.t₀ D.fix D.sphere le_rfl (by omega) (by omega) (by omega))

/-- **`prop:Wpmodels`, second row**: `H₁(Y^{(7)}) = 0`, `H₂ ≅ ℤ`, `H₃ ≅ ℤ/4`, `H₄ = 0`, `H₅ ≅ ℤ`,
`H₆ = 0`, `H₇ ≅ ℤ`, `Hₖ = 0` for `k ≥ 8`. -/
theorem Y7_homology (h : S2WIdent) :
    IsZero (Hz Y7 1) ∧ Nonempty (Hz Y7 2 ≃+ ℤ) ∧ Nonempty (Hz Y7 3 ≃+ ZMod 4) ∧
      IsZero (Hz Y7 4) ∧ Nonempty (Hz Y7 5 ≃+ ℤ) ∧ IsZero (Hz Y7 6) ∧
      Nonempty (Hz Y7 7 ≃+ ℤ) ∧ ∀ k, 8 ≤ k → IsZero (Hz Y7 k) := by
  obtain ⟨D, hD⟩ := h.seven
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := Wpmodels_seven D.t₀ D.fix D.sphere
  exact ⟨isZero_Y7_one, Y7_two_equiv, nonempty_addEquiv_of (hD 3 le_rfl) h3,
    isZero_of_iso_nonempty (hD 4 (by norm_num)) h4, nonempty_addEquiv_int (hD 5 (by norm_num)) h5,
    isZero_of_iso_nonempty (hD 6 (by norm_num)) h6, nonempty_addEquiv_int (hD 7 (by norm_num)) h7,
    fun k hk => isZero_of_iso_nonempty (hD k (by omega)) (h8 k hk)⟩

/-- **`prop:Wpmodels`, third row**: `H₁(Y^{(9)}_0) = 0`, `H₂ ≅ ℤ`, `H₃ ≅ ℤ/4`, `H₄ = H₅ = H₆ = 0`,
`H₇ ≅ ℤ`, `H₈ = 0`, `H₉ ≅ ℤ`, `Hₖ = 0` for `k ≥ 10`. -/
theorem Y9zero_homology (h : S2WIdent) :
    IsZero (Hz Y9zero 1) ∧ Nonempty (Hz Y9zero 2 ≃+ ℤ) ∧ Nonempty (Hz Y9zero 3 ≃+ ZMod 4) ∧
      IsZero (Hz Y9zero 4) ∧ IsZero (Hz Y9zero 5) ∧ IsZero (Hz Y9zero 6) ∧
      Nonempty (Hz Y9zero 7 ≃+ ℤ) ∧ IsZero (Hz Y9zero 8) ∧ Nonempty (Hz Y9zero 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9zero k) := by
  obtain ⟨D, hD⟩ := h.nine
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩ := Wpmodels_nine D.t₀ D.fix D.sphere
  exact ⟨isZero_Y9zero_one, Y9zero_two_equiv, nonempty_addEquiv_of (hD 3 le_rfl) h3,
    isZero_of_iso_nonempty (hD 4 (by norm_num)) h4, isZero_of_iso_nonempty (hD 5 (by norm_num)) h5,
    isZero_of_iso_nonempty (hD 6 (by norm_num)) h6, nonempty_addEquiv_int (hD 7 (by norm_num)) h7,
    isZero_of_iso_nonempty (hD 8 (by norm_num)) h8, nonempty_addEquiv_int (hD 9 (by norm_num)) h9,
    fun k hk => isZero_of_iso_nonempty (hD k (by omega)) (h10 k hk)⟩

end SphericalRips.S2Hom
