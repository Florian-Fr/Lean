import SphericalRips.RipsYdCW
import SphericalRips.RipsRightStar
import SphericalRips.RipsConnRight
import SphericalRips.RipsS2TypesLevels
import SphericalRips.RipsMWGapPlateau
import SphericalRips.RipsYdHom

/-!
# The main theorems without hypotheses

The space `Y_d` has the homotopy type of a CW complex (`SphericalRips.Attach.cwType_Yd`, an
instance), which is the hypothesis of Theorem `thm:second` used for Whitehead's theorem, and the
frame data of `Y_d` (the pentagon loop of Lemma `lem:monodromy` and the apex data) are constructed
in the module `RipsYdHom` (`SphericalRips.Yd.pentagonFrameData`). This file states the main
theorems of the manuscript in their final form, with no hypothesis and no cited input. Each
statement with suffix `_uncond` is the statement of the theorem named in its docstring with the
discharged hypotheses removed.

* `Law.thm_second_uncond`: **Theorem `thm:second`**, `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` for
  `r*_n < r < r*_n + ε_n`, with the inclusions.
* `theorem2` (also available as `theorem1`): **Theorem `thm:main-drop`** (the manuscript's
  Theorem 2, the first theorem of the introduction), both lines: `VR(Sⁿ; r) ≃ Sⁿ ∗ Q_d` for
  `ζ_n < r ≤ r*_n` and `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` for `r*_n < r < r*_n + ε_n`, and the inclusions
  between any two scales in either interval are homotopy equivalences.
* `Yd.prop_Yhom`, `Yd.isZero_homology_one`, `Yd.homology_two_three`, `Yd.homology_two_zmod`:
  **Proposition `prop:Yhom`**, the low-degree homology of `Y_d` for every `d ≥ 3`.
* `Conn.main_conn_uncond`: **Theorem `thm:main-conn`** for every `n ≥ 2`.
* `Conn.cor_ABV_uncond`: **Corollary `cor:ABV`** for `n = 3` and `n ≥ 6`.
* `Conn.not_abvConjecture_uncond`: **the conjecture of Adams, Bush and Virk (Conjecture 7.1 of
  arXiv:2407.15818) is false**.
* `Law.s2RightModel_rP_five_uncond`: `VR(S²; r) ≃ S² ∗ Y_3` just to the right of `r₅`.
-/

noncomputable section

open Real TopComb TopComb.Rips TopComb.CriticalSphere AbstractSimplicialComplex
open SphericalRips.Attach
open CategoryTheory CategoryTheory.Limits TopComb.CriticalSphere.RegularFrame
open scoped ContinuousMap

namespace SphericalRips

namespace Law

variable {k : ℕ}

/-- **Theorem `thm:second`** (second line of Theorem `thm:main-drop`), with no hypothesis: for
`n = k + 1 ≥ 2` there is `ε > 0` with `r*_n + ε < ζ_{n-1}` such that
`VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` for `r*_n < r < r*_n + ε`, and the inclusions between scales in this
interval are homotopy equivalences. The statement of `thm_second` without its hypothesis
`TauCeti.CWType (Yd hk)`. -/
theorem thm_second_uncond (hk : 1 ≤ k) :
    ∃ ε > 0, rStar (k + 1) + ε < zeta (k + 1 - 1) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) :=
  thm_second hk

/-- **Right model at `r₅`** (Theorem `thm:second` on `S²`), with no hypothesis:
`VR(S²; r) ≃ S² ∗ Y_3` just to the right of `r₅`. The statement of `s2RightModel_rP_five`
without its hypothesis `TauCeti.CWType (Yd (k := 1) le_rfl)`. -/
theorem s2RightModel_rP_five_uncond : S2RightModel (rP 5) (Yd (k := 1) le_rfl) :=
  s2RightModel_rP_five inferInstance

end Law

/-- **Theorem `thm:main-drop`** (the first theorem of the introduction; the manuscript's Theorem 2,
also stated as `theorem2`; the name `theorem1` is kept for compatibility), with no hypothesis and
no cited input. For `n = k + 1 ≥ 2` and `d = n + 1` there is `ε_n > 0` such that
`VR(Sⁿ; r) ≃ Sⁿ ∗ Q_d` for `ζ_n < r ≤ r*_n` (with `Q_d = SO(d)/A_{d+1}`), and
`VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` for `r*_n < r < r*_n + ε_n`, and the inclusions between any two scales
in either interval are homotopy equivalences. Complexes are strict, with the weak topology. -/
theorem theorem1 {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε > 0,
      (∀ r (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1))
            (RegularFrame.SimplexRotationQuotient (k + 1)))) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), zeta (k + 1) < r →
        r' ≤ rStar (k + 1) →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) := by
  obtain ⟨ε, hε, -, h2, i2⟩ := Law.thm_second_uncond hk
  refine ⟨ε, hε, fun r h0 hr hrs => first_plateau_homotopyEquiv_uncond (by omega) hr hrs h0,
    h2, fun r r' h0 h0' hrr hr hr' => ?_, i2⟩
  obtain ⟨_, e, he⟩ := first_plateau_inclusion_uncond (n := k + 1) (by omega) hr hrr hr'
  exact ⟨e, ContinuousMap.ext fun x => congrFun he x⟩

/-- **Theorem 2 of the manuscript** (Theorem `thm:main-drop`), with no hypothesis and no cited
input: the statement of `theorem1`. For `n = k + 1 ≥ 2` and `d = n + 1` there is `ε_n > 0` such
that `VR(Sⁿ; r) ≃ Sⁿ ∗ Q_d` for `ζ_n < r ≤ r*_n` and `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` for
`r*_n < r < r*_n + ε_n`, and the inclusions between any two scales in either interval are
homotopy equivalences. Complexes are strict, with the weak topology. -/
theorem theorem2 {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε > 0,
      (∀ r (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1))
            (RegularFrame.SimplexRotationQuotient (k + 1)))) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), zeta (k + 1) < r →
        r' ≤ rStar (k + 1) →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) :=
  theorem1 hk

namespace Yd

open SphericalRips.Mono SphericalRips.AttHom SphericalRips.Conn

variable {k : ℕ}

/-- **Proposition `prop:Yhom`** for every `d = k + 2 ≥ 3`: `Y_d` is compact, Hausdorff, nonempty
and path-connected, `H₁(Y_d) = 0`, `H₂(Y₃) ≅ ℤ` and `H₂(Y_d) ≅ ℤ/2` for `d ≥ 4`. -/
theorem prop_Yhom (hk : 1 ≤ k) : SecondModelHomology (k + 1) (Yd hk) :=
  secondModelHomology_Yd_uncond hk

/-- **`H₁(Y_d) = 0`** for every `d = k + 2 ≥ 3` (Proposition `prop:Yhom`). -/
theorem isZero_homology_one (hk : 1 ≤ k) : IsZero (Hs (TopCat.of (Yd hk)) 1) :=
  isZero_Yd_one_uncond hk

/-- **`H₂(Y₃) ≅ ℤ`, with image `3ℤ` in `H₂(Y₃, Q₃) ≅ ℤ`** (Proposition `prop:Yhom`, `d = 3`):
there is an isomorphism `e : H₂(Y₃) ≅ ℤ` such that the image of `y` in `H₂(Y₃, Q₃) ≅ ℤ` is
`3 · e y`. -/
theorem homology_two_three :
    ∃ e : Hs (TopCat.of (Yd (k := 1) le_rfl)) 2 ≃+ ℤ, ∀ y,
      attachTopEquivInt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _)
        (isDiskGauge_pGauge _ (critM_hasIntPt 1)) (isAttachment_Yd' le_rfl) det_pRep_pos_one
        (attachRelMap (degreeEquiv (finrank_plane_eq 1) _ y)) = 3 * e y :=
  exists_Yd_two_int

/-- **`H₂(Y_d) ≅ ℤ/2`** for every `d = k + 2 ≥ 4` (Proposition `prop:Yhom`). -/
theorem homology_two_zmod (hk : 1 ≤ k) (hk2 : 2 ≤ k) :
    Nonempty (Hs (TopCat.of (Yd hk)) 2 ≃+ ZMod 2) :=
  nonempty_Yd_two_zmod_uncond hk hk2

end Yd

namespace Conn

variable {k : ℕ}

/-- **Theorem `thm:main-conn`** for every `n = k + 1 ≥ 2`, with no hypothesis: there is `ε > 0`
such that the connectivity of `VR(Sⁿ; r)` is `n + 1` (`n = 2`), `n + 2` (`n = 4, 5`) or `n + 3`
(`n = 3`, `n ≥ 6`) on `ζ_n < r ≤ r*_n` (`plateauConn n`), and `n + 2` on `r*_n < r < r*_n + ε`,
where `H_i = 0` for `1 ≤ i ≤ n + 2` and `H_{n+3} ≅ ℤ` (`n = 2`) or `ℤ/2` (`n ≥ 3`); no complex
of the first interval is homotopy equivalent to one of the second. The statement of
`main_conn_of_cwType` without its hypotheses `TauCeti.CWType (Yd hk)` and
`PentagonFrameData k hk`. -/
theorem main_conn_uncond (hk : 1 ≤ k) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  Yd.main_conn_Yd_uncond hk (rightOfRStar_Yd hk)

/-- **Corollary `cor:ABV`** for `n = k + 1` with `n = 3` or `n ≥ 6`, with no hypothesis: the
connectivity of `VR(Sⁿ; r)` is `n + 3` on `ζ_n < r ≤ r*_n` and `n + 2` on `r*_n < r < r*_n + ε`.
The statement of `cor_ABV_of_cwType` without its hypothesis `TauCeti.CWType (Yd hk)`. -/
theorem cor_ABV_uncond (hk : 1 ≤ k) (hn : k + 1 = 3 ∨ 6 ≤ k + 1) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 3 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ)) :=
  cor_ABV_of_cwType hk hn

/-- **The conjecture of Adams, Bush and Virk is false** (Conjecture 7.1 of arXiv:2407.15818;
Corollary `cor:ABV`), with no hypothesis: the connectivity of `VR(S³; r)` is not nondecreasing
in `r`. The statement of `not_abvConjecture_of_cwType_three` without its hypothesis. -/
theorem not_abvConjecture_uncond : ¬ ABVConjecture :=
  not_abvConjecture_of_cwType_three inferInstance

end Conn

end SphericalRips
