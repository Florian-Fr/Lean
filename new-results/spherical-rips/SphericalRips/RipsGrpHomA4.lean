import SphericalRips.RipsGrpHomA4Cert2
import Mathlib.Data.ZMod.Basic

/-!
# The integral homology of `A₄` in degrees one to four

From the certified free resolution `resA4` of `ℤ` over `ℤ[A₄]`:

* `H₁(A₄; ℤ) ≅ ℤ/3` (`groupHomologyOneA4`),
* `H₂(A₄; ℤ) ≅ ℤ/2` (`groupHomologyTwoA4`),
* `H₃(A₄; ℤ) ≅ ℤ/6` (`groupHomologyThreeA4`),
* `H₄(A₄; ℤ) = 0` (`subsingleton_groupHomologyFourA4`).

The group `H₃(A₄; ℤ) ≅ ℤ/6` is the one used in the proof of `prop:sweep` (manuscript,
§`sec:s2hom`), where the manuscript computes it with the Lyndon–Hochschild–Serre decomposition
`A₄ = V₄ ⋊ C₃`; here it is read off the augmented differentials of an explicit resolution.
-/

namespace SphericalRips.GrpHom

open CategoryTheory

lemma cmatF_apply {m r r' : ℕ} (D : SMat r r' m) (x : Fin r → ℤ) (k : Fin r') :
    cmatF D x k = ∑ j, emat D j k * x j := rfl

lemma ematA1 : ∀ j k, emat dA1 j k = ![![0], ![0]] j k := by decide
lemma ematA2 : ∀ j k, emat dA2 j k = ![![2, 0], ![0, 3], ![-1, 3]] j k := by decide
lemma ematA3 : ∀ j k, emat dA3 j k = ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![2, -4, 4]] j k := by
  decide
lemma ematA4 : ∀ j k, emat dA4 j k =
    ![![2, 0, 0, 0], ![0, 3, 0, 0], ![-2, 0, 0, 0], ![0, 4, -1, 0]] j k := by decide
lemma ematA5 : ∀ j k, emat dA5 j k =
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![2, 0, 2, 0], ![-1, 0, -1, 0]] j k := by decide

/-- The cast `ℤ → ℤ/n` as a `ℤ`-linear map. -/
noncomputable def castLin (n : ℕ) : ℤ →ₗ[ℤ] ZMod n := (Int.castAddHom (ZMod n)).toIntLinearMap

lemma castLin_apply (n : ℕ) (x : ℤ) : castLin n x = (x : ZMod n) := rfl

lemma exists_vec_of_zmod (n : ℕ) [NeZero n] (y : ZMod n) : ∃ t : ℤ, (t : ZMod n) = y :=
  ⟨(ZMod.val y : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

/-! ### `H₃(A₄; ℤ) ≅ ℤ/6` -/

/-- The functional `x ↦ 3x₀ + 2x₁ + 8x₂ mod 6` on the cycles of degree three. -/
noncomputable def phiA3 : (Fin 4 → ℤ) →ₗ[ℤ] ZMod 6 :=
  castLin 6 ∘ₗ (3 • LinearMap.proj 0 + 2 • LinearMap.proj 1 + 8 • LinearMap.proj 2)

lemma phiA3_apply (x : Fin 4 → ℤ) : phiA3 x = ((3 * x 0 + 2 * x 1 + 8 * x 2 : ℤ) : ZMod 6) := by
  simp [phiA3, castLin_apply]

lemma cmatF_dA3 (x : Fin 4 → ℤ) : cmatF dA3 x = ![2 * x 3, -4 * x 3, 4 * x 3] := by
  funext k
  fin_cases k <;> simp [cmatF_apply, ematA3, Fin.sum_univ_four]

lemma cmatF_dA4 (x : Fin 4 → ℤ) :
    cmatF dA4 x = ![2 * x 0 - 2 * x 2, 3 * x 1 + 4 * x 3, -x 3, 0] := by
  funext k
  fin_cases k <;> simp [cmatF_apply, ematA4, Fin.sum_univ_four]; ring

/-- **`H₃(A₄; ℤ) ≅ ℤ/6`.** -/
noncomputable def groupHomologyThreeA4 :
    groupHomology (Rep.trivial ℤ A4M ℤ) 3 ≃ₗ[ℤ] ZMod 6 :=
  resA4.homologyIso₃.toLinearEquiv ≪≫ₗ homologyLinearEquivOf (cmatF dA4) (cmatF dA3) _ phiA3
    (fun y => by
      obtain ⟨t, rfl⟩ := exists_vec_of_zmod 6 y
      refine ⟨![t, -t, 0, 0], ?_, ?_⟩
      · simp [cmatF_dA3]
      · rw [phiA3_apply]
        congr 1
        simp; ring)
    (fun x hx hφ => by
      rw [cmatF_dA3] at hx
      have h3 : x 3 = 0 := by simpa using congrFun hx 0
      rw [phiA3_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hφ
      refine ⟨![x 0 / 2, (x 1 + 4 * x 2) / 3, 0, -x 2], ?_⟩
      rw [cmatF_dA4]
      funext k
      fin_cases k <;> simp <;> omega)
    (fun z => by
      rw [cmatF_dA4, phiA3_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨z 0 - z 2 + z 1, by simp; ring⟩)

lemma cmatF_dA1 (x : Fin 2 → ℤ) : cmatF dA1 x = 0 := by
  funext k
  fin_cases k
  simp [cmatF_apply, ematA1]

lemma cmatF_dA2 (x : Fin 3 → ℤ) : cmatF dA2 x = ![2 * x 0 - x 2, 3 * x 1 + 3 * x 2] := by
  funext k
  fin_cases k <;> simp [cmatF_apply, ematA2, Fin.sum_univ_three]; ring

lemma cmatF_dA5 (x : Fin 4 → ℤ) : cmatF dA5 x = ![2 * x 2 - x 3, 0, 2 * x 2 - x 3, 0] := by
  funext k
  fin_cases k <;> simp [cmatF_apply, ematA5, Fin.sum_univ_four] <;> ring

/-! ### `H₁(A₄; ℤ) ≅ ℤ/3` -/

/-- The functional `x ↦ x₁ mod 3` on the cycles of degree one. -/
noncomputable def phiA1 : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 3 := castLin 3 ∘ₗ LinearMap.proj 1

lemma phiA1_apply (x : Fin 2 → ℤ) : phiA1 x = ((x 1 : ℤ) : ZMod 3) := rfl

/-- **`H₁(A₄; ℤ) ≅ ℤ/3`.** -/
noncomputable def groupHomologyOneA4 :
    groupHomology (Rep.trivial ℤ A4M ℤ) 1 ≃ₗ[ℤ] ZMod 3 :=
  resA4.homologyIso₁.toLinearEquiv ≪≫ₗ homologyLinearEquivOf (cmatF dA2) (cmatF dA1) _ phiA1
    (fun y => by
      obtain ⟨t, rfl⟩ := exists_vec_of_zmod 3 y
      exact ⟨![0, t], cmatF_dA1 _, by simp [phiA1_apply]⟩)
    (fun x _ hφ => by
      rw [phiA1_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hφ
      refine ⟨![0, x 1 / 3 + x 0, -x 0], ?_⟩
      rw [cmatF_dA2]
      funext k
      fin_cases k <;> simp; omega)
    (fun z => by
      rw [cmatF_dA2, phiA1_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨z 1 + z 2, by simp; ring⟩)

/-! ### `H₂(A₄; ℤ) ≅ ℤ/2` -/

/-- The functional `x ↦ x₀ mod 2` on the cycles of degree two. -/
noncomputable def phiA2 : (Fin 3 → ℤ) →ₗ[ℤ] ZMod 2 := castLin 2 ∘ₗ LinearMap.proj 0

lemma phiA2_apply (x : Fin 3 → ℤ) : phiA2 x = ((x 0 : ℤ) : ZMod 2) := rfl

/-- **`H₂(A₄; ℤ) ≅ ℤ/2`.** -/
noncomputable def groupHomologyTwoA4 :
    groupHomology (Rep.trivial ℤ A4M ℤ) 2 ≃ₗ[ℤ] ZMod 2 :=
  resA4.homologyIso₂.toLinearEquiv ≪≫ₗ homologyLinearEquivOf (cmatF dA3) (cmatF dA2) _ phiA2
    (fun y => by
      obtain ⟨t, rfl⟩ := exists_vec_of_zmod 2 y
      refine ⟨![t, -2 * t, 2 * t], ?_, by simp [phiA2_apply]⟩
      rw [cmatF_dA2]
      funext k
      fin_cases k <;> simp)
    (fun x hx hφ => by
      rw [cmatF_dA2] at hx
      have h0 : 2 * x 0 - x 2 = 0 := by simpa using congrFun hx 0
      have h1 : 3 * x 1 + 3 * x 2 = 0 := by simpa using congrFun hx 1
      rw [phiA2_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hφ
      refine ⟨![0, 0, 0, x 0 / 2], ?_⟩
      rw [cmatF_dA3]
      funext k
      fin_cases k <;> simp <;> omega)
    (fun z => by
      rw [cmatF_dA3, phiA2_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨z 3, by simp⟩)

/-! ### `H₄(A₄; ℤ) = 0` -/

/-- `H₄(A₄; ℤ) ≅ ℤ/1`. -/
noncomputable def groupHomologyFourA4 :
    groupHomology (Rep.trivial ℤ A4M ℤ) 4 ≃ₗ[ℤ] ZMod 1 :=
  resA4.homologyIso₄.toLinearEquiv ≪≫ₗ homologyLinearEquivOf (cmatF dA5) (cmatF dA4) _ 0
    (fun y => ⟨0, map_zero _, Subsingleton.elim _ _⟩)
    (fun x hx _ => by
      rw [cmatF_dA4] at hx
      have h0 : 2 * x 0 - 2 * x 2 = 0 := by simpa using congrFun hx 0
      have h1 : 3 * x 1 + 4 * x 3 = 0 := by simpa using congrFun hx 1
      have h2 : -x 3 = 0 := by simpa using congrFun hx 2
      refine ⟨![0, 0, 0, -x 0], ?_⟩
      rw [cmatF_dA5]
      funext k
      fin_cases k <;> simp <;> omega)
    (fun _ => rfl)

/-- **`H₄(A₄; ℤ) = 0`.** -/
theorem subsingleton_groupHomologyFourA4 :
    Subsingleton (groupHomology (Rep.trivial ℤ A4M ℤ) 4) :=
  groupHomologyFourA4.toEquiv.subsingleton

end SphericalRips.GrpHom
