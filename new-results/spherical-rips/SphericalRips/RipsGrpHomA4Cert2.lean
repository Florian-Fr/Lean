import SphericalRips.RipsGrpHomA4Cert1

/-!
# Kernel checks for the free resolution of `ℤ` over `ℤ[A₄]`, part two

The contracting identities in degrees three and four, and the certified resolution `resA4`.
-/

namespace SphericalRips.GrpHom

set_option maxRecDepth 100000 in
lemma hcA3_0 : checkContrRow mulA dA4 sA3 sA2 dA3 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA3_1 : checkContrRow mulA dA4 sA3 sA2 dA3 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA3_2 : checkContrRow mulA dA4 sA3 sA2 dA3 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA3_3 : checkContrRow mulA dA4 sA3 sA2 dA3 3 = true := by
  decide +kernel

lemma hcA3 : checkContr mulA dA4 sA3 sA2 dA3 = true :=
  checkContr_of_rows fun j => by
    fin_cases j
    · exact hcA3_0
    · exact hcA3_1
    · exact hcA3_2
    · exact hcA3_3

set_option maxRecDepth 100000 in
lemma hcA4_0 : checkContrRow mulA dA5 sA4 sA3 dA4 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA4_1 : checkContrRow mulA dA5 sA4 sA3 dA4 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA4_2 : checkContrRow mulA dA5 sA4 sA3 dA4 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA4_3 : checkContrRow mulA dA5 sA4 sA3 dA4 3 = true := by
  decide +kernel

lemma hcA4 : checkContr mulA dA5 sA4 sA3 dA4 = true :=
  checkContr_of_rows fun j => by
    fin_cases j
    · exact hcA4_0
    · exact hcA4_1
    · exact hcA4_2
    · exact hcA4_3

/-- The certified free resolution of `ℤ` over `ℤ[A₄]`. -/
def resA4 : FreeResData A4M 12 where
  e := A4M.equiv
  mul := mulA
  he _ _ := rfl
  one := 0
  he1 := rfl
  r₁ := 2
  r₂ := 3
  r₃ := 4
  r₄ := 4
  r₅ := 4
  D₁ := dA1
  D₂ := dA2
  D₃ := dA3
  D₄ := dA4
  D₅ := dA5
  S₀ := sA0
  S₁ := sA1
  S₂ := sA2
  S₃ := sA3
  S₄ := sA4
  hz₁ := hzA1
  hz₂ := hzA2
  hz₃ := hzA3
  hz₄ := hzA4
  hz₅ := hzA5
  hc₀ := hcA0
  hc₁ := hcA1
  hc₂ := hcA2
  hc₃ := hcA3
  hc₄ := hcA4

end SphericalRips.GrpHom
