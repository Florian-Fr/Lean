import SphericalRips.RipsGrpHomA4Data

/-!
# Kernel checks for the free resolution of `ℤ` over `ℤ[A₄]`, part one

`d ∘ d = 0` in all degrees and the contracting identities in degrees zero to two.
-/

namespace SphericalRips.GrpHom

set_option maxRecDepth 100000 in
lemma hzA1 : checkAug dA1 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma hzA2_0 : checkZeroRow mulA dA2 dA1 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA2_1 : checkZeroRow mulA dA2 dA1 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA2_2 : checkZeroRow mulA dA2 dA1 2 = true := by
  decide +kernel

lemma hzA2 : checkZero mulA dA2 dA1 = true :=
  checkZero_of_rows fun j => by
    fin_cases j
    · exact hzA2_0
    · exact hzA2_1
    · exact hzA2_2

set_option maxRecDepth 100000 in
lemma hzA3_0 : checkZeroRow mulA dA3 dA2 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA3_1 : checkZeroRow mulA dA3 dA2 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA3_2 : checkZeroRow mulA dA3 dA2 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA3_3 : checkZeroRow mulA dA3 dA2 3 = true := by
  decide +kernel

lemma hzA3 : checkZero mulA dA3 dA2 = true :=
  checkZero_of_rows fun j => by
    fin_cases j
    · exact hzA3_0
    · exact hzA3_1
    · exact hzA3_2
    · exact hzA3_3

set_option maxRecDepth 100000 in
lemma hzA4_0 : checkZeroRow mulA dA4 dA3 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA4_1 : checkZeroRow mulA dA4 dA3 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA4_2 : checkZeroRow mulA dA4 dA3 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA4_3 : checkZeroRow mulA dA4 dA3 3 = true := by
  decide +kernel

lemma hzA4 : checkZero mulA dA4 dA3 = true :=
  checkZero_of_rows fun j => by
    fin_cases j
    · exact hzA4_0
    · exact hzA4_1
    · exact hzA4_2
    · exact hzA4_3

set_option maxRecDepth 100000 in
lemma hzA5_0 : checkZeroRow mulA dA5 dA4 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA5_1 : checkZeroRow mulA dA5 dA4 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA5_2 : checkZeroRow mulA dA5 dA4 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hzA5_3 : checkZeroRow mulA dA5 dA4 3 = true := by
  decide +kernel

lemma hzA5 : checkZero mulA dA5 dA4 = true :=
  checkZero_of_rows fun j => by
    fin_cases j
    · exact hzA5_0
    · exact hzA5_1
    · exact hzA5_2
    · exact hzA5_3

set_option maxRecDepth 100000 in
lemma hcA0 : checkContr₀ mulA 0 dA1 sA0 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma hcA1_0 : checkContrRow mulA dA2 sA1 sA0 dA1 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA1_1 : checkContrRow mulA dA2 sA1 sA0 dA1 1 = true := by
  decide +kernel

lemma hcA1 : checkContr mulA dA2 sA1 sA0 dA1 = true :=
  checkContr_of_rows fun j => by
    fin_cases j
    · exact hcA1_0
    · exact hcA1_1

set_option maxRecDepth 100000 in
lemma hcA2_0 : checkContrRow mulA dA3 sA2 sA1 dA2 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA2_1 : checkContrRow mulA dA3 sA2 sA1 dA2 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma hcA2_2 : checkContrRow mulA dA3 sA2 sA1 dA2 2 = true := by
  decide +kernel

lemma hcA2 : checkContr mulA dA3 sA2 sA1 dA2 = true :=
  checkContr_of_rows fun j => by
    fin_cases j
    · exact hcA2_0
    · exact hcA2_1
    · exact hcA2_2

end SphericalRips.GrpHom
