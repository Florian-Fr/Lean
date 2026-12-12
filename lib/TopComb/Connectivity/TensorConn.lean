module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence
public import TauCeti.Algebra.Homology.PrincipalIdealRing

/-!
# Connectivity of tensor products of chain complexes

`TopComb.isZero_homology_tensorObj_succ`: let `C`, `D` be chain complexes of abelian groups indexed
by `ℕ`, with `D` degreewise free. If `H_i(C) = 0` for `i ≤ a` and `H_j(D) = 0` for `j ≤ b`, then
`H_n(C ⊗ D) = 0` for `1 ≤ n ≤ a + b + 1`.

In TauCeti's Künneth short exact sequence
`0 → ⨁_{p+q=n} H_p(C) ⊗ H_q(D) → H_n(C ⊗ D) → ⨁_{p+q=n-1} Tor₁(H_p(C), H_q(D)) → 0`
(`HomologicalComplex.homologyKunnethShortComplex_shortExact`) every summand of the outer terms has
a zero factor, since `p + q ≤ a + b + 1` forces `p ≤ a` or `q ≤ b`. See A. Hatcher, *Algebraic
Topology*, Theorem 3B.5.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace TopComb

/-- `A ⊗ B` vanishes when `A` does. -/
theorem isZero_tensor_left {A B : ModuleCat.{0} ℤ} (hA : IsZero A) : IsZero (A ⊗ B) :=
  Functor.map_isZero (tensorRight B) hA

/-- `A ⊗ B` vanishes when `B` does. -/
theorem isZero_tensor_right {A B : ModuleCat.{0} ℤ} (hB : IsZero B) : IsZero (A ⊗ B) :=
  Functor.map_isZero (tensorLeft A) hB

/-- `Tor₁(A, B)` vanishes when `A` does. -/
theorem isZero_Tor_left {A B : ModuleCat.{0} ℤ} (hA : IsZero A) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj A).obj B) := by
  rw [IsZero.iff_id_eq_zero]
  have h : (1 : ℕ) • 𝟙 A = 0 := by rw [one_smul]; exact hA.eq_of_src _ _
  simpa using nsmul_id_Tor_eq_zero h B 1

/-- `Tor₁(A, B)` vanishes when `B` does. -/
theorem isZero_Tor_right {A B : ModuleCat.{0} ℤ} (hB : IsZero B) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj A).obj B) :=
  have : Projective B := Projective.of_iso hB.isoZero.symm inferInstance
  isZero_Tor_succ_of_projective _ A B 0

/-- **Connectivity of tensor products.** If `H_i(C) = 0` for `i ≤ a` and `H_j(D) = 0` for `j ≤ b`,
and `D` is degreewise free, then `H_{m+1}(C ⊗ D) = 0` for `m + 1 ≤ a + b + 1`. -/
theorem isZero_homology_tensorObj_succ {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    [∀ q, Module.Free ℤ (D.X q)] {a b : ℕ}
    (hC : ∀ i ≤ a, IsZero (C.homology i)) (hD : ∀ j ≤ b, IsZero (D.homology j))
    {m : ℕ} (hm : m ≤ a + b) :
    IsZero ((HomologicalComplex.tensorObj C D).homology (m + 1)) := by
  have hP (q : ℕ) : Module.Projective ℤ (D.X q) := Module.Projective.of_free
  have (q : ℕ) : Projective (D.cycles q) :=
    have hf := @HomologicalComplex.free_cycles_of_isPrincipalIdealRing ℤ _ _ _ _ _ D q (hP q)
    have : Module.Projective ℤ (D.cycles q) := Module.Projective.of_free
    ModuleCat.projective_of_categoryTheory_projective (D.cycles q)
  have (q : ℕ) : Projective (cokernel (D.iCycles q)) :=
    have hf := @HomologicalComplex.free_cokernel_iCycles_of_isPrincipalIdealRing ℤ _ _ _ _ _ D q
      (hP _)
    have : Module.Projective ℤ (cokernel (D.iCycles q) : ModuleCat ℤ) := Module.Projective.of_free
    ModuleCat.projective_of_categoryTheory_projective (cokernel (D.iCycles q))
  have hS := HomologicalComplex.homologyKunnethShortComplex_shortExact C D m
  have h₁ : IsZero (HomologicalComplex.homologyKunnethShortComplex C D m).X₁ := by
    rw [IsZero.iff_id_eq_zero]
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq => ?_
    rw [Category.comp_id, comp_zero]
    rcases le_or_gt p a with hp | hp
    · exact (isZero_tensor_left (hC p hp)).eq_of_src _ _
    · exact (isZero_tensor_right (hD q (by omega))).eq_of_src _ _
  have h₃ : IsZero (HomologicalComplex.homologyKunnethShortComplex C D m).X₃ := by
    rw [IsZero.iff_id_eq_zero]
    refine GradedObject.mapBifunctorMapObj_ext _ _ fun p q hpq => ?_
    rw [Category.comp_id, comp_zero]
    have hpq' : p + q = m := hpq
    rcases le_or_gt p a with hp | hp
    · exact (isZero_Tor_left (hC p hp)).eq_of_src _ _
    · exact (isZero_Tor_right (hD q (by omega))).eq_of_src _ _
  exact hS.exact.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

end TopComb
