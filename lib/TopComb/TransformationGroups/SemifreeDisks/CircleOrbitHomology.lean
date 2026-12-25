module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin
public import TopComb.TransformationGroups.SemifreeDisks.RelativeVanishing
public import Mathlib.Algebra.Module.CharacterModule

/-!
# The homology of the orbit space of a pair of free circle spaces

Let the circle act freely on `P` with an equivariant map to `ES¹`, and let `B` be an invariant
subset. If the integral homology of the pair `(P, B)` vanishes, so does the integral homology of
the pair `(P/S¹, B/S¹)` (`relHomologyVanishes_orbitSet`). The proof uses the Gysin sequence of the
pair in cohomology with arbitrary coefficients, by induction on the degree; the homology of a pair
vanishes if its cohomology with coefficients in `ℚ/ℤ` does.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction Module
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homology

namespace TopComb.SemifreeDisks

section Gysin

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  (B : SubMulAction Circle P)

include l hl in
/-- If the cohomology of a pair of principal circle spaces vanishes, so does the cohomology of the
pair of orbit spaces. -/
theorem subsingleton_cohomology_orbitSet {K : Type} [CommRing K] (M : ModuleCat.{0} K)
    (h : ∀ n, Subsingleton (R M (pair (B : Set P)) n)) (n : ℕ) :
    Subsingleton (R M (pair (orbitSet B)) n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := h n
    by_cases hn : n < 2
    · exact (CircleNumeration.injective_relProj M l hl B hn).subsingleton
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      have := ih p (by omega)
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨y, rfl⟩ := (CircleNumeration.exact_relCup_relProj M l hl B p (p + 2)
        (add_comm 2 p) x).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, map_zero]

end Gysin

section Duality

/-- A chain complex of abelian groups whose dual complex with values in `ℚ/ℤ` is exact is
exact. -/
theorem exactAt_of_characters (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (h : (K.linearYonedaObj ℤ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).ExactAt n) : K.ExactAt n := by
  obtain ⟨m, hm⟩ : ∃ m, (ComplexShape.down ℕ).next n = m := ⟨_, rfl⟩
  rw [K.exactAt_iff' (n + 1) n m (by simp) hm, ShortComplex.moduleCat_exact_iff]
  intro x hx
  change K.d n m x = 0 at hx
  change ∃ y, K.d (n + 1) n y = x
  by_contra hne
  let S : Submodule ℤ (K.X n) := LinearMap.range (K.d (n + 1) n).hom
  have hxS : S.mkQ x ≠ 0 := fun h0 => hne ((Submodule.Quotient.mk_eq_zero S).1 h0)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hxS
  let ψ : K.X n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c S.mkQ.toAddMonoidHom
  let φ : K.X n ⟶ ModuleCat.of ℤ (AddCircle (1 : ℚ)) :=
    ModuleCat.ofHom
      { ψ with
        map_smul' := fun r y =>
          (congrArg ψ (int_smul_eq_zsmul _ r y)).trans (map_zsmul ψ r y) }
  have hφ : K.d (n + 1) n ≫ φ = 0 := by
    ext y
    change c (S.mkQ (K.d (n + 1) n y)) = 0
    rw [show S.mkQ (K.d (n + 1) n y) = 0 from
      (Submodule.Quotient.mk_eq_zero S).2 ⟨y, rfl⟩, map_zero]
  have hφx : φ x ≠ 0 := hc
  cases n with
  | zero =>
    exact hφx (by rw [(ChainComplex.exactAt_linearYonedaObj_zero_iff ..).1 h φ hφ]; rfl)
  | succ k =>
    obtain ⟨g, hg⟩ := (ChainComplex.exactAt_linearYonedaObj_succ_iff ..).1 h φ hφ
    obtain rfl : k = m := by simpa using hm
    refine hφx ?_
    rw [← hg]
    change g (K.d (k + 1) k x) = 0
    rw [hx, map_zero]

variable (Q : TopPair.{0})

/-- A pair of spaces whose integral homology vanishes has vanishing cohomology. -/
theorem subsingleton_cohomology_of_homology (R₀ : ModuleCat.{0} ℤ) [Projective R₀]
    (M : ModuleCat.{0} ℤ) (h : ∀ n, IsZero (Q.singularHomology R₀ n)) (n : ℕ) :
    Subsingleton (Q.singularCohomology R₀ ℤ M n) :=
  ModuleCat.subsingleton_of_isZero
    (TopPair.isZero_singularCohomology_of_isZero_singularHomology (P := Q) (k := ℤ) (R := R₀)
      (M := M) n fun i _ => h i)

/-- A pair of spaces whose cohomology with values in `ℚ/ℤ` vanishes has vanishing homology. -/
theorem isZero_homology_of_cohomology (R₀ : ModuleCat.{0} ℤ) (n : ℕ)
    (h : Subsingleton
      (Q.singularCohomology R₀ ℤ (ModuleCat.of ℤ (AddCircle (1 : ℚ))) n)) :
    IsZero (Q.singularHomology R₀ n) := by
  have h' : IsZero (Q.singularCohomology R₀ ℤ (ModuleCat.of ℤ (AddCircle (1 : ℚ))) n) :=
    ModuleCat.isZero_of_subsingleton _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology] at h' ⊢
  exact exactAt_of_characters _ n h'

end Duality

/-- **Orbit spaces of pairs of free circle spaces.** Let the circle act on `P` with an equivariant
map to `ES¹`, and let `B` be an invariant subset. If the integral homology of `(P, B)` vanishes, so
does the integral homology of `(P/S¹, B/S¹)`. -/
theorem relHomologyVanishes_orbitSet {P : Type} [TopologicalSpace P] [MulAction Circle P]
    [ContinuousSMul Circle P] (l : C(P, MilnorJoin Circle))
    (hl : ∀ (g : Circle) x, l (g • x) = g • l x) (B : SubMulAction Circle P)
    (h : relHomologyVanishes P (B : Set P)) :
    relHomologyVanishes (orbitRel.Quotient Circle P) (orbitSet B) := by
  have : Projective (ModuleCat.of ℤ ℤ) := inferInstance
  refine (relHomologyVanishes_iff _ _).2 fun n => isZero_homology_of_cohomology _ _ n ?_
  have hc := subsingleton_cohomology_of_homology (pair (B : Set P)) (ModuleCat.of ℤ ℤ)
    (ModuleCat.of ℤ (AddCircle (1 : ℚ))) ((relHomologyVanishes_iff _ _).1 h)
  exact subsingleton_cohomology_orbitSet l hl B (ModuleCat.of ℤ (AddCircle (1 : ℚ))) hc n

end TopComb.SemifreeDisks
