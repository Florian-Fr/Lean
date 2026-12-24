module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicSpecializationRing
public import TopComb.Cohomology.PeriodicExtensions.InvariantSpecialization
public import TopComb.Cohomology.PeriodicExtensions.SemidirectCohomologyRing

/-!
# Specialization of the Borel cohomology of a semidirect product with cyclic normal factor

Let `N` be cyclic of odd prime order `p`, let `Q` be a finite group of order `n` acting on `N`
through an injective homomorphism `φ : Q → Aut(N)`, and let `G = N ⋊ Q`. Let
`η : H^*(BG; 𝔽_p) → 𝔽_p` be the homomorphism of algebras with `η(u) = 1` for the polynomial
generator `u` of degree `2n` and `η(v) = 0` for the exterior generator `v` of degree `2n - 1`. For a
`G`-space `X` satisfying the hypotheses of the localization theorem for `N`, restriction to `N` and
to the fixed point set `X^N`, followed by the evaluation at `η`, gives a homomorphism of algebras
`H_G^*(X; 𝔽_p) → H^*(X^N; 𝔽_p)` (`semidirectSpecialization`). It is surjective, and its kernel is
spanned by the elements `b x - η(b) x` with `b ∈ H^*(BG; 𝔽_p)`, so

`H_G^*(X; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^N; 𝔽_p)`

(`semidirectSpecializationEquiv`). The isomorphism is compatible with the grading modulo two.

This is the analogue of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(4.34), asked
for in Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology SemidirectProduct

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh)
open CyclicSpecialization (baseMap fixedSpecialization)

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Fintype Q] (φ : Q →* MulAut (Cg p))
  [Invertible (Fintype.card Q : ZMod p)] {t : Coh p 2} {s : Coh p 1}
  (hφ : Function.Injective φ) (ht : t ≠ 0) (hs : s ≠ 0) (hp : p ≠ 2)
  (X : Type) [TopologicalSpace X] [MulAction (Cg p ⋊[φ] Q) X]

/-- The homomorphism `H^*(BG; 𝔽_p) → H_G^*(X; 𝔽_p)` for `G = ℤ/p ⋊ Q`. -/
abbrev semidirectBaseMap :
    CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q))) →ₐ[ZMod p]
      CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) :=
  cohomologyRingMap (TopCat.ofHom (borelBaseProj (Cg p ⋊[φ] Q) X))

/-- **The evaluation** `η : H^*(BG; 𝔽_p) → 𝔽_p`, `u ↦ 1`, `v ↦ 0`. -/
abbrev semidirectEta :
    CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q))) →ₐ[ZMod p] ZMod p :=
  (isExteriorPolynomial_semidirect φ hφ ht hs hp).evalOne

variable [ContinuousConstSMul (Cg p ⋊[φ] Q) X]

omit [Fintype Q] [Invertible (Fintype.card Q : ZMod p)] in
theorem resRing_baseMap (b : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q)))) :
    (borelModel p φ X).resRing (semidirectBaseMap φ X b) =
      baseMap p (Restrict φ X) ((baseModel p φ).resRing b) := by
  induction b using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i b =>
    change (borelModel p φ X).resRing (semidirectBaseMap φ X (cohomologyOf i b)) =
      baseMap p (Restrict φ X) ((baseModel p φ).resRing (cohomologyOf i b))
    rw [CoverModel.resRing_of, cohomologyRingMap_of, cohomologyRingMap_of, CoverModel.resRing_of]
    exact congrArg _ (res_pull_base p φ X i b)

omit [Fintype Q] [Invertible (Fintype.card Q : ZMod p)] in
theorem actRing_baseMap_t (h : Q) :
    (borelModel p φ X).actRing h (baseMap p (Restrict φ X) (baseOf p 2 t)) =
      scalar φ h • baseMap p (Restrict φ X) (baseOf p 2 t) := by
  rw [cohomologyRingMap_of, CoverModel.actRing_of, ← map_smul]
  refine congrArg _ ((act_pull_base p φ X h 2 t).trans ?_)
  rw [act_two_eq, map_smul]
  rfl

/-- The invariants of `Q` in the Borel cohomology of the restriction to the normal factor. -/
def semidirectInvariants : InvariantAlgebra (ZMod p)
    (CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p))))
    (CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q))))
    (CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p) (Restrict φ X))))
    (CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X))) Q where
  base := baseMap p (Restrict φ X)
  base' := semidirectBaseMap φ X
  coeff := (baseModel p φ).resRing
  incl := (borelModel p φ X).resRing
  incl_base := resRing_baseMap φ X
  act := (borelModel p φ X).actRing
  act_one := (borelModel p φ X).actRing_one
  act_incl := (borelModel p φ X).actRing_res
  average := (borelModel p φ X).averageRing
  average_incl := (borelModel p φ X).averageRing_res
  average_mul := (borelModel p φ X).averageRing_mul
  incl_average := (borelModel p φ X).res_averageRing
  card_ne_zero := card_ne_zero_of_injective φ hφ
  eta := (isExteriorPolynomial_cyclic ht hs hp).evalOne
  T := baseOf p 2 t
  S := baseOf p 1 s
  adjoin_eq_top := (isExteriorPolynomial_cyclic ht hs hp).adjoin_eq_top
  comm := (isExteriorPolynomial_cyclic ht hs hp).comm
  eta_T := (isExteriorPolynomial_cyclic ht hs hp).evalOne_U
  eta_S := (isExteriorPolynomial_cyclic ht hs hp).evalOne_V
  char := scalar φ
  act_T := actRing_baseMap_t φ X
  sum_group k h0 h1 := sum_scalar_pow φ hφ k (Nat.not_dvd_of_pos_of_lt h0 h1)
  sum_powers := sum_pow_scalar φ hφ
  char_one := map_one _
  U := evenGen φ t
  coeff_U := resRing_evenGen φ t
  V := oddGen φ t s
  coeff_V := resRing_oddGen φ t s

/-- **The homomorphism** `H_G^*(X; 𝔽_p) → H^*(X^N; 𝔽_p)`: restriction to the normal factor `N` and
to its fixed point set, followed by the evaluation at `η`. -/
def semidirectSpecialization :
    CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) →ₐ[ZMod p]
      CohomologyRing (ZMod p) (TopCat.of (fixedSetSubMulAction (Cg p) (Restrict φ X))) :=
  (fixedSpecialization p ht hs (Restrict φ X)).comp (borelModel p φ X).resRing

/-- The relations `b x = η(b) x`, `b ∈ H^*(BG; 𝔽_p)`, in `H_G^*(X; 𝔽_p)`. -/
def semidirectRelations :
    Submodule (ZMod p) (CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X))) :=
  Submodule.span (ZMod p) {z | ∃ b x,
    z = semidirectBaseMap φ X b * x - semidirectEta φ hφ ht hs hp b • x}

omit [Fintype Q] [Invertible (Fintype.card Q : ZMod p)] [ContinuousConstSMul (Cg p ⋊[φ] Q) X] in
theorem fixedSpecialization_base
    (b : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p)))) :
    fixedSpecialization p ht hs (Restrict φ X) (baseMap p (Restrict φ X) b) =
      algebraMap (ZMod p) _ ((isExteriorPolynomial_cyclic ht hs hp).evalOne b) := by
  induction b using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i b =>
    refine (CyclicSpecialization.fixedSpecialization_baseMap p ht hs (Restrict φ X) b).trans ?_
    exact congrArg _ (evalOne_cyclic ht hs hp i b).symm

/-- On the classes of `BG` the homomorphism is `η`. -/
theorem semidirectSpecialization_base
    (b : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q)))) :
    semidirectSpecialization φ ht hs X (semidirectBaseMap φ X b) =
      algebraMap (ZMod p) _ (semidirectEta φ hφ ht hs hp b) := by
  rw [semidirectEta, evalOne_semidirect φ hφ ht hs hp, semidirectSpecialization, AlgHom.comp_apply,
    resRing_baseMap, fixedSpecialization_base φ ht hs hp]
  rfl

omit [Fintype Q] [Invertible (Fintype.card Q : ZMod p)] in
include hp in
/-- The homomorphism is compatible with the grading modulo two. -/
theorem semidirectSpecialization_parity {m i : ℕ}
    (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) m)
    (hi : i % 2 ≠ m % 2) :
    semidirectSpecialization φ ht hs X (cohomologyOf m x) i = 0 := by
  rw [semidirectSpecialization, AlgHom.comp_apply, CoverModel.resRing_of]
  exact CyclicSpecialization.fixedSpecialization_parity p ht hs (Restrict φ X) hp _ hi

theorem relations_eq : (semidirectInvariants φ hφ ht hs hp X).relations' =
    semidirectRelations φ hφ ht hs hp X := by
  unfold InvariantAlgebra.relations' semidirectRelations InvariantAlgebra.eta'
  rw [semidirectEta, evalOne_semidirect φ hφ ht hs hp]
  rfl

theorem semidirectSpecialization_eq_zero_of_mem
    (x : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)))
    (hx : x ∈ semidirectRelations φ hφ ht hs hp X) :
    semidirectSpecialization φ ht hs X x = 0 := by
  rw [← relations_eq] at hx
  exact (semidirectInvariants φ hφ ht hs hp X).comp_eq_zero_of_mem _
    (fixedSpecialization_base φ ht hs hp X) x hx

variable [T2Space X]
  (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (Restrict φ X)))
  (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (subMulActionCompl (fixedSetSubMulAction (Cg p) (Restrict φ X))))

include hφ hp htaut hfin

/-- The homomorphism `H_G^*(X; 𝔽_p) → H^*(X^N; 𝔽_p)` is surjective. -/
theorem surjective_semidirectSpecialization :
    Function.Surjective (semidirectSpecialization φ ht hs X) :=
  (semidirectInvariants φ hφ ht hs hp X).surjective_comp _
    (fixedSpecialization_base φ ht hs hp X)
    (CyclicSpecialization.surjective_fixedSpecialization p ht hs (Restrict φ X) htaut hfin)

/-- The kernel of the homomorphism is spanned by the relations `b x = η(b) x`. -/
theorem semidirectSpecialization_eq_zero_iff
    (x : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X))) :
    semidirectSpecialization φ ht hs X x = 0 ↔ x ∈ semidirectRelations φ hφ ht hs hp X := by
  refine ⟨fun hx => ?_, semidirectSpecialization_eq_zero_of_mem φ hφ ht hs hp X x⟩
  rw [← relations_eq]
  refine (semidirectInvariants φ hφ ht hs hp X).mem_relations'_of_comp_eq_zero
    (fixedSpecialization p ht hs (Restrict φ X)) (fun y hy => ?_) x hx
  have h1 : y ∈ BorelCyclicDegrees.balancing p ht hs (Restrict φ X) := by
    rw [← CyclicSpecialization.mem_etaIdeal_iff p ht hs (Restrict φ X) htaut hfin,
      ← CyclicSpecialization.ker_fixedSpecialization p ht hs (Restrict φ X) htaut hfin]
    exact (TwoSidedIdeal.mem_ker _).mpr hy
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨a, b, c, h, u, x, rfl⟩
  refine ⟨baseOf p a u, cohomologyOf b x, ?_⟩
  refine congrArg₂ (· - ·) ?_ (congrArg (· • _) (evalOne_cyclic ht hs hp a u).symm)
  change _ = baseMap p (Restrict φ X) (cohomologyOf a u) * _
  rw [cohomologyRingMap_of, cohomologyOf_mul h]
  rfl

/-- **The specialization theorem**: `H_G^*(X; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^N; 𝔽_p)`, where
the tensor product is given as the quotient by the relations `b x = η(b) x`. -/
def semidirectSpecializationEquiv :
    (CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) ⧸
      semidirectRelations φ hφ ht hs hp X) ≃ₗ[ZMod p]
        CohomologyRing (ZMod p) (TopCat.of (fixedSetSubMulAction (Cg p) (Restrict φ X))) :=
  have hk : semidirectRelations φ hφ ht hs hp X =
      LinearMap.ker (semidirectSpecialization φ ht hs X).toLinearMap := by
    ext x
    exact (semidirectSpecialization_eq_zero_iff φ hφ ht hs hp X htaut hfin x).symm
  (Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivOfSurjective _
    (surjective_semidirectSpecialization φ hφ ht hs hp X htaut hfin))

theorem semidirectSpecializationEquiv_mk
    (x : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X))) :
    semidirectSpecializationEquiv φ hφ ht hs hp X htaut hfin (Submodule.Quotient.mk x) =
      semidirectSpecialization φ ht hs X x := rfl

end TopComb.PeriodicExtensions
