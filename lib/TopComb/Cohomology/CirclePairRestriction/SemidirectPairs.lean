module

public import TopComb.Cohomology.CirclePairRestriction.CyclicDoubles

/-!
# Specialization of the relative Borel cohomology of a semidirect product

Let `N` be cyclic of odd prime order `p`, let `Q` be a finite group acting on `N` through an
injective homomorphism `φ : Q → Aut(N)`, and let `G = N ⋊ Q`. Let `η : H^*(BG; 𝔽_p) → 𝔽_p` be the
homomorphism of algebras with `u ↦ 1` and `v ↦ 0`. For a `G`-space `X` with an invariant subset `A`,
restriction to `N` and to the fixed point sets of `N`, followed by the evaluation at `t = 1`,
`s = 0`, gives a homomorphism `Θ : H_G^*(X, A; 𝔽_p) → H^*(X^N, A^N; 𝔽_p)`. If the localization
theorem for `N` holds for `X` and for `A`, then `Θ` is surjective, and its kernel is spanned by the
elements `b x - η(b) x`, `b ∈ H^*(BG; 𝔽_p)`. So

`H_G^*(X, A; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^N, A^N; 𝔽_p)`.

The proof applies the theorem for single spaces to the double of `X` along `A`.

* `TopComb.PeriodicExtensions.semidirectPairSpecialization`: the homomorphism `Θ`;
* `TopComb.PeriodicExtensions.surjective_semidirectPairSpecialization`,
  `TopComb.PeriodicExtensions.semidirectPairSpecialization_eq_zero_iff`,
  `TopComb.PeriodicExtensions.semidirectPairEquiv`: the isomorphism;
* `TopComb.PeriodicExtensions.semidirectPairSpecialization_product`,
  `TopComb.PeriodicExtensions.semidirectPairSpecialization_parity`: products and parity.

This is the analogue for pairs of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
III.(4.34), asked for in Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology SemidirectProduct Set

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh)
open CyclicSpecialization (baseMap fixedSpecialization)
open CyclicPairs RelativeDouble

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (φ : Q →* MulAut (Cg p))
  {X : Type} [TopologicalSpace X] [MulAction (Cg p ⋊[φ] Q) X] (A : SubMulAction (Cg p ⋊[φ] Q) X)

/-- An invariant subset of a `G`-space as an invariant subset for the normal factor. -/
def normalPart : SubMulAction (Cg p) (Restrict φ X) where
  carrier := {x | (show X from x) ∈ A}
  smul_mem' n _ hx := A.smul_mem (inl n : Cg p ⋊[φ] Q) hx

variable [ContinuousConstSMul (Cg p ⋊[φ] Q) X]

/-- The map of pairs `(X_N, A_N) → (X_G, A_G)`. -/
def normalPairMap : borelPair (normalPart φ A) ⟶ borelPair A :=
  TopPair.ofHom (X := borelPair (normalPart φ A)) (Y := borelPair A)
    (TopCat.ofHom (borelModel p φ X).map) (TopCat.ofHom (borelModel p φ A).map)
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, a⟩, rfl⟩ := borelMk_surjective z
      have h₁ := borelModel_map_mk p φ A e a
      have h₂ := borelModel_map_mk p φ X e a.1
      have h₃ := (congrArg (borelModel p φ X).map (borelMap_mk (Volovikov.subMulActionIncl
        (normalPart φ A)) e a)).trans h₂
      exact ((congrArg (borelMap (Volovikov.subMulActionIncl A)) h₁).trans
        (borelMap_mk (Volovikov.subMulActionIncl A) _ _)).trans h₃.symm)

/-- The restriction `H_G^*(X, A; 𝔽_p) → H_N^*(X, A; 𝔽_p)` to the normal factor. -/
def normalPairPull :
    PairCohomology.Total (ZMod p) (borelPair A) →ₗ[ZMod p] BorelTotal p (normalPart φ A) :=
  PairCohomology.map (normalPairMap φ A)

/-- The restriction to the normal factor for the double and for the pair. -/
theorem normalPairMap_double
    (v : borelSpace (Cg p) (Double (normalPart φ A : Set (Restrict φ X)))) :
    borelDoubleHomeomorph A ((borelModel p φ (Double (A : Set X))).map v) =
      RelativeDouble.map (TopPair.Hom.fst (normalPairMap φ A)).hom
        (mapsTo_rangeSet (normalPairMap φ A)) (borelDoubleHomeomorph (normalPart φ A) v) := by
  obtain ⟨⟨e, d⟩, rfl⟩ := borelMk_surjective v
  have h := borelModel_map_mk p φ (Double (A : Set X)) e d
  refine (congrArg (borelDoubleHomeomorph A) h).trans ?_
  refine (borelDoubleHomeomorph_mk A _ _).trans ?_
  rw [borelDoubleHomeomorph_mk]
  exact Subtype.ext (Prod.ext (borelModel_map_mk p φ X e d.1.1).symm rfl)

/-- The restriction to the normal factor on the projection of a class of the double. -/
theorem normalPairPull_fromTotal
    (z : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) (Double (A : Set X))))) :
    normalPairPull φ A (fromTotal (P := borelPair A) (borelDoubleHomeomorph A) z) =
      fromTotal (P := borelPair (normalPart φ A)) (borelDoubleHomeomorph (normalPart φ A))
        ((borelModel p φ (Double (A : Set X))).resRing z) :=
  map_fromTotal (borelDoubleHomeomorph A) (borelDoubleHomeomorph (normalPart φ A))
    (normalPairMap φ A) (borelModel p φ (Double (A : Set X))).map (normalPairMap_double φ A) z

/-- The restriction to the normal factor in the cohomology of the double. -/
theorem borelDoubleMap_normalPairPull (x : PairCohomology.Total (ZMod p) (borelPair A)) :
    borelDoubleMap p (normalPart φ A) (normalPairPull φ A x) =
      (borelModel p φ (Double (A : Set X))).resRing (toTotal (borelDoubleHomeomorph A) x) :=
  toTotal_map (borelDoubleHomeomorph A) (borelDoubleHomeomorph (normalPart φ A))
    (normalPairMap φ A) (borelModel p φ (Double (A : Set X))).map (normalPairMap_double φ A) x

variable {t : Coh p 2} {s : Coh p 1} (ht : t ≠ 0) (hs : s ≠ 0)

/-- The total relative cohomology `H^*(X^N, A^N; 𝔽_p)` of the fixed point sets of the normal
factor. -/
abbrev NormalFixedTotal : Type := FixedTotal p (normalPart φ A)

/-- **The homomorphism** `Θ : H_G^*(X, A; 𝔽_p) → H^*(X^N, A^N; 𝔽_p)`: restriction to the normal
factor `N` and to its fixed point sets, followed by the evaluation at `t = 1`, `s = 0`. -/
def semidirectPairSpecialization :
    PairCohomology.Total (ZMod p) (borelPair A) →ₗ[ZMod p] NormalFixedTotal φ A :=
  pairSpecialization p ht hs (normalPart φ A) ∘ₗ normalPairPull φ A

/-- **Products**: `Θ(a x) = Θ(a) Θ(x)` for `a ∈ H_G^*(X; 𝔽_p)` and `x ∈ H_G^*(X, A; 𝔽_p)`. -/
theorem semidirectPairSpecialization_product
    (a : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)))
    (x : PairCohomology.Total (ZMod p) (borelPair A)) :
    semidirectPairSpecialization φ A ht hs
        ((show CohomologyRing (ZMod p) (borelPair A).fst from a) • x) =
      ordinaryProduct p (fixedPart p (normalPart φ A)) (semidirectSpecialization φ ht hs X a)
        (semidirectPairSpecialization φ A ht hs x) := by
  have h : normalPairPull φ A ((show CohomologyRing (ZMod p) (borelPair A).fst from a) • x) =
      borelProduct p (normalPart φ A) ((borelModel p φ X).resRing a) (normalPairPull φ A x) :=
    PairCohomology.map_smul_along (normalPairMap φ A) a x
  exact (congrArg _ h).trans (pairSpecialization_borelProduct p ht hs (normalPart φ A) _ _)

/-- `Θ` respects the parity of degrees. -/
theorem semidirectPairSpecialization_parity (hp : p ≠ 2) {n i : ℕ}
    (x : PairCohomology.Group (ZMod p) (borelPair A) n) (hi : i % 2 ≠ n % 2) :
    semidirectPairSpecialization φ A ht hs (PairCohomology.of n x) i = 0 := by
  rw [semidirectPairSpecialization, LinearMap.comp_apply, normalPairPull, PairCohomology.map_of]
  exact pairSpecialization_parity p ht hs (normalPart φ A) hp _ hi

/-- The product with a class of `BG` on `H_G^*(X, A; 𝔽_p)`. -/
def semidirectAction
    (b : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q)))) :
    Module.End (ZMod p) (PairCohomology.Total (ZMod p) (borelPair A)) :=
  Algebra.lsmul (ZMod p) (ZMod p) (PairCohomology.Total (ZMod p) (borelPair A))
    (A := CohomologyRing (ZMod p) (borelPair A).fst) (semidirectBaseMap φ X b)

section Finite

variable [Fintype Q] [Invertible (Fintype.card Q : ZMod p)] (hφ : Function.Injective φ) (hp : p ≠ 2)

/-- The relations `b x = η(b) x`, `b ∈ H^*(BG; 𝔽_p)`, in `H_G^*(X, A; 𝔽_p)`. -/
def semidirectPairRelations :
    Submodule (ZMod p) (PairCohomology.Total (ZMod p) (borelPair A)) :=
  Submodule.span (ZMod p) {z | ∃ b x,
    z = semidirectAction φ A b x - semidirectEta φ hφ ht hs hp b • x}

/-- The value of `Θ` on a product with a class `b` of `BG` is `η(b) Θ(x)`. -/
theorem semidirectPairSpecialization_action
    (b : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q))))
    (x : PairCohomology.Total (ZMod p) (borelPair A)) :
    semidirectPairSpecialization φ A ht hs (semidirectAction φ A b x) =
      semidirectEta φ hφ ht hs hp b • semidirectPairSpecialization φ A ht hs x := by
  refine (semidirectPairSpecialization_product φ A ht hs (semidirectBaseMap φ X b) x).trans ?_
  rw [semidirectSpecialization_base φ hφ ht hs hp]
  have h : ordinaryProduct p (fixedPart p (normalPart φ A)) (algebraMap (ZMod p) _
      (semidirectEta φ hφ ht hs hp b)) = algebraMap (ZMod p) _ (semidirectEta φ hφ ht hs hp b) :=
    AlgHom.commutes _ _
  rw [h]
  rfl

/-- `Θ` vanishes on the relations. -/
theorem semidirectPairSpecialization_eq_zero_of_mem
    {x : PairCohomology.Total (ZMod p) (borelPair A)}
    (hx : x ∈ semidirectPairRelations φ A ht hs hφ hp) :
    semidirectPairSpecialization φ A ht hs x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, x, rfl⟩ := hx
    rw [map_sub, semidirectPairSpecialization_action φ A ht hs hφ hp, map_smul, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

variable [T2Space X]
  (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (Restrict φ X)))
  (htaut' : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (normalPart φ A)))
  (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (subMulActionCompl (fixedSetSubMulAction (Cg p) (Restrict φ X))))

include htaut htaut' hfin

omit [Fintype Q] [Invertible (Fintype.card Q : ZMod p)] in
/-- `Θ` is surjective for the double of `X` along `A` and the group `N`. -/
theorem surjective_normal_double : Function.Surjective
    (fixedSpecialization p ht hs (Double (normalPart φ A : Set (Restrict φ X)))) :=
  have h := isBorelLocalIso_pair p (normalPart φ A) htaut htaut' hfin
  surjective_fixedSpecialization_double
    (CyclicSpecialization.surjective_fixedSpecialization p ht hs (Restrict φ X) htaut hfin)
    (surjective_pairSpecialization ht hs h.1 h.2)

omit [Fintype Q] [Invertible (Fintype.card Q : ZMod p)] in
/-- The kernel of `Θ` for the double of `X` along `A` and the group `N`. -/
theorem ker_normal_double
    (z : CohomologyRing (ZMod p) (BorelCyclicDegrees.Base p
      (Double (normalPart φ A : Set (Restrict φ X)))))
    (hz : fixedSpecialization p ht hs (Double (normalPart φ A : Set (Restrict φ X))) z = 0) :
    z ∈ etaRelations p ht hs (Double (normalPart φ A : Set (Restrict φ X))) := by
  have h := isBorelLocalIso_pair p (normalPart φ A) htaut htaut' hfin
  refine mem_etaRelations_double (fun x hx ↦ balancing_le_etaRelations p ht hs _ ?_)
    (fun x hx ↦ (pairSpecialization_eq_zero_iff ht hs h.1 h.2 x).1 hx) z hz
  rw [← CyclicSpecialization.mem_etaIdeal_iff p ht hs (Restrict φ X) htaut hfin,
    ← CyclicSpecialization.ker_fixedSpecialization p ht hs (Restrict φ X) htaut hfin]
  exact (TwoSidedIdeal.mem_ker _).mpr hx

include hφ hp

/-- `Θ` is surjective for the double of `X` along `A` and the group `G`. -/
theorem surjective_semidirectSpecialization_double :
    Function.Surjective (semidirectSpecialization φ ht hs (Double (A : Set X))) :=
  (semidirectInvariants φ hφ ht hs hp (Double (A : Set X))).surjective_comp _
    (fixedSpecialization_base φ ht hs hp (Double (A : Set X)))
    (surjective_normal_double φ A ht hs htaut htaut' hfin)

/-- **Surjectivity of** `Θ : H_G^*(X, A; 𝔽_p) → H^*(X^N, A^N; 𝔽_p)`. -/
theorem surjective_semidirectPairSpecialization :
    Function.Surjective (semidirectPairSpecialization φ A ht hs) := by
  intro y
  obtain ⟨c, hc⟩ := (bijective_fixedDoublePull p (normalPart φ A)).2
    (ordinaryDoubleMap p (fixedPart p (normalPart φ A)) y)
  obtain ⟨z, hz⟩ := surjective_semidirectSpecialization_double φ A ht hs hφ hp htaut htaut' hfin c
  refine ⟨fromTotal (P := borelPair A) (borelDoubleHomeomorph A) z, ?_⟩
  refine (congrArg (pairSpecialization p ht hs (normalPart φ A))
    (normalPairPull_fromTotal φ A z)).trans ?_
  refine (pairSpecialization_fromTotal p ht hs (normalPart φ A) _).trans ?_
  refine (congrArg _ ((congrArg _ hz).trans hc)).trans ?_
  exact fromTotal_toTotal _ y

/-- **The kernel of** `Θ` is spanned by the relations `b x = η(b) x`. -/
theorem semidirectPairSpecialization_eq_zero_iff
    (x : PairCohomology.Total (ZMod p) (borelPair A)) :
    semidirectPairSpecialization φ A ht hs x = 0 ↔
      x ∈ semidirectPairRelations φ A ht hs hφ hp := by
  refine ⟨fun hx ↦ ?_, semidirectPairSpecialization_eq_zero_of_mem φ A ht hs hφ hp⟩
  let D := Double (A : Set X)
  let z : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) D)) :=
    toTotal (P := borelPair A) (borelDoubleHomeomorph A) x
  have h₁ : fixedSpecialization p ht hs (Double (normalPart φ A : Set (Restrict φ X)))
      ((borelModel p φ D).resRing z) = 0 := by
    refine (bijective_fixedDoublePull p (normalPart φ A)).1 ?_
    refine (congrArg (fun w ↦ fixedDoublePull p (normalPart φ A) (fixedSpecialization p ht hs _ w))
      (borelDoubleMap_normalPairPull φ A x).symm).trans ?_
    refine (fixedDoublePull_toTotal _).trans ?_
    exact ((congrArg _ hx).trans (map_zero _)).trans (map_zero _).symm
  have h₂ : z ∈ semidirectRelations φ hφ ht hs hp D := by
    rw [← relations_eq]
    refine (semidirectInvariants φ hφ ht hs hp D).mem_relations'_of_comp_eq_zero
      (fixedSpecialization p ht hs (Restrict φ D)) (fun y hy ↦ ?_) z h₁
    refine Submodule.span_mono ?_ (ker_normal_double φ A ht hs htaut htaut' hfin y hy)
    rintro _ ⟨a, u, x, rfl⟩
    exact ⟨baseOf p a u, x, congrArg (fun c ↦ _ - c • x) (evalOne_cyclic ht hs hp a u).symm⟩
  have h₃ : fromTotal (P := borelPair A) (borelDoubleHomeomorph A) z ∈
      semidirectPairRelations φ A ht hs hφ hp := by
    clear h₁
    clear_value z
    induction h₂ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, y, rfl⟩ := hz
      refine Submodule.subset_span
        ⟨b, fromTotal (P := borelPair A) (borelDoubleHomeomorph A) y, ?_⟩
      have h₄ := fromTotal_mul (P := borelPair A) (borelDoubleHomeomorph A)
        (semidirectBaseMap φ X b) y
      have h₅ : cohomologyRingMap (retraction (P := borelPair A) (borelDoubleHomeomorph A))
          (semidirectBaseMap φ X b) = semidirectBaseMap φ D b := by
        rw [retraction_borelDouble]
        refine (cohomologyRingMap_comp _ _ b).symm.trans ?_
        exact congrArg (fun g ↦ cohomologyRingMap g b)
          (TopCat.ext (borelBaseProj_borelMap (foldMap A)))
      rw [h₅] at h₄
      rw [map_sub, map_smul]
      exact congrArg (· - _) h₄
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  rwa [fromTotal_toTotal] at h₃

/-- **The specialization theorem for a pair**:
`H_G^*(X, A; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^N, A^N; 𝔽_p)`, where the tensor product is given
as the quotient by the relations `b x = η(b) x`. -/
def semidirectPairEquiv :
    (PairCohomology.Total (ZMod p) (borelPair A) ⧸ semidirectPairRelations φ A ht hs hφ hp)
      ≃ₗ[ZMod p] NormalFixedTotal φ A :=
  (Submodule.quotEquivOfEq _ _ (Submodule.ext fun x ↦
    (semidirectPairSpecialization_eq_zero_iff φ A ht hs hφ hp htaut htaut' hfin x).symm)).trans
      ((semidirectPairSpecialization φ A ht hs).quotKerEquivOfSurjective
        (surjective_semidirectPairSpecialization φ A ht hs hφ hp htaut htaut' hfin))

/-- The isomorphism on the class of `x`. -/
theorem semidirectPairEquiv_mk (x : PairCohomology.Total (ZMod p) (borelPair A)) :
    semidirectPairEquiv φ A ht hs hφ hp htaut htaut' hfin (Submodule.Quotient.mk x) =
      semidirectPairSpecialization φ A ht hs x := rfl

end Finite

end TopComb.PeriodicExtensions
