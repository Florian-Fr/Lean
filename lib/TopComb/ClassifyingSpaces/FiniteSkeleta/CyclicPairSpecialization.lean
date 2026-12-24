module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairLocalization
public import TopComb.ClassifyingSpaces.FiniteSkeleta.PairDoubles

/-!
# The relative cohomology of the fixed points of a cyclic group of prime order

Let `G = ℤ/p`, `p` prime, let `K = 𝔽_p` and let `η : H^*(BG; K) → K` be the homomorphism of algebras
with `η(t) = 1` and `η(s) = 0` for odd `p`, `η(s) = 1` for `p = 2`. For a `G`-space `X` with an
invariant subset `A`, restriction to the fixed points and evaluation of the factor `H^*(BG; K)` at
`η` give a homomorphism `Θ : H_G^*(X, A; K) → H^*(X^G, A^G; K)`. If the localization theorem holds
for `X` and for `A`, then `Θ` is surjective, and its kernel is spanned by the elements
`u x - η(u) x`, `u ∈ H^*(BG; K)`. So `H_G^*(X, A; K) ⊗_{H^*(BG; K)} K_η` is isomorphic to
`H^*(X^G, A^G; K)`. The homomorphisms `Θ` are compatible with products, with equivariant maps, with
the exact sequences of pairs and, for odd `p`, with the parity of degrees. See T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.(4.15).

The evaluation for a pair with trivial action is defined by means of the double of the space along
the subset, whose cohomology ring contains the relative cohomology as a direct summand.

* `TopComb.CyclicPairs.pairEvaluation`: the evaluation for a trivial action;
* `TopComb.CyclicPairs.pairSpecialization`: the homomorphism `Θ`;
* `TopComb.CyclicPairs.pairBalancing`: the span of the elements `u x - η(u) x`;
* `TopComb.CyclicPairs.fixedPairEquiv`: the isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.CyclicPairs

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh one)
open BorelCyclicDegrees (Base projB eta)
open CyclicSpecialization
open RelativeDouble

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)

/-! ### Complements on the evaluation for spaces with trivial action -/

section Trivial

variable {F F' : Type} [TopologicalSpace F] [MulAction (Cg p) F] [TopologicalSpace F']
  [MulAction (Cg p) F'] (hF : ∀ (g : Cg p) (x : F), g • x = x)
  (hF' : ∀ (g : Cg p) (x : F'), g • x = x)

/-- The projections `F_G → F` are natural. -/
theorem borelPull_fiberMap (f : EquivariantMap (Cg p) F F')
    (y : CohomologyRing (ZMod p) (TopCat.of F')) :
    borelPull p f (fiberMap p hF' y) =
      fiberMap p hF (cohomologyRingMap (TopCat.ofHom f.toContinuousMap) y) := by
  refine (cohomologyRingMap_comp _ _ y).symm.trans (Eq.trans (congrArg
    (fun φ ↦ cohomologyRingMap φ y) (TopCat.ext fun z ↦ ?_)) (cohomologyRingMap_comp _ _ y))
  obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
  change (borelTrivialHomeomorph hF' (borelMap f (borelMk (Cg p) e w))).2 =
    f (borelTrivialHomeomorph hF (borelMk (Cg p) e w)).2
  rw [borelMap_mk, borelTrivialHomeomorph_mk, borelTrivialHomeomorph_mk]

/-- **Naturality** of the evaluation for trivial actions. -/
theorem evaluation_borelPull (f : EquivariantMap (Cg p) F F')
    (x : CohomologyRing (ZMod p) (Base p F')) :
    evaluation p ht hs hF (borelPull p f x) =
      cohomologyRingMap (TopCat.ofHom f.toContinuousMap) (evaluation p ht hs hF' x) := by
  refine LinearMap.congr_fun (f := evaluation p ht hs hF ∘ₗ (borelPull p f).toLinearMap)
    (g := (cohomologyRingMap (K := ZMod p) (TopCat.ofHom f.toContinuousMap)).toLinearMap ∘ₗ
      evaluation p ht hs hF') (linearMap_ext p hF' fun a b u y ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, evaluation_mul_of, map_mul, borelPull_baseMap,
    borelPull_fiberMap p hF hF' f,
    cohomologyRingMap_of (TopCat.ofHom f.toContinuousMap), evaluation_mul_of, map_smul,
    cohomologyRingMap_of]

/-- The evaluation is the identity on the classes of the fibre. -/
theorem evaluation_fiberMap (y : CohomologyRing (ZMod p) (TopCat.of F)) :
    evaluation p ht hs hF (fiberMap p hF y) = y := by
  refine LinearMap.congr_fun (f := evaluation p ht hs hF ∘ₗ (fiberMap p hF).toLinearMap)
    (g := LinearMap.id) (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun z ↦ ?_) y
  have h := evaluation_mul_of p ht hs hF (one p) z
  have h₁ : (cohomologyOf 0 (one p) : CohomologyRing (ZMod p) (BG p)) = 1 := by
    rw [← BorelCyclicDegrees.zeroOne_eq_one]
    rfl
  rw [h₁, map_one, one_mul, BorelCyclicDegrees.eta_one, one_smul] at h
  exact h

/-- The kernel of the evaluation is spanned by the elements `u x - η(u) x`. -/
theorem mem_balancing_of_evaluation_eq_zero {x : CohomologyRing (ZMod p) (Base p F)}
    (hx : evaluation p ht hs hF x = 0) : x ∈ BorelCyclicDegrees.balancing p ht hs F := by
  have h : evaluation p ht hs hF = BorelCyclicDegrees.evalTrivial p ht hs hF ∘ₗ
      (BorelCyclicDegrees.balancing p ht hs F).mkQ :=
    DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun z ↦
      (DirectSum.toModule_lof (ZMod p) n z).trans
        (BorelCyclicDegrees.liftSpecialized_apply p ht hs F _
          (BorelCyclicDegrees.contract_eta_action p ht hs hF) n z).symm
  rw [h] at hx
  exact (Submodule.Quotient.mk_eq_zero _).1
    ((BorelCyclicDegrees.bijective_evalTrivial p ht hs hF).1 (hx.trans (map_zero _).symm))

/-- The evaluation respects the parity of degrees for odd `p`. -/
theorem evaluation_parity (hp : p ≠ 2) {n i : ℕ} (x : CohomologyGroup (ZMod p) (Base p F) n)
    (hi : i % 2 ≠ n % 2) : evaluation p ht hs hF (cohomologyOf n x) i = 0 := by
  let L : CohomologyGroup (ZMod p) (Base p F) n →ₗ[ZMod p]
      CohomologyGroup (ZMod p) (TopCat.of F) i :=
    DirectSum.component (ZMod p) ℕ _ i ∘ₗ BorelCyclicDegrees.contract p hF (eta p ht hs) n
  have h : L = 0 := by
    refine BorelCyclicDegrees.trivial_ext p hF fun a b hab u y ↦ ?_
    change (BorelCyclicDegrees.contract p hF (eta p ht hs) n _) i = 0
    rw [BorelCyclicDegrees.contract_action]
    rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
    · refine (DirectSum.smul_apply _ _ _).trans ?_
      rw [show (BorelCyclicDegrees.inclOrdinary p F b y) i = 0 from
        DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
    · rw [BorelCyclicDegrees.eta_odd p ht hs hp k u, zero_smul]
      rfl
  exact (congrArg (fun z : CohomologyRing (ZMod p) (TopCat.of F) ↦ z i)
    (DirectSum.toModule_lof (ZMod p) n x)).trans (LinearMap.congr_fun h x)

end Trivial

/-! ### The balancing relations of a pair -/

section Balancing

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  (A : SubMulAction (Cg p) X)

/-- The span of the elements `u x - η(u) x` of `H_G^*(X, A; K)`, `u ∈ H^*(BG; K)`. The quotient is
the tensor product `H_G^*(X, A; K) ⊗_{H^*(BG; K)} K_η`. -/
def pairBalancing : Submodule (ZMod p) (BorelTotal p A) :=
  Submodule.span (ZMod p) {z | ∃ (a : ℕ) (u : CohomologyGroup (ZMod p) (BG p) a)
    (x : BorelTotal p A), z = classAction p A (cohomologyOf a u) x - eta p ht hs a u • x}

/-- The product `H_G^*(X; K) × H_G^*(X, A; K) → H_G^*(X, A; K)`. -/
def borelProduct (a : CohomologyRing (ZMod p) (Base p X)) :
    Module.End (ZMod p) (BorelTotal p A) :=
  Algebra.lsmul (ZMod p) (ZMod p) (BorelTotal p A) (A := CohomologyRing (ZMod p)
    (borelPair A).fst) a

variable {p A}

/-- The elements `u x - η(u) x` are balancing relations. -/
theorem sub_mem_pairBalancing {a : ℕ} (u : CohomologyGroup (ZMod p) (BG p) a)
    (x : BorelTotal p A) :
    classAction p A (cohomologyOf a u) x - eta p ht hs a u • x ∈ pairBalancing p ht hs A :=
  Submodule.subset_span ⟨a, u, x, rfl⟩

/-- Modulo the balancing relations the powers of `t` act as the identity. -/
theorem pow_sub_mem_pairBalancing (r : ℕ) (x : BorelTotal p A) :
    (classAction p A (cohomologyOf 2 t) ^ r) x - x ∈ pairBalancing p ht hs A := by
  induction r with
  | zero => rw [pow_zero, one_apply_eq_self, sub_self]; exact Submodule.zero_mem _
  | succ r ih =>
    have h := sub_mem_pairBalancing ht hs t ((classAction p A (cohomologyOf 2 t) ^ r) x)
    rw [BorelCyclicDegrees.eta_t, one_smul] at h
    rw [pow_succ', mul_apply_eq_comp, ← sub_add_sub_cancel]
    exact Submodule.add_mem _ h ih

/-- The balancing relations are mapped into themselves by the product with `t`. -/
theorem classAction_mem_pairBalancing {x : BorelTotal p A} (hx : x ∈ pairBalancing p ht hs A) :
    classAction p A (cohomologyOf 2 t) x ∈ pairBalancing p ht hs A := by
  have h := pow_sub_mem_pairBalancing ht hs (A := A) 1 x
  rw [pow_one] at h
  exact (Submodule.sub_mem_iff_left _ hx).1 h

/-- The product with `t` commutes with the products with classes of `BG`. -/
theorem pow_classAction (r : ℕ) (u : CohomologyRing (ZMod p) (BG p)) (x : BorelTotal p A) :
    (classAction p A (cohomologyOf 2 t) ^ r) (classAction p A u x) =
      classAction p A u ((classAction p A (cohomologyOf 2 t) ^ r) x) := by
  have h : Commute (classAction p A (cohomologyOf 2 t)) (classAction p A u) := by
    have h₁ : Commute (cohomologyOf 2 t : CohomologyRing (ZMod p) (BG p)) u :=
      (commute_of_even even_two t u).symm
    exact (h₁.map (pairBase p A)).map (Algebra.lsmul (ZMod p) (ZMod p) (BorelTotal p A))
  exact LinearMap.congr_fun (h.pow_left r).eq x

end Balancing

/-! ### Pairs with trivial action -/

section TrivialPairs

variable {F : Type} [TopologicalSpace F] [MulAction (Cg p) F] [ContinuousConstSMul (Cg p) F]
  (hF : ∀ (g : Cg p) (x : F), g • x = x) (B : SubMulAction (Cg p) F)

omit [TopologicalSpace F] [ContinuousConstSMul (Cg p) F] in
include hF in
/-- The action on the double of a space with trivial action is trivial. -/
theorem smul_double (g : Cg p) (x : Double (B : Set F)) : g • x = x :=
  Subtype.ext (Prod.ext (hF g x.1.1) rfl)

omit [TopologicalSpace F] [ContinuousConstSMul (Cg p) F] in
include hF in
/-- The action on an invariant subset of a space with trivial action is trivial. -/
theorem smul_subset (g : Cg p) (x : B) : g • x = x := Subtype.ext (hF g x.1)

/-- The total relative cohomology `H^*(F, B; K)`. -/
abbrev OrdinaryTotal : Type := PairCohomology.Total (ZMod p) (pair (B : Set F))

/-- The product `H^*(F; K) × H^*(F, B; K) → H^*(F, B; K)`. -/
def ordinaryProduct (a : CohomologyRing (ZMod p) (TopCat.of F)) :
    Module.End (ZMod p) (OrdinaryTotal p B) :=
  Algebra.lsmul (ZMod p) (ZMod p) (OrdinaryTotal p B) (A := CohomologyRing (ZMod p)
    (pair (B : Set F)).fst) a

/-- The embedding of `H_G^*(F, B; K)` in the ring `H_G^*(D; K)` of the double `D`. -/
abbrev borelDoubleMap : BorelTotal p B →ₗ[ZMod p]
    CohomologyRing (ZMod p) (Base p (Double (B : Set F))) :=
  toTotal (borelDoubleHomeomorph B)

/-- The embedding of `H^*(F, B; K)` in the ring `H^*(D; K)` of the double `D`. -/
abbrev ordinaryDoubleMap : OrdinaryTotal p B →ₗ[ZMod p]
    CohomologyRing (ZMod p) (TopCat.of (Double (B : Set F))) :=
  toTotal (subsetDoubleHomeomorph (B : Set F))

/-- **The evaluation for a pair with trivial action**: the homomorphism
`H_G^*(F, B; K) ≅ H^*(BG; K) ⊗ H^*(F, B; K) → H^*(F, B; K)`, `u ⊗ y ↦ η(u) y`. -/
def pairEvaluation : BorelTotal p B →ₗ[ZMod p] OrdinaryTotal p B :=
  fromTotal (subsetDoubleHomeomorph (B : Set F)) ∘ₗ
    evaluation p ht hs (smul_double p hF B) ∘ₗ borelDoubleMap p B

/-- The evaluation for a pair in terms of the evaluation for the double. -/
theorem ordinaryDoubleMap_pairEvaluation (x : BorelTotal p B) :
    ordinaryDoubleMap p B (pairEvaluation p ht hs hF B x) =
      evaluation p ht hs (smul_double p hF B) (borelDoubleMap p B x) := by
  have h₁ : borelPull p (bottomMap B) (borelDoubleMap p B x) = 0 := by
    have h := (exact_toTotal (K := ZMod p) (borelDoubleHomeomorph B) _).2 ⟨x, rfl⟩
    rwa [section_borelDouble] at h
  have h₂ := evaluation_borelPull p ht hs hF (smul_double p hF B) (bottomMap B)
    (borelDoubleMap p B x)
  rw [h₁, map_zero] at h₂
  refine (toTotal_fromTotal (subsetDoubleHomeomorph (B : Set F)) _).trans ?_
  have h₃ : cohomologyRingMap (section₀ (P := pair (B : Set F))
      (subsetDoubleHomeomorph (B : Set F))) (evaluation p ht hs (smul_double p hF B)
        (borelDoubleMap p B x)) = 0 := h₂.symm
  rw [LinearMap.comp_apply, h₃, map_zero, sub_zero]

/-- The evaluation is compatible with the products with classes of the ambient space. -/
theorem pairEvaluation_borelProduct (a : CohomologyRing (ZMod p) (Base p F))
    (x : BorelTotal p B) : pairEvaluation p ht hs hF B (borelProduct p B a x) =
      ordinaryProduct p B (evaluation p ht hs hF a) (pairEvaluation p ht hs hF B x) := by
  refine injective_toTotal (subsetDoubleHomeomorph (B : Set F)) ?_
  refine (ordinaryDoubleMap_pairEvaluation p ht hs hF B _).trans ?_
  have h₁ : borelDoubleMap p B (borelProduct p B a x) =
      borelPull p (foldMap B) a * borelDoubleMap p B x := by
    refine (toTotal_smul (borelDoubleHomeomorph B) _ x).trans ?_
    rw [retraction_borelDouble]
    rfl
  rw [h₁, evaluation_mul, evaluation_borelPull p ht hs (smul_double p hF B) hF (foldMap B),
    ← ordinaryDoubleMap_pairEvaluation]
  exact (toTotal_smul (subsetDoubleHomeomorph (B : Set F)) _ _).symm

/-- The evaluation of a product with a class of `BG`. -/
theorem pairEvaluation_classAction {a : ℕ} (u : CohomologyGroup (ZMod p) (BG p) a)
    (x : BorelTotal p B) : pairEvaluation p ht hs hF B (classAction p B (cohomologyOf a u) x) =
      eta p ht hs a u • pairEvaluation p ht hs hF B x := by
  refine (pairEvaluation_borelProduct p ht hs hF B (baseMap p F (cohomologyOf a u)) x).trans ?_
  have h := evaluation_mul_of p ht hs hF u (cohomologyOne (K := ZMod p) (X := TopCat.of F))
  rw [cohomologyOf_one, map_one, mul_one] at h
  have h₁ : ordinaryProduct p B (eta p ht hs a u • 1) = eta p ht hs a u • LinearMap.id :=
    (map_smul (Algebra.lsmul (ZMod p) (ZMod p) (OrdinaryTotal p B)
      (A := CohomologyRing (ZMod p) (pair (B : Set F)).fst)) _ _).trans
        (congrArg (eta p ht hs a u • ·) (map_one _))
  rw [h, h₁]
  rfl

/-- The evaluation is compatible with the maps `H^*(F, B) → H^*(F)`. -/
theorem forget_pairEvaluation (x : BorelTotal p B) :
    PairCohomology.forget (ZMod p) (pair (B : Set F)) (pairEvaluation p ht hs hF B x) =
      evaluation p ht hs hF (PairCohomology.forget (ZMod p) (borelPair B) x) := by
  rw [← top_toTotal (subsetDoubleHomeomorph (B : Set F))]
  have h₁ : borelPull p (topMap B) (borelDoubleMap p B x) =
      PairCohomology.forget (ZMod p) (borelPair B) x := by
    have h := top_toTotal (K := ZMod p) (borelDoubleHomeomorph B) x
    rwa [topSection_borelDouble] at h
  refine (congrArg _ (ordinaryDoubleMap_pairEvaluation p ht hs hF B x)).trans ?_
  exact (evaluation_borelPull p ht hs hF (smul_double p hF B) (topMap B) _).symm.trans
    (congrArg _ h₁)

/-- The elements `u x - η(u) x` are in the kernel of the evaluation. -/
theorem pairEvaluation_eq_zero_of_mem {x : BorelTotal p B} (hx : x ∈ pairBalancing p ht hs B) :
    pairEvaluation p ht hs hF B x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, u, x, rfl⟩ := hx
    rw [map_sub, pairEvaluation_classAction, map_smul, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- **The kernel of the evaluation** is spanned by the elements `u x - η(u) x`. -/
theorem mem_pairBalancing_of_pairEvaluation {x : BorelTotal p B}
    (hx : pairEvaluation p ht hs hF B x = 0) : x ∈ pairBalancing p ht hs B := by
  have h₁ : borelDoubleMap p B x ∈ BorelCyclicDegrees.balancing p ht hs (Double (B : Set F)) :=
    mem_balancing_of_evaluation_eq_zero p ht hs (smul_double p hF B)
      ((ordinaryDoubleMap_pairEvaluation p ht hs hF B x).symm.trans
        ((congrArg _ hx).trans (map_zero _)))
  have h₂ : ∀ z ∈ BorelCyclicDegrees.balancing p ht hs (Double (B : Set F)),
      fromTotal (P := borelPair B) (borelDoubleHomeomorph B) z ∈ pairBalancing p ht hs B := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, c, h, u, y, rfl⟩ := hz
      have h₃ : cohomologyRingMap (retraction (P := borelPair B) (borelDoubleHomeomorph B))
          (pairBase p B (cohomologyOf a u)) * cohomologyOf b y =
            cohomologyOf c (BorelCyclicDegrees.action p (Double (B : Set F)) u b c h y) := by
        rw [retraction_borelDouble]
        refine (congrArg (· * cohomologyOf b y)
          (borelPull_baseMap p (foldMap B) (cohomologyOf a u))).trans ?_
        rw [baseMap, cohomologyRingMap_of, cohomologyOf_mul h]
        rfl
      rw [map_sub, map_smul]
      have h₄ := fromTotal_mul (P := borelPair B) (borelDoubleHomeomorph B)
        (pairBase p B (cohomologyOf a u)) (cohomologyOf b y)
      rw [h₃] at h₄
      exact (congrArg (· - _) h₄).symm ▸ sub_mem_pairBalancing ht hs u _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have h₅ := h₂ _ h₁
  rwa [borelDoubleMap, fromTotal_toTotal] at h₅

/-- The projection of pairs `(F_G, B_G) → (F, B)` for a trivial action. -/
def pairToFiber : borelPair B ⟶ pair (B : Set F) :=
  TopPair.ofHom (X := borelPair B) (Y := pair (B : Set F)) (toFiber p hF)
    (toFiber p (smul_subset p hF B)) (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
      change ((borelTrivialHomeomorph (smul_subset p hF B) (borelMk (Cg p) e w)).2 : F) =
        (borelTrivialHomeomorph hF (borelMap (Volovikov.subMulActionIncl B)
          (borelMk (Cg p) e w))).2
      rw [borelMap_mk, borelTrivialHomeomorph_mk, borelTrivialHomeomorph_mk]
      rfl)

/-- The evaluation is the identity on the relative classes of the fibre. -/
theorem pairEvaluation_pairToFiber (y : OrdinaryTotal p B) :
    pairEvaluation p ht hs hF B (PairCohomology.map (pairToFiber p hF B) y) = y := by
  refine injective_toTotal (subsetDoubleHomeomorph (B : Set F)) ?_
  refine (ordinaryDoubleMap_pairEvaluation p ht hs hF B _).trans ?_
  have h : borelDoubleMap p B (PairCohomology.map (pairToFiber p hF B) y) =
      fiberMap p (smul_double p hF B) (ordinaryDoubleMap p B y) := by
    refine toTotal_map (P := pair (B : Set F)) (subsetDoubleHomeomorph (B : Set F))
      (borelDoubleHomeomorph B) (pairToFiber p hF B) (toFiber p (smul_double p hF B)).hom
      (fun v ↦ ?_) y
    obtain ⟨⟨e, d⟩, rfl⟩ := borelMk_surjective v
    rw [borelDoubleHomeomorph_mk]
    refine Subtype.ext ?_
    change (borelTrivialHomeomorph (smul_double p hF B) (borelMk (Cg p) e d)).2.1 =
      ((borelTrivialHomeomorph hF (borelMk (Cg p) e d.1.1)).2, d.1.2)
    rw [borelTrivialHomeomorph_mk, borelTrivialHomeomorph_mk]
  rw [h]
  exact evaluation_fiberMap p ht hs (smul_double p hF B) _

/-- The evaluation is surjective. -/
theorem surjective_pairEvaluation : Function.Surjective (pairEvaluation p ht hs hF B) :=
  fun y ↦ ⟨_, pairEvaluation_pairToFiber p ht hs hF B y⟩

/-- The connecting map and the product with a class of the ambient space, with its sign. -/
theorem sign_smul_delta {K : Type} [CommRing K] {P : TopPair.{0}} {n : ℕ}
    (a : CohomologyGroup K P.fst n) (y : CohomologyRing K P.snd) :
    PairCohomology.delta K P (cohomologyRingMap P.map (cohomologyOf n a) * y) =
      ((-1 : K) ^ n) • (cohomologyOf n a • PairCohomology.delta K P y) := by
  refine PairCohomology.directSum_ext_apply (K := K)
    ((PairCohomology.delta K P).toAddMonoidHom.comp
      (AddMonoidHom.mulLeft (cohomologyRingMap P.map (cohomologyOf n a))))
    ((DistribSMul.toAddMonoidHom _ ((-1 : K) ^ n)).comp
      ((DistribSMul.toAddMonoidHom _ (cohomologyOf n a)).comp
        (PairCohomology.delta K P).toAddMonoidHom)) (fun q b ↦ ?_) y
  change PairCohomology.delta K P (cohomologyRingMap P.map (cohomologyOf n a) *
    cohomologyOf q b) = ((-1 : K) ^ n) • (cohomologyOf n a •
      PairCohomology.delta K P (cohomologyOf q b))
  rw [PairCohomology.delta_of, cohomologyRingMap_of, cohomologyOf_mul rfl,
    PairCohomology.delta_of,
    PairCohomology.cohomologyOf_smul_of (q := q + 1) (n := n + q + 1) rfl, ← map_smul]
  refine congrArg _ ?_
  refine (TopPair.singularCohomologyδ_singularCup K P (λ_ (𝟙_ (ModuleCat.{0} K))).inv
    (λ_ (𝟙_ (ModuleCat.{0} K))).hom rfl rfl rfl rfl a b).trans ?_
  rw [← Int.cast_smul_eq_zsmul K]
  push_cast
  rfl

/-- **The evaluation is compatible with the connecting maps** `H^*(B) → H^*(F, B)`. -/
theorem pairEvaluation_delta (y : CohomologyRing (ZMod p) (Base p B)) :
    pairEvaluation p ht hs hF B (PairCohomology.delta (ZMod p) (borelPair B) y) =
      PairCohomology.delta (ZMod p) (pair (B : Set F))
        (evaluation p ht hs (smul_subset p hF B) y) := by
  refine LinearMap.congr_fun
    (f := pairEvaluation p ht hs hF B ∘ₗ PairCohomology.delta (ZMod p) (borelPair B))
    (g := PairCohomology.delta (ZMod p) (pair (B : Set F)) ∘ₗ
      evaluation p ht hs (smul_subset p hF B))
    (linearMap_ext p (smul_subset p hF B) fun a b u v ↦ ?_) y
  let w := fiberMap p (smul_subset p hF B) (cohomologyOf b v)
  have h₁ : PairCohomology.delta (ZMod p) (borelPair B) (baseMap p B (cohomologyOf a u) * w) =
      ((-1 : ZMod p) ^ a) • classAction p B (cohomologyOf a u)
        (PairCohomology.delta (ZMod p) (borelPair B) w) := by
    have e₁ : pairBase p B (cohomologyOf a u) =
        cohomologyOf a (cohomologyMap (projPair p B) a u) := cohomologyRingMap_of _ a u
    have e₂ : cohomologyRingMap (borelPair B).map (pairBase p B (cohomologyOf a u)) =
        baseMap p B (cohomologyOf a u) :=
      borelPull_baseMap p (Volovikov.subMulActionIncl B) (cohomologyOf a u)
    have h := sign_smul_delta (P := borelPair B) (cohomologyMap (projPair p B) a u) w
    rw [← e₁, e₂] at h
    exact h
  have h₂ : PairCohomology.delta (ZMod p) (borelPair B) w =
      PairCohomology.map (pairToFiber p hF B)
        (PairCohomology.delta (ZMod p) (pair (B : Set F)) (cohomologyOf b v)) :=
    (PairCohomology.map_delta (pairToFiber p hF B) (cohomologyOf b v)).symm
  have h₃ := sign_smul_eta p ht hs a 1 u
  rw [one_mul] at h₃
  refine (congrArg (pairEvaluation p ht hs hF B) h₁).trans ?_
  rw [map_smul, pairEvaluation_classAction, h₂, pairEvaluation_pairToFiber, smul_smul, h₃]
  exact ((congrArg _ (evaluation_mul_of p ht hs (smul_subset p hF B) u v)).trans
    (map_smul _ _ _)).symm

/-- The evaluation for pairs respects the parity of degrees for odd `p`. -/
theorem pairEvaluation_parity (hp : p ≠ 2) {n i : ℕ}
    (x : PairCohomology.Group (ZMod p) (borelPair B) n) (hi : i % 2 ≠ n % 2) :
    pairEvaluation p ht hs hF B (PairCohomology.of n x) i = 0 := by
  have h := congrArg (fun z : CohomologyRing (ZMod p) (TopCat.of (Double (B : Set F))) ↦ z i)
    (ordinaryDoubleMap_pairEvaluation p ht hs hF B (PairCohomology.of n x))
  refine injective_toDegree (K := ZMod p) (P := pair (B : Set F))
    (subsetDoubleHomeomorph (B : Set F)) i ?_
  rw [map_zero, ← toTotal_apply]
  refine h.trans ?_
  rw [borelDoubleMap, toTotal_of]
  exact evaluation_parity p ht hs (smul_double p hF B) hp _ hi

variable {F' : Type} [TopologicalSpace F'] [MulAction (Cg p) F'] [ContinuousConstSMul (Cg p) F']
  (hF' : ∀ (g : Cg p) (x : F'), g • x = x) (B' : SubMulAction (Cg p) F')

/-- **Naturality** of the evaluation for pairs with trivial action. -/
theorem pairEvaluation_pairPull (f : EquivariantMap (Cg p) F F') (h : ∀ x ∈ B, f x ∈ B')
    (x : BorelTotal p B') : pairEvaluation p ht hs hF B (pairPull p f h x) =
      PairCohomology.map (pairMap f.toContinuousMap h) (pairEvaluation p ht hs hF' B' x) := by
  let φ : EquivariantMap (Cg p) (Double (B : Set F)) (Double (B' : Set F')) :=
    { RelativeDouble.map f.toContinuousMap h with
      map_smul' := fun g y ↦ Subtype.ext (Prod.ext (f.map_smul' g y.1.1) rfl) }
  refine injective_toTotal (subsetDoubleHomeomorph (B : Set F)) ?_
  refine (ordinaryDoubleMap_pairEvaluation p ht hs hF B _).trans ?_
  have h₁ : borelDoubleMap p B (pairPull p f h x) = borelPull p φ (borelDoubleMap p B' x) := by
    refine toTotal_map (borelDoubleHomeomorph B') (borelDoubleHomeomorph B) (borelPairMap p f h)
      (borelMap φ) (fun v ↦ ?_) x
    obtain ⟨⟨e, d⟩, rfl⟩ := borelMk_surjective v
    rw [borelMap_mk, borelDoubleHomeomorph_mk, borelDoubleHomeomorph_mk]
    exact Subtype.ext (Prod.ext (borelMap_mk f e d.1.1).symm rfl)
  have h₂ : ordinaryDoubleMap p B
      (PairCohomology.map (pairMap f.toContinuousMap h) (pairEvaluation p ht hs hF' B' x)) =
        cohomologyRingMap (TopCat.ofHom φ.toContinuousMap)
          (ordinaryDoubleMap p B' (pairEvaluation p ht hs hF' B' x)) :=
    toTotal_map (subsetDoubleHomeomorph (B' : Set F')) (subsetDoubleHomeomorph (B : Set F))
      (pairMap f.toContinuousMap h) φ.toContinuousMap
      (fun v ↦ Subtype.ext (Prod.ext (TopPair.ofSubsetMap_fst_apply
        (TopCat.ofHom f.toContinuousMap) h v.1.1).symm rfl)) _
  rw [h₁, evaluation_borelPull p ht hs (smul_double p hF B) (smul_double p hF' B') φ,
    ← ordinaryDoubleMap_pairEvaluation]
  exact h₂.symm

end TrivialPairs

/-! ### The homomorphism for a pair -/

section Fixed

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  (A : SubMulAction (Cg p) X)

/-- The pair `(X^G, A^G)` of the fixed point sets. -/
abbrev fixedTopPair : TopPair := pair (fixedPart p A : Set (fixedSetSubMulAction (Cg p) X))

/-- The total relative cohomology `H^*(X^G, A^G; K)` of the fixed point sets. -/
abbrev FixedTotal : Type := OrdinaryTotal p (fixedPart p A)

/-- **The homomorphism** `Θ : H_G^*(X, A; K) → H^*(X^G, A^G; K)`: restriction to the fixed points,
followed by the evaluation at `η` of the factor `H^*(BG; K)`. -/
def pairSpecialization : BorelTotal p A →ₗ[ZMod p] FixedTotal p A :=
  pairEvaluation p ht hs (smul_fixed p X) (fixedPart p A) ∘ₗ pairRestriction p A

/-- `Θ` is the evaluation of the restriction to the fixed points. -/
theorem pairSpecialization_apply (x : BorelTotal p A) : pairSpecialization p ht hs A x =
    pairEvaluation p ht hs (smul_fixed p X) (fixedPart p A) (pairRestriction p A x) := rfl

/-- The restriction to the fixed points is compatible with the products with classes of `X`. -/
theorem pairRestriction_borelProduct (a : CohomologyRing (ZMod p) (Base p X))
    (x : BorelTotal p A) : pairRestriction p A (borelProduct p A a x) =
      borelProduct p (fixedPart p A) (restriction p X a) (pairRestriction p A x) :=
  PairCohomology.map_smul_along
    (borelPairMap p (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) fun _ h ↦ h) a x

/-- The restriction to the fixed points is linear over `H^*(BG; K)`. -/
theorem pairRestriction_classAction (u : CohomologyRing (ZMod p) (BG p)) (x : BorelTotal p A) :
    pairRestriction p A (classAction p A u x) =
      classAction p (fixedPart p A) u (pairRestriction p A x) :=
  pairPull_classAction p (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X))
    (fun _ h ↦ h) u x

/-- **Products**: `Θ(a x) = Θ(a) Θ(x)` for `a ∈ H_G^*(X; K)` and `x ∈ H_G^*(X, A; K)`. -/
theorem pairSpecialization_borelProduct (a : CohomologyRing (ZMod p) (Base p X))
    (x : BorelTotal p A) : pairSpecialization p ht hs A (borelProduct p A a x) =
      ordinaryProduct p (fixedPart p A) (fixedSpecialization p ht hs X a)
        (pairSpecialization p ht hs A x) := by
  rw [pairSpecialization_apply, pairRestriction_borelProduct, pairEvaluation_borelProduct]
  rfl

/-- The value of `Θ` on a product with a class `u` of `BG` is `η(u) Θ(x)`. -/
theorem pairSpecialization_classAction {a : ℕ} (u : CohomologyGroup (ZMod p) (BG p) a)
    (x : BorelTotal p A) : pairSpecialization p ht hs A (classAction p A (cohomologyOf a u) x) =
      eta p ht hs a u • pairSpecialization p ht hs A x := by
  rw [pairSpecialization_apply, pairRestriction_classAction, pairEvaluation_classAction]
  rfl

/-- `Θ` is compatible with the maps `H^*(X, A) → H^*(X)`. -/
theorem forget_pairSpecialization (x : BorelTotal p A) :
    PairCohomology.forget (ZMod p) (fixedTopPair p A)
        (pairSpecialization p ht hs A x) =
      fixedSpecialization p ht hs X (PairCohomology.forget (ZMod p) (borelPair A) x) := by
  have h : PairCohomology.forget (ZMod p) (borelPair (fixedPart p A)) (pairRestriction p A x) =
      restriction p X (PairCohomology.forget (ZMod p) (borelPair A) x) :=
    PairCohomology.forget_map (borelPairMap p
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) fun _ h ↦ h) x
  rw [pairSpecialization_apply]
  refine (forget_pairEvaluation p ht hs (smul_fixed p X) (fixedPart p A) _).trans ?_
  rw [h]
  rfl

/-- `Θ` is compatible with the products of relative classes. -/
theorem pairSpecialization_relative_product (x y : BorelTotal p A) :
    pairSpecialization p ht hs A
        (borelProduct p A (PairCohomology.forget (ZMod p) (borelPair A) x) y) =
      ordinaryProduct p (fixedPart p A) (PairCohomology.forget (ZMod p)
        (fixedTopPair p A) (pairSpecialization p ht hs A x))
          (pairSpecialization p ht hs A y) :=
  (pairSpecialization_borelProduct p ht hs A _ y).trans (congrArg (fun a ↦ ordinaryProduct p
    (fixedPart p A) a (pairSpecialization p ht hs A y))
      (forget_pairSpecialization p ht hs A x).symm)

/-- `Θ` is compatible with the connecting maps `H^*(A) → H^*(X, A)`. -/
theorem pairSpecialization_delta (y : CohomologyRing (ZMod p) (Base p A)) :
    pairSpecialization p ht hs A (PairCohomology.delta (ZMod p) (borelPair A) y) =
      PairCohomology.delta (ZMod p) (fixedTopPair p A)
        (cohomologyRingMap (TopCat.ofHom (fixedPartMap p A).toContinuousMap)
          (fixedSpecialization p ht hs A y)) := by
  let ι := Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)
  let φ : EquivariantMap (Cg p) (fixedPart p A) A := restrictMap p ι fun _ h ↦ h
  have h₁ : pairRestriction p A (PairCohomology.delta (ZMod p) (borelPair A) y) =
      PairCohomology.delta (ZMod p) (borelPair (fixedPart p A)) (borelPull p φ y) :=
    PairCohomology.map_delta (borelPairMap p ι fun _ h ↦ h) y
  have h₂ : borelPull p φ y = borelPull p (fixedPartMap p A) (restriction p A y) :=
    (borelPull_comp p _ (fixedPartMap p A) φ (fun _ ↦ rfl) y).symm
  refine (congrArg (pairEvaluation p ht hs (smul_fixed p X) (fixedPart p A)) h₁).trans ?_
  rw [pairEvaluation_delta, h₂,
    evaluation_borelPull p ht hs (smul_subset p (smul_fixed p X) (fixedPart p A)) (smul_fixed p A)]
  rfl

/-- **The grading** for odd `p`: a relative class of degree `n` is mapped to a sum of classes of
degrees congruent to `n` modulo two. -/
theorem pairSpecialization_parity (hp : p ≠ 2) {n i : ℕ}
    (x : PairCohomology.Group (ZMod p) (borelPair A) n) (hi : i % 2 ≠ n % 2) :
    pairSpecialization p ht hs A (PairCohomology.of n x) i = 0 := by
  rw [pairSpecialization, LinearMap.comp_apply, PairCohomology.map_of]
  exact pairEvaluation_parity p ht hs (smul_fixed p X) (fixedPart p A) hp _ hi

/-- The map of fixed point sets of an equivariant map. -/
def fixedMap {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y] (f : EquivariantMap (Cg p) Y X) :
    EquivariantMap (Cg p) (fixedSetSubMulAction (Cg p) Y) (fixedSetSubMulAction (Cg p) X) where
  toFun y := ⟨f y.1, (mem_fixedSetSubMulAction _ _).2 fun g ↦ (f.map_smul' g y.1).symm.trans
    (congrArg f ((mem_fixedSetSubMulAction _ _).1 y.2 g))⟩
  continuous_toFun := by fun_prop
  map_smul' g y := Subtype.ext (f.map_smul' g y.1)

/-- **Naturality** of `Θ` for equivariant maps `(Y, B) → (X, A)`. -/
theorem pairSpecialization_natural {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y]
    [ContinuousConstSMul (Cg p) Y] {B : SubMulAction (Cg p) Y} (f : EquivariantMap (Cg p) Y X)
    (h : ∀ y ∈ B, f y ∈ A) (x : BorelTotal p A) :
    pairSpecialization p ht hs B (pairPull p f h x) =
      PairCohomology.map (pairMap (B := (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y)))
        (B' := (fixedPart p A : Set (fixedSetSubMulAction (Cg p) X)))
        (fixedMap p f).toContinuousMap fun y hy ↦ h y.1 hy)
          (pairSpecialization p ht hs A x) := by
  have h₁ : borelPairMap p (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) Y))
        (A := B) (B := fixedPart p B) (fun _ h ↦ h) ≫ borelPairMap p f h =
      borelPairMap p (fixedMap p f) (A := fixedPart p A) (B := fixedPart p B)
        (fun y hy ↦ h y.1 hy) ≫
        borelPairMap p (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X))
          (A := A) (B := fixedPart p A) fun _ h ↦ h := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    change borelMap f (borelMap (Volovikov.subMulActionIncl _) (borelMk (Cg p) e w)) =
      borelMap (Volovikov.subMulActionIncl _) (borelMap (fixedMap p f) (borelMk (Cg p) e w))
    rw [borelMap_mk, borelMap_mk, borelMap_mk, borelMap_mk]
    rfl
  have h₂ : pairRestriction p B (pairPull p f h x) =
      pairPull p (fixedMap p f) (A := fixedPart p A) (B := fixedPart p B)
        (fun y hy ↦ h y.1 hy) (pairRestriction p A x) :=
    (PairCohomology.map_comp _ _ x).symm.trans
      ((congrArg (fun φ ↦ PairCohomology.map φ x) h₁).trans (PairCohomology.map_comp _ _ x))
  refine (congrArg (pairEvaluation p ht hs (smul_fixed p Y) (fixedPart p B)) h₂).trans ?_
  exact pairEvaluation_pairPull p ht hs (smul_fixed p Y) (fixedPart p B) (smul_fixed p X)
    (fixedPart p A) (fixedMap p f) (fun y hy ↦ h y.1 hy) _

/-- The elements `u x - η(u) x` lie in the kernel of `Θ`. -/
theorem pairSpecialization_eq_zero_of_mem {x : BorelTotal p A}
    (hx : x ∈ pairBalancing p ht hs A) : pairSpecialization p ht hs A x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, u, x, rfl⟩ := hx
    rw [map_sub, pairSpecialization_classAction, map_smul, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

variable {p A}
variable (hX : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)))
  (hA : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A)))

include hX hA

/-- **`Θ` is surjective** if the localization theorem holds for `X` and for `A`. -/
theorem surjective_pairSpecialization : Function.Surjective (pairSpecialization p ht hs A) := by
  intro y
  obtain ⟨z, rfl⟩ := surjective_pairEvaluation p ht hs (smul_fixed p X) (fixedPart p A) y
  obtain ⟨r, x, hx⟩ := (endLocalIso_fixedPair hX hA).2 z
  refine ⟨x, (congrArg (pairEvaluation p ht hs (smul_fixed p X) (fixedPart p A)) hx).trans ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  exact pairEvaluation_eq_zero_of_mem p ht hs _ _ (pow_sub_mem_pairBalancing ht hs r z)

/-- Up to a power of `t`, a combination of balancing relations of the fixed points is the
restriction of one of `(X, A)`. -/
theorem exists_pairBalancing_lift {z : BorelTotal p (fixedPart p A)}
    (hz : z ∈ pairBalancing p ht hs (fixedPart p A)) :
    ∃ (r : ℕ), ∃ x ∈ pairBalancing p ht hs A, pairRestriction p A x =
      (classAction p (fixedPart p A) (cohomologyOf 2 t) ^ r) z := by
  have hL : ∀ x ∈ (pairBalancing p ht hs A).map (pairRestriction p A),
      classAction p (fixedPart p A) (cohomologyOf 2 t) x ∈
        (pairBalancing p ht hs A).map (pairRestriction p A) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, classAction_mem_pairBalancing ht hs hx, pairRestriction_classAction p A _ x⟩
  suffices h : pairBalancing p ht hs (fixedPart p A) ≤ powerPreimage
      (classAction p (fixedPart p A) (cohomologyOf 2 t)) _ hL by
    obtain ⟨r, x, hx, h'⟩ := h hz
    exact ⟨r, x, hx, h'⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, u, y, rfl⟩
  obtain ⟨r, x, hx⟩ := (endLocalIso_fixedPair hX hA).2 y
  refine ⟨r, _, sub_mem_pairBalancing ht hs u x, ?_⟩
  rw [map_sub, map_smul, map_sub, map_smul, pow_classAction, ← hx]
  exact congrArg (· - _) (pairRestriction_classAction p A (cohomologyOf a u) x)

/-- **The kernel of `Θ`** is spanned by the elements `u x - η(u) x`, `u ∈ H^*(BG; K)`. -/
theorem pairSpecialization_eq_zero_iff (x : BorelTotal p A) :
    pairSpecialization p ht hs A x = 0 ↔ x ∈ pairBalancing p ht hs A := by
  refine ⟨fun h ↦ ?_, pairSpecialization_eq_zero_of_mem p ht hs A⟩
  obtain ⟨r, x', hx', h₁⟩ := exists_pairBalancing_lift ht hs hX hA
    (mem_pairBalancing_of_pairEvaluation p ht hs (smul_fixed p X) (fixedPart p A) h)
  let T := classAction p A (cohomologyOf 2 t)
  have h₂ : pairRestriction p A ((T ^ r) x - x') = 0 := by
    rw [map_sub, h₁, map_end_pow (pairRestriction_classAction p A (cohomologyOf 2 t)), sub_self]
  obtain ⟨q, h₃⟩ := (endLocalIso_fixedPair hX hA).1 _ h₂
  have h₄ := pow_sub_mem_pairBalancing ht hs q ((T ^ r) x - x')
  rw [h₃, zero_sub, Submodule.neg_mem_iff] at h₄
  have h₅ : (T ^ r) x ∈ pairBalancing p ht hs A := (Submodule.sub_mem_iff_left _ hx').1 h₄
  exact (Submodule.sub_mem_iff_right _ h₅).1 (pow_sub_mem_pairBalancing ht hs r x)

/-- **The relative cohomology of the fixed points** (T. tom Dieck, *Transformation Groups*,
III.(4.15), `p ≠ 0`, for pairs): `Θ` induces an isomorphism from
`H_G^*(X, A; K) ⊗_{H^*(BG; K)} K_η` onto `H^*(X^G, A^G; K)`. -/
def fixedPairEquiv :
    (BorelTotal p A ⧸ pairBalancing p ht hs A) ≃ₗ[ZMod p] FixedTotal p A :=
  (Submodule.quotEquivOfEq _ _ (Submodule.ext fun x ↦
    (pairSpecialization_eq_zero_iff ht hs hX hA x).symm)).trans
      ((pairSpecialization p ht hs A).quotKerEquivOfSurjective
        (surjective_pairSpecialization ht hs hX hA))

/-- The isomorphism on the class of `x`. -/
theorem fixedPairEquiv_mk (x : BorelTotal p A) :
    fixedPairEquiv ht hs hX hA (Submodule.Quotient.mk x) = pairSpecialization p ht hs A x := rfl

end Fixed

end TopComb.CyclicPairs
