module

public import TopComb.StiefelWhitney.RepresentationBundle
public import TopComb.WreathSquare.SylowRestriction
public import TopComb.Cohomology.BorelVectorBundle

/-!
# Stiefel–Whitney classes of representations in the cohomology of a group

Let `BG = classifyingSpace G` be the orbit space of the contractible free `G`-space
`EG = universalGSpace G`. An orthogonal representation `ρ` of `G` on a real vector space `U ≠ 0`
gives the bundle `EG ×_G U` over `BG`, and so classes `w_i(ρ) ∈ Hⁱ(BG; 𝔽₂)`.

* `GroupCohomologyTwo.repClass ρ i`: the classes `w_i(ρ)`;
* `GroupCohomologyTwo.groupRes_repClass`: the restriction along `φ` sends `w_i(ρ)` to `w_i(ρ ∘ φ)`,
  and `GroupCohomologyTwo.repClass_congr`: isometric representations have the same classes;
* `GroupCohomologyTwo.freeModelEquiv_repClass`: for a contractible space `X` with a covering space
  action of `G` the classes `w_i(ρ)` correspond to the classes of `X ×_G U` over `X/G`;
* `GroupCohomologyTwo.repClass_eq_zero_of_fixed`: vanishing in the presence of invariant vectors;
* `GroupCohomologyTwo.groupResRing φ` and `GroupCohomologyTwo.freeModelRingEquiv hq`: the
  restriction and the comparison with contractible free spaces as maps of cohomology rings.
-/

@[expose] public section

noncomputable section

open Module MulAction TauCeti AlgebraicTopology
open TopComb.Height
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb.GroupCohomologyTwo

variable {G K U U' : Type} [Group G] [Group K]

/-! ### The cohomology rings -/

/-- **The restriction** `H*(BG; 𝔽₂) → H*(BK; 𝔽₂)` along a homomorphism `φ : K → G`, a homomorphism
of rings. -/
def groupResRing (φ : K →* G) : HRing (classifyingSpace G) →ₐ[F] HRing (classifyingSpace K) :=
  cohomologyRingMap (K := F) (TopCat.ofHom φ.classifyingSpaceMap)

theorem groupResRing_eq (φ : K →* G) (z : HRing (classifyingSpace G)) :
    groupResRing φ z = pullRing φ.classifyingSpaceMap z := rfl

@[simp] theorem groupResRing_apply (φ : K →* G) (z : HRing (classifyingSpace G)) (n : ℕ) :
    groupResRing φ z n = groupRes φ n (z n) :=
  pullRing_apply _ z n

@[simp] theorem groupResRing_cls (φ : K →* G) (n : ℕ) (x : H (classifyingSpace G) n) :
    groupResRing φ (cls n x) = cls n (groupRes φ n x) :=
  pullRing_cls _ n x

theorem groupResRing_comp {L : Type} [Group L] (φ : K →* G) (ψ : L →* K)
    (z : HRing (classifyingSpace G)) :
    groupResRing (φ.comp ψ) z = groupResRing ψ (groupResRing φ z) :=
  DFinsupp.ext fun n ↦ by simp [groupRes_comp]

theorem groupResRing_eq_of_conj {φ ψ : K →* G} (a : G) (h : ∀ k, ψ k = a * φ k * a⁻¹) :
    groupResRing ψ = groupResRing φ :=
  AlgHom.ext fun z ↦ DFinsupp.ext fun n ↦ by
    rw [groupResRing_apply, groupResRing_apply, groupRes_eq_of_conj a h]

/-- A map that induces isomorphisms in all degrees induces an isomorphism of cohomology rings. -/
theorem bijective_pullRing {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (h : ∀ n, Function.Bijective (pull f R n)) : Function.Bijective (pullRing f) := by
  refine ⟨fun x y hxy ↦ DFinsupp.ext fun n ↦ (h n).1 ?_, fun y ↦ ?_⟩
  · rw [← pullRing_apply, hxy, pullRing_apply]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of n y =>
      obtain ⟨x, rfl⟩ := (h n).2 y
      exact ⟨cls n x, pullRing_cls f n x⟩
    | add y y' hy hy' =>
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := hy'
      exact ⟨x + x', map_add _ _ _⟩

section Model

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] {q : X → B}

/-- **Contractible free spaces compute the cohomology ring of a group**: the isomorphism
`H*(BG; 𝔽₂) ≅ H*(X/G; 𝔽₂)` of rings for a contractible space `X` with a covering space action of
`G`. -/
def freeModelRingEquiv [ContractibleSpace X] (hq : IsQuotientCoveringMap q G) :
    HRing (classifyingSpace G) ≃ₐ[F] HRing B :=
  have := hq.toContinuousConstSMul
  (AlgEquiv.ofBijective (cohomologyRingMap (K := F) (TopCat.ofHom (borelBaseProj G X)))
      (bijective_pullRing (borelBaseProj G X) bijective_pull_borelBaseProj)).trans
    (AlgEquiv.ofBijective (cohomologyRingMap (K := F) (TopCat.ofHom (borelQuotientProj hq)))
      (bijective_pullRing (borelQuotientProj hq)
        (bijective_borelCohomology_of_quotientCovering hq F))).symm

theorem pullRing_borelQuotientProj_freeModelRingEquiv [ContractibleSpace X]
    (hq : IsQuotientCoveringMap q G) (z : HRing (classifyingSpace G)) :
    pullRing (borelQuotientProj hq) (freeModelRingEquiv hq z) = pullRing (borelBaseProj G X) z :=
  have := hq.toContinuousConstSMul
  (AlgEquiv.ofBijective (cohomologyRingMap (K := F) (TopCat.ofHom (borelQuotientProj hq)))
    (bijective_pullRing (borelQuotientProj hq)
      (bijective_borelCohomology_of_quotientCovering hq F))).apply_symm_apply _

@[simp] theorem freeModelRingEquiv_apply [ContractibleSpace X] (hq : IsQuotientCoveringMap q G)
    (z : HRing (classifyingSpace G)) (n : ℕ) :
    freeModelRingEquiv hq z n = freeModelEquiv hq n (z n) := by
  refine (bijective_borelCohomology_of_quotientCovering hq F n).injective ?_
  change pull (borelQuotientProj hq) R n _ = pull (borelQuotientProj hq) R n _
  rw [pull_borelQuotientProj_freeModelEquiv, ← pullRing_apply,
    pullRing_borelQuotientProj_freeModelRingEquiv, pullRing_apply]

@[simp] theorem freeModelRingEquiv_cls [ContractibleSpace X] (hq : IsQuotientCoveringMap q G)
    (n : ℕ) (x : H (classifyingSpace G) n) :
    freeModelRingEquiv hq (cls n x) = cls n (freeModelEquiv hq n x) :=
  DFinsupp.ext fun i ↦ by
    rw [freeModelRingEquiv_apply]
    by_cases h : i = n
    · subst h
      rw [cls_apply_same, cls_apply_same]
    · rw [cls_apply_ne h, cls_apply_ne h, map_zero]

/-- **Naturality** of the isomorphisms `freeModelRingEquiv`. -/
theorem pullRing_freeModelRingEquiv {X' B' : Type} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction K X'] {q' : X' → B'} [ContractibleSpace X] [ContractibleSpace X']
    (hq : IsQuotientCoveringMap q G) (hq' : IsQuotientCoveringMap q' K) (φ : K →* G)
    (f : C(X', X)) (hf : ∀ (k : K) (x : X'), f (k • x) = φ k • f x) (g : C(B', B))
    (hg : ∀ x, g (q' x) = q (f x)) (z : HRing (classifyingSpace G)) :
    pullRing g (freeModelRingEquiv hq z) = freeModelRingEquiv hq' (groupResRing φ z) :=
  DFinsupp.ext fun n ↦ by
    rw [pullRing_apply, freeModelRingEquiv_apply, freeModelRingEquiv_apply, groupResRing_apply,
      pull_freeModelEquiv hq hq' φ f hf g hg]

end Model

/-! ### The classes of a representation -/

variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [Nontrivial U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U'] [Nontrivial U']

/-- The projection `EG → BG`. -/
def universalProj (G : Type) [Group G] : C(universalGSpace G, classifyingSpace G) :=
  ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩

theorem isQuotientCoveringMap_universalProj (G : Type) [Group G] :
    IsQuotientCoveringMap (universalProj G) G := isQuotientCoveringMap_classifyingSpaceProj G

/-- **The Stiefel–Whitney classes** `w_i(ρ) ∈ Hⁱ(BG; 𝔽₂)` of an orthogonal representation `ρ` of
the group `G`: the classes of the bundle `EG ×_G U` over `BG`. -/
def repClass (ρ : G →* (U ≃ₗᵢ[ℝ] U)) (i : ℕ) : H (classifyingSpace G) i :=
  RepresentationBundle.sw ρ (isQuotientCoveringMap_universalProj G) i

variable (ρ : G →* (U ≃ₗᵢ[ℝ] U)) (ρ' : K →* (U' ≃ₗᵢ[ℝ] U'))

@[simp] theorem repClass_zero : repClass ρ 0 = one _ := rfl

theorem repClass_eq_zero {i : ℕ} (hi : finrank ℝ U < i) : repClass ρ i = 0 :=
  RepresentationBundle.sw_eq_zero _ _ hi

/-- **Invariant vectors.** If `ρ` fixes the vectors of a subspace of dimension `k + 1`, then
`w_i(ρ) = 0` for `i ≥ dim U - k`. -/
theorem repClass_eq_zero_of_fixed {k : ℕ} (L : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] U)
    (hL : ∀ g v, ρ g (L v) = L v) {i : ℕ} (hi : finrank ℝ U ≤ i + k) : repClass ρ i = 0 :=
  RepresentationBundle.sw_eq_zero_of_fixed _ _ L hL hi

/-- **Invariant vectors.** If `ρ` fixes `k + 1` linearly independent vectors, then `w_i(ρ) = 0` for
`i ≥ dim U - k`. -/
theorem repClass_eq_zero_of_linearIndependent {k : ℕ} {v : Fin (k + 1) → U}
    (hv : LinearIndependent ℝ v) (hρ : ∀ g j, ρ g (v j) = v j) {i : ℕ}
    (hi : finrank ℝ U ≤ i + k) : repClass ρ i = 0 := by
  have hS : finrank ℝ (Submodule.span ℝ (Set.range v)) = k + 1 := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  let e := ((stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range v))).reindex
    (finCongr hS)).repr.symm
  refine repClass_eq_zero_of_fixed ρ
    ((Submodule.subtypeₗᵢ (Submodule.span ℝ (Set.range v))).comp e.toLinearIsometry)
    (fun g w ↦ ?_) hi
  have h : ∀ x ∈ Submodule.span ℝ (Set.range v), ρ g x = x := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hρ g j
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  exact h _ (e w).2

/-- **Naturality.** Let `φ : K → G` be a homomorphism and `A : U' → U` an isometry of
representations of `K`. Then the restriction along `φ` sends `w_i(ρ)` to `w_i(ρ')`. -/
theorem groupRes_repClass_of_isometry (φ : K →* G) (A : U' ≃ₗᵢ[ℝ] U)
    (hA : ∀ k u, A (ρ' k u) = ρ (φ k) (A u)) (i : ℕ) :
    groupRes φ i (repClass ρ i) = repClass ρ' i :=
  RepresentationBundle.pull_sw _ _ _ _ φ φ.universalGSpaceMap
    (fun k x ↦ φ.universalGSpaceMap_smul k x) A hA _
    (fun x ↦ φ.classifyingSpaceMap_proj x) i

/-- The restriction along `φ` sends `w_i(ρ)` to `w_i(ρ ∘ φ)`. -/
theorem groupRes_repClass (φ : K →* G) (i : ℕ) :
    groupRes φ i (repClass ρ i) = repClass (ρ.comp φ) i :=
  groupRes_repClass_of_isometry ρ (ρ.comp φ) φ (.refl ℝ U) (fun _ _ ↦ rfl) i

/-- Isometric representations have the same classes. -/
theorem repClass_congr (ρ' : G →* (U' ≃ₗᵢ[ℝ] U')) (A : U' ≃ₗᵢ[ℝ] U)
    (hA : ∀ g u, A (ρ' g u) = ρ g (A u)) (i : ℕ) : repClass ρ i = repClass ρ' i := by
  rw [← groupRes_repClass_of_isometry ρ ρ' (.id G) A hA, groupRes_id]

/-- **Contractible free spaces compute the classes of a representation**: for a contractible space
`X` with a covering space action of `G` the class `w_i(ρ)` corresponds to the class of the bundle
`X ×_G U` over `X/G`. -/
theorem freeModelEquiv_repClass {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G X] {q : C(X, B)} [ContractibleSpace X] (hq : IsQuotientCoveringMap q G) (i : ℕ) :
    freeModelEquiv hq i (repClass ρ i) = RepresentationBundle.sw ρ hq i := by
  have := hq.toContinuousConstSMul
  refine (bijective_borelCohomology_of_quotientCovering hq F i).injective ?_
  change pull (borelQuotientProj hq) R i _ = pull (borelQuotientProj hq) R i _
  rw [pull_borelQuotientProj_freeModelEquiv]
  let p : C(universalGSpace G × X, borelSpace G X) :=
    ⟨fun p ↦ borelMk G p.1 p.2, (isQuotientCoveringMap_borelMk G X).continuous⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_borelMk G X
  exact (RepresentationBundle.pull_sw ρ ρ _ hp (.id G) .fst (fun _ _ ↦ rfl) (.refl ℝ U)
    (fun _ _ ↦ rfl) _ (fun z ↦ borelBaseProj_mk z.1 z.2) i).trans
      (RepresentationBundle.pull_sw ρ ρ hq hp (.id G) .snd (fun _ _ ↦ rfl) (.refl ℝ U)
        (fun _ _ ↦ rfl) (borelQuotientProj hq) (fun _ ↦ rfl) i).symm

end TopComb.GroupCohomologyTwo
