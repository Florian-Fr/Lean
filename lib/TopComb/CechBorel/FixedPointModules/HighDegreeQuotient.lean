module

public import TopComb.CechBorel.FixedPointModules.PeriodicQuotient
public import TopComb.CechBorel.FixedPointModules.QuaternionHighDegrees

/-!
# The extension of scalars of a quaternion group for an arbitrary action

Let `G` be a generalized quaternion group with centre `C`, let `(X, A)` be a pair of `G`-spaces, and
let `η : H*(BG; 𝔽₂) → 𝔽₂` be the homomorphism of algebras that has the value one on the class
`u` of degree four and vanishes in the degrees not divisible by four. Suppose that
`Hⁱ(X^C, A^C; 𝔽₂) = 0` for `i > N`. No condition on the action of `G/C` on `H*(X^C, A^C; 𝔽₂)` is
needed for the following two results.

* `TopComb.FixedPointModules.bijective_baseCup_central`: the product with `u` is a bijection
  `Hⁿ_G(X^C, A^C; 𝔽₂) → Hⁿ⁺⁴_G(X^C, A^C; 𝔽₂)` for `n > N`.
* `TopComb.FixedPointModules.exists_highDegreeEquiv`: for `m > N + 3` the part of
  `H*_G(X, A) ⊗_{H*(BG)} (𝔽₂)_η` in the residue class of `m` modulo four is isomorphic to the
  quotient of `Hᵐ_G(X^C, A^C; 𝔽₂)` by the subspace
  (`TopComb.FixedPointModules.offProducts`) that is spanned by the products `b x` with `b ∈ Hᵃ(BG)`,
  `a` not divisible by four, and `x ∈ Hᵐ⁻ᵃ_G(X^C, A^C)`.

This is a description of the left side of T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.(4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp)
open CyclicPairs RelativeDouble QuaternionAction

variable {G : Type} [Group G]

section Products

variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (B : SubMulAction G F)

/-- The span of the products `b x` of the classes `b ∈ Hᵃ(BG; 𝔽₂)`, `a` not divisible by four, with
the classes `x ∈ Hⁿ⁻ᵃ_G(F, B; 𝔽₂)`. -/
def offProducts (n : ℕ) : Submodule (ZMod 2) (PairCohomology.Group (ZMod 2) (borelPair B) n) :=
  Submodule.span (ZMod 2) {z | ∃ (a q : ℕ) (h : a + q = n)
    (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) a)
    (x : PairCohomology.Group (ZMod 2) (borelPair B) q), ¬ 4 ∣ a ∧ z = baseCup B h b x}

/-- The product with a class of degree four as a linear map. -/
def fourCup (u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4) (n : ℕ) :
    PairCohomology.Group (ZMod 2) (borelPair B) n →ₗ[ZMod 2]
      PairCohomology.Group (ZMod 2) (borelPair B) (n + 4) :=
  PairCohomology.cup (P := borelPair B) (add_comm 4 n)
    (cohomologyMap (TopCat.ofHom (borelBaseProj G F)) 4 u)

variable {B} (u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4)

/-- The product with a class of degree four commutes with the products with classes of `BG`. -/
theorem fourCup_baseCup {a q n : ℕ} (h : a + q = n)
    (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) a)
    (x : PairCohomology.Group (ZMod 2) (borelPair B) q) :
    fourCup B u n (baseCup B h b x) =
      baseCup B (show a + (q + 4) = n + 4 by omega) b (fourCup B u q x) := by
  refine DirectSum.of_injective (β := PairCohomology.Group (ZMod 2) (borelPair B)) (n + 4) ?_
  have h₁ := congrArg (fun T : Module.End (ZMod 2) (PairTotal (ZMod 2) B) ↦
    T (PairCohomology.of q x)) (commute_pairAction (ZMod 2) B (by decide : Even 4) u
      (cohomologyOf a b)).eq
  change pairAction (ZMod 2) B (cohomologyOf 4 u) (pairAction (ZMod 2) B (cohomologyOf a b) _) =
    pairAction (ZMod 2) B (cohomologyOf a b) (pairAction (ZMod 2) B (cohomologyOf 4 u) _) at h₁
  rw [pairAction_of_eq (ZMod 2) B h, pairAction_of_eq (ZMod 2) B (add_comm 4 n),
    pairAction_of_eq (ZMod 2) B (add_comm 4 q),
    pairAction_of_eq (ZMod 2) B (show a + (q + 4) = n + 4 by omega)] at h₁
  exact h₁

/-- The product with a product of classes of `BG`. -/
theorem fourCup_baseCup_mul {a q n : ℕ} (h : a + q = n)
    (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) a)
    (x : PairCohomology.Group (ZMod 2) (borelPair B) q) :
    fourCup B u n (baseCup B h b x) = baseCup B (show 4 + a + q = n + 4 by omega)
      (cohomologyCup rfl u b) x := by
  refine DirectSum.of_injective (β := PairCohomology.Group (ZMod 2) (borelPair B)) (n + 4) ?_
  have h₁ : pairAction (ZMod 2) B (cohomologyOf 4 u)
      (pairAction (ZMod 2) B (cohomologyOf a b) (PairCohomology.of q x)) =
        pairAction (ZMod 2) B (cohomologyOf (4 + a)
          (cohomologyCup rfl u b)) (PairCohomology.of q x) := by
    rw [pairAction_apply, pairAction_apply, pairAction_apply, smul_smul, ← map_mul]
    exact congrArg (fun c ↦ ambientBase (ZMod 2) B c • PairCohomology.of q x)
      (cohomologyOf_mul rfl u b)
  rw [pairAction_of_eq (ZMod 2) B h, pairAction_of_eq (ZMod 2) B (add_comm 4 n),
    pairAction_of_eq (ZMod 2) B (show 4 + a + q = n + 4 by omega)] at h₁
  exact h₁

/-- The product with a class of degree four preserves the spans of products. -/
theorem fourCup_mem_offProducts {n : ℕ} {y : PairCohomology.Group (ZMod 2) (borelPair B) n}
    (hy : y ∈ offProducts B n) : fourCup B u n y ∈ offProducts B (n + 4) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, q, h, b, x, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, q + 4, by omega, b, _, ha, fourCup_baseCup u h b x⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable {u} {N : ℕ} (hu : ∀ n, N < n → Function.Bijective (fourCup B u n))
  (ht : ∀ i, Function.Surjective fun b : CohomologyGroup (ZMod 2)
    (TopCat.of (classifyingSpace G)) i ↦ cohomologyCup (rfl : 4 + i = 4 + i) u b)

include hu ht in
/-- In high degrees every product of degree `n + 4` is divisible by `u`. -/
theorem offProducts_le_map {n : ℕ} (hn : N + 3 < n) :
    offProducts B (n + 4) ≤ (offProducts B n).map (fourCup B u n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, q, h, b, x, ha, rfl⟩
  by_cases h4 : a < 4
  · obtain ⟨q, rfl⟩ : ∃ r, q = r + 4 := ⟨q - 4, by omega⟩
    obtain ⟨x, rfl⟩ := (hu q (by omega)).2 x
    have hq : a + q = n := by omega
    exact ⟨_, Submodule.subset_span ⟨a, q, hq, b, x, ha, rfl⟩, fourCup_baseCup u hq b x⟩
  · obtain ⟨a, rfl⟩ : ∃ r, a = 4 + r := ⟨a - 4, by omega⟩
    obtain ⟨b, rfl⟩ := ht a b
    have hq : a + q = n := by omega
    exact ⟨_, Submodule.subset_span ⟨a, q, hq, b, x, by omega, rfl⟩, fourCup_baseCup_mul u hq b x⟩

include hu ht in
/-- In high degrees `u y` is a sum of products only if `y` is. -/
theorem mem_offProducts_of_fourCup {n : ℕ} (hn : N + 3 < n)
    {y : PairCohomology.Group (ZMod 2) (borelPair B) n}
    (hy : fourCup B u n y ∈ offProducts B (n + 4)) : y ∈ offProducts B n := by
  obtain ⟨z, hz, hzy⟩ := offProducts_le_map hu ht hn hy
  exact (hu n (by omega)).1 hzy ▸ hz

variable {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}

include ht in
/-- **The relations of the extension of scalars** are generated by the products with the classes of
degree not divisible by four and the elements `u y - y`. -/
theorem scalarRelations_eq_periodicRelations (h₁ : η (cohomologyOf 4 u) = 1)
    (h₀ : ∀ a, ¬ 4 ∣ a → ∀ b, η (cohomologyOf a b) = 0) :
    scalarRelations (pairAction (ZMod 2) B) η.toLinearMap =
      periodicRelations (V := PairCohomology.Group (ZMod 2) (borelPair B)) (fourCup B u)
        (offProducts B) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · have key : ∀ a (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) a) q
        (x : PairCohomology.Group (ZMod 2) (borelPair B) q),
        pairAction (ZMod 2) B (cohomologyOf a b) (PairCohomology.of q x) -
          η (cohomologyOf a b) • PairCohomology.of q x ∈
        periodicRelations (V := PairCohomology.Group (ZMod 2) (borelPair B)) (fourCup B u)
          (offProducts B) := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a ih =>
        intro b q x
        by_cases h4 : a < 4
        · by_cases ha : a = 0
          · subst ha
            obtain ⟨c, rfl⟩ := BorelDimension.exists_smul_unit (G := G) (k := ZMod 2) b
            have h₂ : (cohomologyOf 0
                (c • (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne) :
                  BaseRing (ZMod 2) G) = c • 1 :=
              (map_smul (cohomologyOf 0) c _).trans (congrArg (c • ·) cohomologyOf_one)
            rw [h₂, pairAction_apply, map_smul, map_smul, map_one, map_one, smul_assoc, one_smul,
              smul_eq_mul, mul_one, sub_self]
            exact Submodule.zero_mem _
          · have ha' : ¬ 4 ∣ a := by omega
            rw [h₀ a ha', zero_smul, sub_zero, pairAction_of_eq (ZMod 2) B rfl]
            exact Submodule.subset_span (.inl ⟨a + q, _,
              Submodule.subset_span ⟨a, q, rfl, b, x, ha', rfl⟩, rfl⟩)
        · obtain ⟨a, rfl⟩ : ∃ r, a = 4 + r := ⟨a - 4, by omega⟩
          obtain ⟨b, rfl⟩ := ht a b
          have h₂ : (cohomologyOf (4 + a) (cohomologyCup rfl u b) : BaseRing (ZMod 2) G) =
            cohomologyOf 4 u * cohomologyOf a b := (cohomologyOf_mul rfl u b).symm
          have h₃ : pairAction (ZMod 2) B (cohomologyOf 4 u * cohomologyOf a b)
              (PairCohomology.of q x) = PairCohomology.of (a + q + 4)
                (fourCup B u (a + q) (baseCup B rfl b x)) := by
            rw [pairAction_apply, map_mul, ← smul_smul, ← pairAction_apply, ← pairAction_apply,
              pairAction_of_eq (ZMod 2) B rfl b x]
            exact pairAction_of_eq (ZMod 2) B (add_comm 4 (a + q)) u _
          rw [h₂, h₃, map_mul, h₁, one_mul]
          have h₆ : PairCohomology.of (a + q + 4) (fourCup B u (a + q) (baseCup B rfl b x)) -
              PairCohomology.of (a + q) (baseCup B rfl b x) ∈
              periodicRelations (V := PairCohomology.Group (ZMod 2) (borelPair B)) (fourCup B u)
                (offProducts B) :=
            Submodule.subset_span (Or.inr ⟨a + q, baseCup B rfl b x, rfl⟩)
          have h₄ := Submodule.add_mem _ h₆ (ih a (by omega) b q x)
          rw [pairAction_of_eq (ZMod 2) B rfl b x] at h₄
          have h₅ := sub_add_sub_cancel
            (PairCohomology.of (a + q + 4) (fourCup B u (a + q) (baseCup B rfl b x)))
            (PairCohomology.of (a + q) (baseCup B rfl b x))
            (η (cohomologyOf a b) • PairCohomology.of q x)
          exact h₅ ▸ h₄
    rintro _ ⟨b, x, rfl⟩
    induction b using DirectSum.induction_on with
    | zero =>
      rw [pairAction_apply, map_zero, map_zero, zero_smul, zero_smul, sub_zero]
      exact Submodule.zero_mem _
    | add b b' hb hb' =>
      rw [pairAction_add, map_add, add_smul, add_sub_add_comm]
      exact Submodule.add_mem _ hb hb'
    | of a b =>
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero, smul_zero, sub_zero]; exact Submodule.zero_mem _
      | add x y hx hy =>
        rw [map_add, smul_add, add_sub_add_comm]
        exact Submodule.add_mem _ hx hy
      | of q x => exact key a b q x
  · rintro _ (⟨n, y, hy, rfl⟩ | ⟨n, y, rfl⟩)
    · induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, q, h, b, x, ha, rfl⟩ := hy
        have h₂ := sub_mem_scalarRelations (pairAction (ZMod 2) B) η.toLinearMap (cohomologyOf a b)
          (PairCohomology.of q x)
        have h₃ : η.toLinearMap (cohomologyOf a b) = 0 := h₀ a ha b
        rw [h₃, zero_smul, sub_zero, pairAction_of_eq (ZMod 2) B h] at h₂
        exact h₂
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · have h₂ := sub_mem_scalarRelations (pairAction (ZMod 2) B) η.toLinearMap (cohomologyOf 4 u)
        (PairCohomology.of n y)
      have h₃ : η.toLinearMap (cohomologyOf 4 u) = 1 := h₁
      rw [h₃, one_smul, pairAction_of_eq (ZMod 2) B (add_comm 4 n)] at h₂
      exact h₂

end Products

/-! ### Generalized quaternion groups -/

section Quaternion

variable [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))
  {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2} (hη : IsPeriodicCharacter η)

include e hη in
/-- The product with the class `u` of degree four with `η(u) = 1` is bijective on `H*(BG; 𝔽₂)`. -/
theorem bijective_cup_of_eq_one {u : DegreeFour G} (hu : η (cohomologyOf 4 u) = 1) (i : ℕ) :
    Function.Bijective fun b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) i ↦
      cohomologyCup (rfl : 4 + i = 4 + i) u b := by
  obtain ⟨t, h⟩ := exists_periodicRing e
  let v := Specialization.evaluation G h
  have h₁ : v.value 4 u = 1 := (evaluation_eq_quaternionEta e v 4 u).trans
    ((congrArg (fun f : BaseRing (ZMod 2) G →ₗ[ZMod 2] ZMod 2 ↦ f (cohomologyOf 4 u))
      (hη.toLinearMap_eq e)).symm.trans hu)
  have h₂ : u = t := sub_eq_zero.1 (v.eq_zero_of_value_eq_zero e (dvd_refl 4)
    (by rw [map_sub, h₁, v.period, sub_self]))
  exact h₂ ▸ h.periodic i

include hη in
/-- The class `u` with `η(u) = 1` has nonzero restriction to the centre. -/
theorem resCenter_ne_zero_of_eq_one {u : DegreeFour G} (hu : η (cohomologyOf 4 u) = 1) :
    cohomologyMap (TopCat.ofHom (centralHom e).classifyingSpaceMap) 4 u ≠ 0 := by
  intro h
  have h₁ : quaternionEta e (cohomologyOf 4 u) = 1 :=
    (congrArg (fun f : BaseRing (ZMod 2) G →ₗ[ZMod 2] ZMod 2 ↦ f (cohomologyOf 4 u))
      (hη.toLinearMap_eq e)).symm.trans hu
  refine zero_ne_one (α := ZMod 2) (Eq.trans ?_ h₁)
  refine Eq.symm ((centralEta_of (centralHom e) orderTwoT_ne orderTwoS_ne u).trans ?_)
  exact (congrArg _ h).trans (map_zero _)

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (A : SubMulAction G X)

include hη in
/-- **Periodicity on the fixed pair of the centre**, for every action: if
`Hⁱ(X^C, A^C; 𝔽₂) = 0` for `i > N` and `η(u) = 1`, the product with `u` is a bijection
`Hⁿ_G(X^C, A^C; 𝔽₂) → Hⁿ⁺⁴_G(X^C, A^C; 𝔽₂)` for `n > N`. -/
theorem bijective_baseCup_central {u : DegreeFour G} (hu : η (cohomologyOf 4 u) = 1) {N : ℕ}
    (hN : ∀ i, N < i → Subsingleton (PlainGroup (ZMod 2) (centralPart e A) i)) {n : ℕ}
    (hn : N < n) : Function.Bijective (baseCup (centralPart e A) (add_comm 4 n) u) :=
  highPeriodic_quaternion e (resCenter_ne_zero_of_eq_one e hη hu) (fixedSpace e X)
    (centralPart e A) (fun a x ↦ Subtype.ext (centralHom_smul e a x.1 x.2)) N hN n hn

variable [T2Space X] [ParacompactSpace X] {A}
  (hfin : Cech.Finitistic X) (hA : IsClosed (A : Set X))
  (hx : IsBorelTaut (Fp 2) (fixedSpace e X)) (ha : IsBorelTaut (Fp 2) (fixedSpace e A))

include hη hfin hA hx ha in
/-- **III.(4.34), the left side for an arbitrary action.** If `Hⁱ(X^C, A^C; 𝔽₂) = 0` for `i > N` and
`m > N + 3`, the part of `H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η` in the residue class of `m` modulo
four is isomorphic to the quotient of `Hᵐ_G(X^C, A^C; 𝔽₂)` by the span of the products with classes
of `BG` of degree not divisible by four. The class of `x ∈ Hᵐ_G(X, A; 𝔽₂)` corresponds to the class
of its restriction. -/
theorem exists_highDegreeEquiv {N : ℕ}
    (hN : ∀ i, N < i → Subsingleton (PlainGroup (ZMod 2) (centralPart e A) i)) {m : ℕ}
    (hm : N + 3 < m) :
    ∃ Φ : PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 (m : ZMod 4) ≃ₗ[ZMod 2]
        PairCohomology.Group (ZMod 2) (borelPair (centralPart e A)) m ⧸
          offProducts (centralPart e A) m,
      ∀ x : PairCohomology.Group (ZMod 2) (borelPair A) m,
        Φ ⟨_, mk_mem_residuePart m x⟩ = Submodule.Quotient.mk
          (PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (inducedPairMap
            (A := A) (B := centralPart e A) (Volovikov.subMulActionIncl (fixedSpace e X))
              fun _ h ↦ h) m x) := by
  obtain ⟨u, hu⟩ := hη.period
  have hb (n : ℕ) (hn : N < n) : Function.Bijective (fourCup (centralPart e A) u n) :=
    bijective_baseCup_central e hη A hu hN hn
  have ht (i : ℕ) := (bijective_cup_of_eq_one e hη hu i).2
  let Ψ := residuePartEquiv (N := N + 3) (by omega)
    (fun _ _ h ↦ fourCup_mem_offProducts u h)
    (fun _ hn _ h ↦ mem_offProducts_of_fourCup hb ht hn h)
    (scalarRelations_eq_periodicRelations (B := centralPart e A) ht hu hη.off)
    (fun n hn ↦ (hb n (by omega)).2) hm
  have hr := bijective_restrictCentral e (η := η.toLinearMap) (u := u) hu hfin hA hx ha
  let r := PairSpecialized.map (ZMod 2) (η := η.toLinearMap) (A := A) (B := centralPart e A)
    (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h
  let R := (LinearEquiv.ofBijective r hr).submoduleMap
    (PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 (m : ZMod 4))
  let E := LinearEquiv.ofEq _ _ (restrictCentral_part e hη hfin hA hx ha (m : ZMod 4))
  refine ⟨(R.trans E).trans Ψ.symm, fun x ↦ ?_⟩
  refine (LinearEquiv.symm_apply_eq Ψ).2 (Subtype.ext ?_)
  refine Eq.trans ?_ (residuePartEquiv_mk _ _ _ _ _ hm _).symm
  refine (PairSpecialized.map_mk (ZMod 2) _ _ (PairCohomology.of m x)).trans ?_
  exact congrArg Submodule.Quotient.mk (PairCohomology.map_of (inducedPairMap _ _) m x)

end Quaternion

end TopComb.FixedPointModules
