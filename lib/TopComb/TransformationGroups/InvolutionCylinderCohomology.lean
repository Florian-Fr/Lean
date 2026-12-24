module

public import TopComb.Cech.ClosedUnionPair
public import TopComb.Cech.DiskProduct
public import TopComb.Cech.FloydPGroup
public import TopComb.Cech.QuotientVanishing

/-!
# Fixed points of `p`-groups on spaces that look like a cylinder

Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338), the statements on
cohomology. Let `A`, `B` be disjoint closed sets of a paracompact Hausdorff space `X`; the example
is `X = S × I` with the two ends.

* `Cech.bijective_cohomologyRestriction_of_subsingleton`: if `Ȟ*(X, A; M) = 0`, the restriction
  `Ȟⁱ(X; M) → Ȟⁱ(A; M)` is bijective.
* `Cech.cohomologyUnionEquiv`: if `Ȟ*(X, B; M) = 0`, then `Ȟⁱ(A; M) ≅ Ȟⁱ⁺¹(X, A ∪ B; M)`, from the
  triple `(X, A ∪ B, B)` and excision; and `Ȟ⁰(X, A ∪ B; M) = 0`.
* `Cech.cylinder_cohomology_equiv`: so the groups of `X`, `A`, `B`, `(X, A)`, `(X, B)` and
  `(X, A ∪ B)` are determined by those of `A`.
* `Cech.subsingleton_cohomology_fixedPoints_of_isPGroup`: for a finite `p`-group `G` acting on a
  finitistic space `X` and a closed invariant set `A`, `Ȟ*(X, A; M) = 0` implies
  `Ȟ*(X^G, A^G; M) = 0` (Bredon, Theorem III.7.9 (p. 144), by induction on the order).
* `Cech.fixedPoints_cylinder`: if `Ȟ*(X, A; ℤ_p) = 0 = Ȟ*(X, B; ℤ_p)` and `A` is a mod `p`
  cohomology `n`-sphere, then `X^G` is empty or `A^G` is a mod `p` cohomology `k`-sphere with
  `k ≤ n`, and `Ȟ*(X^G, A^G; ℤ_p) = 0 = Ȟ*(X^G, B^G; ℤ_p)`.

The action is only assumed continuous.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction Pointwise
open scoped unitInterval

universe u v w

namespace TopComb.Cech

section Pair

variable {X : Type u} [TopologicalSpace X] [T2Space X] {A B : Set X} {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Restriction to a subspace with vanishing relative cohomology**: if `Ȟⁱ(X, A; M) = 0` for all
`i`, then `Ȟⁱ(X; M) → Ȟⁱ(A; M)` is bijective. -/
theorem bijective_cohomologyRestriction_of_subsingleton (hA : IsClosed A)
    (h : ∀ i, Subsingleton (cohomology PUnit.{1} X A M i)) (i : ℕ) :
    Function.Bijective (cohomologyRestriction A M i).hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_closedPair₁ A M i hA x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (exact_closedPair₂ A M i hA y).1 (Subsingleton.elim _ _)

omit [TopologicalSpace X] [T2Space X] in
theorem union_range_subtypeVal (A B : Set X) : B ∪ range (Subtype.val : A → X) = A ∪ B := by
  rw [Subtype.range_coe, union_comm]

variable [ParacompactSpace X]

/-- **The connecting map from one end**: `Ȟⁱ(A; M) → Ȟⁱ⁺¹(X, A ∪ B; M)` for disjoint closed sets,
from the triple `(X, A ∪ B, B)` and excision. -/
def endConnecting (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (i : ℕ) :
    cohomology PUnit.{1} A ∅ M i →ₗ[R] cohomology PUnit.{1} X (A ∪ B) M (i + 1) :=
  closedUnionConnecting hA.isClosedEmbedding_subtypeVal hB (union_range_subtypeVal A B)
    (Subtype.preimage_coe_eq_empty.2 hAB.inter_eq) M i

theorem bijective_endConnecting (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (h : ∀ i, Subsingleton (cohomology PUnit.{1} X B M i)) (i : ℕ) :
    Function.Bijective (endConnecting M hA hB hAB i) := by
  have hD : (Subtype.val : A → X) ⁻¹' B = ∅ := Subtype.preimage_coe_eq_empty.2 hAB.inter_eq
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_closedUnion₂ hA.isClosedEmbedding_subtypeVal hB
      (union_range_subtypeVal A B) hD M i x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (exact_closedUnion₃ hA.isClosedEmbedding_subtypeVal hB
      (union_range_subtypeVal A B) hD M i y).1 (Subsingleton.elim _ _)

/-- **The cohomology relative to both ends**: if `Ȟⁱ(X, B; M) = 0` for all `i`, then
`Ȟⁱ(A; M) ≅ Ȟⁱ⁺¹(X, A ∪ B; M)`. -/
def cohomologyUnionEquiv (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (h : ∀ i, Subsingleton (cohomology PUnit.{1} X B M i)) (i : ℕ) :
    cohomology PUnit.{1} A ∅ M i ≃ₗ[R] cohomology PUnit.{1} X (A ∪ B) M (i + 1) :=
  LinearEquiv.ofBijective _ (bijective_endConnecting M hA hB hAB h i)

omit [T2Space X] [ParacompactSpace X] in
theorem subsingleton_cohomology_union_zero (h : Subsingleton (cohomology PUnit.{1} X B M 0)) :
    Subsingleton (cohomology PUnit.{1} X (A ∪ B) M 0) :=
  (injective_cohomologyMapOfSubset_zero .rel (subset_union_right : B ⊆ A ∪ B) M).subsingleton

/-- **Spaces that look like a cylinder have the same cohomology if their ends do.** Let `A`, `B` be
disjoint closed sets of `X` with `Ȟ*(X, A; M) = 0 = Ȟ*(X, B; M)`, and `A'`, `B'`, `X'` likewise. If
`Ȟⁱ(A; M) ≅ Ȟⁱ(A'; M)` for all `i`, then in every degree the groups of `X`, `A`, `B`, `(X, A)`,
`(X, B)` and `(X, A ∪ B)` are isomorphic to those of `X'`, `A'`, `B'`, `(X', A')`, `(X', B')` and
`(X', A' ∪ B')` (Bredon, *Introduction to Compact Transformation Groups*, p. 338). -/
theorem cylinder_cohomology_equiv (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (h₀ : ∀ i, Subsingleton (cohomology PUnit.{1} X A M i))
    (h₁ : ∀ i, Subsingleton (cohomology PUnit.{1} X B M i))
    {X' : Type u} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {A' B' : Set X'}
    (hA' : IsClosed A') (hB' : IsClosed B') (hAB' : Disjoint A' B')
    (h₀' : ∀ i, Subsingleton (cohomology PUnit.{1} X' A' M i))
    (h₁' : ∀ i, Subsingleton (cohomology PUnit.{1} X' B' M i))
    (e : ∀ i, Nonempty (cohomology PUnit.{1} A ∅ M i ≃ₗ[R] cohomology PUnit.{1} A' ∅ M i))
    (i : ℕ) :
    Nonempty (cohomology PUnit.{1} X ∅ M i ≃ₗ[R] cohomology PUnit.{1} X' ∅ M i) ∧
    Nonempty (cohomology PUnit.{1} A ∅ M i ≃ₗ[R] cohomology PUnit.{1} A' ∅ M i) ∧
    Nonempty (cohomology PUnit.{1} B ∅ M i ≃ₗ[R] cohomology PUnit.{1} B' ∅ M i) ∧
    Nonempty (cohomology PUnit.{1} X A M i ≃ₗ[R] cohomology PUnit.{1} X' A' M i) ∧
    Nonempty (cohomology PUnit.{1} X B M i ≃ₗ[R] cohomology PUnit.{1} X' B' M i) ∧
    Nonempty (cohomology PUnit.{1} X (A ∪ B) M i ≃ₗ[R]
      cohomology PUnit.{1} X' (A' ∪ B') M i) := by
  obtain ⟨ei⟩ := e i
  let rA := LinearEquiv.ofBijective _ (bijective_cohomologyRestriction_of_subsingleton M hA h₀ i)
  let rB := LinearEquiv.ofBijective _ (bijective_cohomologyRestriction_of_subsingleton M hB h₁ i)
  let rA' :=
    LinearEquiv.ofBijective _ (bijective_cohomologyRestriction_of_subsingleton M hA' h₀' i)
  let rB' :=
    LinearEquiv.ofBijective _ (bijective_cohomologyRestriction_of_subsingleton M hB' h₁' i)
  let eX := (rA.trans ei).trans rA'.symm
  refine ⟨⟨eX⟩, ⟨ei⟩, ⟨(rB.symm.trans eX).trans rB'⟩, ⟨0⟩, ⟨0⟩, ?_⟩
  cases i with
  | zero =>
    have := subsingleton_cohomology_union_zero (A := A) M (h₁ 0)
    have := subsingleton_cohomology_union_zero (A := A') M (h₁' 0)
    exact ⟨0⟩
  | succ i =>
    obtain ⟨ej⟩ := e i
    exact ⟨((cohomologyUnionEquiv M hA hB hAB h₁ i).symm.trans ej).trans
      (cohomologyUnionEquiv M hA' hB' hAB' h₁' i)⟩

end Pair

/-- **Mod `p` cohomology spheres of the same dimension have isomorphic cohomology groups**, being
finite-dimensional of the same ranks. -/
theorem IsModCohomologySphere.nonempty_linearEquiv {p : ℕ} [Fact p.Prime] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} (hX : IsModCohomologySphere p X k)
    (hY : IsModCohomologySphere p Y k) (i : ℕ) :
    Nonempty (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i ≃ₗ[ZMod p]
      cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have := finiteDimensional_of_rankENat_lt_top ((hX i).trans_lt (ENat.natCast_lt_top _))
  have := finiteDimensional_of_rankENat_lt_top ((hY i).trans_lt (ENat.natCast_lt_top _))
  have h := (hX i).trans (hY i).symm
  rw [rankENat_eq_finrank, rankENat_eq_finrank, Nat.cast_inj] at h
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h

section Model

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R)

/-- **The cylinder relative to a level**: `Ȟⁱ(Y × I, Y × {s}; M) = 0`. -/
theorem subsingleton_cohomology_prod_unitInterval (s : I) (i : ℕ) :
    Subsingleton (cohomology PUnit.{1} (Y × I) {z | z.2 = s} M i) := by
  let r : C(Y × I, Y × I) := ⟨fun z => (z.1, s), by fun_prop⟩
  have hI (t x : I) : (1 - t : ℝ) * x + t * s ∈ Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 x.2 s.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  let H : (ContinuousMap.id (Y × I)).Homotopy r :=
    { toFun := fun q => (q.2.1, ⟨(1 - q.1 : ℝ) * q.2.2 + q.1 * s, hI q.1 q.2.2⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Prod.ext rfl (Subtype.ext (by simp))
      map_one_left := fun z => Prod.ext rfl (Subtype.ext (by simp [r])) }
  refine subsingleton_cohomology_of_homotopy H (fun _ => rfl) (fun t z hz => Subtype.ext ?_)
    .rel M i
  change (1 - t : ℝ) * z.2 + t * s = s
  rw [show z.2 = s from hz]
  ring

omit [T2Space Y] [ParacompactSpace Y] in
/-- A level of the cylinder is homeomorphic to its base. -/
def levelHomeomorph (Y : Type u) [TopologicalSpace Y] (s : I) : Y ≃ₜ {z : Y × I | z.2 = s} where
  toFun y := ⟨(y, s), rfl⟩
  invFun z := z.1.1
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl z.2.symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Model

section Fixed

variable {p : ℕ} [Fact p.Prime]

theorem subsingleton_cohomology_fixedPoints_of_card (m : ℕ) :
    ∀ {G : Type v} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
      [ContinuousConstSMul G X] (M : ModuleCat.{u} (ZMod p)), Finitistic X → ∀ {A : Set X},
      IsClosed A → (∀ g : G, g • A ⊆ A) → ∀ {N : ℕ},
      (∀ i, N ≤ i → Subsingleton (cohomology PUnit.{1} X A M i)) → ∀ i, N ≤ i →
      Subsingleton (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M i) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG X _ _ _ _ _ M hX A hAc hA N h i hi
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact subsingleton_cohomology_of_homeomorph (fixedPointsHomeomorphOfSubsingleton G X).symm rfl
      (h i hi)
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hG
    have : Fact (Nat.card H).Prime := hHp ▸ inferInstance
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card (p := Nat.card H) rfl).exists_generator
    have hA₁ : ∀ q : G ⧸ H, q • (Subtype.val ⁻¹' A : Set (fixedPoints H X)) ⊆
        Subtype.val ⁻¹' A := fun q => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hA g ⟨x.1, hx, rfl⟩
    refine subsingleton_cohomology_of_homeomorph (fixedPointsQuotientHomeomorph X H) rfl
      (ih _ (hm ▸ card_quotient_lt_of_card_eq_prime H hHp) rfl (hG.to_quotient H) M hX.fixedPoints
        (hAc.preimage continuous_subtype_val) hA₁ (fun j hj => ?_) i hi)
    exact subsingleton_fixedPointsCohomology_of_finitistic (G := H) (fun h => hA h) M hHp hh₀ hX
      hAc h hj

/-- **Vanishing cohomology passes to the fixed points of `p`-groups** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem III.7.9 (p. 144), for `p`-groups): if a finite `p`-group `G`
acts on a paracompact Hausdorff finitistic space `X`, `A ⊆ X` is closed and invariant and
`Ȟⁱ(X, A; M) = 0` for all `i ≥ N`, then `Ȟⁱ(X^G, A^G; M) = 0` for all `i ≥ N`. -/
theorem subsingleton_cohomology_fixedPoints_of_isPGroup {G : Type v} [Group G] [Finite G]
    (hG : IsPGroup p G) {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (M : ModuleCat.{u} (ZMod p)) (hX : Finitistic X)
    {A : Set X} (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) {N : ℕ}
    (h : ∀ i, N ≤ i → Subsingleton (cohomology PUnit.{1} X A M i)) (i : ℕ) (hi : N ≤ i) :
    Subsingleton (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M i) :=
  subsingleton_cohomology_fixedPoints_of_card _ rfl hG M hX hAc hA h i hi

/-- **The fixed points of a `p`-group on a space that looks like a cylinder over a sphere** (Bredon,
*Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338), the first statements, for
continuous actions of finite `p`-groups). Let `G` act on a paracompact Hausdorff finitistic space
`X`, and let `A`, `B` be closed invariant sets with `Ȟ*(X, A; ℤ_p) = 0 = Ȟ*(X, B; ℤ_p)`, `A` a mod
`p` cohomology `n`-sphere. Then `X^G` is empty, or `A^G` is a mod `p` cohomology `k`-sphere for some
`k ≤ n` and `Ȟ*(X^G, A^G; ℤ_p) = 0 = Ȟ*(X^G, B^G; ℤ_p)`. -/
theorem fixedPoints_cylinder {G : Type v} [Group G] [Finite G] (hG : IsPGroup p G) {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAi : ∀ g : G, g • A ⊆ A) (hBi : ∀ g : G, g • B ⊆ B)
    (h₀ : ∀ i, Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i))
    (h₁ : ∀ i, Subsingleton (cohomology PUnit.{1} X B (Smith.fieldCoeff.{0, u} (ZMod p)) i))
    {n : ℕ} (hS : IsModCohomologySphere p A n) :
    IsEmpty (fixedPoints G X) ∨ ∃ k ≤ n,
      IsModCohomologySphere p (Subtype.val ⁻¹' A : Set (fixedPoints G X)) k ∧
      (∀ i, Subsingleton (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod p)) i)) ∧
      ∀ i, Subsingleton (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' B)
        (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have hF₀ := subsingleton_cohomology_fixedPoints_of_isPGroup hG _ hX hA hAi (N := 0)
    fun i _ => h₀ i
  have hF₁ := subsingleton_cohomology_fixedPoints_of_isPGroup hG _ hX hB hBi (N := 0)
    fun i _ => h₁ i
  let S : SubMulAction G X := ⟨A, fun g x hx => hAi g ⟨x, hx, rfl⟩⟩
  have : ParacompactSpace S := hA.isClosedEmbedding_subtypeVal.paracompactSpace
  have : ContinuousConstSMul G S :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let e : fixedPoints G S ≃ₜ (Subtype.val ⁻¹' A : Set (fixedPoints G X)) :=
    { toFun := fun x => ⟨⟨x.1.1, fun g => congrArg Subtype.val (x.2 g)⟩, x.1.2⟩
      invFun := fun x => ⟨⟨x.1.1, x.2⟩, fun g => Subtype.ext (x.1.2 g)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rcases fixed_isModCohomologySphere (X := S) hG (hX.subtype_of_isClosed hA) hS with
    ⟨hE, -⟩ | ⟨k, hk, hSk, -⟩
  · refine Or.inl (not_nonempty_iff.1 fun hne => ?_)
    have hA0 : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hE.false (e.symm ⟨x, hx⟩)
    have h1 := one_le_rankENat_cohomology_zero p (X := fixedPoints G X)
    have : Subsingleton (cohomology PUnit.{1} (fixedPoints G X) ∅
        (Smith.fieldCoeff.{0, u} (ZMod p)) 0) := by
      rw [← hA0]
      exact hF₀ 0 le_rfl
    rw [rankENat_eq_zero] at h1
    exact absurd h1 (by simp)
  · exact Or.inr ⟨k, hk, hSk.of_homeomorph e, fun i => hF₀ i i.zero_le, fun i => hF₁ i i.zero_le⟩

end Fixed

end TopComb.Cech
