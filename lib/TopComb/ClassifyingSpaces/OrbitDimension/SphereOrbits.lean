module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CirclePeriodicity
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitTriples
public import TopComb.ClassifyingSpaces.OrbitDimension.SphereRanks

/-!
# The cohomology of `S^q ×_{S¹} X`

Let `S^q = S(ℂᵈ)`, `q = 2 d - 1`, with the action of `S¹` by scalars, let `X` be a circle space with
an invariant subset `A` and let `K` be a field. The space `S^q ×_{S¹} X` has the homotopy type of
`(ES¹ × X) ×_{S¹} S^q`, so that the dimensions of `H^*(S^q ×_{S¹} X, S^q ×_{S¹} A; K)` can be
compared with those of `H^*(X, A; K)` and of the Borel cohomology `H^*_{S¹}(X, A; K)`. This gives
the general form of (6.2)–(6.5) in T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.6, p. 219, for the circle: let `F ⊆ X` be an invariant subset such that the multiplication by
`t` on `H^*_{S¹}(F, F ∩ A; K)` is injective.

* `TopComb.OrbitDimension.rankENat_balanced_split`: (6.2),
  `dim Hᵐ(S^q ×_{S¹} (X, A)) = dim Hᵐ(S^q ×_{S¹} (F, F ∩ A)) + dim Hᵐ(S^q ×_{S¹} (X, F ∪ A))`;
* `TopComb.OrbitDimension.rankENat_balanced_eq_sum`: (6.3);
* `TopComb.OrbitDimension.rankENat_balanced_le_sum`: (6.4);
* `TopComb.OrbitDimension.le_rankENat_balanced`: (6.5) for the Borel cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.OrbitDimension

open CircleNumeration RelativeDouble OrbitPairs OperatorPowers
open CirclePeriodicity (total)

/-! ### The balanced products of a union -/

section Balanced

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {G : Type} [Group G]
  (Q : Type) [TopologicalSpace Q] [MulAction G Q] [ContinuousConstSMul G Q] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {A F : SubMulAction G X}

/-- The map of pairs `Q ×_G (X, A) → Q ×_G (X, F ∪ A)`. -/
abbrev balancedToUnion (F A : SubMulAction G X) : balanced Q A ⟶ balanced Q (unionSub F A) :=
  orbitPairMap (C := prodRight Q A) (B := prodRight Q (unionSub F A)) (ContinuousMap.id _)
    (fun _ _ ↦ rfl) fun _ h ↦ Or.inr h

/-- The map of pairs `Q ×_G (F, F ∩ A) → Q ×_G (X, A)`. -/
abbrev balancedFromPart (F A : SubMulAction G X) : balanced Q (restr F A) ⟶ balanced Q A :=
  balancedMap (ContinuousMap.id Q) (fun _ _ ↦ rfl) (subIncl F) (fun _ _ ↦ rfl) fun _ h ↦ h

/-- **The exact sequence of the triple** `Q ×_G (X, F ∪ A, A)`. -/
theorem exists_balanced_triple (hA : IsClosed (A : Set X)) (hc : HasCollar A F) :
    ∃ δ : ∀ n, R M (balanced Q (restr F A)) n →ₗ[K] R M (balanced Q (unionSub F A)) (n + 1),
      (∀ n, Function.Exact (rel M (balancedToUnion Q F A) n) (rel M (balancedFromPart Q F A) n)) ∧
      (∀ n, Function.Exact (rel M (balancedFromPart Q F A) n) (δ n)) ∧
      ∀ n, Function.Exact (δ n) (rel M (balancedToUnion Q F A) (n + 1)) := by
  obtain ⟨δ, h₁, h₂, h₃⟩ := exists_triple M (A := prodRight Q A) (F := prodRight Q F)
    (hA.preimage continuous_snd) (hc.prodRight Q)
  let i : C(Q × F, prodRight Q F) := ⟨fun z ↦ ⟨(z.1, z.2.1), z.2.2⟩, by fun_prop⟩
  let i' : C(prodRight Q F, Q × F) := ⟨fun z ↦ (z.1.1, ⟨z.1.2, z.2⟩), by
    refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_
    exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
  have hi : IsEmbedding i := (Homeomorph.mk ⟨i, i', fun _ ↦ rfl, fun _ ↦ rfl⟩ i.continuous
    i'.continuous).isEmbedding
  have he (n : ℕ) := bijective_rel_of_cover M i (fun _ _ ↦ rfl) hi (C := prodRight Q (restr F A))
    (B := restr (prodRight Q F) (prodRight Q A)) (fun _ ↦ Iff.rfl) univ ∅ isOpen_univ isOpen_empty
    (union_empty _) (fun x _ ↦ ⟨i' x, rfl⟩) (empty_subset _) n
  let e (n : ℕ) := LinearEquiv.ofBijective _ (he n)
  have hj (n : ℕ) (x) : rel M (balancedFromPart Q F A) n x =
      e n (rel M (fromPart (prodRight Q F) (prodRight Q A)) n x) :=
    (rel_comp M i (fun _ _ ↦ rfl) (fun _ h ↦ h) (subIncl (prodRight Q F)) (fun _ _ ↦ rfl)
      (fun _ h ↦ h) _ _ (fun _ h ↦ h) (fun _ ↦ rfl) n x).symm
  have ho : balancedToUnion Q F A = toUnion (prodRight Q F) (prodRight Q A) := by
    have key (φ : C(orbitRel.Quotient G (Q × X), orbitRel.Quotient G (Q × X)))
        (hφ : MapsTo φ (orbitSet (prodRight Q A)) (orbitSet (prodRight Q (unionSub F A))))
        (h : φ = ContinuousMap.id _) :
        pairMap φ hφ = toUnion (prodRight Q F) (prodRight Q A) := by
      subst h
      rfl
    refine key _ _ (ContinuousMap.ext fun x ↦ ?_)
    induction x using Quotient.inductionOn with | _ x
    rfl
  refine ⟨fun n ↦ δ n ∘ₗ (e n).symm.toLinearMap, fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_⟩
  · rw [hj, LinearEquiv.map_eq_zero_iff, ho]
    exact h₁ n x
  · obtain ⟨x, rfl⟩ := (e n).surjective x
    refine (iff_of_eq (congrArg (δ n · = 0) ((e n).symm_apply_apply x))).trans
      ((h₂ n x).trans (exists_congr fun y ↦ ?_))
    exact ⟨fun h ↦ (hj n y).trans (congrArg (e n) h),
      fun h ↦ (e n).injective ((hj n y).symm.trans h)⟩
  · rw [ho]
    refine (h₃ n x).trans ⟨fun ⟨y, hy⟩ ↦ ⟨e n y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨_, hy⟩⟩
    exact (congrArg (δ n) ((e n).symm_apply_apply y)).trans hy

end Balanced

/-! ### An equivariant map `S^q → ES¹` -/

section Sphere

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **There is an equivariant map** `S(V) → ES¹`, for the action of `S¹` by scalars. -/
theorem exists_sphere_map : ∃ l : C(Metric.sphere (0 : V) 1, MilnorJoin Circle),
    ∀ (g : Circle) z, l (g • z) = g • l z := by
  classical
  let b := finBasis ℂ V
  let d := finrank ℂ V
  let c (n : ℕ) : V →L[ℂ] ℂ := if h : n < d then (b.coord ⟨n, h⟩).toContinuousLinearMap else 0
  have hc (n : ℕ) (h : ¬n < d) : c n = 0 := dite_eq_right h
  let s (z : V) : ℝ := ∑ n ∈ Finset.range d, ‖c n z‖
  have hs (z : Metric.sphere (0 : V) 1) : 0 < s z.1 := by
    refine (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).lt_of_ne' fun h ↦ ?_
    have h₀ : z.1 = 0 := b.ext_elem fun j ↦ by
      have h' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).1 h j.1
        (Finset.mem_range.2 j.2)
      have hj : c j.1 = (b.coord j).toContinuousLinearMap := dite_eq_left j.2
      rw [hj, norm_eq_zero] at h'
      exact h'.trans ((congrFun (congrArg DFunLike.coe (map_zero b.repr)) j).symm)
    have h₁ : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    rw [h₀, norm_zero] at h₁
    exact zero_ne_one h₁
  have hcs (n : ℕ) (g : Circle) (z : Metric.sphere (0 : V) 1) :
      ‖c n (g • z).1‖ = ‖c n z.1‖ := by
    have h : c n (g • z).1 = (g : ℂ) * c n z.1 := (c n).map_smul (g : ℂ) z.1
    rw [h, norm_mul, Circle.norm_coe, one_mul]
  have hsc : Continuous fun z : Metric.sphere (0 : V) 1 ↦ s z.1 := by fun_prop
  have hne (n : ℕ) (z : Metric.sphere (0 : V) 1) (h : 0 < ‖c n z.1‖ / s z.1) : c n z.1 ≠ 0 :=
    fun h₀ ↦ by rw [h₀, norm_zero, zero_div] at h; exact h.false
  let f (z : Metric.sphere (0 : V) 1) : MilnorJoin Circle :=
    { weight := fun n ↦ ‖c n z.1‖ / s z.1
      nonneg := fun n ↦ div_nonneg (norm_nonneg _) (hs z).le
      finite := (Finset.range d).finite_toSet.subset fun n hn ↦ by
        by_contra h
        refine hn ?_
        change ‖c n z.1‖ / s z.1 = 0
        rw [hc n fun h' ↦ h (Finset.mem_coe.2 (Finset.mem_range.2 h')),
          zero_apply, norm_zero, zero_div]
      sum := by
        have h : ∑ n ∈ Finset.range d, ‖c n z.1‖ / s z.1 = 1 := by
          rw [← Finset.sum_div]
          exact div_self (hs z).ne'
        have h' : HasSum (fun n ↦ ‖c n z.1‖ / s z.1) (∑ n ∈ Finset.range d, ‖c n z.1‖ / s z.1) :=
          hasSum_sum_of_ne_finset_zero fun n hn ↦ by
            rw [hc n fun h' ↦ hn (Finset.mem_range.2 h'), zero_apply, norm_zero, zero_div]
        exact (congrArg (HasSum fun n ↦ ‖c n z.1‖ / s z.1) h).mp h'
      label := fun n h ↦ formMap (c n) ⟨z, hne n z h⟩ }
  have hf : Continuous f := by
    refine MilnorJoin.continuous (fun n ↦ ?_) fun n ↦ ?_
    · exact ((c n).continuous.comp continuous_subtype_val).norm.div hsc fun z ↦ (hs z).ne'
    · exact (formMap (c n)).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  refine ⟨⟨f, hf⟩, fun g z ↦ MilnorJoin.ext (fun n ↦ ?_) fun n hx hy ↦ ?_⟩
  · have h : s (g • z).1 = s z.1 := Finset.sum_congr rfl fun n _ ↦ hcs n g z
    change ‖c n (g • z).1‖ / s (g • z).1 = ‖c n z.1‖ / s z.1
    rw [h, hcs]
  · have h := formMap_smul (c n) g ⟨z, hne n z hy⟩
    rw [pow_one] at h
    exact h

/-- An equivariant map `S(V) → ES¹`. -/
def sphereMap : C(Metric.sphere (0 : V) 1, MilnorJoin Circle) := (exists_sphere_map V).choose

/-- The map `S(V) → ES¹` is equivariant. -/
theorem sphereMap_smul (g : Circle) (z : Metric.sphere (0 : V) 1) :
    sphereMap V (g • z) = g • sphereMap V z := (exists_sphere_map V).choose_spec g z

end Sphere

/-! ### The comparison of `S^q ×_{S¹} X` and `(ES¹ × X) ×_{S¹} S^q` -/

section Model

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) (V : Type) [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A : SubMulAction Circle X)

omit [MulAction Circle X] [ContinuousSMul Circle X] in
/-- The map `S(V) × X → (ES¹ × X) × S(V)`, `(z, x) ↦ ((l z, x), z)`. -/
def modelMap : C(Metric.sphere (0 : V) 1 × X, (MilnorJoin Circle × X) × Metric.sphere (0 : V) 1) :=
  ⟨fun z ↦ ((sphereMap V z.1, z.2), z.1), by fun_prop⟩

omit [ContinuousSMul Circle X] [FiniteDimensional ℂ V] in
/-- The diagonal action of the circle on `S(V) × X`. -/
instance sphereProdSMul : SMul Circle (Metric.sphere (0 : V) 1 × X) := Prod.instSMul

omit [ContinuousSMul Circle X] [FiniteDimensional ℂ V] in
/-- The diagonal action of the circle on `(ES¹ × X) × S(V)`. -/
instance modelProdSMul : SMul Circle ((MilnorJoin Circle × X) × Metric.sphere (0 : V) 1) :=
  Prod.instSMul

omit [ContinuousSMul Circle X] in
/-- The map to the model is equivariant. -/
theorem modelMap_smul (g : Circle) (z : Metric.sphere (0 : V) 1 × X) :
    modelMap V (g • z) = g • modelMap V z :=
  Prod.ext (Prod.ext (sphereMap_smul V g z.1) rfl) rfl

/-- The map in cohomology from the model to `S^q ×_{S¹} (X, A)`. -/
abbrev fromModel (n : ℕ) : R M (pair (orbitSet (sphereSub V (total A)))) n →ₗ[K]
    R M (balanced (Metric.sphere (0 : V) 1) A) n :=
  rel M (orbitPairMap (C := prodRight (Metric.sphere (0 : V) 1) A) (B := sphereSub V (total A))
    (modelMap V) (modelMap_smul V) fun _ h ↦ h) n

/-- **The comparison** with the model is an isomorphism. -/
theorem bijective_fromModel (n : ℕ) : Function.Bijective (fromModel M V A n) := by
  let S := Metric.sphere (0 : V) 1
  let q : C((MilnorJoin Circle × X) × S, S × X) := ⟨fun z ↦ (z.2, z.1.2), by fun_prop⟩
  have hq (g : Circle) (z) : q (g • z) = g • q z := rfl
  let l₀ : C((MilnorJoin Circle × X) × S, MilnorJoin Circle) := ⟨fun z ↦ z.1.1, by fun_prop⟩
  let l₁ : C((MilnorJoin Circle × X) × S, MilnorJoin Circle) :=
    ⟨fun z ↦ sphereMap V z.2, by fun_prop⟩
  obtain ⟨W⟩ := MilnorJoin.equivariant_homotopy (K := Circle) (f := l₀) (g := l₁)
    (fun _ _ ↦ rfl) fun g z ↦ sphereMap_smul V g z.2
  let r := rel M (orbitPairMap (C := sphereSub V (total A)) (B := prodRight S A) q hq
    fun _ h ↦ h) n
  refine Function.bijective_iff_has_inverse.2 ⟨r, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (rel_comp M (C := sphereSub V (total A)) (B := prodRight S A)
      (D := sphereSub V (total A)) q hq (fun _ h ↦ h) (modelMap V) (modelMap_smul V) (fun _ h ↦ h)
      ((modelMap V).comp q) (fun g z ↦ modelMap_smul V g (q z)) (fun _ h ↦ h) (fun _ ↦ rfl)
      n x).trans ?_
    refine Eq.trans (rel_eq_of_homotopy M (f₀ := ContinuousMap.id _) (fun _ _ ↦ rfl) _
      (fun _ h ↦ h) (fun _ h ↦ h) ⟨⟨fun z ↦ ((W (z.1, z.2), z.2.1.2), z.2.2),
        ((W.continuous.comp continuous_id).prodMk (by fun_prop)).prodMk (by fun_prop)⟩,
        fun z ↦ Prod.ext (Prod.ext (W.map_zero_left z) rfl) rfl,
        fun z ↦ Prod.ext (Prod.ext (W.map_one_left z) rfl) rfl⟩
      (fun t g z ↦ Prod.ext (Prod.ext (W.prop' t g z) rfl) rfl) (fun _ _ h ↦ h) n x).symm ?_
    exact rel_id M n x
  · refine (rel_comp M (C := prodRight S A) (B := sphereSub V (total A))
      (D := prodRight S A) (modelMap V) (modelMap_smul V) (fun _ h ↦ h) q hq (fun _ h ↦ h)
      (ContinuousMap.id _) (fun _ _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ rfl) n x).trans ?_
    exact rel_id M n x

/-- **The restriction** `Hⁿ_{S¹}(X, A) → Hⁿ(S^q ×_{S¹} (X, A))` along `S^q → ES¹`. -/
abbrev toSphere (n : ℕ) : R M (balanced (MilnorJoin Circle) A) n →ₗ[K]
    R M (balanced (Metric.sphere (0 : V) 1) A) n :=
  rel M (balancedMap (A := A) (A' := A) (sphereMap V) (sphereMap_smul V) (ContinuousMap.id X)
    (fun _ _ ↦ rfl) fun _ h ↦ h) n

omit [ContinuousSMul Circle X] in
/-- The restriction is the pullback to the sphere bundle, followed by the comparison. -/
theorem fromModel_relScalarProj (n : ℕ) (x : R M (CirclePeriodicity.borelPair A) n) :
    fromModel M V A n (relScalarProj M (total A) V n x) = toSphere M V A n x :=
  rel_comp M (C := prodRight (Metric.sphere (0 : V) 1) A) (B := sphereSub V (total A))
    (D := total A) (modelMap V) (modelMap_smul V) (fun _ h ↦ h) ContinuousMap.fst
    (fst_sphere_smul _ V) (fun _ h ↦ h) ((sphereMap V).prodMap (ContinuousMap.id X))
    (fun g x ↦ Prod.ext (sphereMap_smul V g x.1) rfl) (fun _ h ↦ h) (fun _ ↦ rfl) n x

end Model

/-! ### The estimates -/

variable (K : Type) [Field K] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {d : ℕ} {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A F : SubMulAction Circle X)

/-- **The multiplication by** `t` on the total Borel cohomology `H^*_{S¹}(X, A; K)`. -/
abbrev borelOperator : PairCohomology.Total K (CirclePeriodicity.borelPair A) →ₗ[K]
    PairCohomology.Total K (CirclePeriodicity.borelPair A) :=
  chernOperator (ContinuousMap.fst : C(MilnorJoin Circle × X, MilnorJoin Circle)) (fun _ _ ↦ rfl)
    (total A)

omit [ContinuousSMul Circle X] in
/-- The dimension of `Hⁿ(ES¹ × X, ES¹ × A; K)` is that of `Hⁿ(X, A; K)`. -/
theorem rankENat_total (n : ℕ) :
    rankENat K (R (ModuleCat.of K K) (pair (total A : Set (MilnorJoin Circle × X))) n) =
      rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) n) :=
  (rankENat_congr (LinearEquiv.ofBijective _
    (CirclePeriodicity.bijective_totalProj (ModuleCat.of K K) (A : Set X) n))).symm

/-- The dimension of `Hⁿ(S^q ×_{S¹} (X, A); K)` is that of the model. -/
theorem rankENat_model (n : ℕ) :
    rankENat K (R (ModuleCat.of K K) (pair (orbitSet (sphereSub V (total A)))) n) =
      rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) A) n) :=
  rankENat_congr (LinearEquiv.ofBijective _ (bijective_fromModel (ModuleCat.of K K) V A n))

/-- **The upper bound** (T. tom Dieck, *Transformation Groups*, III.(6.4), for the circle):
`dim Hᵐ(S^q ×_{S¹} (X, A); K) ≤ ∑_{j < d, 2 j ≤ m} dim H^{m - 2 j}(X, A; K)`, `q = 2 d - 1`. -/
theorem rankENat_balanced_le_sum (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ) :
    rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) A) m) ≤
      ∑ j ∈ Finset.range d with 2 * j ≤ m,
        rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) (m - 2 * j)) := by
  rw [← rankENat_model]
  refine (rankENat_sphere_le (ContinuousMap.fst : C(MilnorJoin Circle × X, MilnorJoin Circle))
    (fun _ _ ↦ rfl) (total A) V hd h0 m).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ ↦ rankENat_total K A _

variable {A} in
/-- **The equality** (T. tom Dieck, *Transformation Groups*, III.(6.3)) if the multiplication by `t`
on `H^*_{S¹}(X, A; K)` is injective. -/
theorem rankENat_balanced_eq_sum (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ)
    (hT : Function.Injective (borelOperator K A)) :
    rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) A) m) =
      ∑ j ∈ Finset.range d with 2 * j ≤ m,
        rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) (m - 2 * j)) := by
  rw [← rankENat_model]
  refine (rankENat_sphere_eq_sum (ContinuousMap.fst : C(MilnorJoin Circle × X, MilnorJoin Circle))
    (fun _ _ ↦ rfl) (total A) V hd h0 m hT).trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ rankENat_total K A _

/-- **The lower bound** (T. tom Dieck, *Transformation Groups*, III.(6.5)) by the Borel cohomology:
if `Hᵐ⁺¹_{S¹}(X, A; K) = 0`, then
`dim H_{S¹}^i(X, A; K) ≤ dim Hᵐ(S^q ×_{S¹} (X, A); K)`, `i = m + 1 - 2 d ≥ 0`. -/
theorem le_rankENat_balanced (hd : finrank ℂ V = d) (h0 : 0 < d) {m i : ℕ}
    (hi : i + 2 * d = m + 1)
    (h : Subsingleton (R (ModuleCat.of K K) (CirclePeriodicity.borelPair A) (m + 1))) :
    rankENat K (R (ModuleCat.of K K) (CirclePeriodicity.borelPair A) i) ≤
      rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) A) m) := by
  rw [← rankENat_model]
  exact le_rankENat_sphere (ContinuousMap.fst : C(MilnorJoin Circle × X, MilnorJoin Circle))
    (fun _ _ ↦ rfl) (total A) V hd h0 hi h

variable {A F}

/-- If the multiplication by `t` is injective on `H^*_{S¹}(X, A; K)`, then
`Hⁿ_{S¹}(X, A) → Hⁿ(S^q ×_{S¹} (X, A))` is onto. -/
theorem surjective_toSphere (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ)
    (hT : Function.Injective (borelOperator K A)) :
    Function.Surjective (toSphere (ModuleCat.of K K) V A m) := by
  have h := (bijective_fromModel (ModuleCat.of K K) V A m).2.comp
    (surjective_relScalarProj (ContinuousMap.fst : C(MilnorJoin Circle × X, MilnorJoin Circle))
      (fun _ _ ↦ rfl) (total A) V hd h0 m hT)
  exact fun y ↦ (h y).imp fun x hx ↦ (fromModel_relScalarProj (ModuleCat.of K K) V A m x).symm.trans
    hx

/-- The restriction to the part `F` is onto on `S^q ×_{S¹} (X, A)` if
`Hᵐ⁺¹_{S¹}(X, F ∪ A; K) = 0`. -/
theorem surjective_balancedFromPart (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ)
    (hA : IsClosed (A : Set X)) (hc : HasCollar A F)
    (hT : Function.Injective (borelOperator K (restr F A)))
    (h : Subsingleton (R (ModuleCat.of K K) (CirclePeriodicity.borelPair (unionSub F A)) (m + 1))) :
    Function.Surjective (rel (ModuleCat.of K K)
      (balancedFromPart (Metric.sphere (0 : V) 1) F A) m) := by
  obtain ⟨δ, -, h₂, -⟩ := exists_balanced_triple (ModuleCat.of K K) (MilnorJoin Circle) hA hc
  intro y
  obtain ⟨z, rfl⟩ := surjective_toSphere K V hd h0 m hT y
  obtain ⟨x, rfl⟩ := (h₂ m z).1 (h.elim _ _)
  refine ⟨toSphere (ModuleCat.of K K) V A m x, ?_⟩
  let S := Metric.sphere (0 : V) 1
  let k : C(S × F, MilnorJoin Circle × X) := (sphereMap V).prodMap (subIncl F)
  have hk (g : Circle) (x : S × F) : k (g • x) = g • k x :=
    Prod.ext (sphereMap_smul V g x.1) rfl
  exact (rel_comp (ModuleCat.of K K) (C := prodRight S (restr F A)) (B := prodRight S A)
    (D := prodRight (MilnorJoin Circle) A) _ _ (fun _ h ↦ h) _ _ (fun _ h ↦ h) k hk
    (fun _ h ↦ h) (fun _ ↦ rfl) m x).trans
      (rel_comp (ModuleCat.of K K) (C := prodRight S (restr F A))
        (B := prodRight (MilnorJoin Circle) (restr F A)) (D := prodRight (MilnorJoin Circle) A)
        _ _ (fun _ h ↦ h) _ _ (fun _ h ↦ h) k hk (fun _ h ↦ h) (fun _ ↦ rfl) m x).symm

/-- **The additivity** (T. tom Dieck, *Transformation Groups*, III.(6.2)): if the multiplication by
`t` on `H^*_{S¹}(F, F ∩ A; K)` is injective and `Hⁱ_{S¹}(X, F ∪ A; K) = 0` for `i = m, m + 1`, then
`dim Hᵐ(S^q ×_{S¹} (X, A)) = dim Hᵐ(S^q ×_{S¹} (F, F ∩ A)) + dim Hᵐ(S^q ×_{S¹} (X, F ∪ A))` for
`m > 0`. -/
theorem rankENat_balanced_split (hd : finrank ℂ V = d) (h0 : 0 < d) {m : ℕ} (hm : 0 < m)
    (hA : IsClosed (A : Set X)) (hc : HasCollar A F)
    (hT : Function.Injective (borelOperator K (restr F A)))
    (h : ∀ i, m ≤ i →
      Subsingleton (R (ModuleCat.of K K) (CirclePeriodicity.borelPair (unionSub F A)) i)) :
    rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) A) m) =
      rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) (restr F A)) m) +
        rankENat K (R (ModuleCat.of K K)
          (balanced (Metric.sphere (0 : V) 1) (unionSub F A)) m) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨δ, h₁, h₂, h₃⟩ :=
    exists_balanced_triple (ModuleCat.of K K) (Metric.sphere (0 : V) 1) hA hc
  have hs := surjective_balancedFromPart K V hd h0 m hA hc hT (h _ le_rfl)
  have hs' := surjective_balancedFromPart K V hd h0 (m + 1) hA hc hT (h _ (Nat.le_succ _))
  have hi : Function.Injective (rel (ModuleCat.of K K)
      (balancedToUnion (Metric.sphere (0 : V) 1) F A) (m + 1)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (h₃ m x).1 hx
    exact (h₂ m y).2 (hs y)
  rw [rankENat_eq_add_of_shortExact hi (h₁ (m + 1)) hs', add_comm]

end TopComb.OrbitDimension
