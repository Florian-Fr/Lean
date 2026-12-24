module

public import TopComb.CircleFixedSpheres.GysinRanks
public import TopComb.ClassifyingSpaces.CircleActions.CirclePairs
public import TopComb.ClassifyingSpaces.FiniteSkeleta.CirclePeriodicity
public import TopComb.ClassifyingSpaces.OrbitDimension.LowDegrees
public import TopComb.BorelPairDimensions.GradedDimensions

/-!
# The restriction to the fibre for a pair of circle spaces

Let the circle `G = S¹` act on `X`, let `A ⊆ X` be an invariant subset and let `K` be a field. A
point `e` of `ES¹` gives the inclusion `x ↦ [e, x]` of `(X, A)` as a fibre of `(X_G, A_G) → BG`. The
restriction to this fibre is the map `H*_G(X, A; K) → H*(X, A; K)` in the Gysin sequence, whose
other maps are the multiplication by `t ∈ H²(BG; K)` and a connecting map.

* `TopComb.CirclePairs.fiberIncl`, `TopComb.CirclePairs.fiberPull`: the fibre inclusion and the
  restriction;
* `TopComb.CirclePairs.chernMul`: the multiplication by `t`;
* `TopComb.CirclePairs.exists_fiber_gysin`: the Gysin sequence;
* `TopComb.CirclePairs.surjective_fiberPull_iff_injective`: the restriction to the fibre is onto if
  and only if the multiplication by `t` is injective;
* `TopComb.CirclePairs.tfae_surjective_fiberPull`: this holds if and only if the dimensions of the
  groups `Hʳ_G(X, A; K)` in high degrees are as large as possible.

Compare T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.4) and III.(4.16).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum MulAction Set Module

namespace TopComb.CirclePairs

open CircleBorel
open CircleRelative (incl underlying totalIncl mem_total_iff)
open RelativeDouble (orbitSet)
open PairLocalization (rel R)

/-! ### Two descriptions of the Borel construction of a pair -/

section Comparison

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (A : SubMulAction Circle X)

/-- The image of `A_G` in `X_G` consists of the orbits of `ES¹ × A`. -/
theorem range_borel_map : range (CircleRelative.borel A).map =
    orbitSet (CirclePeriodicity.total A) := by
  ext z
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
  refine (mem_total_iff A z).symm.trans (Iff.trans ⟨?_, fun h ↦ ⟨(z.1, ⟨z.2, h⟩), rfl⟩⟩
    (RelativeDouble.mk_mem_orbitSet (CirclePeriodicity.total A)).symm)
  rintro ⟨w, rfl⟩
  exact w.2.2

/-- A pair is isomorphic to the pair of its ambient space and the image of its subspace. -/
theorem exists_isIso_ofSubset (P : TopPair.{0}) (B : Set P.fst) (h : range P.map = B) :
    ∃ f : P ⟶ TopPair.ofSubset B, IsIso f ∧ TopPair.Hom.fst f = 𝟙 P.fst := by
  subst h
  exact ⟨(TopPair.isoOfSubsetRange P).hom, inferInstance, TopPair.isoOfSubsetRange_hom_fst P⟩

/-- The identity of `X_G` as a map from `(X_G, A_G)`, with `A_G` as the image of an embedding, to
the pair of orbit spaces of `(ES¹ × X, ES¹ × A)`. -/
def toOrbitPair : CircleRelative.borel A ⟶ CirclePeriodicity.borelPair A :=
  (exists_isIso_ofSubset (CircleRelative.borel A) (orbitSet (CirclePeriodicity.total A))
    (range_borel_map A)).choose

theorem toOrbitPair_fst : TopPair.Hom.fst (toOrbitPair A) = 𝟙 (CircleRelative.borel A).fst :=
  (exists_isIso_ofSubset (CircleRelative.borel A) (orbitSet (CirclePeriodicity.total A))
    (range_borel_map A)).choose_spec.2

instance isIso_toOrbitPair : IsIso (toOrbitPair A) :=
  (exists_isIso_ofSubset (CircleRelative.borel A) (orbitSet (CirclePeriodicity.total A))
    (range_borel_map A)).choose_spec.1

/-- An isomorphism of pairs induces an isomorphism in cohomology. -/
theorem bijective_rel_of_isIso {K : Type} [CommRing K] (M : ModuleCat.{0} K) {P Q : TopPair.{0}}
    (f : P ⟶ Q) [IsIso f] (n : ℕ) : Function.Bijective (rel M f n) := by
  have hid (P : TopPair.{0}) (x : R M P n) : rel M (𝟙 P) n x = x :=
    ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (R := ModuleCat.of K K) (k := K)
      (M := M) P n) x
  refine Function.bijective_iff_has_inverse.2 ⟨rel M (inv f) n, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (RelativeDouble.rel_rel (inv f) f n x).trans
      ((congrArg (fun f ↦ rel M f n x) (IsIso.inv_hom_id f)).trans (hid _ x))
  · exact (RelativeDouble.rel_rel f (inv f) n x).trans
      ((congrArg (fun f ↦ rel M f n x) (IsIso.hom_inv_id f)).trans (hid _ x))

end Comparison

/-! ### The fibre and the multiplication by `t` -/

section Fiber

variable (K : Type) [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A : SubMulAction Circle X)

theorem nonempty_join : Nonempty (MilnorJoin Circle) :=
  have := Lashof.contractible Circle
  ⟨(id_nullhomotopic (MilnorJoin Circle)).choose⟩

/-- **The inclusion of the fibre** `(X, A) → (X_G, A_G)`, `x ↦ [e, x]`, for a point `e` of
`ES¹`. -/
def fiberIncl (e : MilnorJoin Circle) : underlying A ⟶ CircleRelative.borel A :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ Quotient.mk _ (e, x), continuous_quotient_mk'.comp (by fun_prop)⟩)
    (TopCat.ofHom ⟨fun a ↦ Quotient.mk _ (e, a), continuous_quotient_mk'.comp (by fun_prop)⟩) rfl

@[simp]
theorem fiberIncl_fst_apply (e : MilnorJoin Circle) (x : X) :
    TopPair.Hom.fst (fiberIncl A e) x = (Quotient.mk _ (e, x) : Base X) := rfl

/-- **The restriction to the fibre** `Hⁿ_G(X, A; K) → Hⁿ(X, A; K)`. -/
abbrev fiberPull (e : MilnorJoin Circle) (n : ℕ) :
    PairCohomology.Group K (CircleRelative.borel A) n →ₗ[K]
      PairCohomology.Group K (underlying A) n :=
  rel (ModuleCat.of K K) (fiberIncl A e) n

/-- The class `t ∈ H²(X_G; K)`, for the ambient space of the pair `(X_G, A_G)`. -/
abbrev pairChern : CohomologyGroup K (CircleRelative.borel A).fst 2 := baseChern K X

/-- **The multiplication by** `t`, `Hⁿ_G(X, A; K) → Hⁿ⁺²_G(X, A; K)`. -/
def chernMul (n : ℕ) : PairCohomology.Group K (CircleRelative.borel A) n →ₗ[K]
    PairCohomology.Group K (CircleRelative.borel A) (n + 2) :=
  PairCohomology.cup (add_comm 2 n) (pairChern K A)

/-- On homogeneous classes the action of `c ∈ H²(BG; K)` is the multiplication by `t`. -/
theorem chern_smul_of (n : ℕ) (x : PairCohomology.Group K (CircleRelative.borel A) n) :
    chern K • (PairCohomology.of n x : PairCohomology.Total K (CircleRelative.borel A)) =
      PairCohomology.of (n + 2) (chernMul K A n x) := by
  have hc : pairScalar K A (chern K) = cohomologyOf 2 (pairChern K A) :=
    cohomologyRingMap_of _ _ _
  rw [baseModule_smul_def, hc, PairCohomology.cohomologyOf_smul_of (add_comm 2 n)]
  rfl

/-- The action of `c ∈ H²(BG; K)` on the total cohomology is the map given by the multiplications by
`t`. -/
theorem chern_smul_eq_shift {K : Type} [Field K] (A : SubMulAction Circle X)
    (x : PairCohomology.Total K (CircleRelative.borel A)) :
    chern K • x = GysinRanks.shift (chernMul K A) x := by
  refine PairCohomology.directSum_ext_apply (K := K)
    (DistribSMul.toAddMonoidHom _ (chern K)) (GysinRanks.shift (chernMul K A)).toAddMonoidHom
    (fun n z ↦ ?_) x
  exact (chern_smul_of K A n z).trans (GysinRanks.shift_lof n z).symm

/-- The two descriptions of the multiplication by `t` agree. -/
theorem rel_toOrbitPair_mulT (n : ℕ)
    (x : R (ModuleCat.of K K) (CirclePeriodicity.borelPair A) n) :
    rel (ModuleCat.of K K) (toOrbitPair A) (n + 2)
        (CirclePeriodicity.mulT (ModuleCat.of K K) A n x) =
      chernMul K A n (rel (ModuleCat.of K K) (toOrbitPair A) n x) := by
  let c : CohomologyGroup K (CirclePeriodicity.borelPair A).fst 2 := baseChern K X
  have h := PairCohomology.map_smul_along (K := K) (toOrbitPair A) (cohomologyOf 2 c)
    (PairCohomology.of n x)
  have h₁ : cohomologyRingMap (TopPair.Hom.fst (toOrbitPair A)) (cohomologyOf 2 c) =
      cohomologyOf 2 (pairChern K A) := by
    rw [cohomologyRingMap_of, toOrbitPair_fst]
    exact congrArg _ (ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_id (CircleRelative.borel A).fst 2) (pairChern K A))
  rw [h₁, PairCohomology.map_of, PairCohomology.cohomologyOf_smul_of (add_comm 2 n),
    PairCohomology.cohomologyOf_smul_of (add_comm 2 n), PairCohomology.map_of] at h
  exact DirectSum.of_injective (β := PairCohomology.Group K (CircleRelative.borel A)) (n + 2) h

/-- **The Gysin sequence of a pair of circle spaces** with the restriction to the fibre at a point
`e` of `ES¹`: the maps

`⋯ → Hⁿ_G(X, A) --t--> Hⁿ⁺²_G(X, A) → Hⁿ⁺²(X, A) --ψ--> Hⁿ⁺¹_G(X, A) → ⋯`

form a long exact sequence. -/
theorem exists_fiber_gysin (e : MilnorJoin Circle) :
    ∃ ψ : ∀ n, PairCohomology.Group K (underlying A) (n + 1) →ₗ[K]
        PairCohomology.Group K (CircleRelative.borel A) n,
      (∀ n, Function.Exact (chernMul K A n) (fiberPull K A e (n + 2))) ∧
      (∀ n, Function.Exact (fiberPull K A e (n + 1)) (ψ n)) ∧
      (∀ n, Function.Exact (ψ n) (chernMul K A n)) ∧
      (∀ n < 2, Function.Injective (fiberPull K A e n)) ∧
      Function.Surjective (fiberPull K A e 0) := by
  let M := ModuleCat.of K K
  obtain ⟨π, ψ, h₀, h₁, h₂, h₃, h₄⟩ := CirclePeriodicity.exists_gysin M A
  let u (n : ℕ) : R M (CirclePeriodicity.borelPair A) n ≃ₗ[K] R M (CircleRelative.borel A) n :=
    LinearEquiv.ofBijective _ (bijective_rel_of_isIso M (toOrbitPair A) n)
  have hu (n x) : u (n + 2) (CirclePeriodicity.mulT M A n x) = chernMul K A n (u n x) :=
    rel_toOrbitPair_mulT K A n x
  have hπ (n x) : fiberPull K A e n (u n x) = π n x := by
    let i : TopCat.of X ⟶ TopCat.of (MilnorJoin Circle × X) :=
      TopCat.ofHom ⟨fun x ↦ (e, x), by fun_prop⟩
    let q : TopCat.of (MilnorJoin Circle × X) ⟶ TopCat.of (Base X) :=
      TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
    let s : underlying A ⟶ RelativeDouble.pair
        (CirclePeriodicity.total A : Set (MilnorJoin Circle × X)) :=
      TopPair.ofSubsetMap i fun _ h ↦ h
    have h := congrArg (rel M s n) (h₀ n x)
    refine Eq.trans ?_ (h.symm.trans ?_)
    · refine (RelativeDouble.rel_rel _ _ n x).trans (Eq.trans ?_
        (RelativeDouble.rel_rel _ _ n x).symm)
      refine congrArg (fun f ↦ rel M f n x) (TopPair.hom_ext_of_fst _ ?_)
      refine (TopPair.Hom.fst_comp _ _).trans (Eq.trans ?_ (TopPair.Hom.fst_comp _ _).symm)
      refine (congrArg (TopPair.Hom.fst (fiberIncl A e) ≫ ·) (toOrbitPair_fst A)).trans ?_
      exact (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst i _) (TopPair.ofSubsetMap_fst q _)).symm
    · refine (RelativeDouble.rel_rel _ _ n _).trans ?_
      refine Eq.trans (congrArg (fun f ↦ rel M f n (π n x)) ?_)
        (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (R := ModuleCat.of K K)
          (k := K) (M := M) (underlying A) n) (π n x))
      exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (mapsTo_id _) rfl).trans
        (TopPair.ofSubsetMap_id _)
  have h₅ : Function.Surjective (π 0) := fun y ↦ by
    obtain ⟨x, hx⟩ := CircleNumeration.surjective_relProj_zero M (CirclePeriodicity.toJoin X)
      (fun _ _ ↦ rfl) (CirclePeriodicity.total A)
        (rel M (CirclePeriodicity.totalProj (A : Set X)) 0 y)
    exact ⟨x, (CirclePeriodicity.bijective_totalProj M (A : Set X) 0).1 ((h₀ 0 x).trans hx)⟩
  refine ⟨fun n ↦ (u n).toLinearMap ∘ₗ ψ n, fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_,
    fun n hn x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (u (n + 2)).surjective x
    rw [hπ, h₁ n x]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨u n z, (hu n z).symm.trans (congrArg _ hz)⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := (u n).surjective z
    exact ⟨z, (u (n + 2)).injective ((hu n z).trans hz)⟩
  · refine ((u n).map_eq_zero_iff.trans (h₂ n x)).trans ?_
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨u (n + 1) z, (hπ _ z).trans hz⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := (u (n + 1)).surjective z
    exact ⟨z, (hπ _ z).symm.trans hz⟩
  · obtain ⟨x, rfl⟩ := (u n).surjective x
    rw [← hu, (u (n + 2)).map_eq_zero_iff, h₃ n x]
    exact exists_congr fun z ↦ (u n).injective.eq_iff.symm
  · obtain ⟨x, rfl⟩ := (u n).surjective x
    obtain ⟨y, rfl⟩ := (u n).surjective y
    rw [hπ, hπ] at hxy
    rw [h₄ n hn hxy]
  · obtain ⟨x, hx⟩ := h₅ y
    exact ⟨u 0 x, (hπ 0 x).trans hx⟩

variable {K A}

/-- If `Hⁱ(X, A; K) = 0` for `i > n`, then the multiplication by `t` on `Hʳ_G(X, A; K)` is bijective
for `r ≥ n`. -/
theorem bijective_chernMul {n : ℕ}
    (hA : ∀ i, n < i → Subsingleton (PairCohomology.Group K (underlying A) i)) {r : ℕ}
    (hr : n ≤ r) : Function.Bijective (chernMul K A r) := by
  obtain ⟨ψ, h₁, -, h₃, -⟩ := exists_fiber_gysin K A nonempty_join.some
  have h' := hA (r + 1) (by omega)
  have h'' := hA (r + 2) (by omega)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦
    (h₁ r y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨y, rfl⟩ := (h₃ r x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

end Fiber

section Ranks

variable {K : Type} [Field K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {A : SubMulAction Circle X}

/-- **Totally nonhomologous to zero.** The restriction `H*_G(X, A; K) → H*(X, A; K)` to the fibre is
surjective if and only if the multiplication by `t` on `H*_G(X, A; K)` is injective. -/
theorem surjective_fiberPull_iff_injective (e : MilnorJoin Circle) :
    (∀ n, Function.Surjective (fiberPull K A e n)) ↔
      ∀ n, Function.Injective (chernMul K A n) := by
  obtain ⟨ψ, -, h₂, h₃, -, h₅⟩ := exists_fiber_gysin K A e
  refine ⟨fun h n ↦ (GysinRanks.surjective_iff_injective h₂ h₃ n).1 (h _), fun h n ↦ ?_⟩
  cases n with
  | zero => exact h₅
  | succ n => exact (GysinRanks.surjective_iff_injective h₂ h₃ n).2 (h n)

variable (hf : ∀ i, FiniteDimensional K (PairCohomology.Group K (underlying A) i)) {n : ℕ}
  (hA : ∀ i, n < i → Subsingleton (PairCohomology.Group K (underlying A) i))

include hf hA

omit [ContinuousSMul Circle X] in
/-- The dimension of the total cohomology of a pair with bounded cohomology. -/
theorem finrank_total_eq_sum : finrank K (PairCohomology.Total K (underlying A)) =
    ∑ i ∈ Finset.range (n + 1), finrank K (PairCohomology.Group K (underlying A) i) :=
  (GradedDimensions.finite_and_finrank_eq hA hf).2

/-- **The dimensions in high degrees.** Let the groups `Hⁱ(X, A; K)` be finite dimensional, and zero
for `i > n`. For `r ≥ n` the dimensions of `Hʳ_G(X, A; K)` and `Hʳ⁺¹_G(X, A; K)` add up to at most
the dimension of `H*(X, A; K)`. -/
theorem finrank_borel_add_succ_le {r : ℕ} (hr : n ≤ r) :
    finrank K (PairCohomology.Group K (CircleRelative.borel A) r) +
        finrank K (PairCohomology.Group K (CircleRelative.borel A) (r + 1)) ≤
      finrank K (PairCohomology.Total K (underlying A)) := by
  have := fun i ↦ (CircleRelative.dimension_borel_pair A hf i).1
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅⟩ := exists_fiber_gysin K A nonempty_join.some
  rw [finrank_total_eq_sum hf hA]
  exact GysinRanks.finrank_add_succ_le h₁ h₂ h₃ h₄ h₅ hA hr

/-- If the dimensions of `Hʳ_G(X, A; K)` and `Hʳ⁺¹_G(X, A; K)`, for one `r ≥ n`, add up to the
dimension of `H*(X, A; K)`, then the restriction to the fibre is surjective. -/
theorem surjective_fiberPull_of_finrank {r : ℕ} (hr : n ≤ r)
    (h : finrank K (PairCohomology.Group K (CircleRelative.borel A) r) +
        finrank K (PairCohomology.Group K (CircleRelative.borel A) (r + 1)) =
      finrank K (PairCohomology.Total K (underlying A))) (e : MilnorJoin Circle) (j : ℕ) :
    Function.Surjective (fiberPull K A e j) := by
  have := fun i ↦ (CircleRelative.dimension_borel_pair A hf i).1
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅⟩ := exists_fiber_gysin K A e
  rw [finrank_total_eq_sum hf hA] at h
  cases j with
  | zero => exact h₅
  | succ j =>
    exact (GysinRanks.surjective_iff_eq_zero h₂ j).2
      (GysinRanks.eq_zero_of_finrank_add_succ h₁ h₂ h₃ h₄ h₅ hA hr h j)

/-- **Maximal dimensions in high degrees** (T. tom Dieck, *Transformation Groups*, III.(4.16),
(iii) ⇔ (iv), for `p = 0`). Let the groups `Hⁱ(X, A; K)` be finite dimensional, and zero for
`i > n`. The following are equivalent: the restriction to the fibre is surjective; for all `r > n`
the dimensions of `Hʳ_G(X, A; K)` and `Hʳ⁺¹_G(X, A; K)` add up to the dimension of `H*(X, A; K)`;
for all `r > n` the dimension of `Hʳ_G(X, A; K)` is the sum of the dimensions of the groups
`Hⁱ(X, A; K)`, `i ≡ r` mod 2. -/
theorem tfae_surjective_fiberPull (e : MilnorJoin Circle) : List.TFAE [
    ∀ j, Function.Surjective (fiberPull K A e j),
    ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) +
        finrank K (PairCohomology.Group K (CircleRelative.borel A) (r + 1)) =
      finrank K (PairCohomology.Total K (underlying A)),
    ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) =
      CircleRelative.parity (fun i ↦ finrank K (PairCohomology.Group K (underlying A) i)) r] := by
  have := fun i ↦ (CircleRelative.dimension_borel_pair A hf i).1
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅⟩ := exists_fiber_gysin K A e
  rw [finrank_total_eq_sum hf hA]
  exact GysinRanks.tfae h₁ h₂ h₃ h₄ h₅ hA

/-- The dimension of `Hʳ_G(X, A; K)` equals the dimension of `H*(X, A; K)` for all `r > n` only if
`H*(X, A; K) = 0`: the groups of two successive degrees share the dimension of `H*(X, A; K)`. -/
theorem forall_finrank_borel_eq_total_iff :
    (∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) =
      finrank K (PairCohomology.Total K (underlying A))) ↔
        ∀ i, Subsingleton (PairCohomology.Group K (underlying A) i) := by
  constructor
  · intro h i
    have h₁ := finrank_borel_add_succ_le hf hA n.le_succ
    rw [h _ n.lt_succ_self, h _ (n.lt_succ_self.trans (n + 1).lt_succ_self),
      finrank_total_eq_sum hf hA] at h₁
    have h₂ : ∑ i ∈ Finset.range (n + 1),
        finrank K (PairCohomology.Group K (underlying A) i) = 0 := by omega
    by_cases hi : n < i
    · exact hA i hi
    · exact finrank_zero_iff.1 (Finset.sum_eq_zero_iff.1 h₂ i (Finset.mem_range.2 (by omega)))
  · intro h r hr
    have h₀ : finrank K (PairCohomology.Total K (underlying A)) = 0 := by
      rw [finrank_total_eq_sum hf hA]
      exact Finset.sum_eq_zero fun i _ ↦ finrank_zero_of_subsingleton
    have h₁ := finrank_borel_add_succ_le hf hA hr.le
    omega

end Ranks

end TopComb.CirclePairs
