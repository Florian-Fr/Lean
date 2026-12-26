module

public import TopComb.BrieskornFibres.FibreHomotopyType
public import TopComb.TransformationGroups.BrieskornManifolds.RotatingPageData
public import TopComb.Cech.SingularComparisonIso
public import TopComb.Cech.SingularComparisonNaturality
public import TopComb.FramedManifolds.PathPairs
public import TopComb.NormalFieldCuts.FiniteDimension

@[expose] public section

/-!
# The real cohomology of the Brieskorn fibre

Let `V` be the compact fibre of `f = u³ + v^q + ∑ zⱼ²` with `m + 2` variables, `m ≥ 0`, and
let the roots of unity `c = (cᵢ)`, `cᵢ^{aᵢ} = 1`, act on `V` by `x ↦ (cᵢ xᵢ)`.

* `TopComb.BrieskornFibres.finrank_absH_fibre`: `H^{m+1}(V; ℝ)` has dimension `2 (q - 1)`, and
  `Hʲ(V; ℝ) = 0` for the other `j > 0`.
* `TopComb.BrieskornFibres.sum_rootRep_pow_eq_zero`: `1 + s + ⋯ + s^{aᵢ - 1} = 0` on
  `Hʲ(V; ℝ)`, `j > 0`, for the operator `s` of a primitive `aᵢ`-th root of unity on the `i`-th
  coordinate.

Both are known for the Čech cohomology of the set `P` of the points `u ≠ 0` with `f(u) ≥ 0`. The
spaces `V` and `P` are homotopy equivalent to an open set of a vector space, where Čech and singular
cohomology agree.
-/

noncomputable section

open Set Function Topology ContinuousMap CategoryTheory Module
open TopComb.FramedManifolds TopComb.Cech

open scoped unitInterval

namespace TopComb.BrieskornFibres

/-! ### Čech and singular cohomology for homotopy types of open sets -/

section Comparison

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)

/-- The comparison map from the Čech cohomology to the singular cohomology with real
coefficients. -/
def cechToAbs (X : Type) [TopologicalSpace X] :
    cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} ℝ) n →ₗ[ℝ] AbsH ℝ X n :=
  (cechToSingular (TopCat.of X) ℝ (ModuleCat.of ℝ ℝ) n).hom ∘ₗ (fieldEquiv n ℝ X).toLinearMap

theorem cechToAbs_naturality (f : C(X, Y))
    (x : cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, 0} ℝ) n) :
    cechToAbs n X ((Cech.cohomologyMap .rel _ n f.continuous (punit_equivariant f)
      (empty_subset _)).hom x) = absPull f n (cechToAbs n Y x) := by
  change (cechToSingular (TopCat.of X) ℝ (ModuleCat.of ℝ ℝ) n).hom (fieldEquiv n ℝ X _) = _
  rw [fieldEquiv_naturality]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cechToSingular (TopCat.ofHom f) ℝ (ModuleCat.of ℝ ℝ) n)) _

theorem bijective_cechToAbs_of_isOpen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) : Bijective (cechToAbs n W) := by
  have h := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cechToSingular_of_isOpen ℝ (ModuleCat.of ℝ ℝ) n hW)
  have h' : Bijective (cechToSingular (TopCat.of W) ℝ (ModuleCat.of ℝ ℝ) n).hom := h
  exact h'.comp (g := (cechToSingular (TopCat.of W) ℝ (ModuleCat.of ℝ ℝ) n).hom)
    (fieldEquiv n ℝ W).bijective

/-- **Čech and singular cohomology agree** for a paracompact Hausdorff space that is homotopy
equivalent to an open set of a normed space. -/
theorem bijective_cechToAbs [T2Space X] [ParacompactSpace X] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hW : IsOpen W) (e : X ≃ₕ W) : Bijective (cechToAbs n X) := by
  have h₁ : Bijective (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, 0} ℝ) n
      e.toFun.continuous (punit_equivariant e.toFun) (empty_subset (e.toFun ⁻¹' ∅))).hom :=
    (cohomologyIsoOfHomotopyEquiv .rel (Smith.fieldCoeff.{0, 0} ℝ) n e).toLinearEquiv.bijective
  refine (Bijective.of_comp_iff _ h₁).1 ?_
  have h₂ : ⇑(cechToAbs n X) ∘ _ = absPull e.toFun n ∘ cechToAbs n W :=
    funext fun x => cechToAbs_naturality n e.toFun x
  rw [h₂]
  exact (bijective_absPull_of_homotopyEquiv e n).comp (bijective_cechToAbs_of_isOpen n hW)

end Comparison

variable {ι : Type} [Fintype ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)]

/-! ### The action of the roots of unity -/

variable (a) in
/-- **The families of roots of unity** `c = (cᵢ)`, `cᵢ^{aᵢ} = 1`. -/
def rootFamily : Submonoid (ι → ℂ) where
  carrier := {c | ∀ i, c i ^ a i = 1}
  one_mem' _ := one_pow _
  mul_mem' hc hd i := (mul_pow _ _ _).trans (by rw [hc i, hd i, one_mul])

omit [Fintype ι] in
theorem norm_rootFamily (c : rootFamily a) (i : ι) : ‖c.1 i‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (c.2 i) (NeZero.ne _)

variable (a) in
/-- The point `(cᵢ xᵢ)`. -/
def diagMul (c : ι → ℂ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => c i * x i

omit [Fintype ι] ha in
theorem continuous_diagMul (c : ι → ℂ) : Continuous (diagMul (ι := ι) c) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) i).continuous)

theorem norm_diagMul (c : rootFamily a) (x : EuclideanSpace ℂ ι) : ‖diagMul c.1 x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  change ‖c.1 i * x i‖ ^ 2 = _
  rw [norm_mul, norm_rootFamily, one_mul]

omit ha in
theorem poly_diagMul (c : rootFamily a) (x : EuclideanSpace ℂ ι) :
    poly a (diagMul c.1 x) = poly a x :=
  Finset.sum_congr rfl fun i _ => by
    change (c.1 i * x i) ^ a i = _
    rw [mul_pow, c.2 i, one_mul]

/-- **The map** `x ↦ (cᵢ xᵢ)` of the fibre. -/
def rootMap (c : rootFamily a) : C(Fibre a, Fibre a) where
  toFun x := Fibre.mk (diagMul c.1 x.val)
    (by rw [mem_openFibre, poly_diagMul, norm_diagMul]; exact x.poly_eq)
    (by rw [norm_diagMul]; exact x.norm_sq_le)
  continuous_toFun := Fibre.isEmbedding_val.continuous_iff.2
    ((continuous_diagMul c.1).comp Fibre.continuous_val)

theorem val_rootMap (c : rootFamily a) (x : Fibre a) :
    (rootMap c x).val = diagMul c.1 x.val := rfl

theorem rootMap_comp (c d : rootFamily a) : (rootMap c).comp (rootMap d) = rootMap (c * d) :=
  ContinuousMap.ext fun _ => Fibre.ext (PiLp.ext fun _ => (mul_assoc _ _ _).symm)

theorem rootMap_one : rootMap (1 : rootFamily a) = ContinuousMap.id (Fibre a) :=
  ContinuousMap.ext fun _ => Fibre.ext (PiLp.ext fun _ => one_mul _)

variable (a) in
/-- **The operators of the roots of unity** on `Hⁿ(V; ℝ)`, `c ↦ (x ↦ (cᵢ xᵢ))^*`. -/
def rootRep (n : ℕ) : rootFamily a →* Module.End ℝ (AbsH ℝ (Fibre a) n) where
  toFun c := absPull (rootMap c) n
  map_one' := LinearMap.ext fun x => by
    rw [rootMap_one]
    exact absPull_id n x
  map_mul' c d := LinearMap.ext fun x => by
    rw [mul_comm c d, ← rootMap_comp]
    exact (absPull_absPull _ _ n x).symm

variable (a) in
/-- The family with the entry `ζ` at `i₀` and `1` elsewhere. -/
def coordRoot [DecidableEq ι] (i₀ : ι) {ζ : ℂ} (hζ : ζ ^ a i₀ = 1) : rootFamily a :=
  ⟨WeightedCone.single i₀ ζ, WeightedCone.single_pow i₀ hζ⟩

/-! ### Transport from the set `P` -/

variable {n : ℕ} [DecidableEq ι] [hn : Fact (2 * Fintype.card ι = n + 3)]

/-- The isomorphism of the Čech cohomology of `P` with the singular cohomology of `V`. -/
def posToFibre (j : ℕ) : cohomology PUnit.{1} ↥(cone a).posSet ∅ (Smith.fieldCoeff.{0, 0} ℝ) j →ₗ[ℝ]
    AbsH ℝ (Fibre a) j :=
  absPull fibreIncl j ∘ₗ cechToAbs j ↥(cone a).posSet

include hn in
theorem bijective_posToFibre [Nonempty (Brieskorn a)] (j : ℕ) :
    Bijective (posToFibre (a := a) j) := by
  obtain ⟨e⟩ := nonempty_fibreEquivRePos (a := a) (n := n)
  exact (bijective_absPull_of_homotopyEquiv fibreEquivPosSet j).comp
    (bijective_cechToAbs j (WeightedCone.isOpen_rePos (cone a)) (fibreEquivPosSet.symm.trans e))

omit [DecidableEq ι] in
theorem posToFibre_diagEnd (j : ℕ) (c : rootFamily a)
    (x : cohomology PUnit.{1} ↥(cone a).posSet ∅ (Smith.fieldCoeff.{0, 0} ℝ) j) :
    posToFibre j (WeightedCone.diagEnd _ j c.1 c.2 x) = rootRep a j c (posToFibre j x) := by
  change absPull fibreIncl j (cechToAbs j _ _) = absPull (rootMap c) j (absPull fibreIncl j _)
  refine (congrArg _ (cechToAbs_naturality j (WeightedCone.diagMap c.1 c.2) x)).trans ?_
  rw [absPull_absPull, absPull_absPull]
  rfl

include hn in
/-- **The norm relation**: `1 + s + ⋯ + s^{a_i - 1} = 0` in positive degrees, for the operator `s`
of a primitive `a_i`-th root of unity on the `i`-th coordinate. -/
theorem sum_rootRep_pow_eq_zero [Nonempty (Brieskorn a)] (i₀ : ι) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (a i₀)) (j : ℕ) :
    ∑ i ∈ Finset.range (a i₀), rootRep a (j + 1) (coordRoot a i₀ hζ.pow_eq_one) ^ i = 0 := by
  have h := WeightedCone.sum_diagEnd_pow_eq_zero (a := a)
    (ha := fun _ => Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) (Smith.fieldCoeff.{0, 0} ℝ) i₀ rfl hζ j
  have hp (i : ℕ) (x) : posToFibre (a := a) (j + 1)
      ((WeightedCone.diagEnd (Smith.fieldCoeff.{0, 0} ℝ) (j + 1) (WeightedCone.single i₀ ζ)
        (WeightedCone.single_pow i₀ hζ.pow_eq_one) ^ i) x) =
      (rootRep a (j + 1) (coordRoot a i₀ hζ.pow_eq_one) ^ i) (posToFibre (j + 1) x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      exact posToFibre_diagEnd (j + 1) (coordRoot a i₀ hζ.pow_eq_one) _
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (bijective_posToFibre (a := a) (n := n) (j + 1)).2 y
  rw [LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => (hp i x).symm, ← map_sum,
    ← LinearMap.sum_apply, h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end TopComb.BrieskornFibres

namespace TopComb.WeightedCone

variable {K : Type} [Field K]

/-- **The exponents `(3, q, 2, …, 2)`** with `m + 2` entries: the reduced cohomology of `P(a)` is
concentrated in degree `m + 1` with dimension `2 (q - 1)`. -/
theorem isConcentrated_brieskorn_three_of {q : ℕ} (m : ℕ) :
    ∀ {κ : Type} [Fintype κ] {a : κ → ℕ} (ha : ∀ i, 1 ≤ a i) {u v : κ}, u ≠ v → a u = 3 → a v = q →
      (∀ j, j ≠ u → j ≠ v → a j = 2) → Fintype.card κ = m + 2 →
      IsConcentrated K ↥(brieskorn a ha).posSet (m + 1) (2 * (q - 1)) := by
  classical
  induction m with
  | zero =>
    intro κ _ a ha u v huv hu hv _ hcard
    have hcard' : Fintype.card {j // j ≠ u} = 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    have : Unique {j // j ≠ u} := (Fintype.card_eq_one_iff_nonempty_unique.1 hcard').some
    have h := isConcentrated_brieskorn_unique (K := K) (a := fun j : {j // j ≠ u} => a j.1)
      fun j => ha j.1
    rw [← Subsingleton.elim ⟨v, huv.symm⟩ default] at h
    simp only [hv] at h
    exact (isConcentrated_addPow_three h).of_homeomorph (splitPosSet a ha u (by norm_num) hu)
  | succ m ih =>
    intro κ _ a ha u v huv hu hv h₂ hcard
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ ({u, v} : Finset κ) := by
      by_contra! h
      have := Finset.card_le_card (fun i _ => h i : (Finset.univ : Finset κ) ⊆ {u, v})
      rw [Finset.card_univ, hcard] at this
      have := this.trans Finset.card_le_two
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₀
    refine isConcentrated_brieskorn_two ha i₀ (h₂ i₀ hi₀.1 hi₀.2)
      (ih (u := ⟨u, Ne.symm hi₀.1⟩) (v := ⟨v, Ne.symm hi₀.2⟩) _
        (fun h => huv (congrArg Subtype.val h)) hu hv
        (fun j hj hj' => h₂ j.1 (fun h => hj (Subtype.ext h)) fun h => hj' (Subtype.ext h)) ?_)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    omega

end TopComb.WeightedCone

namespace TopComb.BrieskornFibres

variable {ι : Type} [Fintype ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)] {n : ℕ} [DecidableEq ι]
  [hn : Fact (2 * Fintype.card ι = n + 3)]

include hn in
/-- **The real cohomology of the fibre** of `u³ + v^q + ∑ zⱼ²` with `m + 2` variables: in positive
degrees it is concentrated in degree `m + 1`, with dimension `2 (q - 1)`. -/
theorem finrank_absH_fibre [Nonempty (Brieskorn a)] {m : ℕ} (hm : Fintype.card ι = m + 2) {u v : ι}
    (huv : u ≠ v) (hu : a u = 3) (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (j : ℕ) :
    Module.Finite ℝ (AbsH ℝ (Fibre a) (j + 1)) ∧
      finrank ℝ (AbsH ℝ (Fibre a) (j + 1)) = if j = m then 2 * (a v - 1) else 0 := by
  have h := (WeightedCone.isConcentrated_brieskorn_three_of (K := ℝ) m
    (fun _ => Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) huv hu rfl h₂ hm).finite_and_finrank j
  let e := LinearEquiv.ofBijective _ (bijective_posToFibre (a := a) (n := n) (j + 1))
  have := h.1
  refine ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (h.2.trans ?_)⟩
  simp only [Nat.add_right_cancel_iff]

end TopComb.BrieskornFibres
