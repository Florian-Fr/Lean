module

public import TopComb.Cohomology.Powers
public import TauCeti.Topology.VectorBundle.Thom.Bijective
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Orientation.Cover.FundamentalGroup
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.Smul
import all TauCeti.Topology.VectorBundle.EulerClass
public import TopComb.Cohomology.Generated

public section

/-!
# Euler classes and periodicity

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/EulerPeriodicity.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Bundle Module Postnikov Set
attribute [local instance 1500] ModuleCat.instLinear

/-- Positive-degree cohomology of a punctured real vector space away from its sphere degree. -/
theorem punctured_cohomology_vanishes (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (k : ℕ) (hk : k ≠ 0) (hd : k + 1 ≠ finrank ℝ V) :
    IsZero (Class {v : V // v ≠ 0} ℤ k) := by
  let P := TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)
  have h₁ := isZero_singularCohomology_of_contractibleSpace integers ℤ integers (TopCat.of V) hk
  have h₂ := isZero_singularCohomology_complSingleton_of_ne integers integers
    (OpenPartialHomeomorph.refl V) (mem_univ (0 : V)) rfl hd
  have ex := P.singularCohomology_exact_subspace integers ℤ integers k (k+1) rfl
  have hepi : Epi (TopCat.singularCohomologyMap (R := integers) (k := ℤ) (M := integers) P.map k) :=
    ex.epi_f (h₂.eq_of_tgt _ _)
  exact @IsZero.of_epi _ _ _ _ _ _ hepi h₁

section Bundle
variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The zero section and projection are homotopy inverses by scalar contraction. -/
private def zeroEquiv : ContinuousMap.HomotopyEquiv B (TotalSpace F E) where
  toFun := (zeroSectionHom F E).hom
  invFun := (thomPairProj F E).hom
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun z => TotalSpace.mk' F z.2.proj ((z.1 : ℝ) • z.2.2)
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul_totalSpace continuous_snd
    map_zero_left := fun z => congrArg (TotalSpace.mk' F z.proj) (zero_smul ℝ z.2)
    map_one_left := fun z => congrArg (TotalSpace.mk' F z.proj) (one_smul ℝ z.2) }⟩

omit [FiniteDimensional ℝ F] in
private theorem zeroSection_iso (m : ℕ) : IsIso
    (TopCat.singularCohomologyMap (R := integers) (k := ℤ) (M := integers) (zeroSectionHom F E) m) :=
  (zeroEquiv (F := F) (E := E)).isIso_singularCohomologyMap integers ℤ integers m

/-- Below the rank, vanishing on the punctured total space implies vanishing on the base. -/
theorem base_vanishes_below_rank {m : ℕ} (hm : m < finrank ℝ F)
    (hv : IsZero (Class (zeroSectionCompl F E) ℤ m)) : IsZero (Class B ℤ m) := by
  let P := thomPair F E
  have : Epi (P.singularCohomologyπ integers ℤ integers m) :=
    (P.singularCohomology_exact_space integers ℤ integers m).epi_f (hv.eq_of_tgt _ _)
  have ht := IsZero.of_epi (P.singularCohomologyπ integers ℤ integers m)
    (isZero_singularCohomology_thomPair (F := F) (E := E) integers integers hm)
  have := zeroSection_iso (F := F) (E := E) m
  exact IsZero.of_epi (TopCat.singularCohomologyMap (zeroSectionHom F E) m) ht

private theorem multiplication_int : multiplication ℤ = (ρ_ integers).hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change a * b = b • a
  simp [mul_comm]

omit [FiniteDimensional ℝ F] in
/-- Forgetting supports in the Thom isomorphism and restricting along the zero section
is right cup multiplication by the Euler class. -/
theorem euler_thom_cup {r p m : ℕ} (h : p+r=m)
    (u : (thomPair F E).singularCohomology integers ℤ integers r) (a : Class B ℤ p) :
    eulerClass integers ℤ integers F E m (thomMap F E integers r p m h u a) =
      cup (multiplication ℤ) h a (eulerClass integers ℤ integers F E r u) := by
  rw [thomMap_apply, eulerClass_def, ConcreteCategory.comp_apply, TopPair.singularCohomologyπ_singularCup,
    ← TopCat.singularCup_naturality, eulerClass_def, ConcreteCategory.comp_apply, cup, multiplication_int]
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    show zeroSectionHom F E ≫ thomPairProj F E = 𝟙 (TopCat.of B) from rfl,
    TopCat.singularCohomologyMap_id]
  rfl

/-- If two consecutive cohomology groups of the punctured bundle vanish, the Euler class
induces an isomorphism across the corresponding degrees of the base. -/
theorem euler_cup_bijective [CompactSpace B] (hr : 2 ≤ finrank ℝ F)
    {u : (thomPair F E).singularCohomology integers ℤ integers (finrank ℝ F)}
    (hu : IsThomClass F E u) {k p m : ℕ} (h : p+finrank ℝ F=m) (hk : k+1=m)
    (hk₀ : IsZero (Class (zeroSectionCompl F E) ℤ k))
    (hm₀ : IsZero (Class (zeroSectionCompl F E) ℤ m)) :
    Function.Bijective (fun a : Class B ℤ p => cup (multiplication ℤ) h a
      (eulerClass integers ℤ integers F E _ u)) := by
  let P := thomPair F E
  have : Mono (P.singularCohomologyπ integers ℤ integers m) :=
    (P.singularCohomology_exact_relative integers ℤ integers k m hk).mono_g (hk₀.eq_of_src _ _)
  have : Epi (P.singularCohomologyπ integers ℤ integers m) :=
    (P.singularCohomology_exact_space integers ℤ integers m).epi_f (hm₀.eq_of_tgt _ _)
  have := zeroSection_iso (F := F) (E := E) m
  have : IsIso (P.singularCohomologyπ integers ℤ integers m) := isIso_of_mono_of_epi _
  have he : Function.Bijective (eulerClass integers ℤ integers F E m) :=
    (ConcreteCategory.isIso_iff_bijective _).mp (by rw [eulerClass_def]; infer_instance)
  simpa only [Function.comp_def, euler_thom_cup] using he.comp (hu.bijective_thomMap integers hr h)

end Bundle

/-- One integral class generates, with infinite order, each of the groups in degrees
`r, 2r, …, nr`. The exponent in `posPower` is indexed starting at zero. -/
@[expose] def IntegralPowerGenerators (X : Type) [TopologicalSpace X] (r n : ℕ) : Prop :=
  ∃ x : Class X ℤ r, ∀ l, l < n → Function.Bijective
    (fun c : ℤ => c • posPower x l)

/-- Passing from generators to the nonvanishing input used in the vertex estimates of
[2609.10402]. -/
theorem IntegralPowerGenerators.hasPower {X : Type} [TopologicalSpace X] {r n : ℕ}
    (h : IntegralPowerGenerators X r n) : HasPower X ℤ r n := by
  obtain ⟨x,hx⟩ := h
  rintro l rfl
  refine ⟨x, fun hz => one_ne_zero ((hx l (by omega)).1 (a₁ := 1) (a₂ := 0) ?_)⟩
  simp [hz]

/-- The degree-zero unit generates the integral cohomology of a path-connected space. -/
theorem integral_unit_bijective (B : Type) [TopologicalSpace B] [PathConnectedSpace B] :
    Function.Bijective (fun c : ℤ => c • (TopCat.of B).singularCohomologyZeroOne (k := ℤ)) := by
  let b : TopCat.of B := Classical.arbitrary B
  constructor
  · intro a c h
    have he := congrArg (singularCohomologyZeroEval (k := ℤ) b) h
    simpa using he
  · intro u
    let c := singularCohomologyZeroEval (k := ℤ) b u
    refine ⟨c, ?_⟩
    exact (int_smul_eq_zsmul _ c _).symm.trans
      (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (k := ℤ) b u).symm

private theorem cup_int_smul_left {B : Type} [TopologicalSpace B] {p q m : ℕ}
    (c : ℤ) (h : p+q=m) (a : Class B ℤ p) (b : Class B ℤ q) :
    cup (multiplication ℤ) h (c • a) b = c • cup (multiplication ℤ) h a b := by
  let f : Class B ℤ p →+ Class B ℤ m := {
    toFun := fun z => cup (multiplication ℤ) h z b
    map_zero' := by simp [cup]
    map_add' := fun _ _ => by simp [cup] }
  exact map_zsmul f c a

private theorem bijective_cast_smul {B : Type} [TopologicalSpace B] {p q : ℕ}
    (h : p=q) (x : Class B ℤ p) (hx : Function.Bijective (fun c : ℤ => c • x)) :
    Function.Bijective (fun c : ℤ => c • cast (congrArg (fun d => ↥(Class B ℤ d)) h) x) := by
  subst q
  exact hx

/-- Iterated Euler isomorphisms send the integral generator in degree zero to the
positive cup powers, including the top one. -/
theorem generators_of_cup_periodicity {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
    {r n : ℕ} (x : Class B ℤ r)
    (step : ∀ {p m} (h : p+r=m), m ≤ r*n →
      Function.Bijective (fun a : Class B ℤ p => cup (multiplication ℤ) h a x)) :
    IntegralPowerGenerators B r n := by
  refine ⟨x, fun l => ?_⟩
  induction l with
  | zero =>
    intro hl
    have hr : r ≤ r*n := by simpa using Nat.mul_le_mul_left r (show 1 ≤ n by omega)
    have h := (step (Nat.zero_add r) hr).comp (integral_unit_bijective B)
    have hm : multiplication ℤ = (λ_ integers).hom := multiplication_int.trans (by monoidal)
    have hu : cup (multiplication ℤ) (Nat.zero_add r) (TopCat.of B).singularCohomologyZeroOne x = x := by
      rw [cup, hm]
      exact (TopCat.of B).singularCup_singularCohomologyZeroOne_left (Nat.zero_add r) x
    apply bijective_cast_smul (p := r) (q := r*(0+1)) (by simp) x
    convert h using 1
    funext c
    exact ((cup_int_smul_left c (Nat.zero_add r) (TopCat.of B).singularCohomologyZeroOne x).trans
      (congrArg (fun z : Class B ℤ r => c • z) hu)).symm
  | succ l ih =>
    intro hl
    have hm := Nat.mul_le_mul_left r (show l+1+1 ≤ n by omega)
    have h := (step (Nat.mul_succ r (l+1)).symm hm).comp
      (ih (by omega))
    simpa only [Function.comp_def, posPower, cup_int_smul_left] using h

/-- A periodicity isomorphism propagates vanishing from the first `r-1` positive degrees
through all degrees in the same residue classes. -/
theorem vanishing_of_cup_periodicity {B : Type} [TopologicalSpace B] {r N : ℕ} (hr : 0 < r)
    (x : Class B ℤ r) (low : ∀ m, 0 < m → m < r → m ≤ N → IsZero (Class B ℤ m))
    (step : ∀ {p m} (h : p+r=m), m ≤ N →
      Function.Bijective (fun a : Class B ℤ p => cup (multiplication ℤ) h a x))
    (m : ℕ) (hm : m ≤ N) (hdiv : ¬r ∣ m) : IsZero (Class B ℤ m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < r
    · apply low _ _ h hm
      exact Nat.pos_of_ne_zero fun e => hdiv (e ▸ dvd_zero r)
    have he : m-r+r=m := Nat.sub_add_cancel (by omega)
    have hz := ih (m-r) (by omega) (by omega) (fun ht => hdiv (he ▸ dvd_add ht (dvd_refl r)))
    have := ModuleCat.isZero_iff_subsingleton.mp hz
    have : Subsingleton (Class B ℤ m) :=
      ⟨fun a b => by
        obtain ⟨c,rfl⟩ := (step he hm).2 a
        obtain ⟨d,rfl⟩ := (step he hm).2 b
        rw [Subsingleton.elim c d]⟩
    exact ModuleCat.isZero_of_subsingleton _

end TopComb.Geometry
