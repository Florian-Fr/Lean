module

public import TopComb.TransformationGroups.InverseBundleExample.DoubleCoverLineBundle
public import PaperLib.Topology.BorsukUlam.KuhnParity
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# A free involution without equivariant maps to finite-dimensional spheres

Let `C` be the group of order two. For a set `I` let `A(I)` be the one-point compactification of the
discrete space `I × C`; `C` acts freely on `I × C` and fixes the point `∞`. Let `S` be the
topological sum of the spheres `S⁰, S¹, S², …` with the antipodal involutions. We consider the free
`C`-space

  `Y = (A(I) × A(ℕ) ∖ {(∞, ∞)}) × S`, where `I` is an uncountable set.

There is no continuous map `f : Y → ℝⁿ ∖ {0}` with `f(g y) = sign(g) f(y)`
(`TopComb.DoubleCover.no_odd_map`): for all but countably many `i ∈ I` such a map satisfies
`f(i, g, d, s) = f(∞, d, s)` for all `g ∈ C`, `d ∈ ℕ × C` and `s ∈ S`. Hence `f(i, g, ∞, s)` does
not depend on `g`, and `s ↦ f(i, 1, ∞, s)` is an odd map from `S` to `ℝⁿ ∖ {0}`. This contradicts
the Borsuk–Ulam theorem.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction
open SignCharacter
open OnePoint (some)

namespace TopComb.DoubleCover

/-! ### One-point compactifications -/

/-- The discrete space `I × C₂`. -/
def Points (I : Type) : Type := I × C₂

instance (I : Type) : TopologicalSpace (Points I) := ⊥
instance (I : Type) : DiscreteTopology (Points I) := ⟨rfl⟩
instance (I : Type) [Countable I] : Countable (Points I) := inferInstanceAs (Countable (I × C₂))
instance (I : Type) [Infinite I] : Infinite (Points I) := inferInstanceAs (Infinite (I × C₂))

/-- The one-point compactification of `I × C₂`. -/
abbrev Fort (I : Type) : Type := OnePoint (Points I)

variable {I : Type}

/-- The translation of `I × C₂` by an element of `C₂`. -/
def shift (g : C₂) (p : Points I) : Points I := (p.1, g * p.2)

instance : MulAction C₂ (Fort I) where
  smul g a := OnePoint.map (shift g) a
  one_smul a := by
    induction a using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg OnePoint.some (Prod.ext rfl (one_mul p.2))
  mul_smul g h a := by
    induction a using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg OnePoint.some (Prod.ext rfl (mul_assoc g h p.2))

theorem smul_infty (g : C₂) : g • (OnePoint.infty : Fort I) = OnePoint.infty := rfl

theorem smul_coe (g : C₂) (p : Points I) :
    g • (p : Fort I) = (shift g p : Points I) := rfl

theorem smul_eq_infty_iff (g : C₂) (a : Fort I) : g • a = OnePoint.infty ↔ a = OnePoint.infty :=
  ⟨fun h ↦ by rw [← inv_smul_smul g a, h, smul_infty], fun h ↦ by rw [h, smul_infty]⟩

instance : ContinuousSMul C₂ (Fort I) := ⟨continuous_prod_of_discrete_left.2 fun g ↦ by
  change Continuous (OnePoint.map (shift g))
  refine OnePoint.continuous_map continuous_of_discreteTopology ?_
  rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
  exact Function.Injective.tendsto_cofinite fun p q h ↦ by
    have h1 : (p.1, g * p.2) = (q.1, g * q.2) := h
    exact Prod.ext (Prod.ext_iff.1 h1).1 (mul_left_cancel (Prod.ext_iff.1 h1).2)⟩

/-- The points of `I × C₂` converge to `∞` along the complements of finite sets. -/
theorem tendsto_coe : Tendsto (OnePoint.some : Points I → Fort I) cofinite (𝓝 OnePoint.infty) := by
  rw [← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

/-- Every function on `A(I)` is continuous on the complement of `∞`. -/
theorem continuousOn_compl_infty {Z : Type*} [TopologicalSpace Z] (f : Fort I → Z) :
    ContinuousOn f {a | a ≠ OnePoint.infty} := by
  intro a ha
  induction a using OnePoint.rec with
  | infty => exact absurd rfl ha
  | coe p =>
    refine ContinuousAt.continuousWithinAt ?_
    exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := f)).1
      continuous_of_discreteTopology.continuousAt

/-- If `f` is continuous on `A(I)`, then `f(p) = f(∞)` for all but countably many `p ∈ I × C₂`. -/
theorem countable_ne {Z : Type*} [TopologicalSpace Z] [T1Space Z] [FirstCountableTopology Z]
    {f : Fort I → Z} (hf : Continuous f) :
    {p : Points I | f p ≠ f OnePoint.infty}.Countable := by
  have h := ((hf.tendsto OnePoint.infty).comp tendsto_coe).countable_compl_preimage_ker
  rw [ker_nhds] at h
  exact h

/-! ### The space -/

/-- The sum of the spheres `Sⁿ⁻¹ ⊆ ℝⁿ`, `n ≥ 0`. -/
abbrev Spheres : Type := Σ n : ℕ, AntipodalSphere n

instance (n : ℕ) : SecondCountableTopology (AntipodalSphere n) :=
  inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

instance : ContinuousSMul C₂ Spheres := ⟨continuous_prod_of_discrete_left.2 fun g ↦
  continuous_sigma fun _ ↦ continuous_sigmaMk.comp (continuous_const_smul g)⟩

/-- The set of the points `(a, d, s)` with `(a, d) ≠ (∞, ∞)`. -/
def totalSet (I : Type) : SubMulAction C₂ ((Fort I × Fort ℕ) × Spheres) where
  carrier := {q | ¬ (q.1.1 = OnePoint.infty ∧ q.1.2 = OnePoint.infty)}
  smul_mem' g _ hq h := hq ⟨(smul_eq_infty_iff g _).1 h.1, (smul_eq_infty_iff g _).1 h.2⟩

/-- **The space** `Y = (A(I) × A(ℕ) ∖ {(∞, ∞)}) × S`. -/
abbrev Total (I : Type) : Type := totalSet I

/-- The point `(p, d, s)` with `p ∈ I × C₂`. -/
def leftPoint (p : Points I) (d : Fort ℕ) (s : Spheres) : Total I :=
  ⟨((p, d), s), fun h ↦ OnePoint.coe_ne_infty p h.1⟩

/-- The point `(a, d, s)` with `d ∈ ℕ × C₂`. -/
def rightPoint (a : Fort I) (d : Points ℕ) (s : Spheres) : Total I :=
  ⟨((a, d), s), fun h ↦ OnePoint.coe_ne_infty d h.2⟩

variable {Z : Type*} [TopologicalSpace Z] {f : Total I → Z}

/-- A continuous map satisfies `f(p, d, s) = f(∞, d, s)` for all `d ∈ ℕ × C₂` and `s ∈ S`, for all
but countably many `p ∈ I × C₂`. -/
theorem countable_exceptions [T2Space Z] [FirstCountableTopology Z] (hf : Continuous f) :
    {p : Points I | ∃ d s, f (rightPoint p d s) ≠ f (rightPoint OnePoint.infty d s)}.Countable := by
  obtain ⟨T, hT, hd⟩ := TopologicalSpace.exists_countable_dense Spheres
  have : Countable T := hT.to_subtype
  refine (countable_iUnion fun q : Points ℕ × T ↦ countable_ne (I := I)
    (f := fun a ↦ f (rightPoint a q.1 q.2)) (hf.comp ?_)).mono ?_
  · exact Continuous.subtype_mk (by fun_prop) _
  · rintro p ⟨d, s, h⟩
    by_contra h1
    simp only [mem_iUnion, not_exists] at h1
    refine h (congrFun (Continuous.ext_on hd (hf.comp ?_) (hf.comp ?_) fun s hs ↦ ?_) s)
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact not_not.1 (h1 (d, ⟨s, hs⟩))

/-- There is no continuous map without zeros from `S` to `ℝⁿ` with `f(g s) = sign(g) f(s)`, by the
Borsuk–Ulam theorem. -/
theorem no_odd_map_spheres {n : ℕ} (f : Spheres → EuclideanSpace ℝ (Fin n)) (hf : Continuous f)
    (h0 : ∀ s, f s ≠ 0) (hodd : ∀ (g : C₂) s, f (g • s) = zmod2Sign g • f s) : False := by
  let k : AntipodalSphere (n + 1) → AntipodalSphere n := fun x ↦
    ⟨‖f ⟨n + 1, x⟩‖⁻¹ • f ⟨n + 1, x⟩, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 _))])⟩
  have hc : Continuous fun x : AntipodalSphere (n + 1) ↦ f ⟨n + 1, x⟩ := hf.comp continuous_sigmaMk
  refine no_antipodal_map_sphere_succ n k
    (((hc.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (h0 _)).smul hc).subtype_mk _) fun g x ↦ ?_
  refine Subtype.ext ?_
  have h1 : f ⟨n + 1, g • x⟩ = zmod2Sign g • f ⟨n + 1, x⟩ := hodd g ⟨n + 1, x⟩
  rw [AntipodalSphere.val_smul]
  change ‖f ⟨n + 1, g • x⟩‖⁻¹ • f ⟨n + 1, g • x⟩ = zmod2Sign g • ‖f ⟨n + 1, x⟩‖⁻¹ • f ⟨n + 1, x⟩
  rw [h1, norm_smul, Real.norm_eq_abs, abs_zmod2Sign, one_mul, smul_comm]

/-- **There is no odd map** from `Y` to `ℝⁿ ∖ {0}` if the set `I` is uncountable. -/
theorem no_odd_map [Uncountable I] {n : ℕ} (f : Total I → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (h0 : ∀ y, f y ≠ 0)
    (hodd : ∀ (g : C₂) y, f (g • y) = zmod2Sign g • f y) : False := by
  obtain ⟨i, hi⟩ : ∃ i : I, ∀ (g : C₂) d s,
      f (rightPoint (OnePoint.some ((i, g) : Points I)) d s) =
        f (rightPoint OnePoint.infty d s) := by
    by_contra h
    push Not at h
    refine not_countable (α := I) (countable_univ_iff.1 (((countable_exceptions hf).image
      Prod.fst).mono fun i _ ↦ ?_))
    obtain ⟨g, d, s, h1⟩ := h i
    exact ⟨(i, g), ⟨d, s, h1⟩, rfl⟩
  have hl (p : Points I) : Continuous fun q : Fort ℕ × Spheres ↦ f (leftPoint p q.1 q.2) :=
    hf.comp (Continuous.subtype_mk (by fun_prop) _)
  have h1 (g : C₂) (s : Spheres) : f (leftPoint ((i, g) : Points I) OnePoint.infty s) =
      f (leftPoint ((i, 1) : Points I) OnePoint.infty s) := by
    have h2 (g : C₂) : Tendsto (fun d : Points ℕ ↦ f (rightPoint OnePoint.infty d s)) cofinite
        (𝓝 (f (leftPoint ((i, g) : Points I) OnePoint.infty s))) := by
      have h3 := (((hl (i, g)).comp (Continuous.prodMk_left s)).tendsto OnePoint.infty).comp
        (tendsto_coe (I := ℕ))
      exact h3.congr fun d ↦ hi g d s
    exact tendsto_nhds_unique (h2 g) (h2 1)
  refine no_odd_map_spheres (fun s ↦ f (leftPoint ((i, 1) : Points I) OnePoint.infty s))
    ((hl (i, 1)).comp (Continuous.prodMk_right _)) (fun s ↦ h0 _) fun g s ↦ ?_
  rw [← hodd]
  refine (h1 (g * 1) (g • s)).symm.trans (congrArg f (Subtype.ext ?_))
  rfl

end TopComb.DoubleCover
