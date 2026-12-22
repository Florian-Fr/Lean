module

public import TopComb.Index.EquivHopf.ManifoldOrientation
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Chapter 2, §2.3. Reflection of the circle

For conjugation on the complex unit circle, the identity and the constant map at `1`
are equivariant. Their degrees differ by one, and the two restrictions to the fixed set
cannot be joined by an equivariant homotopy (Example 2.1, p. 39).
-/

@[expose] public section

noncomputable section

open TauCeti Set Module unitInterval

namespace KushkuleyBalanov

/-- The order two group in the circle example. -/
abbrev ReflectionGroup := Multiplicative (ZMod 2)

/-- Inversion on the complex unit circle is reflection in the real axis. -/
def reflectionAction : ReflectionGroup →* Equiv.Perm Circle where
  toFun g := if g = 1 then Equiv.refl Circle else Equiv.inv Circle
  map_one' := by simp; rfl
  map_mul' := by
    intro g h
    by_cases hg : g = 1
    · subst g
      simp [show Equiv.refl Circle = 1 by rfl]
    by_cases hh : h = 1
    · subst h
      simp [show Equiv.refl Circle = 1 by rfl]
    have hgh : g * h = 1 :=
      (by decide : ∀ a b : ReflectionGroup, a ≠ 1 → b ≠ 1 → a * b = 1) g h hg hh
    ext x
    simp [hg, hh, hgh]

theorem reflectionAction_apply {g : ReflectionGroup} (hg : g ≠ 1) (x : Circle) :
    reflectionAction g x = x⁻¹ := by simp [reflectionAction, hg]

theorem continuous_reflectionAction (g : ReflectionGroup) : Continuous (reflectionAction g) := by
  by_cases hg : g = 1
  · subst g
    rw [map_one]
    exact continuous_id
  · simp_rw [show ⇑(reflectionAction g) = Inv.inv from funext (reflectionAction_apply hg)]
    exact continuous_inv

/-- The exceptional set consists of the points with nontrivial stabilizer. -/
def reflectionFixed : Set Circle := {x | ∃ g ≠ (1 : ReflectionGroup), reflectionAction g x = x}

theorem reflectionFixed_eq : reflectionFixed = {1, -1} := by
  ext x
  constructor
  · rintro ⟨g, hg, hx⟩
    rw [reflectionAction_apply hg] at hx
    have hs : (x : ℂ) ^ 2 = 1 := by
      rw [sq, ← Circle.coe_mul, show x * x = 1 by simpa only [hx] using inv_mul_cancel x]
      rfl
    rcases sq_eq_one_iff.mp hs with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · intro hx
    have hg : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    refine ⟨_, hg, ?_⟩
    rw [reflectionAction_apply hg]
    rcases (show x = 1 ∨ x = -1 from hx) with rfl | rfl <;> simp

theorem reflectionAction_fixed (g : ReflectionGroup) (x : reflectionFixed) :
    reflectionAction g x = x := by
  by_cases hg : g = 1
  · rw [hg, map_one]; rfl
  obtain ⟨h, hh, hfix⟩ := x.property
  rw [reflectionAction_apply hh] at hfix
  exact (reflectionAction_apply hg x).trans hfix

private theorem circle_neg_one_ne_one : (-1 : Circle) ≠ 1 := by
  intro h
  have : (-1 : ℂ) = 1 := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at this

/-- The homological orientation parameter in Example 2.1 exists. -/
theorem nonempty_circle_orientation :
    Nonempty (HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1) := by
  have hv : finrank ℝ ℂ = 0 + 1 + 1 := Complex.finrank_real_complex
  let : Fact (finrank ℝ ℂ = 0 + 1 + 1) := ⟨hv⟩
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := ℂ) hv
  exact ⟨TopComb.EquivHopf.orientationOfFundamentalClass (EuclideanSpace ℝ (Fin 1))
    (TopComb.EquivHopf.isFundamentalClass_sphereClass o)⟩

/-- **Example 2.1.** For the reflection action, two equivariant maps have degrees `1`
and `0`. There is no equivariant homotopy on the exceptional set. Here equivariance
requires that the homotopy take values in the fixed set, since its domain is fixed. -/
theorem example_2_1 (o : HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1) :
    ∃ φ ψ : C(Circle, Circle),
      (∀ g x, φ (reflectionAction g x) = reflectionAction g (φ x)) ∧
      (∀ g x, ψ (reflectionAction g x) = reflectionAction g (ψ x)) ∧
      o.degree o (by simp) φ = 1 ∧ o.degree o (by simp) ψ = 0 ∧
      ¬ ∃ H : C(reflectionFixed × I, Circle),
        (∀ x : reflectionFixed, H (x, 0) = φ x) ∧ (∀ x : reflectionFixed, H (x, 1) = ψ x) ∧
          ∀ g p, reflectionAction g (H p) = H p := by
  have h1 : (1 : Circle) ∈ reflectionFixed := by simp [reflectionFixed_eq]
  have hm : (-1 : Circle) ∈ reflectionFixed := by simp [reflectionFixed_eq]
  refine ⟨ContinuousMap.id Circle, ContinuousMap.const Circle 1, fun _ _ => rfl,
    fun g _ => (reflectionAction_fixed g ⟨1, h1⟩).symm, o.degree_id _, ?_, ?_⟩
  · by_contra h
    obtain ⟨_, hx⟩ := o.surjective_of_degree_ne_zero o (by simp) (by simp)
      (ContinuousMap.const Circle 1).continuous.isProperMap h (-1)
    exact circle_neg_one_ne_one hx.symm
  · rintro ⟨H, h₀, h₁, hfix⟩
    let x : reflectionFixed := ⟨-1, hm⟩
    let p : I → Circle := fun t => H (x, t)
    have hp : Continuous p := H.continuous.comp (continuous_const.prodMk continuous_id)
    have hs : range p ⊆ reflectionFixed := by
      rintro _ ⟨t, rfl⟩
      exact ⟨Multiplicative.ofAdd 1, by decide, hfix _ _⟩
    have hf : reflectionFixed.Finite := by rw [reflectionFixed_eq]; exact toFinite _
    have he : p 0 = p 1 := (isPreconnected_range hp).isDiscrete_iff_subsingleton.mp
      (hf.subset hs).isDiscrete (mem_range_self 0) (mem_range_self 1)
    exact circle_neg_one_ne_one (((h₀ x).symm.trans he).trans (h₁ x))

/-- The congruence modulo the group order fails without the homotopy on the fixed set. -/
theorem example_2_1_not_congruent :
    ∃ (o : HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1)
      (φ ψ : C(Circle, Circle)),
      (∀ g x, φ (reflectionAction g x) = reflectionAction g (φ x)) ∧
      (∀ g x, ψ (reflectionAction g x) = reflectionAction g (ψ x)) ∧
      ¬ (Fintype.card ReflectionGroup : ℤ) ∣ o.degree o (by simp) φ - o.degree o (by simp) ψ := by
  obtain ⟨o⟩ := nonempty_circle_orientation
  obtain ⟨φ, ψ, hφ, hψ, dφ, dψ, -⟩ := example_2_1 o
  refine ⟨o, φ, ψ, hφ, hψ, ?_⟩
  rw [dφ, dψ, show Fintype.card ReflectionGroup = 2 by simp [ReflectionGroup]]
  norm_num

end KushkuleyBalanov
