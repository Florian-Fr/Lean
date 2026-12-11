module

public import Trapezoid.Defs
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section

/-! # Regular maps and passage to an affine chart -/

noncomputable section
namespace Trapezoid

variable {d n k : ℕ}

/-- Definition 8. A continuous map is `k`-regular if every configuration of `k` distinct
source points has linearly independent images. -/
def IsKRegular (k : ℕ) (f : E d → E n) : Prop :=
  Continuous f ∧ ∀ x : Fin k → E d, Function.Injective x → LinearIndependent ℝ (f ∘ x)

/-- An affinely `j`-regular map takes `j+1` distinct source points to an affinely independent
family. -/
def IsAffRegular (j : ℕ) (g : E d → E n) : Prop :=
  Continuous g ∧ ∀ x : Fin (j+1) → E d, Function.Injective x → AffineIndependent ℝ (g ∘ x)

/-- Positive-dimensional Euclidean space contains a coordinate line. -/
theorem infinite_space (hd : 1 ≤ d) : Infinite (E d) := by
  let j : Fin d := ⟨0, hd⟩
  apply Infinite.of_injective (EuclideanSpace.single j : ℝ → E d)
  intro a b eq
  simpa [PiLp.single_apply] using congrArg (fun u : E d => u j) eq

private def dropCoord (j : Fin (n+1)) (p : E (n+1)) : E n :=
  WithLp.toLp 2 (fun i => p (j.succAbove i))

private def addCoord (j : Fin (n+1)) (p : E n) : E (n+1) :=
  WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) 1 (fun i => p i))

private theorem continuous_dropCoord (j : Fin (n+1)) : Continuous (dropCoord j) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ => PiLp.continuous_apply _ _ _

private theorem continuous_addCoord (j : Fin (n+1)) : Continuous (addCoord j) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  refine (Fin.forall_iff_succAbove j).2 ⟨?_, fun i => ?_⟩
  · simpa only [Fin.insertNth_apply_same] using (continuous_const : Continuous fun _ : E n => (1 : ℝ))
  · simpa only [Fin.insertNth_apply_succAbove] using (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)

private theorem weighted_coord {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → E n) (j : Fin n) :
    (∑ i ∈ s, w i • v i) j = ∑ i ∈ s, w i * v i j := by
  change (EuclideanSpace.proj j) (∑ i ∈ s, w i • v i) = _
  rw [map_sum]
  simp

/-- On the affine hyperplane with coordinate `j` equal to one, a linear dependence
has coefficient sum zero; its remaining coordinates record the affine dependence. -/
private theorem linearIndependent_chart_iff {ι : Type*} (j : Fin (n+1)) (v : ι → E (n+1))
    (h1 : ∀ i, v i j = 1) :
    LinearIndependent ℝ v ↔ AffineIndependent ℝ (fun i => dropCoord j (v i)) := by
  constructor
  · intro h
    apply affineIndependent_iff.mpr
    intro s w hsum hvec
    apply linearIndependent_iff'.mp h s w
    ext l
    rcases Fin.eq_self_or_eq_succAbove j l with eq | ⟨i, rfl⟩
    · rw [eq, weighted_coord]
      simpa only [h1, mul_one, PiLp.zero_apply] using hsum
    · have hh := congrArg (fun p : E n => p i) hvec
      simpa only [weighted_coord, dropCoord, PiLp.toLp_apply, PiLp.zero_apply] using hh
  · intro h
    apply linearIndependent_iff'.mpr
    intro s w hw
    apply affineIndependent_iff.mp h s w
    · have hh := congrArg (fun p : E (n+1) => p j) hw
      simpa only [weighted_coord, h1, mul_one, PiLp.zero_apply] using hh
    · ext i
      have hh := congrArg (fun p : E (n+1) => p (j.succAbove i)) hw
      simpa only [weighted_coord, dropCoord, PiLp.toLp_apply, PiLp.zero_apply] using hh

private theorem kRegular_of_affRegular {g : E d → E n} (hg : IsAffRegular k g) :
    ∃ f : E d → E (n+1), IsKRegular (k+1) f := by
  let j := Fin.last n
  refine ⟨addCoord j ∘ g, (continuous_addCoord j).comp hg.1, fun x hx => ?_⟩
  apply (linearIndependent_chart_iff j _ (fun _ => by simp [Function.comp_def, addCoord])).mpr
  simpa [Function.comp_def, dropCoord, addCoord] using hg.2 x hx

private theorem affRegular_of_kRegular {f : E d → E (n+1)} (hf : IsKRegular (k+1) f) :
    ∃ g : E d → E n, IsAffRegular k g := by
  classical
  by_cases hex : ∃ x : Fin (k+1) → E d, Function.Injective x
  · obtain ⟨x, hx⟩ := hex
    let a := x 0
    have hne : f a ≠ 0 := (hf.2 x hx).ne_zero 0
    obtain ⟨j, hj⟩ : ∃ j : Fin (n+1), f a j ≠ 0 := by
      by_contra! h
      exact hne (by ext j; exact h j)
    have ho : IsOpen {z : E d | f z j ≠ 0} :=
      isOpen_ne.preimage ((PiLp.continuous_apply 2 _ j).comp hf.1)
    obtain ⟨r, hr, incl⟩ := Metric.isOpen_iff.mp ho a hj
    let e : OpenPartialHomeomorph (E d) (E d) := OpenPartialHomeomorph.univBall a r
    have src (z : E d) : z ∈ e.source := by simp [e]
    have ec : Continuous e := OpenPartialHomeomorph.continuous_univBall a r
    have ei : Function.Injective e := fun z z' heq => e.injOn (src z) (src z') heq
    let u (z : E d) := f (e z)
    have uc : Continuous u := hf.1.comp ec
    have hcoord (z : E d) : u z j ≠ 0 := incl (by
      simpa only [e, OpenPartialHomeomorph.univBall_target a hr] using e.map_source (src z))
    let normalized (z : E d) := (u z j)⁻¹ • u z
    have norm_cont : Continuous normalized :=
      (((PiLp.continuous_apply 2 _ j).comp uc).inv₀ hcoord).smul uc
    refine ⟨dropCoord j ∘ normalized, (continuous_dropCoord j).comp norm_cont, fun ys hys => ?_⟩
    have hone (i : Fin (k+1)) : normalized (ys i) j = 1 := by
      change (u (ys i) j)⁻¹ * u (ys i) j = 1
      exact inv_mul_cancel₀ (hcoord _)
    apply (linearIndependent_chart_iff j (normalized ∘ ys) hone).mp
    have ind := hf.2 (e ∘ ys) (ei.comp hys)
    exact ind.units_smul (fun i => Units.mk0 (u (ys i) j)⁻¹ (inv_ne_zero (hcoord _)))
  · exact ⟨fun _ => 0, continuous_const, fun x hx => (hex ⟨x, hx⟩).elim⟩

/-- Lemma 10. Homogenizing an affinely regular map adds one coordinate. A regular map gives
a projective affine chart on a ball, which is homeomorphic to the whole source space. -/
theorem lemma10 (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∃ f : E d → E n, IsKRegular k f) ↔ ∃ g : E d → E (n-1), IsAffRegular (k-1) g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨fun ⟨_, hf⟩ => affRegular_of_kRegular hf, fun ⟨_, hg⟩ => kRegular_of_affRegular hg⟩

end Trapezoid
