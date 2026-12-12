module

public import Trapezoid.HurwitzRadon
public import Trapezoid.HurwitzBinary
public import Trapezoid.TestMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! # The trapezoid and collinearity theorems -/

noncomputable section
namespace Trapezoid

open TauCeti
open TopComb.Examples
open TopComb (DisjointBits)

private theorem sphere_nonzero {q : ℕ} (z : Sphere q) : z.val ≠ 0 := by
  have hz : ‖z.val‖ = 1 := by simp
  intro h
  simp [h] at hz

private theorem continuous_bilinear {r d : ℕ} (B : E r →ₗ[ℝ] E d →ₗ[ℝ] E d) :
    Continuous (fun v : E r × E d => B v.1 v.2) := by
  have : IsModuleTopology ℝ (E r) := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology ℝ (E d) := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.continuous_bilinear_of_finite_left B

private theorem exact_of_bilinear {d q : ℕ} (hd : 0 < d) (bits : DisjointBits (2*d) q)
    (B : E (q+1) →ₗ[ℝ] E d →ₗ[ℝ] E d) (hB : ∀ z x, ‖B z x‖ = ‖z‖ * ‖x‖)
    (f : E d → E (2*d+q)) (hc : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f := by
  apply trapezoid_of_oddFamily hd bits (fun z x => B z.val x) ?_ ?_ ?_ ?_ f hc hi
  · exact (continuous_bilinear B).comp
      (continuous_subtype_val.prodMap continuous_id)
  · exact fun z => normMultiplicative_injective hB (sphere_nonzero z)
  · simp
  · intro z x
    change B (-z.val) x = -(B z.val x)
    simp

private theorem exact_of_composite {d p q : ℕ} (hd : 0 < d)
    (hmp : DisjointBits (2*d) p) (hmq : DisjointBits (2*d) q) (hpq : DisjointBits p q)
    (hsmall : p+1 ≤ q+1) (B : E (q+1) →ₗ[ℝ] E d →ₗ[ℝ] E d)
    (hB : ∀ z x, ‖B z x‖ = ‖z‖ * ‖x‖)
    (f : E d → E (2*d+p+q)) (hc : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f := by
  obtain ⟨i,hinj⟩ := exists_euclidean_inclusion hsmall
  let C : (Sphere p × Sphere q) → E d → E d := fun w x =>
    B (i w.1.val) (B w.2.val x)
  apply trapezoid_of_bioddFamily hd hmp hmq hpq C ?_ ?_ ?_ ?_ ?_ f hc hi
  · have hBc := continuous_bilinear B
    have hp₁ : Continuous (fun v : (Sphere p × Sphere q) × E d => i v.1.1.val) :=
      i.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp continuous_fst.fst)
    have hp₂ : Continuous (fun v : (Sphere p × Sphere q) × E d => B v.1.2.val v.2) :=
      hBc.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)
    exact hBc.comp (hp₁.prodMk hp₂)
  · intro w
    apply (normMultiplicative_injective hB ?_).comp (normMultiplicative_injective hB (sphere_nonzero w.2))
    intro hn
    exact sphere_nonzero w.1 (hinj (hn.trans i.map_zero.symm))
  · simp [C]
  · intro u v x
    change B (i (-u.val)) (B v.val x) = -(B (i u.val) (B v.val x))
    simp
  · intro u v x
    change B (i u.val) (B (-v.val) x) = -(B (i u.val) (B v.val x))
    simp

private theorem lower_target {d n N : ℕ} (h : n ≤ N)
    (f : E d → E n) (hf : Continuous f) (hi : Function.Injective f)
    (atN : ∀ g : E d → E N, Continuous g → Function.Injective g →
      InscribesTrapezoid g ∨ ThreeCollinear g) : InscribesTrapezoid f ∨ ThreeCollinear f := by
  obtain ⟨i,hinj⟩ := exists_euclidean_inclusion h
  exact dichotomy_of_linear_comp f i hinj (atN (i ∘ f) (i.continuous_of_finiteDimensional.comp hf) (hinj.comp hi))

/-- Theorem 1. The Hurwitz–Radon bound for an inscribed trapezoid or collinear triple. -/
theorem thm1 {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ 2*d + radonHurwitz d - 1)
    (f : E d → E n) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f := by
  let q := radonHurwitz d - 1
  have hp := rho_pos hd
  have hq : q+1 = radonHurwitz d := Nat.sub_add_cancel hp
  obtain ⟨B,hB⟩ : ∃ B : E (q+1) →ₗ[ℝ] E d →ₗ[ℝ] E d, ∀ z x, ‖B z x‖ = ‖z‖ * ‖x‖ := by
    rw [hq]
    exact exists_normMultiplicative_bilinear hd
  apply lower_target (N := 2*d+q) (by omega) f hf hi
  exact exact_of_bilinear hd (main_disjointBits hd) B hB

/-- Theorem 3. Replacing the Hurwitz–Radon number by its least power-of-two
upper bound gives the refined dimension bound. -/
theorem thm3 {d n : ℕ} (hd : 1 ≤ d)
    (hn : n ≤ 2*d + 2^Nat.clog 2 (radonHurwitz d) - 1)
    (f : E d → E n) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f := by
  change n ≤ 2*d + ceilingRho d - 1 at hn
  let p := ceilingRho d - radonHurwitz d
  let q := radonHurwitz d - 1
  have hρ := rho_pos hd
  have hr : radonHurwitz d ≤ ceilingRho d := Nat.le_pow_clog (by decide) _
  have hq : q+1 = radonHurwitz d := Nat.sub_add_cancel hρ
  obtain ⟨B,hB⟩ : ∃ B : E (q+1) →ₗ[ℝ] E d →ₗ[ℝ] E d, ∀ z x, ‖B z x‖ = ‖z‖ * ‖x‖ := by
    rw [hq]
    exact exists_normMultiplicative_bilinear hd
  obtain ⟨hpq,hpm,hqm⟩ := refined_disjointBits hd
  apply lower_target (N := 2*d+p+q) (by dsimp [p,q]; omega) f hf hi
  exact exact_of_composite hd hpm.symm hqm.symm hpq (by simpa only [hq] using refined_input_le hd) B hB

/-- Theorem 1 with the trapezoid required to be noncollinear. -/
theorem thm1_nondegenerate {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ 2*d + radonHurwitz d - 1)
    (f : E d → E n) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesNondegenerateTrapezoid f ∨ ThreeCollinear f :=
  (nondegenerate_or_collinear_iff f).mpr (thm1 hd hn f hf hi)

/-- Theorem 3 with the trapezoid required to be noncollinear. -/
theorem thm3_nondegenerate {d n : ℕ} (hd : 1 ≤ d)
    (hn : n ≤ 2*d + 2^Nat.clog 2 (radonHurwitz d) - 1)
    (f : E d → E n) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesNondegenerateTrapezoid f ∨ ThreeCollinear f :=
  (nondegenerate_or_collinear_iff f).mpr (thm3 hd hn f hf hi)

end Trapezoid
