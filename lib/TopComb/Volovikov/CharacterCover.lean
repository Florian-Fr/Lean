module

public import TopComb.Volovikov.Characters
import Mathlib.Topology.UrysohnsLemma

public section

/-!
# Finite character covers of compact spaces

Suppose an elementary abelian group acts on a compact Hausdorff space without
a global fixed point. Each orbit contains two points separated by a continuous
real function. Fourier inversion on the translates of that function gives a
nontrivial character coefficient that detects the orbit. Compactness provides
a finite family of such coefficients with no common zero.
-/

noncomputable section

open scoped BigOperators

namespace TopComb.Volovikov

open Multiplicative

private abbrev stdChar {p : ℕ} [NeZero p] : AddChar (ZMod p) ℂ := ZMod.stdAddChar

section Fourier

variable {p : ℕ} [NeZero p] {G Y : Type} [Group G] [Fintype G]
  [TopologicalSpace Y] [MulAction G Y]

/-- The Fourier coefficient of the translates of a real-valued function. -/
private def orbitCoefficient (f : C(Y, ℝ)) (χ : G →* Multiplicative (ZMod p)) (y : Y) : ℂ :=
  ∑ g : G, (f (g⁻¹ • y) : ℂ) * stdChar (toAdd (χ g))

private theorem continuous_orbitCoefficient [ContinuousConstSMul G Y]
    (f : C(Y, ℝ)) (χ : G →* Multiplicative (ZMod p)) :
    Continuous (orbitCoefficient f χ) :=
  continuous_finsetSum _ fun g _ =>
    (Complex.continuous_ofReal.comp (f.continuous.comp (continuous_const_smul g⁻¹))).mul
      continuous_const

private theorem orbitCoefficient_smul (f : C(Y, ℝ)) (χ : G →* Multiplicative (ZMod p))
    (h : G) (y : Y) :
    orbitCoefficient f χ (h • y) = ζ p ^ (toAdd (χ h)).val * orbitCoefficient f χ y := by
  rw [orbitCoefficient, orbitCoefficient, ζ_pow_val, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
  simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_smul, inv_smul_smul, map_mul, toAdd_mul,
    AddChar.map_add_eq_mul]
  ring

private theorem orbitCoefficient_im (f : C(Y, ℝ)) (χ : G →* Multiplicative (ZMod p))
    (hp : p = 2) (y : Y) : (orbitCoefficient f χ y).im = 0 := by
  subst hp
  rw [orbitCoefficient, Complex.im_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  have him : (stdChar (toAdd (χ g))).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← AddChar.map_neg_eq_conj, ZMod.neg_eq_self_mod_two]
  simp [Complex.mul_im, him]

end Fourier

section Cover

variable {p : ℕ} [Fact p.Prime] {G Y : Type} [Group G] [Finite G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- A point moved by an elementary abelian group admits a continuous function
transforming by a nontrivial character and nonzero at that point. The function
can be chosen real-valued in characteristic two. -/
theorem exists_nonzero_character_function_at [T1Space Y] [NormalSpace Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {y : Y} {h : G} (hh : h • y ≠ y) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (φ : Y → ℂ),
      χ ≠ 1 ∧ Continuous φ ∧
      (∀ g x, φ (g • x) = ζ p ^ (toAdd (χ g)).val * φ x) ∧
      (p = 2 → ∀ x, (φ x).im = 0) ∧ φ y ≠ 0 := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (G →* Multiplicative (ZMod p))
  obtain ⟨f, h₀, h₁, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hh.symm)
  have hfy : f y = 0 := h₀ (Set.mem_singleton y)
  have hfhy : f (h • y) = 1 := h₁ (Set.mem_singleton (h • y))
  suffices ∃ χ : G →* Multiplicative (ZMod p), χ ≠ 1 ∧ orbitCoefficient f χ y ≠ 0 by
    obtain ⟨χ, hχ, hy⟩ := this
    exact ⟨χ, orbitCoefficient f χ, hχ, continuous_orbitCoefficient f χ,
      orbitCoefficient_smul f χ, orbitCoefficient_im f χ, hy⟩
  by_contra! hn
  let d (g : G) : ℂ := (f (g⁻¹ • y) : ℂ) - (f (g⁻¹ • (h • y)) : ℂ)
  have hd : d = 0 := eq_zero_of_forall_sum_eq_zero (p := p)
    (fun _ hg => exists_hom_ne_one_of_comm hcomm hexp hg)
    (f := d) (fun χ => by
      simp only [d, sub_mul, Finset.sum_sub_distrib]
      change orbitCoefficient f χ y - orbitCoefficient f χ (h • y) = 0
      rw [orbitCoefficient_smul f χ h y]
      by_cases hχ : χ = 1
      · simp [hχ]
      · simp [hn χ hχ])
  have hd₁ := congrFun hd (1 : G)
  simp [d, hfy, hfhy] at hd₁

/-- A compact Hausdorff space with an action of a finite elementary abelian group
without global fixed points has a finite cover by the nonvanishing loci of continuous
functions transforming by nontrivial characters. These functions are real in
characteristic two. -/
theorem exists_character_cover_of_compactSpace [CompactSpace Y] [T2Space Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y) :
    ∃ (m : ℕ) (χ : Fin m → (G →* Multiplicative (ZMod p))) (φ : Fin m → Y → ℂ),
      (∀ j, χ j ≠ 1) ∧ (∀ j, Continuous (φ j)) ∧
      (∀ j (g : G) y, φ j (g • y) = ζ p ^ (toAdd (χ j g)).val * φ j y) ∧
      (p = 2 → ∀ j y, (φ j y).im = 0) ∧ (∀ y, ∃ j, φ j y ≠ 0) := by
  classical
  choose g hg using hfree
  choose χ φ hχ hφ heq hreal hnz using
    fun y => exists_nonzero_character_function_at hcomm hexp (hg y)
  let U (y : Y) : Set Y := {x | φ y x ≠ 0}
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun y => isOpen_ne_fun (hφ y) continuous_const)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hnz y⟩)
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, fun j => χ (e j), fun j => φ (e j),
    fun j => hχ (e j), fun j => hφ (e j), fun j => heq (e j),
    fun hp j => hreal (e j) hp, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨hxs, hxy⟩ := Set.mem_iUnion.mp hx
  refine ⟨e.symm ⟨x, hxs⟩, ?_⟩
  change φ (e (e.symm ⟨x, hxs⟩)) y ≠ 0
  rw [Equiv.apply_symm_apply]
  exact hxy

end Cover

end TopComb.Volovikov
