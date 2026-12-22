module

public import TopComb.Cohomology.BorelFormulaTorus

/-!
# Borel's formula on all subtorus fixed sets

For a compact rational Čech sphere with no torus fixed points and with finitely
many isotropy groups, one finite multiplicity function computes the fixed sphere
dimension of *every* subtorus. The shift by one allows empty fixed sets.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelFormula

open Cech MulAction
open scoped Classical Cech.QuotientAction

variable {k l : ℕ} {Z : Type*} [TopologicalSpace Z] [T2Space Z]
  [MulAction (Fin k → Circle) Z] [ContinuousSMul (Fin k → Circle) Z] {n : ℕ}

omit [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
private theorem fixed_of_le {A H : Subgroup (Fin k → Circle)} (hle : A ≤ H) :
    Nonempty (fixedPoints H (fixedPoints A Z) ≃ₜ fixedPoints H Z) := by
  have h : fixedPoints H (fixedPoints A Z) = (Subtype.val ⁻¹' fixedPoints H Z) := by
    ext x
    exact ⟨fun hx t => congrArg Subtype.val (hx t), fun hx t => Subtype.ext (hx t)⟩
  exact ⟨(Homeomorph.setCongr h).trans
    (preimageValHomeomorphOfSubset (fixedPoints_subgroup_antitone hle))⟩

/-- A connected torus image not contained in the kernel of a primitive
character maps surjectively onto the circle under that character. -/
theorem surjective_of_not_le (H : Subtorus k) (ρ : (Fin l → Circle) →* (Fin k → Circle))
    (hρ : Continuous ρ) (hne : ¬ ρ.range ≤ H.val) :
    Function.Surjective ((torusChar (weight H)).comp ρ) := by
  obtain ⟨a, ha⟩ := exists_eq_torusChar ((torusChar (weight H)).comp ρ)
    ((continuous_torusChar _).comp hρ)
  have hn : a ≠ 0 := by
    rintro rfl
    apply hne
    rw [← weight_ker H]
    rintro _ ⟨t, rfl⟩
    exact (ha t).trans (by simp [torusChar_apply])
  exact (show torusChar a = (torusChar (weight H)).comp ρ from
    (MonoidHom.ext ha).symm) ▸ torusChar_surjective hn

omit [TopologicalSpace Z] [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
private theorem fixed_of_not_le (hfree : fixedPoints (Fin k → Circle) Z = ∅)
    (H : Subtorus k) (ρ : (Fin l → Circle) →* (Fin k → Circle))
    (hρ : Continuous ρ) (hne : ¬ ρ.range ≤ H.val) :
    IsEmpty (fixedPoints H.val (fixedPoints ρ.range Z)) := by
  constructor
  rintro ⟨⟨z, hz⟩, h⟩
  suffices z ∈ fixedPoints (Fin k → Circle) Z by
    rw [hfree] at this
    exact this
  intro t
  obtain ⟨x, hx⟩ := surjective_of_not_le H ρ hρ hne (torusChar (weight H) t)
  have hm : t * (ρ x)⁻¹ ∈ H.val := by
    rw [← weight_ker H, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact hx.symm
  have h₁ : (t * (ρ x)⁻¹) • z = z := congrArg Subtype.val (h ⟨_, hm⟩)
  have h₂ : ρ x • z = z := hz ⟨_, x, rfl⟩
  calc t • z = (t * (ρ x)⁻¹) • ρ x • z := by rw [smul_smul, inv_mul_cancel_right]
       _ = z := by rw [h₂, h₁]

universe u

theorem ShiftedSphere.of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {d : ℕ} (h : ShiftedSphere X d) (e : X ≃ₜ Y) :
    ShiftedSphere Y d := by
  rcases h with ⟨rfl, he⟩ | ⟨r, rfl, hr⟩
  · exact Or.inl ⟨rfl, ⟨fun y => he.false (e.symm y)⟩⟩
  exact Or.inr ⟨r, rfl, hr.of_homeomorph e⟩

variable [CompactSpace Z]

omit [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
private theorem compact_finitistic : TorusFinitistic k Z :=
  fun _ _ _ => finitistic_of_compactSpace

omit [CompactSpace Z] [TopologicalSpace Z] [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
private theorem fixed_finite_stabilizers
    (hfin : (Set.range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (A : Subgroup (Fin k → Circle)) :
    (Set.range fun z : fixedPoints A Z => stabilizer (Fin k → Circle) z).Finite := by
  apply hfin.subset
  rintro _ ⟨z, rfl⟩
  refine ⟨z.val, ?_⟩
  ext t
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Restricting the action to a subtorus fixed set discards the factors
whose characters are nontrivial on this subtorus. -/
theorem torus_formula_on_fixed
    (hfin : (Set.range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hfree : fixedPoints (Fin k → Circle) Z = ∅) (hS : IsRatCohomologySphere Z n)
    {m : Subtorus k →₀ ℕ}
    (hm : ∀ H, ShiftedSphere (fixedPoints H.val Z) (2 * m H))
    (ρ : (Fin l → Circle) →* (Fin k → Circle)) (hρ : Continuous ρ) :
    ShiftedSphere (fixedPoints ρ.range Z)
      (∑ H ∈ m.support with ρ.range ≤ H.val, 2 * m H) := by
  rcases fixed_range_isRatCohomologySphere (iT := MulAction.compHom Z ρ) ρ
    (fun _ _ => rfl) hρ compact_finitistic hfin hS with ⟨he, _⟩ | ⟨r, _, hr, _⟩
  · refine Or.inl ⟨Finset.sum_eq_zero ?_, he⟩
    intro H hH
    obtain ⟨_, hle⟩ := Finset.mem_filter.mp hH
    by_contra hne
    obtain ⟨x, hx⟩ := (hm H).nonempty_iff.mpr hne
    exact he.false ⟨x, fixedPoints_subgroup_antitone hle hx⟩
  have : CompactSpace (fixedPoints ρ.range Z) :=
    isCompact_iff_compactSpace.mp (isClosed_fixedPoints_subgroup ρ.range).isCompact
  have hf : fixedPoints (Fin k → Circle) (fixedPoints ρ.range Z) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h : z.val ∈ fixedPoints (Fin k → Circle) Z :=
      fun t => congrArg Subtype.val (hz t)
    rw [hfree] at h
    exact h
  obtain ⟨a, ha, _, hs, _⟩ := torus_formula compact_finitistic
    (fixed_finite_stabilizers hfin ρ.range) hf hr
  have hle (H : Subtorus k) (h : ρ.range ≤ H.val) : 2 * a H = 2 * m H := by
    obtain ⟨e⟩ := fixed_of_le (Z := Z) h
    exact ((ha H).of_homeomorph e).eq (hm H)
  have ht : a.support = m.support.filter (fun H => ρ.range ≤ H.val) := by
    ext H
    rw [Finset.mem_filter, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_cases h : ρ.range ≤ H.val
    · rw [and_iff_left h]
      have := hle H h
      omega
    · have hz := (ha H).eq (Or.inl ⟨rfl, fixed_of_not_le hfree H ρ hρ h⟩ :
        ShiftedSphere _ 0)
      simp [h, show a H = 0 by omega]
  refine Or.inr ⟨r, ?_, hr⟩
  rw [hs, ht]
  exact Finset.sum_congr rfl fun H h => (hle H (Finset.mem_filter.mp h).2).symm

/-- A single finitely supported multiplicity table determines all subtorus
fixed dimensions of a compact rational sphere with no stationary points. -/
theorem torus_formula_subtori
    (hfin : (Set.range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hfree : fixedPoints (Fin k → Circle) Z = ∅) (hS : IsRatCohomologySphere Z n) :
    ∃ m : Subtorus k →₀ ℕ, n + 1 = ∑ H ∈ m.support, 2 * m H ∧
      ∀ (l : ℕ) (ρ : (Fin l → Circle) →* (Fin k → Circle)), Continuous ρ →
        ShiftedSphere (fixedPoints ρ.range Z)
          (∑ H ∈ m.support with ρ.range ≤ H.val, 2 * m H) := by
  obtain ⟨m, hm, _, hs, _⟩ := torus_formula compact_finitistic hfin hfree hS
  exact ⟨m, hs, fun _ => torus_formula_on_fixed hfin hfree hS hm⟩

end TopComb.BorelFormula
