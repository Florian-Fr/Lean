module

public import TopComb.Simplicial.Homology.SetChains
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# A chain contraction criterion for vanishing integral homology

A contraction identity on individual faces extends by linearity to all chains.
Conversely, on a finite complex the image of the boundary is a finitely generated
torsion-free abelian group and hence free. Splitting the boundary onto its image
produces a projection to cycles, which can be filled linearly when homology vanishes.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain Finsupp

/-- Ambient integral chains for a complex with natural number vertices. -/
abbrev Chains := Finset ℕ →₀ ℤ

/-- A contraction identity in degree `k`, checked on each face separately. -/
def Splitting (S : Set (Finset ℕ)) (k : ℕ) : Prop :=
  ∃ H L : Chains →ₗ[ℤ] Chains, ∀ s ∈ faces S (k + 1),
    supp ℤ S (k + 2) (H (single s 1)) ∧
      bd ℤ (H (single s 1)) + L (bd ℤ (single s 1)) = single s 1

variable {S : Set (Finset ℕ)} {k : ℕ}

theorem Splitting.hZero (h : Splitting S k) : HZero ℤ S k := by
  obtain ⟨H, L, hh⟩ := h
  let F : Chains →ₗ[ℤ] Chains := (bd ℤ ∘ₗ H) + (L ∘ₗ bd ℤ) - LinearMap.id
  have hle : supported ℤ ℤ (faces S (k + 1)) ≤
      (supported ℤ ℤ (faces S (k + 2))).comap H ⊓ F.ker := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(hh s hs).1, LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hh s hs).2)⟩
  intro z hz hzero
  obtain ⟨hs, he⟩ := Submodule.mem_inf.mp (hle hz)
  refine ⟨H z, hs, ?_⟩
  have e : bd ℤ (H z) + L (bd ℤ z) = z := sub_eq_zero.mp (LinearMap.mem_ker.mp he)
  simpa only [hzero, map_zero, add_zero] using e

/-- Project onto supported cycles and lift through the boundary in the next degree. -/
private theorem fill_cycles (hfin : S.Finite) (h : HZero ℤ S k) :
    ∃ T : Chains →ₗ[ℤ] Chains, (∀ x, supp ℤ S (k + 2) (T x)) ∧
      ∀ x, supp ℤ S (k + 1) x → bd ℤ x = 0 → bd ℤ (T x) = x := by
  classical
  let A := supported ℤ ℤ (faces S (k + 1))
  let B := supported ℤ ℤ (faces S (k + 2))
  have hA : Module.Finite ℤ A := by
    have hf : (faces S (k + 1)).Finite := hfin.subset fun _ hs => hs.1
    rw [show A = _ from supported_eq_span_single ℤ (faces S (k + 1))]
    exact Module.Finite.of_fg (Submodule.fg_span (hf.image _))
  let f := bd ℤ ∘ₗ A.subtype
  let g := bd ℤ ∘ₗ B.subtype
  have hr : Module.Finite ℤ f.range := Module.Finite.range f
  obtain ⟨u, hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let P : A →ₗ[ℤ] A := LinearMap.id - u ∘ₗ f.rangeRestrict
  have hP : ∀ x : A, (P x).val ∈ g.range := by
    intro x
    have h0 : f (P x) = 0 := by
      change f (x - u (f.rangeRestrict x)) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun hu (f.rangeRestrict x)).symm
    obtain ⟨y, hy, he⟩ := h _ (P x).property h0
    exact ⟨⟨y, hy⟩, he⟩
  let Q := (A.subtype ∘ₗ P).codRestrict g.range hP
  obtain ⟨v, hv⟩ := Module.projective_lifting_property g.rangeRestrict Q
    (LinearMap.range_eq_top.mp g.range_rangeRestrict)
  let R := restrictDom ℤ ℤ (faces S (k + 1))
  refine ⟨B.subtype ∘ₗ v ∘ₗ R, fun x => (v (R x)).property, ?_⟩
  intro x hx hz
  let a : A := ⟨x, hx⟩
  have ha : R x = a := LinearMap.congr_fun (restrictDom_comp_subtype _) a
  have ha0 : f.rangeRestrict a = 0 := Subtype.ext hz
  change g (v (R x)) = x
  rw [ha, show g (v a) = (P a).val from congrArg Subtype.val (LinearMap.congr_fun hv a)]
  change (a - u (f.rangeRestrict a)).val = x
  rw [ha0, map_zero, sub_zero]

/-- Consecutive vanishing degrees give a contraction on the upper degree. -/
theorem splitting_of_hZero (hfin : S.Finite) (hs : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hk : 2 ≤ k) (h₁ : HZero ℤ S (k - 1)) (h₂ : HZero ℤ S k) : Splitting S k := by
  obtain ⟨L, hL, eL⟩ := fill_cycles hfin h₁
  obtain ⟨H, hH, eH⟩ := fill_cycles hfin h₂
  rw [show k - 1 + 2 = k + 1 by omega] at hL
  rw [show k - 1 + 1 = k by omega] at eL
  refine ⟨H ∘ₗ (LinearMap.id - L ∘ₗ bd ℤ), L, ?_⟩
  intro s hs'
  let x : Chains := single s 1
  have hx : supp ℤ S (k + 1) x := single_mem_supported ℤ _ hs'
  have hsub : supp ℤ S (k + 1) (x - L (bd ℤ x)) :=
    (supported ℤ ℤ (faces S (k + 1))).sub_mem hx (hL _)
  have hz : bd ℤ (x - L (bd ℤ x)) = 0 := by
    rw [map_sub, eL _ (supp_bd ℤ hs hx) (bd_bd ℤ x), sub_self]
  exact ⟨hH _, eq_sub_iff_add_eq.mp (eH _ hsub hz)⟩

end NeuralCodes.Cells
