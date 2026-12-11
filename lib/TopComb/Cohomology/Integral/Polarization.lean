module

public import TopComb.Cohomology.Projective.ProductClasses
import TauCeti.LinearAlgebra.Multilinear.Polarization
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.Torsion
public import TopComb.Cohomology.Integral.Operators

public section

/-!
# Polarization of integral cup products

A mixed product of integral degree-two classes of infinite additive
order yields a single class whose corresponding power has infinite order.
Integral polarization works even if other cohomology classes are torsion.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/IntegralCupPolarization.lean`. It adapts the use of multilinear polarization in
TauCeti's `LinearAlgebra/SymmetricAlgebra/Powers.lean` (which credits yuma-mizuno-lean/Mei @
bac6f02d, Apache-2.0) to integral cup operators (TauCetiProject/TauCeti @ d91980bd, Apache-2.0,
copyright (c) 2026 the Tau Ceti contributors).
-/

noncomputable section
namespace TopComb.Geometry.IntegralCup

variable {X : Type} [TopologicalSpace X] {ι : Type}

/-- The integral polarization identity for an ordered list of degree-two classes. -/
theorem polarization_word (a : ι → IH X 2) (w : List ι) :
    (∑ S : Finset (Fin w.length), (-1 : ℤ)^S.card •
      powerClass (∑ i ∈ Sᶜ, a (w.get i)) w.length) = (w.length.factorial : ℤ) • word a w := by
  classical
  let v (i : Fin w.length) := a (w.get i)
  let f : MultilinearMap (RingHom.id ℤ) (fun _ : Fin w.length => IH X 2) (operators X) :=
    (MultilinearMap.mkPiAlgebraFin ℤ w.length (operators X)).compLinearMap (σ₁₂ := RingHom.id ℤ)
      (fun _ => {
        toFun := act
        map_add' := (actHom 2).map_add
        map_smul' c x := (congrArg act (int_smul_eq_zsmul _ c x)).trans
          ((act_zsmul c x).trans (int_smul_eq_zsmul _ c (act x)).symm) })
  have hperm (σ : Equiv.Perm (Fin w.length)) : f (fun i => v (σ i)) = act (word a w) := by
    rw [act_word]
    change (List.ofFn ((fun i => act (v i)) ∘ σ)).prod = _
    rw [(σ.ofFn_comp_perm (fun i => act (v i))).prod_eq'
      (List.pairwise_ofFn.mpr (fun _ _ _ => commute_two _ _))]
    exact congrArg List.prod (List.ofFn_getElem_eq_map w (act ∘ a))
  have hdiag (b : IH X 2) : f (fun _ => b) = act (powerClass b w.length) := by
    rw [act_powerClass]
    exact MultilinearMap.mkPiAlgebraFin_apply_const (R := ℤ) (n := w.length) (act b)
  have pol := f.sum_neg_one_pow_card_smul_apply_sum_compl v
  simp only [hdiag,hperm,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at pol
  apply act_injective
  change (actHom _) _ = (actHom _) _
  simp only [map_sum,map_zsmul]
  rw [Nat.cast_smul_eq_nsmul]
  refine (Finset.sum_congr rfl fun S _ => ?_).trans pol
  exact (int_smul_eq_zsmul _ _ _).symm

/-- An additive map detecting an infinite-order word also detects a pure
power of infinite order, even when its target has torsion. -/
theorem pure_power_of_detected_word {G : Type} [AddCommGroup G] (a : ι → IH X 2) (w : List ι)
    (ψ : IH X (2*w.length) →+ G) (hw : ∀ c : ℤ, c ≠ 0 → c • ψ (word a w) ≠ 0) :
    ∃ b : IH X 2, ¬ IsOfFinAddOrder (ψ (powerClass b w.length)) := by
  classical
  by_contra! bad
  let T := (AddCommGroup.torsion G).comap ψ
  have hs : (∑ S : Finset (Fin w.length), (-1 : ℤ)^S.card •
      powerClass (∑ i ∈ Sᶜ, a (w.get i)) w.length) ∈ T :=
    T.sum_mem fun S _ => T.zsmul_mem (bad _) _
  rw [polarization_word] at hs
  obtain ⟨c,hc,he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp
    (show IsOfFinAddOrder (ψ ((w.length.factorial : ℤ) • word a w)) from hs)
  rw [map_zsmul,smul_smul] at he
  exact hw _ (mul_ne_zero hc (by exact_mod_cast Nat.factorial_ne_zero w.length)) he

theorem pure_power_of_word (a : ι → IH X 2) (w : List ι)
    (hw : ∀ c : ℤ, c ≠ 0 → c • word a w ≠ 0) :
    ∃ b : IH X 2, ¬ IsOfFinAddOrder (powerClass b w.length) :=
  pure_power_of_detected_word a w (AddMonoidHom.id _) hw

end TopComb.Geometry.IntegralCup
