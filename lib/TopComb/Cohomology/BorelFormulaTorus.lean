module

public import TopComb.Cohomology.BorelFormulaFactors
public import TopComb.Cech.BorelFormula

/-!
# Borel's formula for rational Čech spheres

For a torus with no stationary points, Bredon's formula gives the multiplicity
of each codimension-one subtorus. We label these subtori by nonassociate linear
forms over the rationals and encode the dimension function by the product of
those forms with the indicated multiplicities. The polynomial is constructed
from fixed dimensions. For finite dimensional complexes `TopComb.TorusEuler.exists_euler_eq_product`
identifies it with the topological Euler class.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelFormula

open Cech MvPolynomial MulAction
open scoped Classical

variable {k : ℕ}

/-- Codimension-one subtori, identified as the kernels of primitive characters. -/
abbrev Subtorus (k : ℕ) := ↥(codimOneSubtori k)

/-- An integral character weight gives a rational linear polynomial. -/
def weightForm (a : Fin k → ℤ) : MvPolynomial (Fin k) ℚ :=
  ∑ i : Fin k, C (a i : ℚ) * X i

theorem eval_weightForm (a : Fin k → ℤ) (i : Fin k) :
    eval (Pi.single i 1) (weightForm a) = (a i : ℚ) := by
  simp [weightForm, Pi.single_apply]

theorem weightForm_ne {a : Fin k → ℤ} (h : a ≠ 0) : weightForm a ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  intro he
  have h0 := eval_weightForm a i
  rw [he, map_zero] at h0
  exact hi (Int.cast_injective (α := ℚ) (by rw [Pi.zero_apply, Int.cast_zero, h0]))

theorem weightForm_smul (a : Fin k → ℤ) (c : ℤ) :
    weightForm (c • a) = C (c : ℚ) * weightForm a := by
  simp [weightForm, Finset.mul_sum, mul_assoc]

/-- The rational form of a primitive character divides a weight form exactly
when the latter character restricts trivially to its kernel. -/
theorem weightForm_dvd_iff {a : Fin k → ℤ} (ha : Finset.univ.gcd a = 1) (b : Fin k → ℤ) :
    weightForm a ∣ weightForm b ↔ (torusChar a).ker ≤ (torusChar b).ker := by
  constructor
  · by_cases hb : b = 0
    · subst b
      intro _ x _
      simp [MonoidHom.mem_ker, torusChar_apply]
    obtain ⟨d, c, hd, hc, rfl⟩ := exists_primitive_smul hb
    rw [weightForm_smul, mul_comm, IsUnit.dvd_mul_right
      (show IsUnit (C (d : ℚ) : MvPolynomial (Fin k) ℚ) from
        (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)).map C)]
    rintro ⟨q, hq⟩
    have hn := ne_zero_of_gcd_eq_one ha
    have hqn : q ≠ 0 := by
      rintro rfl
      exact weightForm_ne (ne_zero_of_gcd_eq_one hc) (hq.trans (mul_zero _))
    have hdeg (v : Fin k → ℤ) (hv : v ≠ 0) : (weightForm v).totalDegree = 1 :=
      (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _).totalDegree
        (weightForm_ne hv)
    have hq0 : q.totalDegree = 0 := by
      have h := hdeg c (ne_zero_of_gcd_eq_one hc)
      rw [hq, totalDegree_mul_of_isDomain (weightForm_ne hn) hqn, hdeg a hn] at h
      omega
    have he (i : Fin k) : (c i : ℚ) = (a i : ℚ) * q.coeff 0 := by
      rw [← eval_weightForm, hq, map_mul, eval_weightForm,
        (totalDegree_eq_zero_iff_eq_C.mp hq0), eval_C]
      simp [coeff_C]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (ne_zero_of_gcd_eq_one hc)
    have heq : c i • a = a i • c := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_mul, he i, he j, mul_assoc, mul_comm (q.coeff 0)]
    have hker : (torusChar c).ker = (torusChar a).ker := by
      rcases eq_or_eq_neg_of_smul_eq hi ha hc heq with h | h
      · rw [h]
      rw [h, ker_torusChar_neg]
    intro x hx
    have : torusChar c x = 1 := show x ∈ (torusChar c).ker by rwa [hker]
    rw [MonoidHom.mem_ker, torusChar_smul, this, one_zpow]
  · intro h
    obtain ⟨d, rfl⟩ := exists_smul_eq_of_ker_le (ne_zero_of_gcd_eq_one ha) h
    rw [weightForm_smul]
    exact dvd_mul_left _ _

/-- Choose one primitive character defining each codimension-one subtorus. -/
def weight (H : Subtorus k) : Fin k → ℤ := Classical.choose H.property

theorem weight_primitive (H : Subtorus k) : Finset.univ.gcd (weight H) = 1 :=
  (Classical.choose_spec H.property).1

theorem weight_ker (H : Subtorus k) : (torusChar (weight H)).ker = H.val :=
  (Classical.choose_spec H.property).2.symm

/-- The forms `s_H` for the torus case, indexed by its codimension-one subtori. -/
def torusForms (k : ℕ) : Forms (Subtorus k) (Fin k) ℚ where
  s H := weightForm (weight H)
  hom H := IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
  ne H := weightForm_ne (ne_zero_of_gcd_eq_one (weight_primitive H))
  distinct {H J} h := by
    apply Subtype.ext
    rw [← weight_ker H, ← weight_ker J]
    exact le_antisymm ((weightForm_dvd_iff (weight_primitive H) _).mp h.dvd)
      ((weightForm_dvd_iff (weight_primitive J) _).mp h.symm.dvd)

/-- A shifted dimension includes an empty fixed sphere (shifted dimension zero). -/
def ShiftedSphere (X : Type*) [TopologicalSpace X] (d : ℕ) : Prop :=
  (d = 0 ∧ IsEmpty X) ∨ ∃ r : ℕ, d = r + 1 ∧ IsRatCohomologySphere X r

theorem ShiftedSphere.eq {X : Type*} [TopologicalSpace X] {d e : ℕ}
    (hd : ShiftedSphere X d) (he : ShiftedSphere X e) : d = e := by
  rcases hd with ⟨rfl, h⟩ | ⟨r, rfl, hr⟩ <;> rcases he with ⟨rfl, h'⟩ | ⟨s, rfl, hs⟩
  · rfl
  · exact (not_isEmpty_iff.mpr (nonempty_of_isRatCohomologySphere hs) h).elim
  · exact (not_isEmpty_iff.mpr (nonempty_of_isRatCohomologySphere hr) h').elim
  rw [hr.eq hs]

theorem ShiftedSphere.nonempty_iff {X : Type*} [TopologicalSpace X] {d : ℕ}
    (h : ShiftedSphere X d) : Nonempty X ↔ d ≠ 0 := by
  rcases h with ⟨rfl, he⟩ | ⟨r, rfl, hr⟩
  · exact iff_of_false (not_nonempty_iff.mpr he) (by simp)
  exact iff_of_true (nonempty_of_isRatCohomologySphere hr) (Nat.succ_ne_zero _)

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction (Fin k → Circle) Z]
  [ContinuousSMul (Fin k → Circle) Z] {n : ℕ}

/-- Borel's formula for tori with no stationary points, with the linear
factor for each subtorus and all multiplicities. The size of `Z^H` is its
rational Čech sphere dimension plus one, zero if `Z^H` is empty. -/
theorem torus_formula [ParacompactSpace Z] (hX : TorusFinitistic k Z)
    (hfin : (Set.range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hfree : fixedPoints (Fin k → Circle) Z = ∅) (hS : IsRatCohomologySphere Z n) :
    ∃ m : Subtorus k →₀ ℕ, (∀ H, ShiftedSphere (fixedPoints H.val Z) (2 * m H)) ∧
      (∀ H, (fixedPoints H.val Z).Nonempty ↔ (torusForms k).s H ∣ (torusForms k).product m) ∧
      n + 1 = ∑ H ∈ m.support, 2 * m H ∧
      n + 1 = 2 * ((torusForms k).product m).totalDegree := by
  obtain ⟨s, r, hs, hr, hsum⟩ := borel_formula hX hfin hfree hS
  let t := s.subtype (· ∈ codimOneSubtori k)
  let m : Subtorus k →₀ ℕ := Finsupp.onFinset t
    (fun H => if H ∈ t then (r H.val + 1) / 2 else 0)
    (fun H h => by by_contra he; exact h (ite_eq_right he))
  have hm (H : Subtorus k) (hH : H ∈ t) : 2 * m H = r H.val + 1 := by
    obtain ⟨a, ha⟩ := (hr H.val (Finset.mem_subtype.mp hH)).2.2
    rw [show m H = (r H.val + 1) / 2 from ite_eq_left hH]
    omega
  have hsupp : m.support = t := by
    ext H
    rw [Finsupp.mem_support_iff]
    exact ⟨fun h => by by_contra he; exact h (ite_eq_right he), fun h => by have := hm H h; omega⟩
  have hd (H : Subtorus k) : ShiftedSphere (fixedPoints H.val Z) (2 * m H) := by
    by_cases hH : H ∈ t
    · exact Or.inr ⟨_, hm H hH, (hr H.val (Finset.mem_subtype.mp hH)).2.1⟩
    refine Or.inl ⟨by rw [show m H = 0 from ite_eq_right hH, mul_zero], not_nonempty_iff.mp ?_⟩
    exact fun ⟨x, hx⟩ => hH (Finset.mem_subtype.mpr ((hs H.val).mpr ⟨H.property, x, hx⟩))
  have he : n + 1 = ∑ H ∈ m.support, 2 * m H := by
    rw [hsum, hsupp]
    have hsub : ∀ H ∈ s, H ∈ codimOneSubtori k := fun H h => ((hs H).mp h).1
    exact (Finset.sum_subtype_of_mem (fun H => r H + 1) hsub).symm.trans
      (Finset.sum_congr rfl fun H h => (hm H h).symm)
  refine ⟨m, hd, ?_, he, by rw [he, Forms.product_degree, Finset.mul_sum]⟩
  intro H
  rw [← Set.nonempty_coe_sort, (hd H).nonempty_iff, ← pow_one ((torusForms k).s H),
    Forms.pow_dvd_product_iff]
  omega

end TopComb.BorelFormula
