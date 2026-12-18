module

public import MetricReconstruction.RotationQuotientSecondSplitBasic

import MetricReconstruction.RotationQuotientCrossPair
import MetricReconstruction.RotationQuotientCubicRelabelling

public section

/-!
# Splitting central extensions of binary simplex groups

Even permutations conjugate any ordered pair of distinct generators to any other pair.
For central extensions with kernel of exponent dividing two, the lifts of the cubic
generators have pair products with a common square. An order-two commutator shows that
this square is an involution, giving a section of the projection.
-/

noncomputable section

namespace MetricReconstruction

open CliffordAlgebra RegularFrame
open scoped commutatorElement

private theorem exists_cubic_lift {E G : Type*} [Group E] [Group G] (p : E →* G)
    (hp : Function.Surjective p) (h₂ : ∀ x ∈ p.ker, x ^ 2 = 1) {x : G} (hx : x ^ 3 = 1) :
    ∃ a : E, p a = x ∧ a ^ 3 = 1 := by
  obtain ⟨a, ha⟩ := hp x
  have hker : a ^ 3 ∈ p.ker := by rw [MonoidHom.mem_ker, map_pow, ha, hx]
  have ha₆ : a ^ (3 * 2) = 1 := by rw [pow_mul, h₂ _ hker]
  refine ⟨a ^ 4, ?_, ?_⟩
  · rw [map_pow, ha, show (4 : ℕ) = 3 + 1 by decide, pow_succ, hx, one_mul]
  · have h : (a ^ 4) ^ 3 = (a ^ (3 * 2)) ^ 2 := by rw [← pow_mul, ← pow_mul]
    rw [h, ha₆, one_pow]

private theorem cubic_lift_eq {E G : Type*} [Group E] [Group G] (p : E →* G)
    (hc : p.ker ≤ Subgroup.center E) (h₂ : ∀ x ∈ p.ker, x ^ 2 = 1)
    {a b : E} (hab : p a = p b) (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) : a = b := by
  let k := a * b⁻¹
  have hk : k ∈ p.ker := by
    change p (a * b⁻¹) = 1
    rw [map_mul, map_inv, hab, mul_inv_cancel]
  have hkb : k * b = a := by change (a * b⁻¹) * b = a; group
  have hkc : Commute k b := (Subgroup.mem_center_iff.mp (hc hk) b).symm
  have hkcube : k ^ 3 = k := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, h₂ _ hk, one_mul]
  have he : (k * b) ^ 3 = 1 := hkb.symm ▸ ha
  rw [hkc.mul_pow, hb, mul_one, hkcube] at he
  rw [he, one_mul] at hkb
  exact hkb.symm

private theorem spin_cross_pair_sq {n : ℕ} [NeZero (n + 1)] {i j : Fin n} (hij : i ≠ j)
    {x : SpinSimplexGroup n} (hx : spinSimplexAlternatingProjection n x =
      (simplexCubicGenerator i * simplexCubicGenerator j) *
      (simplexCubicGenerator j * simplexCubicGenerator i)) :
    x ^ 2 = spinSimplexNegOne n := by
  have hvi := (simplexCubicVertex_injective n).ne hij
  refine spinSimplex_sq_of_alternatingProjection_doubleSwap Fin.zero_ne_one hvi
    (simplexCubicVertex_ne_zero i).symm (simplexCubicVertex_ne_zero j).symm
    (simplexCubicVertex_ne_one i).symm (simplexCubicVertex_ne_one j).symm (hx.trans ?_)
  apply Subtype.ext
  change (simplexCubicGenerator i * simplexCubicGenerator j).val *
    (simplexCubicGenerator j * simplexCubicGenerator i).val = _
  rw [simplexCubicGenerator_pair_val, simplexCubicGenerator_pair_val]
  exact swap_cross_pair Fin.zero_ne_one (simplexCubicVertex_ne_zero i).symm
    (simplexCubicVertex_ne_zero j).symm (simplexCubicVertex_ne_one i).symm
    (simplexCubicVertex_ne_one j).symm hvi

private theorem commutator_projects_z {n : ℕ} [NeZero (n + 1)] {x y : SpinSimplexGroup n}
    (hz : spinSimplexNegOne n ∈ Subgroup.center (SpinSimplexGroup n))
    (hx : x ^ 2 = spinSimplexNegOne n) (hy : y ^ 2 = spinSimplexNegOne n)
    (hxy : (x * y) ^ 2 = spinSimplexNegOne n) : ⁅x, y⁆ = spinSimplexNegOne n := by
  have h : ⁅x, y⁆ * (y * x ^ 2 * y) = (x * y) ^ 2 := by
    rw [commutatorElement_def, pow_two, pow_two]
    group
  rw [hx, Subgroup.mem_center_iff.mp hz y, mul_assoc (spinSimplexNegOne n), ← pow_two, hy,
    ← pow_two, spinSimplexNegOne_sq, mul_one, hxy] at h
  exact h

set_option maxHeartbeats 1800000 in
/-- For sphere dimension at least six, every central extension of the binary simplex group
whose kernel has exponent dividing two splits. -/
theorem exists_section_spinSimplex_of_central_kernel_pow_two (n : ℕ) (hn : 6 ≤ n)
    [NeZero (n + 1)] {E : Type} [Group E]
    (p : E →* SpinSimplexGroup n) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E) (h₂ : ∀ x ∈ p.ker, x ^ 2 = 1) :
    ∃ s : SpinSimplexGroup n →* E, p.comp s = MonoidHom.id _ := by
  let q := spinSimplexAlternatingProjection n
  let z := spinSimplexNegOne n
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have h₀₁ : i₀ ≠ j₀ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hzc : z ∈ Subgroup.center (SpinSimplexGroup n) := spinSimplexNegOne_mem_center n (by omega)
  have hlift (i : Fin n) : ∃ x : E, q (p x) = simplexCubicGenerator i ∧ x ^ 3 = 1 := by
    obtain ⟨y, hy, hy₃⟩ := exists_cubic_lift q
      (spinSimplexAlternatingProjection_surjective n) spinSimplexAlternatingProjection_ker_sq
      (simplexCubicGenerator_cube i)
    obtain ⟨x, hx, hx₃⟩ := exists_cubic_lift p hp h₂ hy₃
    exact ⟨x, hx ▸ hy, hx₃⟩
  choose a ha ha₃ using hlift
  let S := Subgroup.closure (Set.range a)
  let aS (i : Fin n) : S := ⟨a i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hqS := surjective_alternatingProjection_of_cubic_lifts p a ha
  have hpair₀ (i j : Fin n) (hij : i ≠ j) : p ((a i * a j) ^ 2) = z := by
    rw [map_pow]
    apply spinSimplex_sq_of_projection_cubic_pair hij
    rw [map_mul, map_mul, ha, ha]
  let w := (a i₀ * a j₀) ^ 2
  have hw : p w = z := hpair₀ i₀ j₀ h₀₁
  have hcentral (u : E) (hu : p u = z) (x : E) (hx : x ∈ S) : Commute x u := by
    suffices hs : S ≤ Subgroup.centralizer ({u} : Set E) from
      Subgroup.mem_centralizer_singleton_iff.mp (hs hx)
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hp₀ : p (MulAut.conj u (a i)) = p (a i) := by
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hu,
        ← Subgroup.mem_center_iff.mp hzc (p (a i)), mul_assoc, mul_inv_cancel, mul_one]
    have h₃ : (MulAut.conj u (a i)) ^ 3 = 1 := by rw [← map_pow, ha₃, map_one]
    have h := cubic_lift_eq p hc h₂ hp₀ h₃ (ha₃ i)
    change u * a i * u⁻¹ = a i at h
    change a i * u = u * a i
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using (congrArg (· * u) h).symm
  have hpair (i j : Fin n) (hij : i ≠ j) : (a i * a j) ^ 2 = w := by
    obtain ⟨σ, hi, hj⟩ := exists_simplexCubicGenerator_pair_conj hn i j i₀ j₀ hij h₀₁
    obtain ⟨s, hs⟩ := hqS σ
    have hs' : q (p s.val) = σ := hs
    have hconj {r t : Fin n}
        (hrt : MulAut.conj σ (simplexCubicGenerator r) = simplexCubicGenerator t) :
        MulAut.conj s.val (a r) = a t := by
      have hpower : (MulAut.conj s.val (a r)) ^ 3 = 1 := by rw [← map_pow, ha₃, map_one]
      have hq : q (p (MulAut.conj s.val (a r))) = q (p (a t)) := by
        calc
          _ = MulAut.conj σ (simplexCubicGenerator r) := by
            simp only [MulAut.conj_apply, map_mul, map_inv, hs', ha]
          _ = simplexCubicGenerator t := hrt
          _ = _ := (ha t).symm
      have hp₀ := cubic_lift_eq q (spinSimplexAlternatingProjection_ker_le_center n (by omega))
        spinSimplexAlternatingProjection_ker_sq hq (by rw [← map_pow, hpower, map_one])
        (by rw [← map_pow, ha₃, map_one])
      exact cubic_lift_eq p hc h₂ hp₀ hpower (ha₃ t)
    have hscomm : Commute s.val ((a i * a j) ^ 2) := hcentral _ (hpair₀ i j hij) _ s.property
    calc
      (a i * a j) ^ 2 = MulAut.conj s.val ((a i * a j) ^ 2) := by
        rw [MulAut.conj_apply, hscomm.eq, mul_assoc, mul_inv_cancel, mul_one]
      _ = w := by rw [map_pow, map_mul, hconj hi, hconj hj]
  have hw₂ : w ^ 2 = 1 := by
    let x := a i₀ * a j₀
    let y := a j₀ * a i₀
    let d := ⁅x, y⁆
    have hxS : x ∈ S := S.mul_mem (aS i₀).property (aS j₀).property
    have hyS : y ∈ S := S.mul_mem (aS j₀).property (aS i₀).property
    have hp₀ : p (x ^ 2) = z := hw
    have hp₁ : p (y ^ 2) = z := hpair₀ j₀ i₀ h₀₁.symm
    have hp₂ : (p x * p y) ^ 2 = z := by
      rw [← map_mul]
      apply spin_cross_pair_sq h₀₁
      change q (p ((a i₀ * a j₀) * (a j₀ * a i₀))) = _
      simp only [map_mul, ha]
    have hd : p d = z := by
      change p ⁅x, y⁆ = z
      rw [map_commutatorElement]
      exact commutator_projects_z hzc (by rwa [← map_pow]) (by rwa [← map_pow]) hp₂
    have hd₂ : d ^ 2 = 1 := by
      have hcomm : Commute x d := hcentral _ hd _ hxS
      change ⁅x, y⁆ ^ 2 = 1
      rw [hcomm.commutatorElement_pow_left 2]
      exact commutatorElement_eq_one_iff_commute.mpr (hcentral _ hp₀ y hyS).symm
    let k := w * d⁻¹
    have hk : k ∈ p.ker := by
      change p (w * d⁻¹) = 1
      rw [map_mul, map_inv, hw, hd, mul_inv_cancel]
    have hkd : Commute k d := (Subgroup.mem_center_iff.mp (hc hk) d).symm
    have hkw : k * d = w := by change (w * d⁻¹) * d = w; group
    rw [← hkw, hkd.mul_pow, h₂ _ hk, hd₂, one_mul]
  exact exists_section_spinSimplex_of_cubic_lifts n (by omega) p a ha ha₃ w hw₂ hpair (hcentral w hw)

end MetricReconstruction
