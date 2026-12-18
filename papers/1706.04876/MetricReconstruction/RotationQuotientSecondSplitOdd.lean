module

public import MetricReconstruction.RotationQuotientSecondSplitBasic
import MetricReconstruction.RotationQuotientCubicLifts
import MetricReconstruction.RotationQuotientCubicInversions

public section

/-!
# Odd-exponent central extensions of the binary simplex group

The composite projection to the alternating group is central. Choose cubic
lifts reversed by interchanging the two distinguished vertices. The same
interchange can reverse any two lifts, so the square of their product has
order dividing two. All these squares lift the central sign and coincide
because the kernel has odd exponent.
-/

noncomputable section

namespace MetricReconstruction

open CliffordAlgebra RegularFrame

variable {n : ℕ} {E : Type} [Group E]

private theorem commute_of_fixes_cubic_vertices (hn : 6 ≤ n)
    (q : E →* alternatingGroup (Fin (n + 2))) (hq : Function.Surjective q)
    (hc : q.ker ≤ Subgroup.center E) {i : Fin n} {x s : E} (hx : q x = simplexCubicGenerator i)
    (h0 : (q s).val 0 = 0) (h1 : (q s).val 1 = 1)
    (hi : (q s).val (simplexCubicVertex i) = simplexCubicVertex i) : Commute s x := by
  apply commute_lift_of_mem_closure_cubic q hq hc (by rw [hx, simplexCubicGenerator_cube])
  refine Subgroup.closure_mono ?_ (mem_closure_even_involutions_fixing_cubic_vertex hn h0 h1 hi)
  rintro σ ⟨hσ0, hσ1, hσi, hσ₂⟩
  refine ⟨hσ₂, ?_⟩
  rw [hx]
  have h := simplexCubicGenerator_conj hσ0 hσ1 hσi
  rw [MulAut.conj_apply] at h
  exact mul_inv_eq_iff_eq_mul.mp h

private theorem exists_reversible_cubic_lift (hn : 6 ≤ n)
    (q : E →* alternatingGroup (Fin (n + 2))) (hq : Function.Surjective q)
    (hc : q.ker ≤ Subgroup.center E) (i : Fin n) :
    ∃ a : E, q a = simplexCubicGenerator i ∧ a ^ 3 = 1 ∧
      ∀ t : E, (q t).val 0 = 1 → (q t).val 1 = 0 →
        (q t).val (simplexCubicVertex i) = simplexCubicVertex i → MulAut.conj t a = a⁻¹ := by
  obtain ⟨σ, h0, h1, hi, _⟩ := exists_even_relabelling_swap_zero_one_fixing_cubic_vertices hn i i
  obtain ⟨s, rfl⟩ := hq σ
  obtain ⟨u, hu⟩ := hq (simplexCubicGenerator i)
  have hsu : Commute (s * s) u := by
    apply commute_of_fixes_cubic_vertices hn q hq hc hu <;>
      simp only [map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, h0, h1, hi]
  obtain ⟨a, ha, ha₃, has⟩ := exists_cubic_lift_reversed q hc
    (by rw [hu, simplexCubicGenerator_cube]) (by rw [hu]; exact simplexCubicGenerator_conj_inv h0 h1 hi) hsu
  refine ⟨a, ha.trans hu, ha₃, ?_⟩
  intro t ht0 ht1 hti
  have hta : Commute (s * t) a := by
    apply commute_of_fixes_cubic_vertices hn q hq hc (ha.trans hu) <;>
      simp only [map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, ht0, ht1, hti, h0, h1, hi]
  apply (MulAut.conj s).injective
  rw [map_inv, has, inv_inv, ← MulAut.mul_apply, ← map_mul, MulAut.conj_apply,
    hta.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- Central extensions of the binary simplex group with kernel of odd exponent
split in every sphere dimension at least six. -/
theorem exists_section_spinSimplex_of_central_kernel_odd (n : ℕ) (hn : 6 ≤ n)
    [NeZero (n + 1)] {m : ℕ} (hm : Odd m) {E : Type} [Group E]
    (p : E →* SpinSimplexGroup n) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E) (hm' : ∀ x ∈ p.ker, x ^ m = 1) :
    ∃ s : SpinSimplexGroup n →* E, p.comp s = MonoidHom.id _ := by
  let q := (spinSimplexAlternatingProjection n).comp p
  have hn₂ : 2 ≤ n := by omega
  have hq : Function.Surjective q := (spinSimplexAlternatingProjection_surjective n).comp hp
  have hqc : q.ker ≤ Subgroup.center E := by
    intro x hx
    have hk : p x ∈ (spinSimplexAlternatingProjection n).ker := hx
    exact central_of_odd_extension_of_central_sq p hc hm hm'
      (spinSimplexAlternatingProjection_ker_le_center n hn₂ hk)
      (spinSimplexAlternatingProjection_ker_sq _ hk)
  choose a ha ha₃ hrev using exists_reversible_cubic_lift hn q hq hqc
  let w (i j : Fin n) := (a i * a j) ^ 2
  have hw (i j : Fin n) (hij : i ≠ j) : p (w i j) = spinSimplexNegOne n := by
    unfold w
    rw [map_pow]
    apply spinSimplex_sq_of_projection_cubic_pair hij
    change q (a i * a j) = _
    rw [map_mul, ha, ha]
  have hwc (i j : Fin n) (hij : i ≠ j) : w i j ∈ Subgroup.center E := by
    apply hqc
    change spinSimplexAlternatingProjection n (p (w i j)) = 1
    rw [hw i j hij, spinSimplexAlternatingProjection_negOne n hn₂]
  have hw₂ (i j : Fin n) (hij : i ≠ j) : w i j ^ 2 = 1 := by
    obtain ⟨σ, h0, h1, hi, hj⟩ := exists_even_relabelling_swap_zero_one_fixing_cubic_vertices hn i j
    obtain ⟨s, rfl⟩ := hq σ
    exact sq_pair_of_simultaneous_inversion (hwc i j hij) (hrev i s h0 h1 hi) (hrev j s h0 h1 hj)
  let k : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨1, by omega⟩
  have hkl : k ≠ l := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine exists_section_spinSimplex_of_cubic_lifts n hn₂ p a ha ha₃ (w k l) (hw₂ k l hkl)
    (fun i j hij => ?_) (fun x _ => Subgroup.mem_center_iff.mp (hwc k l hkl) x)
  exact central_sq_eq_of_odd_extension p hm hm' ((hw i j hij).trans (hw k l hkl).symm)
    (hw₂ i j hij) (hw₂ k l hkl) (hwc k l hkl)

end MetricReconstruction
