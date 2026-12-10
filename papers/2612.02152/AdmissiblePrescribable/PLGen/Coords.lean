module

public import AdmissiblePrescribable.PLGen.Derived
public import AdmissiblePrescribable.PLApprox.GP

@[expose] public section

/-!
# Barycentric coordinates and lifted vertices

* `liftw_sum`: `∑ c v • (f v, 1) = (∑ c v • f v, ∑ c v)`.
* `affine_sum`: an affine map commutes with convex combinations.
* `mem_openS_iff`: a point of an open simplex has positive barycentric coordinates.
* `linearIndependent_lift`: if `A` is affine and injective on the simplex spanned by affinely
  independent points `p i`, the lifts `(A (p i), 1)` are linearly independent.
-/

noncomputable section

open Finset Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

variable {d : ℕ}

theorem liftw_sum {β : Type*} (s : Finset β) (c : β → ℝ) (f : β → Fin d → ℝ) :
    ∑ v ∈ s, c v • liftw (f v) 1 = liftw (∑ v ∈ s, c v • f v) (∑ v ∈ s, c v) := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftw]
  split_ifs <;> simp

theorem liftw_injective {y y' : Fin d → ℝ} {s s' : ℝ} (h : liftw y s = liftw y' s') :
    y = y' ∧ s = s' := by
  refine ⟨funext fun i => ?_, ?_⟩
  · have := congrFun h (Fin.castSucc i)
    simpa [liftw] using this
  · have := congrFun h (Fin.last d)
    simpa [liftw] using this

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]

theorem affine_sum (A : E →ᵃ[ℝ] F) {β : Type*} (s : Finset β) (w : β → ℝ) (p : β → E)
    (hw : ∑ v ∈ s, w v = 1) : A (∑ v ∈ s, w v • p v) = ∑ v ∈ s, w v • A (p v) := by
  rw [← s.affineCombination_eq_linear_combination p w hw, Finset.map_affineCombination _ _ _ hw,
    s.affineCombination_eq_linear_combination _ w hw]
  rfl

/-- **Open simplices in coordinates.** -/
theorem mem_openS_iff {t : Finset E} (ht : AffineIndependent ℝ ((↑) : ↥t → E)) {x : E} :
    x ∈ openS t ↔ ∃ w : E → ℝ, (∀ v ∈ t, 0 < w v) ∧ ∑ v ∈ t, w v = 1 ∧
      ∑ v ∈ t, w v • v = x := by
  classical
  have hr : Set.range ((↑) : ↥t → E) = (t : Set E) := Subtype.range_coe
  rw [openS, ← hr, ht.mem_intrinsicInterior_convexHull_iff]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨fun v => if hv : v ∈ t then w ⟨v, hv⟩ else 0, fun v hv => by simpa [hv] using hw0 _,
      ?_, ?_⟩
    · rw [← hw1, ← Finset.sum_coe_sort t]; simp
    · rw [Finset.univ.affineCombination_eq_linear_combination _ w hw1, ← Finset.sum_coe_sort t]
      simp
  · rintro ⟨w, hw0, hw1, rfl⟩
    have hw1' : ∑ v : ↥t, w v = 1 := by rw [Finset.sum_coe_sort t w]; exact hw1
    refine ⟨fun v => w v, fun v => hw0 v v.2, hw1', ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1',
      Finset.sum_coe_sort t fun v => w v • v]

/-- **Lifted images of a simplex.** -/
theorem linearIndependent_lift {ι : Type*} [Fintype ι] {p : ι → E}
    (hp : AffineIndependent ℝ p) {A : E →ᵃ[ℝ] (Fin d → ℝ)}
    (hA : Set.InjOn A (convexHull ℝ (Set.range p))) :
    LinearIndependent ℝ fun i => liftw (A (p i)) 1 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [liftw_sum] at hc
  have hc' := liftw_injective (hc.trans (show (0 : Fin (d + 1) → ℝ) = liftw 0 0 by
    funext k; simp only [liftw, Pi.zero_apply]; split_ifs <;> rfl))
  obtain ⟨hcA, hcs⟩ := hc'
  -- positive and negative parts
  set cp : ι → ℝ := fun i => max (c i) 0
  set cn : ι → ℝ := fun i => max (-c i) 0
  have hcpn : ∀ i, c i = cp i - cn i := fun i => by
    simp only [cp, cn]; rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hsum : ∑ i, cp i = ∑ i, cn i := by
    have := hcs
    rw [Finset.sum_congr rfl fun i _ => hcpn i, Finset.sum_sub_distrib] at this
    linarith
  set S := ∑ i, cp i
  have hcp0 : ∀ i, 0 ≤ cp i := fun i => le_max_right _ _
  have hcn0 : ∀ i, 0 ≤ cn i := fun i => le_max_right _ _
  by_cases hS : S = 0
  · intro i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hcp0 i).1 hS i (mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hcn0 i).1 (hsum ▸ hS) i (mem_univ _)
    rw [hcpn i, h1, h2, sub_self]
  have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hcp0 i) (Ne.symm hS)
  set x := ∑ i, (cp i / S) • p i
  set y := ∑ i, (cn i / S) • p i
  have hwx : ∑ i, cp i / S = 1 := by rw [← Finset.sum_div, div_self hS]
  have hwy : ∑ i, cn i / S = 1 := by rw [← Finset.sum_div, ← hsum, div_self hS]
  have hmem : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∑ i, w i • p i ∈ convexHull ℝ (Set.range p) := fun w hw0 hw1 =>
    (convex_convexHull ℝ _).sum_mem (fun i _ => hw0 i) hw1
      fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i)
  have hx := hmem _ (fun i => div_nonneg (hcp0 i) hSpos.le) hwx
  have hy := hmem _ (fun i => div_nonneg (hcn0 i) hSpos.le) hwy
  have hAxy : A x = A y := by
    rw [affine_sum A univ _ p hwx, affine_sum A univ _ p hwy]
    have : ∑ i, c i • A (p i) = 0 := by
      rw [show ∑ i, c i • A (p i) = ∑ i ∈ univ, c i • A (p i) from rfl, ← hcA]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul, div_sub_div_same, ← hcpn, div_eq_inv_mul, mul_smul, ← Finset.smul_sum,
      this, smul_zero]
  have hxy := hA hx hy hAxy
  have hcp : ∑ i, c i • p i = 0 := by
    have : ∑ i, c i • p i = S • (x - y) := by
      simp only [x, y, ← Finset.sum_sub_distrib, Finset.smul_sum, ← sub_smul, smul_smul,
        div_sub_div_same, ← hcpn]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel₀ _ hS]
    have hxy' : x = y := hxy
    rw [this, hxy', sub_self, smul_zero]
  intro i
  exact affineIndependent_iff.1 hp univ c hcs hcp i (mem_univ _)

end AdmissiblePrescribable.PLGen
