module

public import EuclideanRips.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity

/-!
# Dense samples of star-shaped sets

Lemma 5.3 of arXiv:1602.04131: sufficiently dense finite samples of a bounded star-shaped
subset of a real inner product space have contractible strict Vietoris–Rips complexes.
A uniform contraction towards the star center supplies a dominating vertex of smaller radius.
Deleting vertices in decreasing radius leaves a simplex.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb
open scoped RealInnerProductSpace

namespace EuclideanRips

section Deletion

variable {E : Type*} [PseudoMetricSpace E]

/-- A decreasing family of dominating vertices contracts a finite Rips complex to its
complete subcomplex below a rank threshold. -/
theorem contractible_Rips_of_decreasing (X : Finset E) {r a : ℝ} (hr : 0 < r)
    (ρ : E → ℝ) (hX : X.Nonempty)
    (hclique : ∀ x ∈ X, ∀ y ∈ X, ρ x < a → ρ y < a → dist x y < r)
    (hdom : ∀ x ∈ X, a ≤ ρ x → ∃ w ∈ X, ρ w < ρ x ∧
      ∀ y ∈ X, ρ y ≤ ρ x → dist x y < r → dist w y < r) :
    ContractibleSpace (Nerve.Poly (Rips X r)) := by
  classical
  revert hX hclique hdom
  refine X.strongInductionOn ?_
  intro X ih hX hclique hdom
  obtain ⟨x, hx, hmax⟩ := X.exists_max_image ρ hX
  by_cases hxlarge : a ≤ ρ x
  · obtain ⟨w, hw, hwlt, hwn⟩ := hdom x hx hxlarge
    have hwne : w ≠ x := by intro h; simp [h] at hwlt
    have hW : (X.erase x).Nonempty := ⟨w, Finset.mem_erase.2 ⟨hwne, hw⟩⟩
    have : ContractibleSpace (Nerve.Poly (Rips (X.erase x) r)) := by
      refine ih (X.erase x) (Finset.erase_ssubset hx) hW ?_ ?_
      · intro y hy z hz
        exact hclique y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
      · intro y hy hyl
        obtain ⟨v, hv, hvlt, hvn⟩ := hdom y (Finset.mem_of_mem_erase hy) hyl
        refine ⟨v, Finset.mem_erase.2 ⟨?_, hv⟩, hvlt, ?_⟩
        · intro hvx
          subst v
          exact (not_lt_of_ge (hmax y (Finset.mem_of_mem_erase hy))) hvlt
        · intro z hz
          exact hvn z (Finset.mem_of_mem_erase hz)
    have : ContractibleSpace (Nerve.Poly (deletion (Rips X r) {x})) := by
      rw [deletion_Rips]
      infer_instance
    apply Nerve.contractibleSpace_of_deletion_dominated hwne
    intro s hs hxs
    obtain ⟨hsne, hsX, hsedge⟩ := (mem_Rips_iff hr).1 hs
    apply (mem_Rips_iff hr).2
    refine ⟨Finset.insert_nonempty _ _, Finset.insert_subset hw hsX, ?_⟩
    intro u hu v hv
    rcases Finset.mem_insert.1 hu with huw | hus
    · subst u
      rcases Finset.mem_insert.1 hv with hvw | hvs
      · subst v
        simpa using hr
      · exact hwn v (hsX hvs) (hmax v (hsX hvs)) (hsedge x hxs v hvs)
    · rcases Finset.mem_insert.1 hv with hvw | hvs
      · subst v
        rw [dist_comm]
        exact hwn u (hsX hus) (hmax u (hsX hus)) (hsedge x hxs u hus)
      · exact hsedge u hus v hvs
  · have hxsmall : ρ x < a := lt_of_not_ge hxlarge
    apply contractible_Rips_of_apex hx
    intro y hy _
    exact hclique y hy x hx ((hmax y hy).trans_lt hxsmall) hxsmall

end Deletion

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moving towards the center creates a uniform margin around every lower-radius neighbor. -/
theorem norm_sub_contract_sq (x y : E) (t : ℝ) :
    ‖y - (1 - t) • x‖ ^ 2 = (1 - t) * ‖y - x‖ ^ 2 +
      t * ‖y‖ ^ 2 - t * (1 - t) * ‖x‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A uniform contraction of the farther endpoint shortens all incident edges by a margin. -/
theorem norm_sub_contract_le {x y : E} {r t R : ℝ}
    (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1) (hR : 0 ≤ R)
    (htR : t * R ^ 2 ≤ r ^ 2 / 2) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ ‖x‖)
    (hxy : ‖y - x‖ ≤ r) :
    ‖y - (1 - t) • x‖ ≤ r * (1 - t / 4) := by
  have hxy2 : ‖y - x‖ ^ 2 ≤ r ^ 2 := sq_le_sq₀ (norm_nonneg _) hr.le |>.2 hxy
  have hy2 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hy
  have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq₀ (norm_nonneg _) hR |>.2 hx
  have h₁ := mul_le_mul_of_nonneg_left hxy2 (sub_nonneg.mpr ht1)
  have h₂ := mul_le_mul_of_nonneg_left hy2 ht.le
  have h₃ := mul_le_mul_of_nonneg_left hx2 (sq_nonneg t)
  have h₄ := mul_le_mul_of_nonneg_left htR ht.le
  have hnorm := norm_sub_contract_sq x y t
  have hbound : ‖y - (1 - t) • x‖ ^ 2 ≤ r ^ 2 * (1 - t / 2) := by
    nlinarith
  have hgoal : 0 ≤ r * (1 - t / 4) := mul_nonneg hr.le (by linarith)
  apply (sq_le_sq₀ (norm_nonneg _) hgoal).mp
  nlinarith [sq_nonneg (r * t)]

/-- Approximating a uniform contraction gives a lower-radius point adjacent to each
lower-radius neighbor. -/
theorem exists_lower_neighbor {F : Set E} {o : E} (hF : StarConvex ℝ o F)
    {r t R : ℝ} (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1) (hR : 0 ≤ R)
    (htR : t * R ^ 2 ≤ r ^ 2 / 2) (hFR : ∀ x ∈ F, dist x o ≤ R)
    (X : Finset E) (hXF : (X : Set E) ⊆ F)
    (hdense : ∀ z ∈ F, ∃ w ∈ X, dist w z < t * r / 8)
    {x : E} (hx : x ∈ X) (hxlarge : r / 2 ≤ dist x o) :
    ∃ w ∈ X, dist w o < dist x o ∧
      ∀ y ∈ X, dist y o ≤ dist x o → dist x y < r → dist w y < r := by
  let c : E := o + (1 - t) • (x - o)
  have hc : c ∈ F := hF.add_smul_sub_mem (hXF hx) (by linarith) (by linarith)
  obtain ⟨w, hw, hwc⟩ := hdense c hc
  have hco : dist c o = (1 - t) * dist x o := by
    dsimp [c]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), ← dist_eq_norm]
  refine ⟨w, hw, ?_, ?_⟩
  · have htri := dist_triangle w c o
    rw [hco] at htri
    have hsmall := mul_le_mul_of_nonneg_left hxlarge ht.le
    nlinarith
  · intro y hy hyr hxy
    have hbound := norm_sub_contract_le (x := x - o) (y := y - o)
      hr ht ht1 hR htR (by simpa only [← dist_eq_norm] using hFR x (hXF hx))
      (by simpa only [← dist_eq_norm] using hyr)
      (by simpa only [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm] using hxy.le)
    have hyc : dist y c ≤ r * (1 - t / 4) := by
      rw [dist_eq_norm]
      have heq : y - c = (y - o) - (1 - t) • (x - o) := by dsimp [c]; abel
      rw [heq]
      exact hbound
    have htri := dist_triangle w c y
    rw [dist_comm c y] at htri
    nlinarith

/-- Lemma 5.3 of arXiv:1602.04131. A sufficiently dense nonempty finite sample of a bounded
star-shaped set has a contractible strict Vietoris–Rips complex at any prescribed positive scale. -/
theorem lemma_5_3 {F : Set E} {o : E} (hF : StarConvex ℝ o F)
    (hb : Bornology.IsBounded F) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ X : Finset E, (X : Set E) ⊆ F →
      (∀ y ∈ F, ∃ x ∈ X, dist x y < δ) → X.Nonempty →
      ContractibleSpace (Nerve.Poly (Rips X r)) := by
  obtain ⟨R, hR, hFR⟩ := hb.subset_ball_lt 0 o
  let t : ℝ := min (1 / 2) (r ^ 2 / (2 * R ^ 2))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sq_pos_of_pos hr) (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htR : t * R ^ 2 ≤ r ^ 2 / 2 := by
    have ht' : t ≤ r ^ 2 / (2 * R ^ 2) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 2 * R ^ 2 by positivity)).1 ht'
    nlinarith
  refine ⟨t * r / 8, by positivity, ?_⟩
  intro X hXF hdense hX
  apply contractible_Rips_of_decreasing X (a := r / 2) hr (fun x => dist x o) hX
  · intro x _ y _ hx hy
    have htri := dist_triangle x o y
    rw [dist_comm o y] at htri
    linarith
  · intro x hx hxlarge
    exact exists_lower_neighbor hF hr ht ht1 hR.le htR
      (fun z hz => (hFR hz).le) X hXF hdense hx hxlarge

/-- Lemma 5.3 of arXiv:1602.04131, with nonemptiness of the star-shaped set supplying
nonemptiness of every dense sample. -/
theorem lemma_5_3_of_nonempty {F : Set E} {o : E} (hF : StarConvex ℝ o F)
    (hne : F.Nonempty) (hb : Bornology.IsBounded F) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ X : Finset E, (X : Set E) ⊆ F →
      (∀ y ∈ F, ∃ x ∈ X, dist x y < δ) →
      ContractibleSpace (Nerve.Poly (Rips X r)) := by
  obtain ⟨δ, hδ, h⟩ := lemma_5_3 hF hb hr
  refine ⟨δ, hδ, fun X hXF hdense => h X hXF hdense ?_⟩
  obtain ⟨x, hx, _⟩ := hdense o (hF.mem hne)
  exact ⟨x, hx⟩

end Geometry
end EuclideanRips
