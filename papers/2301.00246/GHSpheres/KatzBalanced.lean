module

public import GHSpheres.KatzPacking
public import GHSpheres.KatzStress

@[expose] public section

/-!
# Balanced configurations on the two-sphere

In the range of Remark 5.7 of arXiv:2301.00246, balance at a vertex rules
out any other vertex close to it. The five-line bound then leaves at most four
vertices in a balanced configuration. Each vertex together with its contacts
spans zero by convex combinations, so at least four vertices are needed and
all pairwise distances must agree.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped RealInnerProductSpace Classical

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- A vertex is balanced when the tangent projections of its contacts
have zero in their convex hull. -/
def BalancedAt (A : Finset E) (q : ℝ) (x : E) : Prop :=
  ∃ B ⊆ A, (∀ y ∈ B, ⟪x, y⟫ = -q) ∧ (-q) • x ∈ convexHull ℝ (B : Set E)

variable {A : Finset E} {q : ℝ} {x : E}

private theorem span_contact {B : Finset E} (hq : 0 < q)
    (hz : (-q) • x ∈ convexHull ℝ (B : Set E)) :
    (0 : E) ∈ convexHull ℝ (↑(insert x B) : Set E) := by
  have hx : x ∈ convexHull ℝ (↑(insert x B) : Set E) :=
    subset_convexHull ℝ _ (mem_insert_self _ _)
  have hb : (-q) • x ∈ convexHull ℝ (↑(insert x B) : Set E) :=
    convexHull_mono (coe_subset.mpr (subset_insert _ _)) hz
  have hp : 0 < 1 + q := by linarith
  have he : q / (1 + q) + 1 / (1 + q) = 1 := by
    rw [← add_div, add_comm q, div_self hp.ne']
  have h := convex_convexHull ℝ _ hx hb
    (div_nonneg hq.le hp.le) (div_nonneg zero_le_one hp.le) he
  have hz' : q / (1 + q) + 1 / (1 + q) * -q = 0 := by
    rw [mul_neg, div_mul_eq_mul_div, one_mul, add_neg_cancel]
  rwa [smul_smul, ← add_smul, hz', zero_smul] at h

private theorem contact_card_le (hq : 0 < q) (hb : q < cutoff)
    (hu : ∀ t ∈ A, ‖t‖ = 1) (hp : ∀ t ∈ A, ∀ u ∈ A, -q ≤ ⟪t, u⟫)
    (hc : ∀ t ∈ A, BalancedAt A q t) : A.card ≤ 4 := by
  by_contra! he
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq he
  have hs : Small B := ⟨fun t ht => hu t (hB ht),
    fun t ht u h => (neg_lt_neg hb).trans_le (hp _ (hB ht) _ (hB h))⟩
  obtain ⟨u, hu', t, ht', hne, hclose⟩ := pack B hs hcard
  obtain ⟨T, hT, ht, hz⟩ := hc t (hB ht')
  have hlt := contact_separation hq hb (hs.unit t ht') (hs.unit u hu') hne
    (fun y hy => hu y (hT hy)) (fun y hy z hz => hp _ (hT hy) _ (hT hz))
    ht (fun y hy => hp _ (hB hu') _ (hT hy)) hz
  exact (hlt.trans hb).not_ge hclose

private theorem contact_all (hq : 0 < q) (hs : Small A) (hcard : A.card ≤ 4)
    (hx : x ∈ A) (h : BalancedAt A q x) :
    A.card = 4 ∧ (0 : E) ∈ convexHull ℝ (A : Set E) ∧
      ∀ y ∈ A, x ≠ y → ⟪x, y⟫ = -q := by
  obtain ⟨B, hB, hc, hz⟩ := h
  have hi := insert_subset hx hB
  have ht := span_contact hq hz
  have hl : 4 ≤ (insert x B).card := four_le_card
    (fun y hy => hs.unit y (hi hy)) (fun y hy z hz => hs.half _ (hi hy) _ (hi hz)) ht
  have he := eq_of_subset_of_card_le hi (hcard.trans hl)
  rw [he] at ht hl
  refine ⟨le_antisymm hcard hl, ht, ?_⟩
  intro y hy hne
  rw [← he] at hy
  exact hc y ((mem_insert.mp hy).resolve_left hne.symm)

private theorem regular_value (hu : ∀ t ∈ A, ‖t‖ = 1) (hcard : A.card = 4)
    (hz : (0 : E) ∈ convexHull ℝ (A : Set E))
    (he : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → ⟪t, u⟫ = -q) : q = 1 / 3 := by
  let z := ∑ y ∈ A, y
  have hd (t) (ht : t ∈ A) : ⟪t, z⟫ = 1 - 3 * q := by
    have hh : ∑ y ∈ A.erase t, ⟪t, y⟫ = ∑ _y ∈ A.erase t, -q :=
      sum_congr rfl fun y hy => he t ht y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
    unfold z
    rw [inner_sum, ← add_sum_erase _ _ ht, hh, real_inner_self_eq_norm_sq, hu t ht, one_pow,
      sum_const, card_erase_of_mem ht, hcard]
    norm_num [sub_eq_add_neg]
  obtain ⟨w, _, hs, hw⟩ := Finset.mem_convexHull'.mp hz
  have h : ∑ t ∈ A, w t * (1 - 3 * q) = 0 := by
    calc
      _ = ∑ t ∈ A, w t * ⟪t, z⟫ := sum_congr rfl fun t ht => by rw [hd t ht]
      _ = ⟪∑ t ∈ A, w t • t, z⟫ := by simp only [sum_inner, real_inner_smul_left]
      _ = 0 := by rw [hw, inner_zero_left]
  rw [← sum_mul, hs] at h
  linarith

/-- Below the upper threshold of Remark 5.7, a nonempty configuration balanced at
each vertex for its maximal angle is a regular tetrahedron. -/
theorem balanced_regular (hq : 0 < q) (hb : q < cutoff)
    (hn : A.Nonempty) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (hp : ∀ t ∈ A, ∀ u ∈ A, -q ≤ ⟪t, u⟫) (hc : ∀ t ∈ A, BalancedAt A q t) :
    A.card = 4 ∧ q = 1 / 3 ∧ (0 : E) ∈ convexHull ℝ (A : Set E) ∧
      ∀ t ∈ A, ∀ u ∈ A, t ≠ u → ⟪t, u⟫ = -(1 / 3) := by
  have hs : Small A := ⟨hu, fun t ht u h => (neg_lt_neg hb).trans_le (hp t ht u h)⟩
  have hl := contact_card_le hq hb hu hp hc
  obtain ⟨x, hx⟩ := hn
  obtain ⟨hcard, hz, -⟩ := contact_all hq hs hl hx (hc x hx)
  have he (t) (ht : t ∈ A) := (contact_all hq hs hl ht (hc t ht)).2.2
  have hq' := regular_value hu hcard hz he
  exact ⟨hcard, hq', hz, hq' ▸ he⟩

/-- There is an unbalanced vertex at every scale strictly between the regular
tetrahedron angle and the next threshold. -/
theorem exists_unbalanced (hq : 1 / 3 < q) (hb : q < cutoff)
    (hn : A.Nonempty) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (hp : ∀ t ∈ A, ∀ u ∈ A, -q ≤ ⟪t, u⟫) :
    ∃ t ∈ A, ¬ BalancedAt A q t := by
  by_contra! h
  exact hq.ne' (balanced_regular (by linarith) hb hn hu hp h).2.1

end GHSpheres.Katz
