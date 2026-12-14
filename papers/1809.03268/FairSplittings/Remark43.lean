module

public import FairSplittings.Equivariant

/-!
# The intersection criterion for graph augmentation

Remark 4.3 of arXiv:1809.03268. At the minimum possible number of vertices, the intersection
of the affine images of the splitting faces is a singleton. Two intersection points would
give two barycentric tuples; extending their affine line until a coefficient vanishes would
give a smaller tuple with intersecting images.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {q N d m n : ℕ}

/-- At the counting-general-position threshold, affine images of disjoint faces have at most
one common point, as used in Remark 4.3 of arXiv:1809.03268. -/
theorem intersection_subsingleton_of_minimal (hq : 1 ≤ q)
    (p : Fin (N + 1) → Fin d → ℝ) (L : ℕ)
    (hgp : ∀ S : Fin q → Finset (Fin (N + 1)),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) → ImagesMeet (affMap p) S →
      L ≤ ∑ i, (S i).card)
    (S : Fin q → Finset (Fin (N + 1)))
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hcard : ∑ i, (S i).card = L) :
    (⋂ i, affMap p '' face (S i)).Subsingleton := by
  intro y hy z hz
  simp only [Set.mem_iInter] at hy hz
  choose x hx hxy using hy
  choose w hw hwz using hz
  by_contra hyz
  let i₀ : Fin q := ⟨0, by omega⟩
  have hex : ∃ v, x i₀ v < w i₀ v := by
    by_contra h
    push Not at h
    have heq : ∑ v, w i₀ v = ∑ v, x i₀ v := (hw i₀).1.2.trans (hx i₀).1.2.symm
    have heach := (sum_eq_sum_iff_of_le (fun v _ => h v)).mp heq
    have hwx : w i₀ = x i₀ := funext (fun v => heach v (mem_univ _))
    exact hyz ((hxy i₀).symm.trans ((congrArg (affMap p) hwx).symm.trans (hwz i₀)))
  let D (a : Fin q × Fin (N + 1)) := w a.1 a.2 - x a.1 a.2
  let A : Finset (Fin q × Fin (N + 1)) := univ.filter fun a => 0 < D a
  have hA : A.Nonempty := by
    obtain ⟨v, hv⟩ := hex
    exact ⟨(i₀, v), by simp [A, D, hv]⟩
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image (fun a => x a.1 a.2 / D a) hA
  have hD : 0 < D a₀ := (mem_filter.mp ha₀).2
  let r : ℝ := x a₀.1 a₀.2 / D a₀
  have hr : 0 ≤ r := div_nonneg ((hx a₀.1).1.1 a₀.2) hD.le
  let u : Fin q → Fin (N + 1) → ℝ :=
    fun i v => x i v - r * (w i v - x i v)
  have hu_nonneg (i : Fin q) (v : Fin (N + 1)) : 0 ≤ u i v := by
    dsimp [u]
    apply sub_nonneg.mpr
    by_cases hpos : 0 < w i v - x i v
    · apply (le_div_iff₀ hpos).mp
      exact hmin (i, v) (mem_filter.mpr ⟨mem_univ _, hpos⟩)
    · exact (mul_nonpos_of_nonneg_of_nonpos hr (by linarith)).trans ((hx i).1.1 v)
  have hu_sum (i : Fin q) : ∑ v, u i v = 1 := by
    simp only [u, sum_sub_distrib, ← mul_sum, (hx i).1.2, (hw i).1.2,
      sub_self, mul_zero, sub_zero]
  have hu_sub (i : Fin q) : supp (u i) ⊆ S i := by
    intro v hv
    by_contra hvS
    have hx0 : x i v = 0 := notMem_supp.mp (fun hvx => hvS ((hx i).2 hvx))
    have hw0 : w i v = 0 := notMem_supp.mp (fun hvw => hvS ((hw i).2 hvw))
    apply mem_supp.mp hv
    simp [u, hx0, hw0]
  have hu_zero : u a₀.1 a₀.2 = 0 := by
    change x a₀.1 a₀.2 - (x a₀.1 a₀.2 / D a₀) * D a₀ = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hD), sub_self]
  have haS : a₀.2 ∈ S a₀.1 := by
    apply (hw a₀.1).2
    apply mem_supp.mpr
    have hxpos := (hx a₀.1).1.1 a₀.2
    dsimp [D] at hD
    linarith
  have hu_strict : (supp (u a₀.1)).card < (S a₀.1).card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu_sub a₀.1, ?_⟩)
    intro heq
    have hmem : a₀.2 ∈ supp (u a₀.1) := heq.symm ▸ haS
    exact mem_supp.mp hmem hu_zero
  have hu_disj (i j : Fin q) (hij : i ≠ j) : Disjoint (supp (u i)) (supp (u j)) :=
    (hS i j hij).mono (hu_sub i) (hu_sub j)
  have hu_image (i : Fin q) : affMap p (u i) = y - r • (z - y) := by
    calc
      affMap p (u i) = affMap p (x i) - r • (affMap p (w i) - affMap p (x i)) := by
        simp [affMap, u, sub_smul, mul_smul, sum_sub_distrib, smul_sub, Finset.smul_sum]
      _ = y - r • (z - y) := by rw [hxy i, hwz i]
  have hu_meet : ImagesMeet (affMap p) (fun i => supp (u i)) :=
    ⟨y - r • (z - y), fun i => ⟨u i, ⟨⟨hu_nonneg i, hu_sum i⟩, subset_rfl⟩, hu_image i⟩⟩
  have hlow := hgp _ hu_disj hu_meet
  have hlt : (∑ i, (supp (u i)).card) < ∑ i, (S i).card :=
    sum_lt_sum (fun i _ => card_le_card (hu_sub i)) ⟨a₀.1, mem_univ _, hu_strict⟩
  omega

/-- The affine-map augmentation criterion of Remark 4.3 of arXiv:1809.03268. -/
def AugmentationSafe (K : Cx N) (p : Fin (N + 1) → Fin d → ℝ)
    (H : SimpleGraph (Fin (N + 1))) : Prop :=
  ∀ S : Fin q → Finset (Fin (N + 1)), (∀ i, S i ∈ K.faces) →
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    (∃ y, (⋂ i, affMap p '' face (S i)) = {y}) → ∀ i, IsIndep H (S i)

/-- Remark 4.3 of arXiv:1809.03268, in the stronger deleted-product formulation. -/
theorem remark_4_3_prod (hq : 2 ≤ q) (K : Cx N) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hN : N + 1 ≤ (q - 1) * (d + m + 1) + 1)
    (p : Fin (N + 1) → Fin d → ℝ)
    (hgp : ∀ S : Fin q → Finset (Fin (N + 1)),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) → ImagesMeet (affMap p) S →
      (q - 1) * (d + 1) + 1 ≤ ∑ i, (S i).card)
    (hno : ¬ ∃ F, IsSrMap tupAct tupAct (PiK K (fun _ : Fin q => N)) (SW q (d + m)) F)
    (H : SimpleGraph (Fin (N + 1))) (hsafe : AugmentationSafe (q := q) K p H) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep H (S i)) ∧
      IsAlmostFairSplitting c S := by
  obtain ⟨S, hS, hfair, hmeet, hcard, -⟩ := exists_almostFair_of_no_map K c hq hV hN
    (affMap p) (continuous_affMap _).continuousOn hgp hno
  have hsub := intersection_subsingleton_of_minimal (by omega) p _ hgp S hfair.disjoint hcard
  obtain ⟨y, hy⟩ := hmeet
  have hy' : y ∈ ⋂ i, affMap p '' face (S i) := Set.mem_iInter.mpr hy
  have heq : (⋂ i, affMap p '' face (S i)) = {y} := by
    ext z
    exact ⟨fun hz => Set.mem_singleton_iff.mpr (hsub hz hy'),
      fun hz => (Set.mem_singleton_iff.mp hz) ▸ hy'⟩
  exact ⟨S, hsafe S hS hfair.disjoint ⟨y, heq⟩, hfair⟩

/-- Remark 4.3 of arXiv:1809.03268: affine intersection obstructions allow additional edges. -/
theorem remark_4_3 (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hN : N + 1 ≤ (q - 1) * n + 1)
    (p : Fin (N + 1) → Fin (n - m - 1) → ℝ)
    (hgp : ∀ S : Fin q → Finset (Fin (N + 1)),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) → ImagesMeet (affMap p) S →
      (q - 1) * (n - m - 1 + 1) + 1 ≤ ∑ i, (S i).card)
    (hno : ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F)
    (H : SimpleGraph (Fin (N + 1))) (hsafe : AugmentationSafe (q := q) (indCx G) p H) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep H (S i)) ∧
      IsAlmostFairSplitting c S := by
  have hd : n - m - 1 + m = n - 1 := by omega
  have hn' : n - m - 1 + m + 1 = n := by omega
  apply remark_4_3_prod hq (indCx G) c hV (by simpa [hn'] using hN) p hgp
    _ H hsafe
  rw [hd]
  exact no_product_map_of_no_join_map (indCx G) (by omega) (by omega) hno

end FairSplittings
