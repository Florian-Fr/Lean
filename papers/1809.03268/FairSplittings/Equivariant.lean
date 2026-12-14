module

public import FairSplittings.Main
public import TopComb.Spaces.BlockConstraint
public import TopComb.Spaces.JoinLift
public import TopComb.Kneser.DeletedJoinConstraint
public import TopComb.Kneser.Stretched
public import TopComb.Tverberg.Constraints.Ambient

@[expose] public section

/-!
# Equivariant criteria for almost fair splittings

Lemma 4.2 and Theorem 1.2 of arXiv:1809.03268, with the general-complex formulation
of Remark 8.1. The deleted-product criterion retains the common image of the faces
under any continuous map in counting general position. The deleted-join
statements follow by the standard join lift.
-/

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {N m q d n : ℕ}

/-- The symmetric multiple chessboard subcomplex of Lemma 4.2 of arXiv:1809.03268,
expressed in join coordinates. -/
def lemmaSigma (q k t N : ℕ) : Set (Fin q → Fin (N + 1) → ℝ) :=
  {z | z ∈ J q N ∧ (∀ i, (supp (z i)).card ≤ k - 1) ∧
    t - 1 ≤ #{i | (supp (z i)).card ≤ k - 2}}

private theorem supportBounds_iff_lemma_bounds {t k : ℕ} (ht : 1 ≤ t) (htq : t ≤ q)
    (hk : 2 ≤ k) (s : Fin q → ℕ) :
    ConstraintGeneral.SupportBounds (k - 2) (q - t + 1) s ↔
      (∀ i, s i ≤ k - 1) ∧ t - 1 ≤ #{i | s i ≤ k - 2} := by
  classical
  have he : k - 2 + 1 = k - 1 := by omega
  have hc (h : ∀ i, s i ≤ k - 1) :
      #{i | s i ≤ k - 2} + #{i | s i = k - 1} = q := by
    have hf : (univ.filter fun i => ¬ s i ≤ k - 2) =
        (univ.filter fun i => s i = k - 1) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      have := h i
      omega
    have hcount := card_filter_add_card_filter_not (s := univ) (fun i => s i ≤ k - 2)
    rw [hf] at hcount
    simpa using hcount
  simp only [ConstraintGeneral.SupportBounds, he]
  constructor
  · rintro ⟨h, hcount⟩
    have := hc h
    exact ⟨h, by omega⟩
  · rintro ⟨h, hcount⟩
    have := hc h
    exact ⟨h, by omega⟩

/-- Lemma 4.2 of arXiv:1809.03268, for `1 ≤ t ≤ q`: the equivariant map has exactly
the prescribed subcomplex as its zero set. -/
theorem lemma_4_2 {t k : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (htq : t ≤ q)
    (hk : min t 2 ≤ k) (hN : N + 1 = q * k - t) :
    ∃ Φ : (Fin q → Fin (N + 1) → ℝ) → Fin q → Fin 1 → ℝ,
      IsSrMap tupAct tupAct (J q N) (W q 1) Φ ∧
      ∀ z ∈ J q N, Φ z = 0 ↔ z ∈ lemmaSigma q k t N := by
  classical
  by_cases hk2 : 2 ≤ k
  · refine ⟨ConstraintGeneral.phi (k - 2) (q - t + 1),
      ConstraintGeneral.isSrMap_phi _ _, fun z hz => ?_⟩
    have hc : #(supp (Constraint.zhat z)) ≤ N + 1 := by
      simpa using BlockConstraint.card_supp_zhat_le hz.2.2 univ (fun _ => subset_univ _)
    have hmul : q * k = q * (k - 2 + 1) + q := by
      have he : k = (k - 2 + 1) + 1 := by omega
      calc q * k = q * ((k - 2 + 1) + 1) := congrArg (q * ·) he
        _ = _ := by ring
    have hbound : #(supp (Constraint.zhat z)) + 1 ≤
        q * (k - 2 + 1) + (q - t + 1) := by
      omega
    constructor
    · intro hzero
      have hp : pr (ConstraintGeneral.psi (k - 2) (q - t + 1) z) = 0 := by
        funext i
        exact congrFun (congrFun hzero i) 0
      have hg := ConstraintGeneral.supportBounds_of_pr_psi_eq_zero (by omega) hz.1 hz.2.2 hbound hp
      exact ⟨hz, (supportBounds_iff_lemma_bounds ht htq hk2 (suppCard z)).1 hg⟩
    · intro hmem
      exact ConstraintGeneral.phi_eq_zero_of_supportBounds
        ((supportBounds_iff_lemma_bounds ht htq hk2 (suppCard z)).2 hmem.2)
  · have hk1 : k = 1 := by omega
    have ht1 : t = 1 := by omega
    subst k
    subst t
    let Φ : (Fin q → Fin (N + 1) → ℝ) → Fin q → Fin 1 → ℝ :=
      fun z i _ => pr (tw z) i
    refine ⟨Φ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (continuous_pi fun i => continuous_pi fun _ =>
        (continuous_apply i).comp (continuous_pr.comp continuous_tw)).continuousOn
    · intro z _
      rw [mem_W_iff_forall]
      exact fun _ => sum_pr (tw z)
    · intro π z _
      funext i j
      simp only [Φ, tw_tupAct, pr_tupAct, tupAct_apply]
    · intro z hz
      constructor
      · intro hzero
        have hc : #(supp (Constraint.zhat z)) ≤ N + 1 := by
          simpa using BlockConstraint.card_supp_zhat_le hz.2.2 univ
            (fun _ => subset_univ _)
        have hp : pr (tw z) = 0 := by
          funext i
          exact congrFun (congrFun hzero i) 0
        have hz0 := BlockConstraint.eq_zero_of_pr_tw_eq_zero hz.1
          (by simpa only [Nat.mul_one] using lt_of_le_of_lt hc (by omega)) hp
        have hsum := hz.2.1
        rw [hz0] at hsum
        norm_num at hsum
      · intro hmem
        have hz0 : z = 0 := by
          funext i v
          have hi : (supp (z i)).card = 0 := Nat.eq_zero_of_le_zero (hmem.2.1 i)
          exact notMem_supp.1 (card_eq_zero.1 hi ▸ notMem_empty v)
        funext i j
        simp [Φ, hz0, tw_apply, pr_apply]

/-- Saturated block constraints give the count conditions of an almost fair splitting;
the counting argument in the proof of Theorem 1.2 of arXiv:1809.03268. -/
theorem almostFair_of_blockSupportBounds (c : Fin (N + 1) → Fin m) (hq : 2 ≤ q)
    (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hN : N + 1 ≤ (q - 1) * (d + m + 1) + 1)
    (S : Fin q → Finset (Fin (N + 1)))
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hB : ∀ j, BlockSupportBounds q (part c j).card (fun i => (S i ∩ part c j).card))
    (hcount : (q - 1) * (d + 1) + 1 ≤ ∑ i, (S i).card) :
    IsAlmostFairSplitting c S ∧ ∑ i, (S i).card = (q - 1) * (d + 1) + 1 := by
  classical
  let a (j : Fin m) := (part c j).card + 1 - q
  have ha (j : Fin m) : a j + (q - 1) = (part c j).card := by
    have := hV j
    dsimp [a]
    omega
  have htotal : ∑ j, ∑ i, (S i ∩ part c j).card = ∑ i, (S i).card := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_card_inter_part c (S i)
  have hle (j : Fin m) : ∑ i, (S i ∩ part c j).card ≤ a j :=
    (hB j).sum_le (by omega)
  have hsumle : ∑ i, (S i).card ≤ ∑ j, a j := by
    rw [← htotal]
    exact sum_le_sum fun j _ => hle j
  have hparts : (∑ j, a j) + m * (q - 1) = N + 1 := by
    calc
      _ = ∑ j, (a j + (q - 1)) := by simp [Finset.sum_add_distrib]
      _ = ∑ j, (part c j).card := sum_congr rfl fun j _ => ha j
      _ = N + 1 := by simpa using sum_card_part c
  have hdim : (q - 1) * (d + m + 1) + 1 =
      ((q - 1) * (d + 1) + 1) + m * (q - 1) := by ring
  have htotalEq : ∑ i, (S i).card = (q - 1) * (d + 1) + 1 := by
    omega
  have hsumEq : ∑ j, ∑ i, (S i ∩ part c j).card = ∑ j, a j := by
    omega
  have heach (j : Fin m) : ∑ i, (S i ∩ part c j).card = a j :=
    (sum_eq_sum_iff_of_le (fun j _ => hle j)).1 hsumEq j (mem_univ _)
  refine ⟨⟨hS, ?_, ?_⟩, htotalEq⟩
  · intro i j
    exact (hB j).lower_of_sum_eq (by omega) (heach j) i
  · intro j
    have hc := uncovered_add_sum c S hS j
    rw [heach j] at hc
    have := ha j
    omega

/-- The deleted-product criterion retaining a common image in counting general position;
the core of Theorem 1.2 and Remark 4.3 of arXiv:1809.03268. -/
theorem exists_almostFair_of_no_map (K : Cx N) (c : Fin (N + 1) → Fin m)
    (hq : 2 ≤ q) (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hN : N + 1 ≤ (q - 1) * (d + m + 1) + 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space)
    (hgp : ∀ S : Fin q → Finset (Fin (N + 1)),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) → ImagesMeet f S →
        (q - 1) * (d + 1) + 1 ≤ ∑ i, (S i).card)
    (hK : ¬ ∃ g, IsSrMap tupAct tupAct (PiK K (fun _ => N)) (SW q (d + m)) g) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, S i ∈ K.faces) ∧
      IsAlmostFairSplitting c S ∧ ImagesMeet f S ∧
      (∑ i, (S i).card = (q - 1) * (d + 1) + 1) ∧
      ∀ j, BlockSupportBounds q (part c j).card (fun i => (S i ∩ part c j).card) := by
  classical
  let T := fun x : Fin q → Fin (N + 1) → ℝ =>
    pairW (testPi f x) (BlockConstraint.phi (part c) x)
  have hz : ∃ x ∈ PiK K (fun _ => N), T x = 0 := by
    by_contra h
    push Not at h
    apply hK
    apply exists_srMap_SW_iff.2
    refine ⟨T, ?_, ?_, ?_⟩
    · exact continuous_pairW.comp_continuousOn
        ((continuousOn_testPi_PiK hf).prodMk
          (BlockConstraint.continuous_phi (part c)).continuousOn)
    · intro x hx
      exact ⟨pairW_mem_W (testPi_mem_W f x) (BlockConstraint.phi_mem_W (part c) x), h x hx⟩
    · intro π x _
      simp only [T, testPi_tupAct, BlockConstraint.phi_tupAct, pairW_tupAct]
  obtain ⟨x, hx, hx0⟩ := hz
  have hzeros := pairW_eq_zero_iff.1 hx0
  let S := fun i => supp (x i)
  have hS : ∀ i j, i ≠ j → Disjoint (S i) (S j) := hx.1.2.1
  have hmeet : ImagesMeet f S := by
    let i₀ : Fin q := ⟨0, by omega⟩
    exact ⟨f (x i₀), fun i => ⟨x i, mem_face_supp (hx.1.1 i),
      testPi_eq_zero_iff.1 hzeros.1 i i₀⟩⟩
  have hB := (BlockConstraint.phi_eq_zero_iff (by omega) (part c)
    (fun i v => (hx.1.1 i).1 v) hS).1 hzeros.2
  have hfair := almostFair_of_blockSupportBounds c hq hV hN S hS hB (hgp S hS hmeet)
  exact ⟨S, hx.2, hfair.1, hmeet, hfair.2, hB⟩

/-- Theorem 1.2 of arXiv:1809.03268 in deleted-product form, for the complexes of Remark 8.1. -/
theorem theorem_1_2_prod (K : Cx N) (c : Fin (N + 1) → Fin m)
    (hq : 2 ≤ q) (hn : m + 1 ≤ n) (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hN : N + 1 ≤ (q - 1) * n + 1)
    (hK : ¬ ∃ g, IsSrMap tupAct tupAct (PiK K (fun _ => N)) (SW q (n - 1)) g) :
    ∃ S : Fin q → Finset (Fin (N + 1)),
      (∀ i, S i ∈ K.faces ∨ S i = ∅) ∧ IsAlmostFairSplitting c S := by
  let d := n - m - 1
  have hdim : d + m = n - 1 := by dsimp [d]; omega
  have hdim' : d + m + 1 = n := by omega
  obtain ⟨S, hfaces, hfair, _⟩ := exists_almostFair_of_no_map (d := d) K c hq hV
    (by simpa only [hdim'] using hN)
    (affMap (stretchedPts d (N + 1))) (continuous_affMap _).continuousOn
    (fun S hS hmeet => by
      by_contra h
      exact not_imagesMeet_affMap_stretched (by omega) hS (by omega) hmeet)
    (by rw [hdim]; exact hK)
  exact ⟨S, fun i => Or.inl (hfaces i), hfair⟩

/-- An obstruction on the deleted join implies the corresponding obstruction on the
deleted product, as used in Theorem 1.2 of arXiv:1809.03268. -/
theorem no_product_map_of_no_join_map (K : Cx N) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hK : ¬ ∃ g, IsSrMap tupAct tupAct (deletedJoin q K) (SW q n) g) :
    ¬ ∃ g, IsSrMap tupAct tupAct (PiK K (fun _ => N)) (SW q (n - 1)) g := by
  intro h
  obtain ⟨g, hg⟩ := exists_srMap_SW_iff.1 h
  obtain ⟨L, hL⟩ := exists_srMap_SigmaK_of_PiK hq K hg
  apply hK
  apply exists_srMap_SW_iff.2
  have he : n - 1 + 1 = n := by omega
  have hmap : ∃ L,
      IsSrMap tupAct tupAct (SigmaK K (fun _ => N)) (Wne q (n - 1 + 1)) L := ⟨L, hL⟩
  rw [he] at hmap
  exact hmap

/-- Remark 8.1 of arXiv:1809.03268: the equivariant criterion for any simplicial complex. -/
theorem remark_8_1 (K : Cx N) (c : Fin (N + 1) → Fin m)
    (hq : 2 ≤ q) (hn : m + 1 ≤ n) (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hN : N + 1 ≤ (q - 1) * n + 1)
    (hK : ¬ ∃ g, IsSrMap tupAct tupAct (deletedJoin q K) (SW q n) g) :
    ∃ S : Fin q → Finset (Fin (N + 1)),
      (∀ i, S i ∈ K.faces ∨ S i = ∅) ∧ IsAlmostFairSplitting c S :=
  theorem_1_2_prod K c hq hn hV hN
    (no_product_map_of_no_join_map K (by omega) (by omega) hK)

/-- Theorem 1.2 of arXiv:1809.03268: the deleted-join obstruction gives independent
sets forming an almost fair splitting. -/
theorem theorem_1_2 (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hq : 2 ≤ q) (hn : m + 1 ≤ n) (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hN : N + 1 ≤ (q - 1) * n + 1)
    (hG : ¬ ∃ g, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) g) :
    ∃ S : Fin q → Finset (Fin (N + 1)),
      (∀ i, IsIndep G (S i)) ∧ IsAlmostFairSplitting c S := by
  obtain ⟨S, hfaces, hfair⟩ := remark_8_1 (indCx G) c hq hn hV hN hG
  refine ⟨S, fun i => ?_, hfair⟩
  rcases hfaces i with hi | hi
  · exact (mem_indCx.1 hi).2
  · simp [hi, IsIndep]

/-- Remark 4.5 of arXiv:1809.03268: failure of the topological Tverberg property
produces the deleted-join map. -/
theorem remark_4_5_tverberg (G : SimpleGraph (Fin (N + 1))) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hT : ¬ TverbergCx q (n - 1) (indCx G)) :
    ∃ g, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) g := by
  classical
  simp only [TverbergCx] at hT
  push Not at hT
  obtain ⟨f, hf, hno⟩ := hT
  have hnoc : NoCoincidence (indCx G) (fun _ : Fin q => N) f :=
    fun S hS hfaces hmeet => hno S hfaces hS.2 hmeet
  obtain ⟨L, hL⟩ := exists_srMap_SigmaK_of_PiK hq (indCx G)
    (isSrMap_testPi_PiK hf hnoc)
  apply exists_srMap_SW_iff.2
  have he : n - 1 + 1 = n := by omega
  have hmap : ∃ L,
      IsSrMap tupAct tupAct (SigmaK (indCx G) (fun _ => N)) (Wne q (n - 1 + 1)) L := ⟨L, hL⟩
  rw [he] at hmap
  exact hmap


/-- The equal-size conclusion in Remark 4.5 of arXiv:1809.03268 when every part
has cardinality `q * k j - 1`. -/
theorem remark_4_5_equal (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hq : 2 ≤ q) (hn : m + 1 ≤ n) (k : Fin m → ℕ) (hk : ∀ j, 1 ≤ k j)
    (hpart : ∀ j, (part c j).card = q * k j - 1)
    (hN : N + 1 ≤ (q - 1) * n + 1)
    (hG : ¬ ∃ g, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) g) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S ∧
      (∀ i j, (S i ∩ part c j).card = k j - 1) ∧
      ∀ i i', (S i).card = (S i').card := by
  have hT : TverbergCx q (n - 1) (indCx G) := by
    by_contra hT
    exact hG (remark_4_5_tverberg G (by omega) (by omega) hT)
  have hNeq : N + 1 = (q - 1) * n + 1 := by
    obtain ⟨S, _, hdisj, hmeet⟩ := hT
      (affMap (stretchedPts (n - 1) (N + 1))) (continuous_affMap _).continuousOn
    have hlo := card_le_of_isTverbergTuple_stretchedPts (by omega : 1 ≤ q)
      ((imagesMeet_affMap_stretched_iff hdisj).1 hmeet)
    have hhi : ∑ i, (S i).card ≤ N + 1 := by
      calc
        ∑ i, (S i).card = (univ.biUnion S).card :=
          (card_biUnion (fun i _ j _ hij => hdisj i j hij)).symm
        _ ≤ N + 1 := (card_le_univ _).trans (by simp)
    have he : n - 1 + 1 = n := by omega
    rw [he] at hlo
    omega
  obtain ⟨S, hi, hf, hb, he⟩ := theorem_1_1 hq hn G c k hk hpart hNeq hT
  refine ⟨S, hi, hf, hb, he, fun i i' => ?_⟩
  rw [← sum_card_inter_part c (S i), ← sum_card_inter_part c (S i')]
  simp only [he]


end FairSplittings

end

