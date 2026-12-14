module

public import FairSplittings.Defs

/-!
# Products of stable almost fair splittings

The refinement argument of Theorem 6.6 of arXiv:1809.03268. Each set in a first splitting
is ordered as a path and split again. The floor quotas compose, and the uncovered vertices
are counted separately in the disjoint first-level sets.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace FairSplittings

/-- The universal stable-splitting property in Theorem 6.6 of arXiv:1809.03268. -/
def SplitProp (q s m : ℕ) : Prop :=
  ∀ n (c : Fin n → Fin m), (∀ j, q - 1 ≤ (part c j).card) →
    ∃ S : Fin q → Finset (Fin n),
      (∀ i, IsPathStable s (S i)) ∧ IsAlmostFairSplitting c S

/-- The floor quota in an iterated splitting. -/
theorem quota_compose {L a q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hL : q₁ * q₂ - 1 ≤ L) (ha : (L + 1) / q₁ - 1 ≤ a) :
    q₂ - 1 ≤ a ∧ (L + 1) / (q₁ * q₂) - 1 ≤ (a + 1) / q₂ - 1 := by
  have hmul : 1 ≤ q₁ * q₂ := by nlinarith
  have hdiv : q₂ ≤ (L + 1) / q₁ := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have hL' : q₁ * q₂ ≤ L + 1 := by omega
    nlinarith
  refine ⟨by omega, ?_⟩
  have hle : (L + 1) / q₁ ≤ a + 1 := by omega
  have hd := Nat.div_le_div_right (c := q₂) hle
  rw [Nat.div_div_eq_div_mul] at hd
  omega

/-- Distance growth along an ordered set whose consecutive vertices are separated by `s`. -/
theorem orderEmb_gap {l n s : ℕ} (e : Fin l ↪o Fin n)
    (hstep : ∀ a b : Fin l, a.val + 1 = b.val → (e a).val + s ≤ (e b).val)
    {a b : Fin l} (hab : a ≤ b) :
    (e a).val + s * (b.val - a.val) ≤ (e b).val := by
  have aux : ∀ t, a.val ≤ t → ∀ ht : t < l,
      (e a).val + s * (t - a.val) ≤ (e ⟨t, ht⟩).val := by
    intro t hat
    induction t, hat using Nat.le_induction with
    | base => intro ht; simp
    | succ t hat ih =>
      intro ht
      have ht' : t < l := by omega
      have hprev := ih ht'
      have hnext := hstep ⟨t, ht'⟩ ⟨t + 1, ht⟩ rfl
      have heq : t + 1 - a.val = (t - a.val) + 1 := by omega
      rw [heq, mul_add]
      omega
  exact aux b.val hab b.isLt

/-- Stability multiplies when a stable subset is selected in an ordered stable set. -/
theorem pathStable_map {l n s₁ s₂ : ℕ} (e : Fin l ↪o Fin n)
    (he : IsPathStable s₁ (univ.map e.toEmbedding))
    (T : Finset (Fin l)) (hT : IsPathStable s₂ T) :
    IsPathStable (s₁ * s₂) (T.map e.toEmbedding) := by
  have hstep (a b : Fin l) (hab : a.val + 1 = b.val) :
      (e a).val + s₁ ≤ (e b).val := by
    have hab' : a < b := by omega
    have hea : e a ∈ univ.map e.toEmbedding := mem_map.mpr ⟨a, mem_univ _, rfl⟩
    have heb : e b ∈ univ.map e.toEmbedding := mem_map.mpr ⟨b, mem_univ _, rfl⟩
    have h := he _ hea _ heb (ne_of_lt (e.strictMono hab'))
    change s₁ ≤ Nat.dist (e a).val (e b).val at h
    rw [Nat.dist_eq_sub_of_le (le_of_lt (e.strictMono hab'))] at h
    have hmono : (e a).val ≤ (e b).val := (e.strictMono hab').le
    omega
  intro v hv w hw hvw
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
  have hab : a ≠ b := fun h => hvw (congrArg e h)
  have hdist := hT a ha b hb hab
  change s₁ * s₂ ≤ Nat.dist (e a).val (e b).val
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hgap := orderEmb_gap e hstep (le_of_lt hlt)
    rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)] at hdist
    rw [Nat.dist_eq_sub_of_le (le_of_lt (e.strictMono hlt))]
    have hmul := Nat.mul_le_mul_left s₁ hdist
    omega
  · have hgap := orderEmb_gap e hstep (le_of_lt hlt)
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hlt)] at hdist
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt (e.strictMono hlt))]
    have hmul := Nat.mul_le_mul_left s₁ hdist
    omega

/-- Intersection counts are preserved by an injective relabelling. -/
theorem map_inter_part {l n m : ℕ} (e : Fin l ↪ Fin n) (c : Fin n → Fin m)
    (T : Finset (Fin l)) (j : Fin m) :
    T.map e ∩ part c j = (T ∩ part (c ∘ e) j).map e := by
  ext v
  simp only [mem_inter, mem_map, mem_part, Function.comp_apply]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    exact ⟨a, ⟨ha, hc⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hc⟩

/-- Refinement preserves almost fairness, with the product number of sets. -/
theorem refine_almostFair {n m q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (c : Fin n → Fin m) (hpart : ∀ j, q₁ * q₂ - 1 ≤ (part c j).card)
    (S : Fin q₁ → Finset (Fin n)) (hS : IsAlmostFairSplitting c S)
    (T : ∀ i : Fin q₁, Fin q₂ → Finset (Fin (S i).card))
    (hT : ∀ i, IsAlmostFairSplitting (c ∘ (S i).orderEmbOfFin rfl) (T i)) :
    IsAlmostFairSplitting c (fun k : Fin (q₁ * q₂) =>
      (T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).map
        ((S (finProdFinEquiv.symm k).1).orderEmbOfFin rfl).toEmbedding) := by
  let e (i : Fin q₁) := (S i).orderEmbOfFin rfl
  let U (p : Fin q₁ × Fin q₂) := (T p.1 p.2).map (e p.1).toEmbedding
  let R (k : Fin (q₁ * q₂)) := U (finProdFinEquiv.symm k)
  have hUsub (p : Fin q₁ × Fin q₂) : U p ⊆ S p.1 := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := mem_map.mp hv
    exact orderEmbOfFin_mem _ rfl a
  have hUdisj (p p' : Fin q₁ × Fin q₂) (hpp' : p ≠ p') : Disjoint (U p) (U p') := by
    by_cases hi : p.1 = p'.1
    · have hj : p.2 ≠ p'.2 := fun hj => hpp' (Prod.ext hi hj)
      obtain ⟨i, j⟩ := p
      obtain ⟨i', j'⟩ := p'
      dsimp at hi hj
      subst i'
      exact (disjoint_map _).mpr ((hT i).disjoint j j' hj)
    · exact (hS.disjoint _ _ hi).mono (hUsub p) (hUsub p')
  have hRdisj (i j : Fin (q₁ * q₂)) (hij : i ≠ j) : Disjoint (R i) (R j) :=
    hUdisj _ _ (fun heq => hij (finProdFinEquiv.symm.injective heq))
  have hcard (i : Fin q₁) (j : Fin m) :
      (part (c ∘ e i) j).card = (S i ∩ part c j).card := by
    have hm := map_inter_part (e i).toEmbedding c univ j
    rw [map_orderEmbOfFin_univ (S i) rfl] at hm
    simpa using congrArg Finset.card hm.symm
  have hUcard (i : Fin q₁) (k : Fin q₂) (j : Fin m) :
      (U (i, k) ∩ part c j).card = (T i k ∩ part (c ∘ e i) j).card := by
    dsimp [U]
    rw [map_inter_part, card_map]
    simp only [RelEmbedding.coe_toEmbedding]
  have hsumR (j : Fin m) :
      ∑ k, (R k ∩ part c j).card = ∑ i, ∑ k, (T i k ∩ part (c ∘ e i) j).card := by
    rw [← Equiv.sum_comp finProdFinEquiv (fun k => (R k ∩ part c j).card)]
    simp only [R, Equiv.symm_apply_apply, Fintype.sum_prod_type, hUcard]
  change IsAlmostFairSplitting c R
  refine ⟨hRdisj, ?_, ?_⟩
  · intro k j
    let p := finProdFinEquiv.symm k
    change ((part c j).card + 1) / (q₁ * q₂) - 1 ≤ (U (p.1, p.2) ∩ part c j).card
    rw [hUcard]
    have hlarge := (hT p.1).large p.2 j
    change ((part (c ∘ e p.1) j).card + 1) / q₂ - 1 ≤ _ at hlarge
    rw [hcard] at hlarge
    exact (quota_compose hq₁ hq₂ (hpart j) (hS.large p.1 j)).2.trans hlarge
  · intro j
    let D (i : Fin q₁) := (part (c ∘ e i) j \ univ.biUnion (T i)).card
    have hD (i : Fin q₁) : D i ≤ q₂ - 1 := (hT i).covers j
    have hcount (i : Fin q₁) : D i + ∑ k, (T i k ∩ part (c ∘ e i) j).card =
        (S i ∩ part c j).card := by
      rw [← hcard]
      exact uncovered_add_sum _ _ (hT i).disjoint j
    have hcounts : (∑ i, D i) + (∑ i, ∑ k, (T i k ∩ part (c ∘ e i) j).card) =
        ∑ i, (S i ∩ part c j).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => hcount i)
    have hDsum : (∑ i, D i) ≤ q₁ * (q₂ - 1) := by
      simpa using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin q₁))) => hD i)
    have hcoarse := uncovered_add_sum c S hS.disjoint j
    have hfine := uncovered_add_sum c R hRdisj j
    rw [hsumR] at hfine
    have hcover := hS.covers j
    have hnum : q₁ - 1 + q₁ * (q₂ - 1) = q₁ * q₂ - 1 := by
      have hq₁' : q₁ - 1 + 1 = q₁ := by omega
      have hq₂' : q₂ - 1 + 1 = q₂ := by omega
      have heq : q₁ - 1 + q₁ * (q₂ - 1) + 1 = q₁ * q₂ := by nlinarith
      omega
    omega

/-- Theorem 6.6 of arXiv:1809.03268: stability and the number of splitting sets multiply. -/
theorem theorem_6_6 {q₁ q₂ s₁ s₂ m : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (h₁ : SplitProp q₁ s₁ m) (h₂ : SplitProp q₂ s₂ m) :
    SplitProp (q₁ * q₂) (s₁ * s₂) m := by
  intro n c hpart
  have hqle : q₁ ≤ q₁ * q₂ := by nlinarith
  obtain ⟨S, hstable, hS⟩ := h₁ n c (fun j => by have := hpart j; omega)
  let e (i : Fin q₁) := (S i).orderEmbOfFin rfl
  have hcard (i : Fin q₁) (j : Fin m) :
      (part (c ∘ e i) j).card = (S i ∩ part c j).card := by
    have hm := map_inter_part (e i).toEmbedding c univ j
    rw [map_orderEmbOfFin_univ (S i) rfl] at hm
    simpa using congrArg Finset.card hm.symm
  have hsmall (i : Fin q₁) (j : Fin m) : q₂ - 1 ≤ (part (c ∘ e i) j).card := by
    rw [hcard]
    exact (quota_compose hq₁ hq₂ (hpart j) (hS.large i j)).1
  choose T hTstable hT using fun i => h₂ (S i).card (c ∘ e i) (hsmall i)
  refine ⟨fun k => (T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).map
    (e (finProdFinEquiv.symm k).1).toEmbedding, ?_,
    refine_almostFair hq₁ hq₂ c hpart S hS T hT⟩
  intro k
  apply pathStable_map _ _ _ (hTstable _ _)
  simpa [e, map_orderEmbOfFin_univ] using hstable (finProdFinEquiv.symm k).1

end FairSplittings
