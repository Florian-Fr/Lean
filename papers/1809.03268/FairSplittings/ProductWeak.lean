module

public import FairSplittings.Product
public import FairSplittings.Stretched

/-!
# Refinement of weakly stable splittings

The second assertion of Theorem 6.6 of arXiv:1809.03268, with the number of colors as the
weak-stability parameter. The indices of the windows containing successive occurrences of
one color strictly increase. Selecting every `s`-th occurrence therefore gives distance at
least `(s - 1) * (q - 1) + 1`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

/-- Weak stability from Section 6 of arXiv:1809.03268. The zero-window case has one vertex;
positive numbers of windows are represented by colorful tuples. -/
def IsWeaklyStable {n q : ℕ} (S : Fin q → Finset (Fin n)) : Prop :=
  (∑ i, (S i).card) = 1 ∨ ∃ d, IsColorfulTuple q d S

/-- The weakly stable version of the splitting property in Theorem 6.6. -/
def SplitPropWeak (q s m : ℕ) : Prop :=
  ∀ n (c : Fin n → Fin m), (∀ j, q - 1 ≤ (part c j).card) →
    ∃ S : Fin q → Finset (Fin n),
      (∀ i, IsPathStable s (S i)) ∧ IsAlmostFairSplitting c S ∧ IsWeaklyStable S

/-- An increasing natural-valued function increases by at least the index difference. -/
theorem strictMono_nat_gap {l : ℕ} (f : Fin l → ℕ) (hf : StrictMono f)
    {a b : Fin l} (hab : a ≤ b) : f a + (b.val - a.val) ≤ f b := by
  have aux : ∀ t, a.val ≤ t → ∀ ht : t < l, f a + (t - a.val) ≤ f ⟨t, ht⟩ := by
    intro t hat
    induction t, hat using Nat.le_induction with
    | base => intro ht; simp
    | succ t hat ih =>
      intro ht
      have ht' : t < l := by omega
      have hprev := ih ht'
      have hnext := hf (show (⟨t, ht'⟩ : Fin l) < ⟨t + 1, ht⟩ from by
        change t < t + 1
        omega)
      omega
  exact aux b.val hab b.isLt

/-- A stable selection in one color of a colorful tuple has the window-spacing bound. -/
theorem pathStable_map_of_colorful {q d n s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin q → Finset (Fin n)} (hS : IsColorfulTuple q d S) (i : Fin q)
    (T : Finset (Fin (S i).card)) (hT : IsPathStable s T) :
    IsPathStable ((s - 1) * (q - 1) + 1)
      (T.map ((S i).orderEmbOfFin rfl).toEmbedding) := by
  obtain ⟨e, c, hc, hparts⟩ := hS
  let f := (S i).orderEmbOfFin rfl
  have hpre (a : Fin (S i).card) :
      ∃ b : Fin ((q - 1) * (d + 1) + 1), c b = i ∧ e b = f a := by
    have ha : f a ∈ S i := orderEmbOfFin_mem _ rfl a
    have ha' : f a ∈ (univ.filter fun k => c k = i).map e.toEmbedding :=
      (congrArg (fun t : Finset (Fin n) => f a ∈ t) (hparts i)).mp ha
    obtain ⟨b, hb, hba⟩ := mem_map.mp ha'
    exact ⟨b, (mem_filter.mp hb).2, hba⟩
  choose u hu heu using hpre
  have humono : StrictMono u := by
    intro a b hab
    apply e.lt_iff_lt.mp
    simpa only [heu] using f.strictMono hab
  have hgmono : StrictMono (fun a => (u a).val / (q - 1)) := by
    intro a b hab
    exact colorful_div_lt_of_eq hq hc (humono hab) ((hu a).trans (hu b).symm)
  have hgap {a b : Fin (S i).card} (hab : a < b) (hsab : s ≤ b.val - a.val) :
      (s - 1) * (q - 1) + 1 ≤ (f b).val - (f a).val := by
    have hw := strictMono_nat_gap _ hgmono hab.le
    have hq' : 0 < q - 1 := by omega
    have hmoda := Nat.mod_lt (u a).val hq'
    have hmodb := Nat.mod_lt (u b).val hq'
    have hda := Nat.div_add_mod (u a).val (q - 1)
    have hdb := Nat.div_add_mod (u b).val (q - 1)
    have hmult : ((u a).val / (q - 1) + s) * (q - 1) ≤
        ((u b).val / (q - 1)) * (q - 1) :=
      Nat.mul_le_mul_right (q - 1) (by omega)
    have hpos : (s - 1) * (q - 1) + 1 ≤ (u b).val - (u a).val := by
      have hs' : s - 1 + 1 = s := by omega
      have hudiff := Nat.sub_add_cancel (show (u a).val ≤ (u b).val from (humono hab).le)
      have hmul : (s - 1) * (q - 1) + (q - 1) = s * (q - 1) := by
        calc
          _ = (s - 1 + 1) * (q - 1) := by ring
          _ = _ := by rw [hs']
      rw [add_mul, ← hmul] at hmult
      rw [Nat.mul_comm (q - 1)] at hda hdb
      omega
    have hegap := strictMono_nat_gap (fun v => (e v).val) e.strictMono
      (humono hab).le
    rw [heu, heu] at hegap
    omega
  intro v hv w hw hvw
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
  have hab : a ≠ b := fun h => hvw (congrArg f h)
  have hdist := hT a ha b hb hab
  change (s - 1) * (q - 1) + 1 ≤ Nat.dist (f a).val (f b).val
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [Nat.dist_eq_sub_of_le hlt.le] at hdist
    rw [Nat.dist_eq_sub_of_le (f.strictMono hlt).le]
    exact hgap hlt hdist
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hlt.le] at hdist
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (f.strictMono hlt).le]
    exact hgap hlt hdist

/-- A one-vertex tuple satisfies the same refinement spacing bound. -/
theorem pathStable_map_of_weak {q n s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin q → Finset (Fin n)} (hS : IsWeaklyStable S) (i : Fin q)
    (T : Finset (Fin (S i).card)) (hT : IsPathStable s T) :
    IsPathStable ((s - 1) * (q - 1) + 1)
      (T.map ((S i).orderEmbOfFin rfl).toEmbedding) := by
  rcases hS with hcard | ⟨d, hcolor⟩
  · have hi : (S i).card ≤ 1 := by
      have hle := single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin q))) =>
        Nat.zero_le (S j).card) (mem_univ i)
      omega
    intro v hv w hw hvw
    obtain ⟨a, _, rfl⟩ := mem_map.mp hv
    obtain ⟨b, _, rfl⟩ := mem_map.mp hw
    have hab : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    exact (hvw (congrArg _ hab)).elim
  · exact pathStable_map_of_colorful hq hs hcolor i T hT

/-- Theorem 6.6 of arXiv:1809.03268, second assertion, with `w₁ = q₁`. -/
theorem theorem_6_6_weak {q₁ q₂ s₁ s₂ m : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hs₂ : 1 ≤ s₂) (h₁ : SplitPropWeak q₁ s₁ m) (h₂ : SplitProp q₂ s₂ m) :
    SplitProp (q₁ * q₂) ((s₂ - 1) * (q₁ - 1) + 1) m := by
  intro n c hpart
  have hqle : q₁ ≤ q₁ * q₂ := by nlinarith
  obtain ⟨S, _, hS, hweak⟩ := h₁ n c (fun j => by have := hpart j; omega)
  let e (i : Fin q₁) := (S i).orderEmbOfFin rfl
  have hcard (i : Fin q₁) (j : Fin m) :
      (part (c ∘ e i) j).card = (S i ∩ part c j).card := by
    have hm := map_inter_part (e i).toEmbedding c univ j
    rw [map_orderEmbOfFin_univ (S i) rfl] at hm
    simpa using congrArg Finset.card hm.symm
  have hsmall (i : Fin q₁) (j : Fin m) : q₂ - 1 ≤ (part (c ∘ e i) j).card := by
    rw [hcard]
    exact (quota_compose (by omega) hq₂ (hpart j) (hS.large i j)).1
  choose T hTstable hT using fun i => h₂ (S i).card (c ∘ e i) (hsmall i)
  refine ⟨fun k => (T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).map
    (e (finProdFinEquiv.symm k).1).toEmbedding, ?_,
    refine_almostFair (by omega) hq₂ c hpart S hS T hT⟩
  intro k
  exact pathStable_map_of_weak hq₁ hs₂ hweak _ _ (hTstable _ _)

end FairSplittings
