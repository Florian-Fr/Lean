module

public import TopComb.PosetSorting.KahnSaks
import Mathlib.Tactic.Linarith

/-!
# Log-concavity of the tails of a first marked position

A new minimal element below all the marks can be inserted at position
`k+1` precisely when the original order avoids the marked set for its
first `k` positions. Stanley's rank inequality in the enlarged poset
then proves log-concavity of the avoidance probabilities. For singleton
marked sets this gives Chan and Pak, *Correlation inequalities for linear
extensions*, Corollary 1.4.
-/

@[expose] public section
noncomputable section

open Finset

namespace TopComb.PosetSorting

open RankGap

variable {X : Type*}

namespace RankGap

/-- Adjoin a minimal element below all elements of `A`. -/
def belowSet (r : X → X → Prop) (A : Finset X) : Option X → Option X → Prop
  | none, none => True
  | none, some b => ∃ a ∈ A, r a b
  | some _, none => False
  | some x, some y => r x y

instance (r : X → X → Prop) [IsPartialOrder X r] (A : Finset X) :
    IsPartialOrder (Option X) (belowSet r A) where
  refl x := by cases x <;> simp [belowSet, refl_of r]
  trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [belowSet]
    · rintro a ha hab hbc
      exact ⟨a,ha,trans_of r hab hbc⟩
    · exact trans_of r
  antisymm x y := by
    cases x <;> cases y <;> simp [belowSet]
    exact antisymm_of r

variable [Fintype X] {r s : X → X → Prop} [IsPartialOrder X r]

private theorem slot_iff (A : Finset X) (hs : s ∈ linearExtensions r) (k : ℕ) :
    k < Insertion.first s (fun a => belowSet r A omitNew.x (omitNew.keep a)) ↔
      k < Insertion.first s (· ∈ A) := by
  obtain ⟨hlin,he⟩ := mem_linearExtensions.mp hs
  rw [Insertion.lt_first,Insertion.lt_first]
  refine and_congr_right fun _ => ⟨fun h a ha => h a ⟨a,ha,refl_of r _⟩, ?_⟩
  rintro h b ⟨a,ha,hab⟩
  rcases eq_or_ne a b with rfl | hne
  · exact h a ha
  · exact (h a ha).trans (position_add_one_le (he _ _ hab) hne)

/-- Inserting a new minimal element identifies avoidance counts with rank counts. -/
theorem positionCount_belowSet (r : X → X → Prop) [IsPartialOrder X r] (A : Finset X) (k : ℕ) :
    positionCount (belowSet r A) none (k+1) = avoidCount r A k := by
  classical
  unfold positionCount avoidCount
  refine card_bij (fun t _ => Insertion.pull omitNew t) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hpos⟩ := mem_filter.mp ht
    have := (mem_linearExtensions.mp ht).1
    obtain ⟨hs,hd⟩ := Insertion.restrict_mem omitNew ht
    rw [position_none] at hpos
    rw [Nat.succ.inj hpos] at hd
    exact mem_filter.mpr ⟨hs,(slot_iff (r := r) A hs k).mp hd⟩
  · intro t ht u hu he
    obtain ⟨ht,hpt⟩ := mem_filter.mp ht
    obtain ⟨hu,hpu⟩ := mem_filter.mp hu
    have := (mem_linearExtensions.mp ht).1
    have := (mem_linearExtensions.mp hu).1
    rw [position_none] at hpt hpu
    exact Insertion.restrict_inj omitNew t u he (Nat.succ.inj (hpt.trans hpu.symm))
  · intro s hs
    obtain ⟨hs,hk⟩ := mem_filter.mp hs
    have hmin : ∀ z, belowSet r A z omitNew.x → z = omitNew.x := by
      rintro (_|a) h
      · rfl
      · exact False.elim h
    obtain ⟨t,ht,hp,hd⟩ := Insertion.restrict_surj omitNew (belowSet r A) hmin hs
      ((slot_iff A hs k).mpr hk)
    have := (mem_linearExtensions.mp ht).1
    exact ⟨t,mem_filter.mpr ⟨ht,by rw [position_none,hd]⟩,hp⟩

end RankGap


variable [Fintype X] (r : X → X → Prop) [IsPartialOrder X r]

/-- The number of extensions avoiding `A` for their first `k` ranks is
log-concave in `k`. The empty marked set is allowed. -/
theorem avoidCount_logConcave (A : Finset X) {k : ℕ} (hk : 1 ≤ k) :
    avoidCount r A (k-1) * avoidCount r A (k+1) ≤ avoidCount r A k ^ 2 := by
  have h := stanley (belowSet r A) none (show 2 ≤ k+1 by omega)
  rw [show k+1-1 = (k-1)+1 by omega,positionCount_belowSet,
    positionCount_belowSet,positionCount_belowSet] at h
  exact h

/-- Tail probabilities of the first marked position are log-concave. -/
theorem avoidance_logConcave (A : Finset X) {k : ℕ} (hk : 1 ≤ k) :
    extensionProb r (fun s => k-1 < Insertion.first s (· ∈ A)) *
      extensionProb r (fun s => k+1 < Insertion.first s (· ∈ A)) ≤
        extensionProb r (fun s => k < Insertion.first s (· ∈ A)) ^ 2 := by
  have eq (i : ℕ) : extensionProb r (fun s => i < Insertion.first s (· ∈ A)) =
      (avoidCount r A i : ℝ) / #(linearExtensions r) := by
    unfold avoidCount extensionProb
    congr 3
    ext s
    simp
  rw [eq,eq,eq,div_mul_div_comm,div_pow,sq (#(linearExtensions r) : ℝ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast avoidCount_logConcave r A hk)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Chan and Pak, Corollary 1.4, inequality (1.7). -/
theorem stanley_tail (x : X) {k : ℕ} (hk : 1 ≤ k) :
    extensionProb r (fun s => k-1 < position s x) *
      extensionProb r (fun s => k+1 < position s x) ≤
        extensionProb r (fun s => k < position s x) ^ 2 := by
  have eq (i : ℕ) : extensionProb r (fun s => i < Insertion.first s (· ∈ ({x} : Finset X))) =
      extensionProb r (fun s => i < position s x) := by
    refine extensionProb_congr r fun s hs => ?_
    have := (mem_linearExtensions.mp hs).1
    simp only [Insertion.lt_first,mem_singleton,forall_eq]
    exact and_iff_right_of_imp fun hi =>
      hi.le.trans (mem_Icc.mp (position_mem_Icc (s := s) x)).2
  simpa only [eq] using avoidance_logConcave r {x} hk

/-- Chan and Pak, Corollary 1.4, inequality (1.9). -/
theorem stanley_miss (x : X) :
    extensionProb r (fun s => 2 < position s x) ≤
      extensionProb r (fun s => 1 < position s x) ^ 2 := by
  have h₀ : extensionProb r (fun s => 0 < position s x) = 1 := by
    have h := extensionProb_congr r (E := fun s => 0 < position s x)
        (F := fun _ => True) fun s hs => by
      have := (mem_linearExtensions.mp hs).1
      exact iff_true_intro (mem_Icc.mp (position_mem_Icc (s := s) x)).1
    have hp : (0:ℝ) < #(linearExtensions r) := Nat.cast_pos.mpr (card_linearExtensions_pos r)
    rw [h]
    simp [extensionProb,hp.ne']
  have h := stanley_tail r x (show 1 ≤ 1 by decide)
  rw [Nat.sub_self,h₀,one_mul] at h
  exact h

/-- Chan and Pak, Corollary 1.4, inequality (1.8). -/
theorem stanley_hit_second (x : X) :
    extensionProb r (fun s => position s x = 1) * extensionProb r (fun s => 1 < position s x) ≤
      extensionProb r (fun s => position s x = 2) := by
  have h₁ : extensionProb r (fun s => position s x = 1) =
      1 - extensionProb r (fun s => 1 < position s x) := by
    rw [← extensionProb_not]
    refine extensionProb_congr r fun s hs => ?_
    have := (mem_linearExtensions.mp hs).1
    have := (mem_Icc.mp (position_mem_Icc (s := s) x)).1
    omega
  have h₂ : extensionProb r (fun s => position s x = 2) =
      extensionProb r (fun s => 1 < position s x) - extensionProb r (fun s => 2 < position s x) := by
    rw [← extensionProb_diff r (by intro s _ h; omega)]
    exact extensionProb_congr r fun s _ => by omega
  rw [h₁,h₂]
  linarith only [stanley_miss r x]

end TopComb.PosetSorting
