module

public import TopComb.PosetSorting.OrderPolytopeSlices
public import TopComb.PosetSorting.CorrelationPositions
import TopComb.Convex.BernsteinConcavity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# The first two positions in a uniform linear extension

For a marked subset A, write pₖ for the probability that none of the first k
elements belongs to A. Chan and Pak prove p₂ ≤ p₁² in Theorem 1.6 of
*Correlation inequalities for linear extensions*. Here the survival function
of the least marked coordinate on the order polytope has Bernstein coefficients
proportional to pₖ. Brunn–Minkowski and the first coefficient inequality give
the bound. The empty subset is allowed, with first position n+1.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Nat

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X]

/-- Probability of a predicate on the linear extensions, for the uniform distribution. -/
def extensionProb (r : X → X → Prop) (E : (X → X → Prop) → Prop) : ℝ :=
  (#((linearExtensions r).filter E) : ℝ) / #(linearExtensions r)

/-- A position occupied by the marked subset. -/
def Hits (s : X → X → Prop) (A : Finset X) (i : ℕ) : Prop :=
  ∃ a ∈ A, position s a = i

theorem avoidCount_zero (r : X → X → Prop) (A : Finset X) :
    avoidCount r A 0 = #(linearExtensions r) := by
  unfold avoidCount
  refine congrArg Finset.card (filter_true_of_mem fun s hs => ?_)
  have := (mem_linearExtensions.mp hs).1
  exact Insertion.lt_first.mpr ⟨Nat.zero_le _,fun a _ =>
    (mem_Icc.mp (position_mem_Icc (s := s) a)).1⟩

/-- Theorem 1.6, inequality (1.11), in terms of counts. -/
theorem avoidCount_two (r : X → X → Prop) [IsPartialOrder X r]
    (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    #(linearExtensions r) * avoidCount r A 2 ≤ (avoidCount r A 1)^2 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let D : ℝ := (Fintype.card X)!
  have hD : 0 < D := by unfold D; positivity
  let p (k : ℕ) := (avoidCount r A k : ℝ)/D
  let F := concaveTail (orderPolytope r) (minCoord A)
  have h0 : 0 < p 0 := by
    unfold p
    rw [avoidCount_zero]
    exact div_pos (Nat.cast_pos.mpr (card_linearExtensions_pos r)) hD
  have hc := concaveOn_concaveTail_rpow (isCompact_orderPolytope r)
    (concaveOn_minCoord A (convex_orderPolytope r)) (continuous_minCoord _).continuousOn
    ⟨1,one_mem_orderPolytope r,minCoord_one _⟩
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : F t =
      ∑ k ∈ range (Fintype.card X+1), p k * (Fintype.card X).choose k * t^k *
        (1-t)^(Fintype.card X-k) := by
    apply mul_left_cancel₀ hD.ne'
    rw [mul_sum]
    refine (concaveTail_minCoord r A ht).trans ?_
    refine sum_congr rfl fun k _ => ?_
    unfold p
    field_simp
  have h := Bernstein.first_log_concave hn h0
    (fun t _ => concaveTail_nonneg _ _ t) hc he
  unfold p at h
  rw [avoidCount_zero,div_mul_div_comm,div_pow,sq D,div_le_div_iff_of_pos_right
    (mul_pos hD hD)] at h
  exact_mod_cast h

variable (r : X → X → Prop)

theorem extensionProb_nonneg (E : (X → X → Prop) → Prop) : 0 ≤ extensionProb r E := by
  unfold extensionProb
  positivity

theorem extensionProb_congr {E F : (X → X → Prop) → Prop}
    (h : ∀ s ∈ linearExtensions r, E s ↔ F s) :
    extensionProb r E = extensionProb r F := by
  unfold extensionProb
  congr 3
  exact filter_congr h

theorem extensionProb_diff {E F : (X → X → Prop) → Prop}
    (h : ∀ s ∈ linearExtensions r, F s → E s) :
    extensionProb r (fun s => E s ∧ ¬ F s) = extensionProb r E - extensionProb r F := by
  have hsub : (linearExtensions r).filter F ⊆ (linearExtensions r).filter E := by
    intro s hs
    obtain ⟨hs,hf⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,h s hs hf⟩
  let G := fun s => E s ∧ ¬F s
  have he : @Finset.filter _ G (fun s => Classical.propDecidable (G s)) (linearExtensions r) =
      (linearExtensions r).filter E \ (linearExtensions r).filter F := by
    ext s
    simp only [G,mem_sdiff,mem_filter]
    tauto
  change extensionProb r G = _
  unfold extensionProb
  rw [he,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),sub_div]

variable [IsPartialOrder X r]

theorem extensionProb_not (E : (X → X → Prop) → Prop) :
    extensionProb r (fun s => ¬ E s) = 1 - extensionProb r E := by
  have h : extensionProb r (fun _ => True) = 1 := by
    have hp : (0:ℝ) < #(linearExtensions r) := Nat.cast_pos.mpr (card_linearExtensions_pos r)
    simp [extensionProb,hp.ne']
  simpa [h] using (extensionProb_diff r (E := fun _ => True) (F := E)
    (fun _ _ _ => trivial))

/-- Chan and Pak, Theorem 1.6. The two inequalities are equivalent by subtraction. -/
theorem correlation_avoidance (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    extensionProb r (fun s => 2 < Insertion.first s (· ∈ A)) ≤
      extensionProb r (fun s => 1 < Insertion.first s (· ∈ A)) ^ 2 ∧
    extensionProb r (fun s => Insertion.first s (· ∈ A) = 1) *
      extensionProb r (fun s => 1 < Insertion.first s (· ∈ A)) ≤
        extensionProb r (fun s => Insertion.first s (· ∈ A) = 2) := by
  let f (s : X → X → Prop) := Insertion.first s (· ∈ A)
  have h : extensionProb r (fun s => 2 < f s) ≤ extensionProb r (fun s => 1 < f s)^2 := by
    have hp : (0:ℝ) < #(linearExtensions r) := Nat.cast_pos.mpr (card_linearExtensions_pos r)
    have heq (k : ℕ) : extensionProb r (fun s => k < f s) =
        (avoidCount r A k : ℝ) / #(linearExtensions r) := by
      unfold extensionProb avoidCount
      congr 3
      ext s
      simp only [f,mem_filter]
    rw [heq,heq]
    have he : (#(linearExtensions r) : ℝ) * avoidCount r A 2 ≤ (avoidCount r A 1 : ℝ)^2 := by
      exact_mod_cast avoidCount_two r hn A
    field_simp
    linarith
  have he₁ : extensionProb r (fun s => f s = 1) = 1 - extensionProb r (fun s => 1 < f s) := by
    rw [← extensionProb_not]
    apply extensionProb_congr
    intro s hs
    have := (mem_linearExtensions.mp hs).1
    have hf : 0 < f s := Insertion.lt_first.mpr ⟨Nat.zero_le _,fun a _ =>
      (mem_Icc.mp (position_mem_Icc (s := s) a)).1⟩
    omega
  have he₂ : extensionProb r (fun s => f s = 2) =
      extensionProb r (fun s => 1 < f s) - extensionProb r (fun s => 2 < f s) := by
    rw [← extensionProb_diff r (fun _ _ h => by omega)]
    exact extensionProb_congr r (fun s _ => by omega)
  refine ⟨h, ?_⟩
  change extensionProb r (fun s => f s = 1) * extensionProb r (fun s => 1 < f s) ≤
    extensionProb r (fun s => f s = 2)
  rw [he₁,he₂]
  linarith

section Positions

variable {s : X → X → Prop} [IsLinearOrder X s]

private theorem miss_one (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    1 < Insertion.first s (· ∈ A) ↔ ¬ Hits s A 1 := by
  rw [Insertion.lt_first,Hits]
  constructor
  · rintro ⟨_,h⟩ ⟨a,ha,e⟩
    exact (h a ha).ne e.symm
  · refine fun h => ⟨by omega,fun a ha => ?_⟩
    have he : position s a ≠ 1 := fun e => h ⟨a,ha,e⟩
    have hpos := (mem_Icc.mp (position_mem_Icc (s := s) a)).1
    omega

private theorem miss_two (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    2 < Insertion.first s (· ∈ A) ↔ ¬ Hits s A 1 ∧ ¬ Hits s A 2 := by
  rw [Insertion.lt_first, Hits, Hits]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨fun ⟨a,ha,e⟩ => by have := h a ha; omega, fun ⟨a,ha,e⟩ => (h a ha).ne e.symm⟩
  · rintro ⟨h,g⟩
    refine ⟨hn,fun a ha => ?_⟩
    have he : position s a ≠ 1 := fun e => h ⟨a,ha,e⟩
    have hf : position s a ≠ 2 := fun e => g ⟨a,ha,e⟩
    have hpos := (mem_Icc.mp (position_mem_Icc (s := s) a)).1
    omega

theorem hits_compl [DecidableEq X] (A : Finset X) {i : ℕ} (hi : i ∈ Icc 1 (Fintype.card X)) :
    Hits s Aᶜ i ↔ ¬ Hits s A i := by
  have hex : ∃ a, position s a = i := by
    obtain ⟨e,rfl⟩ := exists_eq_ofEquiv rfl s
    rw [mem_Icc] at hi
    let j : Fin (Fintype.card X) := ⟨i-1, by omega⟩
    exact ⟨e.symm j, by rw [position_ofEquiv,e.apply_symm_apply]; exact Nat.sub_add_cancel hi.1⟩
  obtain ⟨a,rfl⟩ := hex
  constructor
  · rintro ⟨b,hb,hba⟩ ⟨c,hc,hca⟩
    exact (mem_compl.mp hb) ((position_injective s (hca.trans hba.symm)) ▸ hc)
  · intro h
    exact ⟨a,mem_compl.mpr fun ha => h ⟨a,ha,rfl⟩,rfl⟩

end Positions

/-- Chan and Pak, (1.13). The probability of missing both positions is bounded
by the square of the probability of missing the first. -/
theorem correlation_misses (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    extensionProb r (fun s => ¬ Hits s A 1 ∧ ¬ Hits s A 2) ≤
      extensionProb r (fun s => ¬ Hits s A 1)^2 := by
  have e₁ : extensionProb r (fun s => ¬ Hits s A 1) =
      extensionProb r (fun s => 1 < Insertion.first s (· ∈ A)) := by
    apply extensionProb_congr
    intro s hs
    have := (mem_linearExtensions.mp hs).1
    exact (miss_one hn A).symm
  have e₂ : extensionProb r (fun s => ¬ Hits s A 1 ∧ ¬ Hits s A 2) =
      extensionProb r (fun s => 2 < Insertion.first s (· ∈ A)) := by
    apply extensionProb_congr
    intro s hs
    have := (mem_linearExtensions.mp hs).1
    exact (miss_two hn A).symm
  rw [e₁,e₂]
  exact (correlation_avoidance r hn A).1

/-- The complementary form of (1.13). -/
theorem correlation_hits (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    extensionProb r (fun s => Hits s A 1 ∧ Hits s A 2) ≤
      extensionProb r (fun s => Hits s A 1)^2 := by
  have hc {s : X → X → Prop} (hs : s ∈ linearExtensions r)
      (i : ℕ) (hi : i ∈ Icc 1 (Fintype.card X)) : (¬ Hits s Aᶜ i) ↔ Hits s A i := by
    have := (mem_linearExtensions.mp hs).1
    rw [hits_compl A hi,not_not]
  have h₁ : 1 ∈ Icc 1 (Fintype.card X) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h₂ : 2 ∈ Icc 1 (Fintype.card X) := mem_Icc.mpr ⟨by decide,hn⟩
  have h := correlation_misses r hn Aᶜ
  rwa [extensionProb_congr r (fun _ hs => (hc hs 1 h₁).and (hc hs 2 h₂)),
    extensionProb_congr r (fun _ hs => hc hs 1 h₁)] at h

/-- Chan and Pak, (1.14), in terms of occupied positions. -/
theorem correlation_hit_second (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    extensionProb r (fun s => Hits s A 1) * extensionProb r (fun s => ¬ Hits s A 1) ≤
      extensionProb r (fun s => ¬ Hits s A 1 ∧ Hits s A 2) := by
  have he : extensionProb r (fun s => ¬ Hits s A 1 ∧ Hits s A 2) =
      extensionProb r (fun s => ¬ Hits s A 1) -
      extensionProb r (fun s => ¬ Hits s A 1 ∧ ¬ Hits s A 2) := by
    rw [← extensionProb_diff r (fun _ _ h => h.1)]
    exact extensionProb_congr r (fun _ _ => by tauto)
  have h := correlation_misses r hn A
  rw [he,extensionProb_not]
  rw [extensionProb_not] at h
  linarith

/-- Chan and Pak, Corollary 1.7. The mixed event has probability at least
the geometric mean of the probabilities of the two unmixed events. -/
theorem correlation_first_two (hn : 2 ≤ Fintype.card X) (A : Finset X) :
    extensionProb r (fun s => Hits s A 1 ∧ Hits s A 2) *
      extensionProb r (fun s => ¬ Hits s A 1 ∧ ¬ Hits s A 2) ≤
    extensionProb r (fun s => Hits s A 1 ∧ ¬ Hits s A 2)^2 := by
  have h := correlation_hits r hn A
  have he : extensionProb r (fun s => Hits s A 1 ∧ ¬ Hits s A 2) =
      extensionProb r (fun s => Hits s A 1) -
      extensionProb r (fun s => Hits s A 1 ∧ Hits s A 2) := by
    rw [← extensionProb_diff r (fun _ _ h => h.1)]
    exact extensionProb_congr r (fun _ _ => by tauto)
  refine le_trans (mul_le_mul h (correlation_misses r hn A)
    (extensionProb_nonneg _ _) (sq_nonneg _)) ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (extensionProb_nonneg _ _) (extensionProb_nonneg _ _)) ?_ _
  rw [he,extensionProb_not]
  linarith

end TopComb.PosetSorting
