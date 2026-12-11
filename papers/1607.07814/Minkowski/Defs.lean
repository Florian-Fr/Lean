module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Data.Finset.Sum
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace Minkowski
open scoped Pointwise

variable {α β E : Type*}

/-- Faces are the subfamilies whose Minkowski sum avoids the test point. -/
def mcx [AddCommMonoid E] (P : α → Set E) (μ : E) : Set (Finset α) :=
  {σ | μ ∉ ∑ i ∈ σ, P i}

/-- The compact convex summands in a convex threshold realization. -/
def Admissible [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] (P : α → Set E) : Prop :=
  ∀ i, Convex ℝ (P i) ∧ IsCompact (P i) ∧ 0 ∈ P i

def RealizableIn (Δ : Set (Finset α)) (d : ℕ) : Prop :=
  ∃ (P : α → Set (Fin d → ℝ)) (μ : Fin d → ℝ), Admissible P ∧ mcx P μ = Δ

/-- The least ambient dimension of a convex realization. -/
noncomputable def ctd (Δ : Set (Finset α)) : ℕ := sInf {d | RealizableIn Δ d}

theorem RealizableIn.ctd_le {Δ : Set (Finset α)} {d : ℕ} (h : RealizableIn Δ d) :
    ctd Δ ≤ d := Nat.sInf_le h

theorem realizableIn_ctd {Δ : Set (Finset α)} (h : ∃ d, RealizableIn Δ d) :
    RealizableIn Δ (ctd Δ) := Nat.sInf_mem (s := {d | RealizableIn Δ d}) h

theorem sum_subset_sum_of_zero_mem [AddCommMonoid E] {P : α → Set E} {σ τ : Finset α}
    (h0 : ∀ i, 0 ∈ P i) (h : σ ⊆ τ) : (∑ i ∈ σ, P i) ⊆ ∑ i ∈ τ, P i := by
  classical
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
  refine (Set.mem_finsetSum _ _ _).mpr ⟨fun i => if i ∈ σ then g i else 0, ?_, ?_⟩
  · intro i hi
    dsimp only
    split_ifs with hs
    · exact hg hs
    · exact h0 i
  · rw [← Finset.sum_subset h]
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · intro i _ hi
      simp [hi]

theorem isLowerSet_mcx [AddCommMonoid E] {P : α → Set E} (h0 : ∀ i, 0 ∈ P i) (μ : E) :
    IsLowerSet (mcx P μ) := fun _ _ h hf hx => hf (sum_subset_sum_of_zero_mem h0 h hx)

theorem Admissible.convex_sum [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {P : α → Set E} (hP : Admissible P) (σ : Finset α) : Convex ℝ (∑ i ∈ σ, P i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact convex_singleton (𝕜 := ℝ) (0 : E)
  | insert i σ hi ih => simpa [Finset.sum_insert hi] using (hP i).1.add ih

theorem Admissible.compact_sum [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    {P : α → Set E} (hP : Admissible P) (σ : Finset α) : IsCompact (∑ i ∈ σ, P i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => simp
  | insert i σ hi ih => simpa [Finset.sum_insert hi] using (hP i).2.1.add ih

def join (Δ : Set (Finset α)) (Γ : Set (Finset β)) : Set (Finset (α ⊕ β)) :=
  {ρ | ρ.toLeft ∈ Δ ∧ ρ.toRight ∈ Γ}

theorem isLowerSet_join {Δ : Set (Finset α)} {Γ : Set (Finset β)}
    (hd : IsLowerSet Δ) (hg : IsLowerSet Γ) : IsLowerSet (join Δ Γ) :=
  fun _ _ h hf => ⟨hd (Finset.toLeft_subset_toLeft h) hf.1, hg (Finset.toRight_subset_toRight h) hf.2⟩

end Minkowski
