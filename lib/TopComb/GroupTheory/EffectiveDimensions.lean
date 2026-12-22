module

public import TopComb.GroupTheory.CyclicExpansion

/-!
# Fixed dimensions of actual representations

An actual representation gives an element of an additive submonoid of the group
of dimension functions. For abelian groups we realize finite sums of indicators
with nonnegative weights by direct sums. Complex dimensions here are measured
over ℂ. Multiplication by two gives the dimensions of the underlying real spaces.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti CategoryTheory.Limits
open scoped Classical ZeroObject

section Actual

variable (k : Type*) [Field k] [CharZero k] (G : Type*) [Group G] [Fintype G]

/-- The additive monoid of dimension functions of actual representations. -/
def effectiveDimensions : AddSubmonoid (Subgroup G → ℤ) where
  carrier := { f | ∃ V : FDRep k G, dim k G (SplitK0.of V) = f }
  zero_mem' := ⟨0, by rw [SplitK0.of_zero, map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨V, rfl⟩ ⟨W, rfl⟩
    exact ⟨V ⊞ W, by rw [SplitK0.of_biprod, map_add]⟩

theorem effectiveDimensions_le :
    effectiveDimensions k G ≤ (dimensions k G).toAddSubmonoid := by
  rintro _ ⟨V, rfl⟩
  exact LinearMap.mem_range_self _ _

variable {k G}

/-- An actual representation has a nonnegative, decreasing dimension table. -/
theorem effective_monotone {f : Subgroup G → ℤ} (h : f ∈ effectiveDimensions k G) :
    IsMonotone f := by
  obtain ⟨V, rfl⟩ := h
  constructor
  · intro H
    rw [dim_of]
    exact Int.natCast_nonneg _
  · intro K N _ _ _ _
    rw [dim_of, dim_of, Nat.cast_le]
    apply Submodule.finrank_mono
    intro x hx g
    obtain ⟨a, ha, e⟩ := g.property
    have eq : K.subtype a = g.val := e
    change V.ρ g.val x = x
    rw [← eq]
    exact hx a

end Actual

variable {G : Type*} [CommGroup G] [Fintype G] {w : Subgroup G → ℤ}

/-- To realize the expansion in an additive monoid it suffices to realize
each nonzero term. -/
theorem expand_mem (S : AddSubmonoid (Subgroup G → ℤ))
    (hs : ∀ H, w H ≠ 0 → expand (Pi.single H (w H)) ∈ S) : expand w ∈ S := by
  have he : expand w = ∑ H, expand (Pi.single H (w H)) := by
    funext K
    simp only [Finset.sum_apply, expand_single]
    rfl
  rw [he]
  apply S.sum_mem
  intro H _
  by_cases h : w H = 0
  · simp [show expand (Pi.single H (w H)) = 0 by funext K; rw [expand_single, h]; simp]
  exact hs H h

private theorem single_real (H : Subgroup G) [IsCyclic (G ⧸ H)]
    {b c : ℤ} (hc : b = (if H.index ≤ 2 then 1 else 2) * c) :
    ∃ V : FDRep ℝ G, expand (Pi.single H b) = c • dim ℝ G (SplitK0.of V) := by
  obtain ⟨V, hv⟩ := exists_cyclic_indicator H
  refine ⟨V, ?_⟩
  ext K
  rw [expand_single, Pi.smul_apply, hv, smul_eq_mul, hc]
  split <;> simp [mul_comm]

theorem expand_mem_dimensions (hw : ∀ H, w H ≠ 0 → IsCyclic (G ⧸ H))
    (hd : ∀ H, (if H.index ≤ 2 then (1 : ℤ) else 2) ∣ w H) :
    expand w ∈ dimensions ℝ G := by
  apply expand_mem (dimensions ℝ G).toAddSubmonoid
  intro H hn
  have := hw H hn
  obtain ⟨c, hc⟩ := hd H
  obtain ⟨V, he⟩ := single_real H hc
  rw [he]
  exact (dimensions ℝ G).smul_mem c (LinearMap.mem_range_self _ _)

/-- Positive integral weights give a direct sum of real lines and real planes. -/
theorem expand_mem_effective (hw : ∀ H, w H ≠ 0 → IsCyclic (G ⧸ H))
    (hd : ∀ H, (if H.index ≤ 2 then (1 : ℤ) else 2) ∣ w H) (hp : ∀ H, 0 ≤ w H) :
    expand w ∈ effectiveDimensions ℝ G := by
  apply expand_mem
  intro H hn
  have := hw H hn
  obtain ⟨c, hc⟩ := hd H
  obtain ⟨V, he⟩ := single_real H hc
  have hc' : 0 ≤ c := by
    have h := hp H
    split at hc <;> omega
  rw [he, ← Int.toNat_of_nonneg hc', natCast_zsmul]
  exact (effectiveDimensions ℝ G).nsmul_mem ⟨V, rfl⟩ _

/-- Every positive integral expansion in kernels of cyclic quotients comes
from a sum of complex lines. -/
theorem expand_mem_effective_complex (hw : ∀ H, w H ≠ 0 → IsCyclic (G ⧸ H))
    (hp : ∀ H, 0 ≤ w H) : expand w ∈ effectiveDimensions ℂ G := by
  apply expand_mem
  intro H hn
  have := hw H hn
  obtain ⟨V, hv⟩ := exists_complex_indicator H
  have he : expand (Pi.single H (w H)) = w H • dim ℂ G (SplitK0.of V) := by
    ext K
    rw [expand_single, Pi.smul_apply, hv, smul_eq_mul]
    split <;> simp
  rw [he, ← Int.toNat_of_nonneg (hp H), natCast_zsmul]
  exact (effectiveDimensions ℂ G).nsmul_mem ⟨V, rfl⟩ _

end TopComb.BorelSmith
