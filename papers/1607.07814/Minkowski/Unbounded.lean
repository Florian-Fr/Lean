module

public import Minkowski.Join
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Corollary 4: convex threshold dimension is unbounded

Joining with two disjoint edges raises convex threshold dimension by at least
one. Iterating the construction gives a witness on exactly `4 * d` vertices.
-/

namespace Minkowski

open scoped Pointwise BigOperators

variable {α β : Type*}

/-- Transport a complex along a bijection of its vertex types. -/
def relabel (e : α ≃ β) (Δ : Set (Finset α)) : Set (Finset β) :=
  {σ | σ.map e.symm.toEmbedding ∈ Δ}

theorem isLowerSet_relabel (e : α ≃ β) {Δ : Set (Finset α)} (hΔ : IsLowerSet Δ) :
    IsLowerSet (relabel e Δ) :=
  fun _ _ hστ hτ => hΔ (Finset.map_subset_map.mpr hστ) hτ

@[simp] theorem relabel_symm_relabel (e : α ≃ β) (Δ : Set (Finset α)) :
    relabel e.symm (relabel e Δ) = Δ := by
  ext σ
  simp [relabel, Finset.map_map]

private theorem realizable_relabel {Δ : Set (Finset α)} {d : ℕ} (e : α ≃ β)
    (h : RealizableIn Δ d) : RealizableIn (relabel e Δ) d := by
  obtain ⟨P, μ, hP, rfl⟩ := h
  refine ⟨P ∘ e.symm, μ, fun i => hP (e.symm i), ?_⟩
  ext σ
  change (μ ∉ ∑ i ∈ σ, P (e.symm i)) ↔ μ ∉ ∑ i ∈ σ.map e.symm.toEmbedding, P i
  simp

/-- Relabeling preserves realizability in each ambient dimension. -/
theorem realizableIn_relabel_iff (e : α ≃ β) (Δ : Set (Finset α)) (d : ℕ) :
    RealizableIn (relabel e Δ) d ↔ RealizableIn Δ d :=
  ⟨fun h => by simpa only [relabel_symm_relabel] using realizable_relabel e.symm h,
    realizable_relabel e⟩

@[simp] theorem ctd_relabel (e : α ≃ β) (Δ : Set (Finset α)) : ctd (relabel e Δ) = ctd Δ := by
  unfold ctd
  congr 1
  exact Set.ext (realizableIn_relabel_iff e Δ)

/-- In dimension zero the test point belongs to every Minkowski sum, including the empty sum. -/
theorem realizableIn_zero_iff (Δ : Set (Finset α)) : RealizableIn Δ 0 ↔ Δ = ∅ := by
  constructor
  · rintro ⟨P, μ, hP, rfl⟩
    ext σ
    have h := sum_subset_sum_of_zero_mem (fun i => (hP i).2.2) (Finset.empty_subset σ)
    have mem : (0 : Fin 0 → ℝ) ∈ ∑ i ∈ σ, P i := h (by simp)
    have hμ : μ ∈ ∑ i ∈ σ, P i := (Subsingleton.elim μ 0).symm ▸ mem
    exact ⟨fun hf => hf hμ, False.elim⟩
  · rintro rfl
    refine ⟨fun _ => (0 : Set (Fin 0 → ℝ)), 0, fun _ => ?_, ?_⟩
    · exact ⟨convex_singleton _, isCompact_singleton, Set.mem_singleton _⟩
    · ext σ
      simp [mcx]

@[simp] theorem ctd_empty (α : Type*) : ctd (∅ : Set (Finset α)) = 0 :=
  Nat.eq_zero_of_le_zero ((realizableIn_zero_iff _).mpr rfl).ctd_le

/-- Among finite simplicial complexes, the void complex is the unique one of dimension zero. -/
theorem ctd_eq_zero_iff [Finite α] {Δ : Set (Finset α)} (hΔ : IsLowerSet Δ) : ctd Δ = 0 ↔ Δ = ∅ := by
  constructor
  · intro h
    exact (realizableIn_zero_iff Δ).mp (h ▸ realizableIn_ctd (exists_realizableIn hΔ))
  · rintro rfl
    exact ctd_empty α

/-- Even a right factor with the forbidden graph cannot raise the dimension of the void complex. -/
theorem void_join_counterexample (α : Type*) (Γ : Set (Finset β)) :
    ¬ ctd (∅ : Set (Finset α)) + 1 ≤ ctd (join (∅ : Set (Finset α)) Γ) := by
  have h : join (∅ : Set (Finset α)) Γ = ∅ := by ext σ; simp [join]
  simp [h]

/-- The one-dimensional complex consisting of the two disjoint edges `01` and `23`. -/
private def twoEdges : Set (Finset (Fin 4)) :=
  {σ | σ ⊆ {0, 1} ∨ σ ⊆ {2, 3}}

private theorem twoEdges_lower : IsLowerSet twoEdges :=
  fun _ _ hστ hτ => hτ.elim (fun h => Or.inl (hστ.trans h)) (fun h => Or.inr (hστ.trans h))

private theorem ctd_join_twoEdges [Finite α] {Δ : Set (Finset α)} (hΔ : IsLowerSet Δ) (h₀ : ∅ ∈ Δ) :
    ctd Δ + 1 ≤ ctd (join Δ twoEdges) := by
  apply ctd_join hΔ h₀ twoEdges_lower (a := 0) (b := 1) (c := 2) (e := 3)
  · decide
  · exact Or.inl Finset.Subset.rfl
  · exact Or.inr Finset.Subset.rfl
  · simp only [twoEdges, Set.mem_ofPred_eq]
    decide
  · simp only [twoEdges, Set.mem_ofPred_eq]
    decide

/-- A witness of threshold dimension at least `d` on exactly `4 * d` labeled vertices. -/
theorem exists_ctd_ge_four_mul (d : ℕ) : ∃ Δ : Set (Finset (Fin (4 * d))),
    IsLowerSet Δ ∧ ∅ ∈ Δ ∧ d ≤ ctd Δ := by
  induction d with
  | zero => exact ⟨Set.univ, fun _ _ _ _ => trivial, Set.mem_univ _, Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨Δ, hΔ, h₀, hd⟩ := ih
    let e : Fin (4 * d) ⊕ Fin 4 ≃ Fin (4 * (d + 1)) := finSumFinEquiv
    refine ⟨relabel e (join Δ twoEdges), isLowerSet_relabel e (isLowerSet_join hΔ twoEdges_lower), ?_, ?_⟩
    · have hempty : (∅ : Finset (Fin 4)) ∈ twoEdges := Or.inl (Finset.empty_subset _)
      change (Finset.map _ ∅).toLeft ∈ Δ ∧ (Finset.map _ ∅).toRight ∈ twoEdges
      simpa [Finset.toLeft, Finset.toRight] using And.intro h₀ hempty
    · rw [ctd_relabel]
      exact (Nat.succ_le_succ hd).trans (ctd_join_twoEdges hΔ h₀)

/-- **Corollary 4.** Convex threshold dimension is unbounded among finite simplicial complexes. -/
theorem ctd_unbounded (d : ℕ) : ∃ n, ∃ Δ : Set (Finset (Fin n)), IsLowerSet Δ ∧ d ≤ ctd Δ := by
  obtain ⟨Δ, hΔ, _, hd⟩ := exists_ctd_ge_four_mul d
  exact ⟨4 * d, Δ, hΔ, hd⟩

end Minkowski
