module

public import TopComb.VolumeTree.Pairing

/-!
# The unique optimal volume and its support

Theorems 7 and 9(ii) of I. Obayashi, arXiv:1712.05103.
-/

@[expose] public section

noncomputable section

open Finsupp TauCeti TauCeti.OrderedSimplicialChain TopComb.PersistentVolume

namespace TopComb.VolumeTree

variable {V P : Type*} [LinearOrder V] [Fintype V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {q : ℕ}
  {b : K.RealizationCell q} {d : K.RealizationCell (q + 1)}
  {z : OrderedSimplicialChain K (ZMod 2) (q + 1)}

namespace Dual

variable (D : Dual X q)

theorem optimal (hp : X.Paired (ZMod 2) b d) :
    X.IsOptimalVolume b d (D.component b d) := by
  classical
  obtain ⟨y, he⟩ := D.paired_iff.mp hp
  obtain ⟨h, hl, -⟩ := (D.edge_iff _ _ _).mp he
  have ht := D.component_top hl.symm h
  have hd : D.component b d d = 1 := by
    have hh := (D.toEnds.roots _ b (D.valid_before b)).1
    rw [← hl] at hh
    rw [← read_inside (X := X), D.read_component, ite_eq_left hh]
  refine ⟨⟨⟨?_, fun a ha _ => ht.2 _ ha⟩, ht.1⟩, fun w hw => Finset.card_le_card (D.contains hw)⟩
  refine ⟨D.component b d - single d 1, (mem_supported' _ _).mpr ?_, by abel⟩
  intro a ha
  rw [Finsupp.sub_apply]
  by_cases heq : a = d
  · simp [heq, hd]
  rw [Finsupp.single_eq_of_ne heq, sub_zero]
  by_contra hn
  have hmem := mem_support_iff.mpr hn
  have had := (D.component_le hmem).lt_of_ne ((X.time_injective _).ne heq)
  obtain ⟨w, hw⟩ := hp.exists_volume
  have hwa := D.contains hw hmem
  obtain ⟨w', hw', rfl⟩ := hw.support
  rw [mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne heq, zero_add] at hwa
  exact ha ⟨((mem_supported _ _).mp hw' (mem_support_iff.mpr hwa)).1, had⟩

omit [LinearOrder V] [Fintype V] in
theorem chain_eq {z' : OrderedSimplicialChain K (ZMod 2) (q + 1)}
    (h : z.support = z'.support) : z = z' := by
  ext a
  have hi : z a ≠ 0 ↔ z' a ≠ 0 := by rw [← mem_support_iff, ← mem_support_iff, h]
  rcases two_values (z a) with h₁ | h₁ <;>
    rcases two_values (z' a) with h₂ | h₂ <;> simp_all

theorem optimal_iff (hp : X.Paired (ZMod 2) b d) :
    X.IsOptimalVolume b d z ↔ z = D.component b d := by
  refine ⟨fun hz => chain_eq ?_, fun h => h.symm ▸ D.optimal hp⟩
  exact (Finset.eq_of_subset_of_card_le (D.contains hz.1) (hz.2 _ (D.optimal hp).1)).symm

/-- Theorem 7. -/
theorem unique_volume (hp : X.Paired (ZMod 2) b d) (h : Thin K q) :
    ∃! w, X.IsOptimalVolume b d (w : OrderedSimplicialChain K (ZMod 2) (q + 1)) := by
  obtain ⟨E⟩ := h.exists_dual X
  exact ⟨_, E.optimal hp, fun _ hz => (E.optimal_iff hp).mp hz⟩

/-- Theorem 9(ii). -/
theorem support_descendants {y : Node X q} (he : (b, inside X d, y) ∈ D.tree.edges)
    (hz : X.IsOptimalVolume b d z) (a : K.RealizationCell (q + 1)) :
    a ∈ z.support ↔ D.tree.Below (inside X a) (inside X d) := by
  rw [(D.optimal_iff (D.paired_iff.mpr ⟨_, he⟩)).mp hz, D.support_iff, D.descendants he]

end Dual
end TopComb.VolumeTree
