module

public import NeuralCodes.CellStep
public import NeuralCodes.CollapseCycles

/-!
# Transferring cycles along a simplicial retraction

A simplicial retraction can identify vertices. Its chain map still commutes with
the boundary, since the alternating boundary formula holds even for a list of
vertices with repetitions. The retraction fixes every chain on its target.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain Finsupp

section VertexMap

variable {α β : Type*} [LinearOrder α] [LinearOrder β] (R : Type*) [CommRing R]

/-- The boundary formula extends to oriented simplices with repeated vertices. -/
theorem bd_oriented_all (l : List α) :
    bd R (oriented R l) =
      ∑ j ∈ Finset.range l.length, (-1 : R) ^ j • oriented R (l.eraseIdx j) := by
  induction l with
  | nil => exact bd_oriented R List.nodup_nil
  | cons v l ih =>
    rw [oriented_cons, bd_cone_eq, ih, List.length_cons, Finset.sum_range_succ', map_sum]
    simp only [List.eraseIdx_cons_zero, pow_zero, one_smul, List.eraseIdx_cons_succ,
      oriented_cons, map_smul, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
    exact sub_eq_neg_add _ _

/-- Every vertex map commutes with the augmented boundary. -/
theorem bd_chainMap_all (f : α → β) (c : Finset α →₀ R) :
    bd R (chainMap R f c) = chainMap R f (bd R c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s r =>
    rw [← smul_single_one, ← oriented_sort R s]
    simp only [map_smul, chainMap_oriented, bd_oriented_all, map_sum,
      List.eraseIdx_map, List.length_map]

/-- A repeated image vertex makes the image simplex zero, preserving support in
the required degree. -/
theorem supp_chainMap_all {f : α → β} {S : Set (Finset α)} {T : Set (Finset β)}
    (hm : ∀ s ∈ S, s.image f ∈ T) {n : ℕ} {c : Finset α →₀ R}
    (hc : supp R S n c) : supp R T n (chainMap R f c) := by
  have h : supported R R (faces S n) ≤ (supported R R (faces T n)).comap (chainMap R f) := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, hn⟩, rfl⟩
    apply Submodule.mem_comap.mpr
    rw [chainMap_single, one_smul]
    by_cases hd : ((s.sort (· ≤ ·)).map f).Nodup
    · rw [oriented_eq_smul]
      apply Submodule.smul_mem
      apply single_mem_supported
      have he : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by ext; simp
      exact ⟨he.symm ▸ hm _ hs, by
        rw [List.toFinset_card_of_nodup hd, List.length_map, Finset.length_sort, hn]⟩
    · rw [oriented_of_not_nodup R hd]
      exact Submodule.zero_mem _
  exact h hc

/-- A vertex map fixing the vertices of all faces fixes all supported chains. -/
theorem chainMap_fixed {f : α → α} {S : Set (Finset α)}
    (hf : ∀ s ∈ S, ∀ v ∈ s, f v = v) {n : ℕ} {c : Finset α →₀ R}
    (hc : supp R S n c) : chainMap R f c = c := by
  have h : supported R R (faces S n) ≤ (chainMap R f - LinearMap.id).ker := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    have he : (s.sort (· ≤ ·)).map f = (s.sort (· ≤ ·)).map id :=
      List.map_congr_left fun v hv => hf s hs v ((Finset.mem_sort _).mp hv)
    rw [LinearMap.sub_apply, LinearMap.id_apply, chainMap_single, he, List.map_id,
      oriented_sort, one_smul, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hc))

end VertexMap

variable {K L : Cx} {f : ℕ → ℕ}

/-- For a collapse with a simplicial retraction, each two-cycle is homologous
in the larger complex to its image under that retraction. -/
theorem retract_cycle (h : L.CollapsesTo K) (hd : ∀ t ∈ L, t.card ≤ 4)
    (hm : ∀ t ∈ L, t.image f ∈ K) (hf : ∀ t ∈ K, ∀ v ∈ t, f v = v)
    (z : Chains) (hz : supp ℤ (aug L) 3 z) (hb : bd ℤ z = 0) :
    ∃ u : Chains, supp ℤ (aug L) 4 u ∧ z = chainMap ℤ f z + bd ℤ u := by
  obtain ⟨a, u, ha, -, hu, he⟩ := descend_cycle h hd z hz hb
  have hm' : ∀ s ∈ aug L, s.image f ∈ aug L := by
    rintro s (rfl | hs)
    · exact Or.inl (Finset.image_empty f)
    · exact Or.inr (h.le (hm _ hs))
  have hf' : ∀ s ∈ aug K, ∀ v ∈ s, f v = v := by
    rintro s (rfl | hs)
    · simp
    · exact hf _ hs
  refine ⟨u - chainMap ℤ f u, (supported ℤ ℤ _).sub_mem hu (supp_chainMap_all ℤ hm' hu), ?_⟩
  rw [he, map_add, chainMap_fixed ℤ hf' ha, map_sub, bd_chainMap_all]
  abel

end NeuralCodes.Cells
