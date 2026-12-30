module

public import TopComb.CliquePersistence.Spheres

/-!
# Two-time estimate for cross-polytope copies

Take the early time close enough to the threshold for copies to appear. Then even after
summing over all labelled embeddings, the probability that some early copy has a common
neighbor of its positive facet at the late time tends to zero. Inside the copy one needs
just one more edge. Outside the copy one needs `k + 1` more edges.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open RandomGraph SimpleGraph MeasureTheory Finset Filter Topology unitInterval
open scoped Classical

variable {k n : ℕ}

private theorem early_edges {f : CrossVertex k ↪ Fin n} {ω : Clock n} {p : I}
    (h : CrossCopy (graphAt ω p) f) : ∀ e ∈ crossEdges f, ω e ≤ p := by
  intro e he
  have h' := h e he
  rw [graphAt, edgeSet_fromEdgeSet] at h'
  exact h'.1

private theorem real_broken_facet_le (f : CrossVertex k ↪ Fin n) (p q : I) :
    (law n).real {ω | CrossCopy (graphAt ω p) f ∧ ¬ FreeFacet (graphAt ω q) f} ≤
      (p : ℝ) ^ #(crossEdges f) * ((k + 1) * (q : ℝ) + n * (q : ℝ) ^ (k + 1)) := by
  let A := crossEdges f
  let B (i : Fin (k + 1)) := ({s(f (i,false), f (i,true))} : Finset (Sym2 (Fin n)))
  let C (w : Fin n) := crossFacetStar f (fun _ => false) w
  let E (D : Finset (Sym2 (Fin n))) : Set (Clock n) :=
    {ω | (∀ e ∈ A, ω e ≤ p) ∧ (∀ e ∈ D, ω e ≤ q)}
  have hsub : {ω | CrossCopy (graphAt ω p) f ∧ ¬ FreeFacet (graphAt ω q) f} ⊆
      (⋃ i, E (B i)) ∪ (⋃ w ∈ univ \ crossSupport f, E (C w)) := by
    rintro ω ⟨hc, hf⟩
    unfold FreeFacet at hf
    push Not at hf
    obtain ⟨w, hw⟩ := hf
    by_cases hw' : w ∈ crossSupport f
    · obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_map.mp hw'
      cases b
      · exact ((hw i).ne rfl).elim
      · refine Or.inl (Set.mem_iUnion.mpr ⟨i, early_edges hc, fun e he => ?_⟩)
        rw [mem_singleton.mp he]
        exact (hw i).symm.1
    · refine Or.inr (Set.mem_biUnion (mem_sdiff.mpr ⟨mem_univ _, hw'⟩)
        (show ω ∈ E (C w) from ⟨early_edges hc, fun e he => ?_⟩))
      let : DecidableEq (Fin n) := Classical.decEq _
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact (hw i).1
  have hB (i : Fin (k + 1)) : (law n).real (E (B i)) =
      (p : ℝ) ^ #A * (q : ℝ) := by
    have hd : Disjoint A (B i) := disjoint_singleton_right.mpr (antipodal_not_mem_crossEdges f i)
    simpa only [B, card_singleton, pow_one] using real_two_deadlines A (B i) hd p q
  have hC (w : Fin n) (hw : w ∈ univ \ crossSupport f) : (law n).real (E (C w)) =
      (p : ℝ) ^ #A * (q : ℝ) ^ (k + 1) := by
    have hd : Disjoint A (C w) := crossFacetStar_disjoint f _ w (mem_sdiff.mp hw).2
    simpa only [C, crossFacetStar_card] using real_two_deadlines A (C w) hd p q
  have hn : (#(univ \ crossSupport f) : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (univ \ crossSupport f)).trans_eq (Fintype.card_fin n)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_iUnion_fintype_le _) (measureReal_biUnion_finset_le _ _)).trans ?_))
  rw [sum_congr rfl (fun i _ => hB i), sum_congr rfl hC, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  have hp := p.2.1
  have hq := q.2.1
  unfold A
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (by positivity)))
  exact le_of_eq (by ring)

/-- A joint bound for all early copies in the process of arXiv:2209.05713, Section 4. -/
theorem real_exists_broken_facet_le (k n : ℕ) (p q : I) :
    (law n).real {ω | ∃ f : CrossVertex k ↪ Fin n,
        CrossCopy (graphAt ω p) f ∧ ¬ FreeFacet (graphAt ω q) f} ≤
      (n : ℝ) ^ (2 * (k + 1)) * (p : ℝ) ^ (k * (2 * (k + 1))) *
        ((k + 1) * (q : ℝ) + n * (q : ℝ) ^ (k + 1)) := by
  have hcard : (Fintype.card (CrossVertex k ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ (2 * (k + 1)) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin,
      show Fintype.card (CrossVertex k) = 2 * (k + 1) by simp [CrossVertex, mul_comm]]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun f _ => real_broken_facet_le f p q)).trans ?_)
  simp_rw [crossEdges_card, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  have hp := p.2.1
  have hq := q.2.1
  gcongr

/-- All early copies have a free positive facet at the late time when the two expected
counts of obstructions decay by powers of `n`. -/
theorem highProb_freeFacet {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hi : 2 * (k + 1) * (1 - α * k) < β)
    (ho : 2 * (k + 1) * (1 - α * k) + 1 < β * (k + 1)) :
    HighProb fun n ω => ∀ f : CrossVertex k ↪ Fin n,
      CrossCopy (graphAt ω (pw α n)) f → FreeFacet (graphAt ω (pw β n)) f := by
  let x := 2 * ((k : ℝ) + 1) * (1 - α * k)
  have hlim : Tendsto (fun n : ℕ => ((k : ℝ) + 1) * (n : ℝ) ^ (-(β - x)) +
      (n : ℝ) ^ (-(β * (k + 1) - (x + 1)))) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_rpow_neg (sub_pos.mpr hi)).const_mul ((k : ℝ) + 1)).add
      (tendsto_natCast_rpow_neg (sub_pos.mpr ho))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push Not
  refine (real_exists_broken_facet_le k n (pw α n) (pw β n)).trans_eq ?_
  rw [pw_pow ha hn, pw_pow hb hn, pw_coe hb hn, ← Real.rpow_natCast, ← Real.rpow_add hn']
  have he : (↑(2 * (k + 1) : ℕ) : ℝ) + -(↑(k * (2 * (k + 1)) : ℕ) * α) = x := by
    unfold x
    push_cast
    ring
  rw [he, mul_add, mul_left_comm _ ((k : ℝ) + 1), ← Real.rpow_add hn',
    ← mul_assoc, ← Real.rpow_add_one hn'.ne', ← Real.rpow_add hn']
  push_cast
  ring_nf

/-- A two-time persistent homology bound over any field, by the special cycles of
Theorem 4.1 of arXiv:2209.05713. -/
theorem highProb_persists (K : Type) [Field K] {α β : ℝ} (hb : 0 ≤ β) (hba : β ≤ α)
    (hlo : 1 < α * (k + 1)) (hhi : α * k < 1)
    (hi : 2 * (k + 1) * (1 - α * k) < β)
    (ho : 2 * (k + 1) * (1 - α * k) + 1 < β * (k + 1)) :
    HighProb fun n ω => Persists K k (graphAt ω (pw α n)) (graphAt ω (pw β n)) := by
  refine ((HighProb.of_whp (whp_crossCopy hlo hhi)).and
    (highProb_freeFacet (hb.trans hba) hb hi ho)).mono ?_
  filter_upwards with n ω h
  obtain ⟨⟨f, hf⟩, h'⟩ := h
  exact persists_of_crossCopy K hf (h' f hf)

end TopComb.CliquePersistence
