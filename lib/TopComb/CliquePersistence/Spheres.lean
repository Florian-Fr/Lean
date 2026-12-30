module

public import TopComb.CliquePersistence.Persistence
public import TopComb.Probability.RandomGraph.ActualCrosspolytopeRank
public import TopComb.Probability.RandomGraph.Kahle
public import TopComb.CohenMacaulay.Homology

/-!
# A persistent cross-polytope boundary

The positive facet of a cross-polytope boundary detects its fundamental cycle over every
field. The copy only needs the edges between different axes at the early time. A common
neighbor of the positive vertices is forbidden at the late time.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open RandomGraph Finset SetChain

variable {k n : ℕ}

/-- No vertex is adjacent to the whole positive facet. This includes the `k+1` vertices
opposite the positive ones. -/
def FreeFacet (G : SimpleGraph (Fin n)) (f : CrossVertex k ↪ Fin n) : Prop :=
  ∀ w, ¬ ∀ i, G.Adj w (f (i, false))

/-- A special persistent cycle in the proof of Theorem 4.1 of arXiv:2209.05713 gives a
nonzero map over any field. The coefficient of the positive facet is a unit in the cycle
and zero in every boundary of the larger complex. -/
theorem persists_of_crossCopy (K : Type) [Field K] {G H : SimpleGraph (Fin n)}
    {f : CrossVertex k ↪ Fin n} (hc : CrossCopy G f) (hf : FreeFacet H f) :
    Persists K k G H := by
  let φ := Int.castRingHom K
  refine ⟨mapCoeff φ (actualCrossCycle f), ?_, ?_, ?_⟩
  · refine (supp_iff K).mpr fun s hs => ?_
    have h : actualCrossCycle f s ≠ 0 := by
      intro h
      exact hs (by rw [mapCoeff, Finsupp.mapRange_apply, h, map_zero])
    obtain ⟨c, rfl⟩ := actualCrossCycle_support f h
    exact ⟨⟨subset_univ _, crossCopy_facet_isClique hc c⟩, crosspolytopeFacet_card f c⟩
  · rw [← mapCoeff_bd, bd_actualCrossCycle, mapCoeff, Finsupp.mapRange_zero]
  · rintro ⟨y, hy, hby⟩
    let s := crosspolytopeFacet f fun _ => false
    have h0 : bd K y s = 0 := by
      rw [bd_apply]
      refine sum_eq_zero fun w hw => mul_eq_zero_of_right _ ?_
      by_contra h
      have hcl := ((supp_iff K).mp hy _ h).1.2
      apply hf w
      intro i
      have hi : f (i, false) ∈ s := mem_image.mpr ⟨i, mem_univ _, rfl⟩
      exact hcl (mem_insert_self w s) (mem_insert_of_mem hi)
        (fun he => (mem_sdiff.mp hw).2 (he ▸ hi))
    rw [hby, mapCoeff, Finsupp.mapRange_apply] at h0
    rcases actualCrossCycle_coeff_unit f (fun _ => false) with h | h <;>
      simp [s, h] at h0

private def signed (k : ℕ) : CrossVertex k ↪ Kahle.Signed k where
  toFun x := ⟨x.1, if x.2 then 1 else 0⟩
  inj' := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hij : i = j := congrArg Sigma.fst h
    subst j
    cases b <;> cases c <;> simp_all

/-- The balanced induced copy estimate supplies the boundary at the early time. -/
theorem whp_crossCopy {α : ℝ} (hlo : 1 < α * (k + 1)) (hhi : α * k < 1) :
    WHP (pw α) fun n G => ∃ f : CrossVertex k ↪ Fin n, CrossCopy G f := by
  classical
  refine (Kahle.whp_freeCopy hlo hhi).mono ?_
  rintro n G ⟨f, hf⟩
  refine ⟨(signed k).trans f, fun e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  induction x using Sym2.ind with
  | _ i j =>
    exact (hf.1 (signed k i) (signed k j)).mpr
      ((newmanCrossGraph_adj k i j).mp (SimpleGraph.mem_edgeFinset.mp hx))

end TopComb.CliquePersistence
