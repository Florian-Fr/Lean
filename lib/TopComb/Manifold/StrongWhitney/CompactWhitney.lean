module

public import TopComb.Manifold.StrongWhitney.Projection
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper smooth maps and the compact smooth Whitney bounds

The compact smooth case of the embedding bound `2p + 1` in H. Whitney, *Differentiable
manifolds* (1936), Theorem 1, together with an immersion in dimension `2p` whose only multiple
points are transverse double points. On a σ-compact
manifold a partition of unity gives a proper height adapted to any compact exhaustion.
-/

@[expose] public section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
  [IsManifold 𝓘(ℝ, E p) ∞ M] [T2Space M]

/-- A nonnegative smooth proper height, with explicit lower bounds off each compact set.
The condition on the value at a point is convex. On a neighborhood contained in `K n`,
the constant `n` meets every lower bound there. -/
theorem proper_height [SigmaCompactSpace M] (K : CompactExhaustion M) :
    ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, ℝ) ∞ h ∧ IsProperMap h ∧
      (∀ x, 0 ≤ h x) ∧ ∀ n x, x ∉ K n → (n : ℝ) ≤ h x := by
  let t (x : M) : Set ℝ := Ici 0 ∩ ⋂ n : ℕ, ⋂ (_ : x ∉ K n), Ici (n : ℝ)
  have ht (x : M) : Convex ℝ (t x) :=
    (convex_Ici _).inter (convex_iInter fun _ => convex_iInter fun _ => convex_Ici _)
  have hloc (x : M) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    refine ⟨n, ?_⟩
    filter_upwards [hn] with y hy
    refine ⟨Nat.cast_nonneg _, mem_iInter.mpr fun m => mem_iInter.mpr fun hm => ?_⟩
    exact Nat.cast_le.mpr (le_of_not_ge fun h => hm (K.subset h hy))
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    𝓘(ℝ, E p) (n := ⊤) ht hloc
  have hbound (n : ℕ) (x : M) (hx : x ∉ K n) : (n : ℝ) ≤ g x :=
    mem_iInter.mp (mem_iInter.mp (hg x).2 n) hx
  refine ⟨g, g.contMDiff, ?_, fun x => (hg x).1, hbound⟩
  refine isProperMap_iff_isCompact_preimage.mpr ⟨g.contMDiff.continuous, fun S hS => ?_⟩
  obtain ⟨b, hb⟩ := hS.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  refine (K.isCompact n).of_isClosed_subset (hS.isClosed.preimage g.contMDiff.continuous) ?_
  intro x hx
  by_contra h
  exact hn.not_ge ((hbound n x h).trans (hb hx))

/-- Compact smooth Whitney bounds. The embedding includes dimension zero.
The immersion in twice the dimension has no triple points. -/
theorem compact_embedding_immersion [CompactSpace M] :
    (∃ f : M → E (2 * p + 1), ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p + 1)) ∞ f ∧
      IsClosedEmbedding f ∧ IsProperMap f ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p + 1)) f x)) ∧
    (1 ≤ p → ∃ g : M → E (2 * p), IsProperMap g ∧ IsSelfTransverseImmersion p g ∧
      ∀ z, (g ⁻¹' {z}).encard ≤ 2) := by
  obtain ⟨f, hf, hc, hd⟩ := exists_embedding_two_mul_add_one (p := p) (M := M)
  refine ⟨⟨f, hf, hc, hc.isProperMap, hd⟩, fun hp => ?_⟩
  obtain ⟨g, hg⟩ := exists_isSelfTransverseImmersion (M := M) hp
  refine ⟨g, hg.contMDiff.continuous.isProperMap, hg, fun z => ?_⟩
  rcases (g ⁻¹' {z}).subsingleton_or_nontrivial with h | ⟨x, hx, y, hy, hxy⟩
  · exact (encard_le_one_iff_subsingleton.mpr h).trans (by norm_num)
  rw [← encard_pair hxy]
  apply encard_mono
  intro w hw
  by_contra h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  have hxw := Ne.symm h.1
  have hyw := Ne.symm h.2
  exact hg.no_triplePoints x y w hxy hxw hyw
    ((show g x = z from hx).trans (show g y = z from hy).symm)
    ((show g x = z from hx).trans (show g w = z from hw).symm)

end TopComb.StrongWhitney
