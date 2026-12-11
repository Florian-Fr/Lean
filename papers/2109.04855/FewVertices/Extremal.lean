module

public import FewVertices.Characterization
public import FewVertices.ExtremalCombinatorics

@[expose] public section

/-! # The topological Erdős–Ko–Rado theorem, sharpness, and the converse reduction -/

noncomputable section
namespace FewVertices
open TopComb Finset
open scoped Classical

/-- Theorem 3. If fewer than the threshold number of k-element faces occur,
the complex embeds in the d-sphere. Here k-element faces have dimension k−1. -/
theorem thm3 {d k : ℕ} (K : Cx (d+2)) (hk : 1 ≤ k) (hr : k ≤ (d+3)/2)
    (hfew : faceCount K k < (d+2).choose k) : EmbedsInSphere K d := by
  simpa only [sigmaF_nonfaces] using (thm1 (nonfaces K)).2 (nonfaces_not_intersecting_of_few K hk hr hfew)

/-- The strict threshold cannot be increased. For k at least two the example
also contains every ambient vertex as a singleton face. -/
theorem thm3_sharp {d k : ℕ} (hk : 1 ≤ k) :
    ∃ K : Cx (d+2), faceCount K k = (d+2).choose k ∧ ¬ EmbedsInSphere K d ∧
      (2 ≤ k → ∀ v : Fin (d+3), {v} ∈ K.faces) := by
  let v : Fin (d+3) := 0
  refine ⟨sigmaF (forbiddenStar v k),faceCount_forbiddenStar v hk,?_,fun h w => ?_⟩
  · exact fun h => (thm1 (forbiddenStar v k)).1 h (forbiddenStar_intersecting v k)
  · exact singleton_mem_sigmaF_forbiddenStar v w h

/-- Given the forbidden-face characterization, the topological and set-family
extremal criteria imply one another. The equivalence itself is independent of
the range in which the criteria hold and does not invoke Erdős–Ko–Rado. -/
theorem topological_erdos_ko_rado_iff {d k : ℕ} (hk : 1 ≤ k) :
    (∀ K : Cx (d+2), faceCount K k < (d+2).choose k → EmbedsInSphere K d) ↔
      ∀ F : Finset (Finset (Fin (d+3))),
        (F : Set (Finset (Fin (d+3)))).Intersecting → (F : Set (Finset (Fin (d+3)))).Sized k →
          F.card ≤ (d+2).choose (k-1) := by
  constructor
  · exact fun sparse => uniform_bound_of_embedding_criterion hk (fun F => (thm1 F).1) sparse
  · intro uniformBound K few
    simpa only [sigmaF_nonfaces] using (thm1 (nonfaces K)).2
      (nonfaces_not_intersecting_of_uniform_bound K hk few uniformBound)

/-- Theorem 9, recovered from Theorems 1 and 3 as in the paper. -/
theorem erdos_ko_rado_of_topological {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (F : Finset (Finset (Fin n))) (hi : (F : Set (Finset (Fin n))).Intersecting) (hu : (F : Set (Finset (Fin n))).Sized k) :
    F.card ≤ (n-1).choose (k-1) := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, n = d+3 := ⟨n-3,by omega⟩
  exact (topological_erdos_ko_rado_iff (by omega : 1 ≤ k)).1
    (fun K => thm3 K (by omega) (by omega)) F hi hu

/-- With nonempty faces, extending Theorem 3 mechanically to k=0 would
include the full simplex, which does not embed in the d-sphere. -/
theorem thm3_zero_counterexample (d : ℕ) :
    faceCount (Cx.full (d+2)) 0 < (d+2).choose 0 ∧ ¬ EmbedsInSphere (Cx.full (d+2)) d := by
  refine ⟨by simp,fun h => ?_⟩
  have bad := (thm1 (nonfaces (Cx.full (d+2)))).1 (by simpa only [sigmaF_nonfaces] using h)
  apply bad
  intro s hs
  exact False.elim (hs.2 hs.1)

end FewVertices
