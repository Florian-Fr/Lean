module

public import TopComb.Polytopes.ZeroOnePolytopes

/-!
# Lecture 3: 0/1-polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 3.3, Theorem 3.11 (p. 92) and the monotone version
(p. 93).

The theorem goes back to D. Naddef, *The Hirsch conjecture is true for (0,1)-polytopes*, Math.
Programming 45 (1989), 109–110. The proofs in the library treat the monotone version first and
deduce the bound for the diameter from it.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {d : ℕ}

/-- **Theorem 3.11** (p. 92). Let `P` be the convex hull of a nonempty set `V` of vectors in `ℝ^d`
with the entries `0` and `1`. The diameter of the graph of `P` is at most `dim P`; it is equal to
`dim P` if and only if `P` is affinely isomorphic to the cube of this dimension; and it is at most
the number of facets minus `dim P`. -/
theorem theorem_3_11 {V : Set (Fin d → ℝ)} (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1)
    (hne : V.Nonempty) {P : Set (Fin d → ℝ)} (hP : P = convexHull ℝ V) :
    (graph P).diam ≤ affineDim P ∧
      ((graph P).diam = affineDim P ↔
        AffinelyIsomorphic (Icc (0 : Fin (affineDim P) → ℝ) 1) P) ∧
      (graph P).diam + affineDim P ≤ {H | IsFacet P H}.ncard := by
  have h : IsZeroOnePolytope P := ⟨V, hV, hP⟩
  have hPne : P.Nonempty := hP ▸ convexHull_nonempty_iff.2 hne
  exact ⟨h.diam_graph_le,
    (h.diam_graph_eq_iff hPne).trans isAffineCube_iff_affinelyIsomorphic,
    h.diam_graph_add_affineDim_le hPne⟩

variable {P : Set (Fin d → ℝ)} {c : (Fin d → ℝ) →ₗ[ℝ] ℝ} {u : P.extremePoints ℝ}

/-- **The monotone version of the bound** (p. 93): let the linear functional `c` have its largest
value on a 0/1-polytope `P` only at the vertex `u`. From every vertex there is a walk of length at
most `dim P` to `u` along which `c` increases strictly. -/
theorem page_93_monotone (hP : IsZeroOnePolytope P) (hu : ∀ x ∈ P, x ≠ u → c x < c u)
    (v : P.extremePoints ℝ) :
    ∃ p : (graph P).Walk v u, p.IsIncreasing (fun w : P.extremePoints ℝ => c w) ∧
      p.length ≤ affineDim P :=
  hP.exists_isIncreasing_walk (isFace_self P) u.2.1 hu v v.2.1

/-- **The strictly monotone version of the case of equality** (p. 93): let the linear functional `c`
have its smallest value on a 0/1-polytope `P` only at the vertex `v` and its largest value only at
the vertex `u`. The shortest increasing walk from `v` to `u` has the length `dim P` if and only if
`P` is affinely isomorphic to the cube of this dimension. -/
theorem page_93_strictly_monotone (hP : IsZeroOnePolytope P) {v : P.extremePoints ℝ}
    (hv : ∀ x ∈ P, x ≠ v → c v < c x) (hu : ∀ x ∈ P, x ≠ u → c x < c u) :
    IsLeast {k | ∃ p : (graph P).Walk v u,
        p.IsIncreasing (fun w : P.extremePoints ℝ => c w) ∧ p.length = k} (affineDim P) ↔
      AffinelyIsomorphic (Icc (0 : Fin (affineDim P) → ℝ) 1) P := by
  rw [← isAffineCube_iff_affinelyIsomorphic, ← hP.forall_affineDim_le_length_iff hv hu]
  constructor
  · exact fun h p hp => h.2 ⟨p, hp, rfl⟩
  · intro h
    obtain ⟨p, hp, hpl⟩ := page_93_monotone hP hu v
    refine ⟨⟨p, hp, hpl.antisymm (h p hp)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact h q hq

end LecturesOnPolytopes
