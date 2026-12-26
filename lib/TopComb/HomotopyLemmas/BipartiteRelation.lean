module

public import TopComb.Carriers.NerveTheorem
public import TopComb.Nerve.Generalized

/-!
# The two complexes of a relation

`TopComb.HomotopyLemmas.nonempty_homotopyEquiv_of_bipartite`: **Dowker's theorem.** For a relation
`R` between two sets, the complex of the nonempty finite subsets with a common neighbor on the other
side is homotopy equivalent to the complex that is defined in the same way on the other side. Both
sets may be infinite, and there may be elements without neighbors; these are not vertices of the
complex. For relations without such elements this is `TopComb.Nerve.nonempty_homotopyEquiv_dowker`.

The proof is the one of A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier,
1995, Theorem 10.9: one complex is the union of the simplices on the sets of neighbors of the
elements of the other side, and the nerve theorem applies.

## References

* C. H. Dowker, *Homology groups of relations*, Ann. of Math. 56 (1952), 84–95.
* J. Mather, *Invariance of the homology of a lattice*, Proc. Amer. Math. Soc. 17 (1966), 1120–1124.
-/

public section

open Set PreAbstractSimplicialComplex TopComb.Nerve TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.HomotopyLemmas

/-- **Dowker's theorem** (C. H. Dowker, *Homology groups of relations*, Ann. of Math. 56 (1952);
A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.9). Let `R` be a
relation between the sets `V` and `W`. Let the faces of `K` be the nonempty finite subsets of `V`
with a common neighbor in `W`, and let the faces of `L` be the nonempty finite subsets of `W` with a
common neighbor in `V`. Then `K` and `L` are homotopy equivalent. The sets may be infinite, and
elements without neighbors are allowed. -/
theorem nonempty_homotopyEquiv_of_bipartite {V W : Type*} (R : V → W → Prop)
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (hK : ∀ σ : Finset V, σ ∈ K ↔ σ.Nonempty ∧ ∃ w, ∀ v ∈ σ, R v w)
    (hL : ∀ τ : Finset W, τ ∈ L ↔ τ.Nonempty ∧ ∃ v, ∀ w ∈ τ, R v w) :
    Nonempty (Poly K ≃ₕ Poly L) := by
  let A : W → PreAbstractSimplicialComplex V := fun w => simplexOn {v | R v w}
  have hcommon : ∀ J : Finset W, J.Nonempty →
      commonFaces A J = simplexOn {v | ∀ w ∈ J, R v w} := fun J hJ => SetLike.ext fun σ => by
    simp only [mem_commonFaces, A, mem_simplexOn, subset_def, Finset.mem_coe, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, fun v hv w hw => (h.2 w hw).2 v hv⟩,
      fun h => ⟨h.1, fun w hw => ⟨h.1, fun v hv => h.2 v hv w hw⟩⟩⟩
  have hN : subcomplexNerve A = L := SetLike.ext fun J => by
    rw [mem_subcomplexNerve, hL]
    refine and_congr_right fun _ => ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩
    · obtain ⟨w₀, hw₀⟩ := ‹J.Nonempty›
      obtain ⟨v, hv⟩ := (mem_simplexOn.1 (hσ w₀ hw₀)).1
      exact ⟨v, fun w hw => (mem_simplexOn.1 (hσ w hw)).2 hv⟩
    · exact ⟨{v}, fun w hw => mem_simplexOn.2 ⟨Finset.singleton_nonempty v, by simpa using hv w hw⟩⟩
  rw [← hN]
  refine nonempty_homotopyEquiv_subcomplexNerve A (fun w σ hσ => ?_) (fun σ hσ => ?_)
    fun J hJ => ?_
  · exact (hK σ).2 ⟨(mem_simplexOn.1 hσ).1, w, fun v hv => (mem_simplexOn.1 hσ).2 hv⟩
  · obtain ⟨h, w, hw⟩ := (hK σ).1 hσ
    exact ⟨w, mem_simplexOn.2 ⟨h, hw⟩⟩
  · rw [hN, hL] at hJ
    rw [hcommon J hJ.1]
    exact contractibleSpace_poly_simplexOn hJ.2

end TopComb.HomotopyLemmas
