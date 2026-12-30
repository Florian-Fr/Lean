module

public import TopComb.ShellableCount.Relabel

/-!
# Exponential upper bound in the number of facets

For Corollary 1.2 of Y. Yang, *The Nevo–Santos–Wilson spheres are shellable*,
arXiv:2305.03186. The bounded alphabet on the facets yields the exponential
bound directly for shellable combinatorial spheres.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.ShellableCount

/-- A bounded number of bits per facet determines the sphere up to relabeling. -/
theorem encodings (D : ℕ) (hd : 3 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ M N : ℕ,
      ∃ f : PreAbstractSimplicialComplex ℕ → Fin (2^(C*M)),
        ∀ K ∈ spheres D N, K.faceCount D ≤ M →
          ∀ L ∈ spheres D N, L.faceCount D ≤ M → f K = f L →
            ∃ e : Equiv.Perm (Fin N),
              K.map (fun i : ℕ => if h : i < N then (e ⟨i,h⟩).val else i) = L := by
  classical
  let C := Fintype.card (Option (Symbol (D+1)))
  refine ⟨C,Fintype.card_pos,fun M N => ?_⟩
  have hc : Fintype.card (Tape (D+1) M) ≤ 2^(C*M) := by
    unfold Tape
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  let pack := (Fintype.equivFin (Tape (D+1) M)).toEmbedding.trans (Fin.castLEEmb hc)
  have hex (K : PreAbstractSimplicialComplex ℕ) :
      ∃ w : Tape (D+1) M, K ∈ spheres D N → K.faceCount D ≤ M → Describes K D w := by
    by_cases h : K ∈ spheres D N ∧ K.faceCount D ≤ M
    · obtain ⟨w,hw⟩ := exists_description (by omega) h.1 h.2
      exact ⟨w,fun _ _ => hw⟩
    exact ⟨fun _ => none, fun hk hm => (h ⟨hk,hm⟩).elim⟩
  choose w hw using hex
  refine ⟨fun K => pack (w K), fun K hK hm L hL hn he => ?_⟩
  have h := hw K hK hm
  rw [pack.injective he] at h
  exact h.relabel (hw L hL hn) hK hL

end TopComb.ShellableCount
