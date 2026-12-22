module

public import NeuralCodes.LinkCertificate
import Mathlib.Data.Finset.Sigma

/-!
# Size of the joint certificate for local greatness

A row of the certificate for the link at `σ` accounts for at least one face `ρ` of
that link. The pair `(σ, ρ)` consists of two subsets of a common input codeword.
For a word of size at most `k` there are at most `4^k` such pairs.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert PreAbstractSimplicialComplex Finset

variable {m k : ℕ} {C : Code m} {w : Tape}

/-- Sum over any collection of links. A pair with several possible containing
codewords is counted only once on the left. -/
theorem link_sum (hk : C.IsSparse k) (S : Code m) :
    ∑ σ ∈ S, (faceSet (link C.complex σ)).card ≤ C.card * 4 ^ k := by
  let box (d : Finset (Fin m)) := d.powerset.sigma fun _ => d.powerset
  have hbox (d : Finset (Fin m)) (hd : d ∈ C) : (box d).card ≤ 4 ^ k := by
    unfold box
    rw [card_sigma, sum_const_nat (fun _ _ => rfl), card_powerset, ← mul_pow]
    exact Nat.pow_le_pow_right (by decide) (hk d hd)
  have hsub : (S.sigma fun σ => faceSet (link C.complex σ)) ⊆ C.biUnion box := by
    intro p hp
    have hm := mem_faceSet.mp (mem_sigma.mp hp).2
    obtain ⟨-, d, hd, hu⟩ := Code.mem_complex.mp (mem_link.mp hm).2.2
    have h := union_subset_iff.mp hu
    exact mem_biUnion.mpr ⟨d, hd, mem_sigma.mpr
      ⟨mem_powerset.mpr h.2, mem_powerset.mpr h.1⟩⟩
  rw [← card_sigma]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum hbox).trans_eq (sum_const_nat fun _ _ => rfl)

/-- At fixed sparsity, a linear bound suffices for the lengths of the combined
lists of ordered free pairs, including their row delimiters. -/
theorem length_bound (he : Encodes C w) (hk : C.IsSparse k)
    (S : Code m) (E : Finset (Fin m) → List (Entry (Fin m)))
    (hv : ∀ σ ∈ S, Valid (faceSet (link C.complex σ)) (E σ)) :
    (∑ σ ∈ S, (E σ).length) * (m + 1) ≤ 4 ^ k * w.length := by
  have h := (sum_le_sum fun σ hs => (hv σ hs).length_le).trans (link_sum hk S)
  refine (Nat.mul_le_mul_right (m + 1) h).trans ?_
  rw [Nat.mul_comm C.card, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (input_length he)

end NeuralCodes.LinkCert
