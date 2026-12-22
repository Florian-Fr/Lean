module

public import NeuralCodes.TableSyntax
public import NeuralCodes.OrderCheck

/-!
# Checking downward closure in the incidence table of Lemma 5.17

A one-vertex deletion amounts to setting the corresponding bit to zero. The suffixes of
the packed word have lengths covering all vertex indices. Longer suffixes leave a row
unchanged. Singleton rows are exempt because the table lists only nonempty faces.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

open Finset

variable {m : ℕ} {C : Code m} {w : Tape}

private theorem vec_set (σ : Finset (Fin m)) (i : Fin m) :
    (vec σ).set i.val false = vec (σ.erase i) := by
  unfold vec
  refine List.ext_getElem (by simp) ?_
  intro j h h'
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  have hj : j < m := by simpa using h'
  change (if i.val = j then false else decide ((⟨j, hj⟩ : Fin m) ∈ σ)) =
    decide ((⟨j, hj⟩ : Fin m) ∈ σ.erase i)
  by_cases hij : i.val = j
  · subst j
    simp
  · have hji : (⟨j, hj⟩ : Fin m) ≠ i := fun he => hij (congrArg Fin.val he.symm)
    simp [hij, hji]

private theorem faceTable_iff_erase (h0 : ∅ ∉ C) :
    faceTable m C ↔ ∀ σ ∈ C, σ.card ≠ 1 → ∀ i, σ.erase i ∈ C := by
  have hn : ∀ σ ∈ C, σ.Nonempty :=
    fun σ hσ => nonempty_iff_ne_empty.mpr fun he => h0 (he ▸ hσ)
  constructor
  · intro h σ hσ hc i
    have he : (σ.erase i).Nonempty := by
      by_cases hi : i ∈ σ
      · rw [← card_pos, card_erase_of_mem hi]
        have := (hn σ hσ).card_pos
        omega
      · rw [erase_eq_of_notMem hi]
        exact hn σ hσ
    rw [← show faceSet C.complex = C from h, mem_faceSet]
    exact Code.mem_complex.mpr ⟨he, σ, hσ, erase_subset _ _⟩
  · intro h
    unfold faceTable
    ext σ
    rw [mem_faceSet, Code.mem_complex]
    refine ⟨?_, fun hσ => ⟨hn σ hσ, σ, hσ, Subset.rfl⟩⟩
    rintro ⟨hne, τ, hτ, hστ⟩
    induction τ using Finset.strongInductionOn with
    | _ τ ih =>
      by_cases he : τ ⊆ σ
      · exact he.antisymm hστ ▸ hτ
      obtain ⟨i, hi, hni⟩ := not_subset.mp he
      have hsub := subset_erase.mpr ⟨hστ, hni⟩
      have hpos := (hne.mono hsub).card_pos
      rw [card_erase_of_mem hi] at hpos
      exact ih _ (erase_ssubset hi) (h τ hτ (by omega) i) hsub

private theorem suffix_at (h : Encodes C w) (c : ProofTape) (i : Fin m) :
    ∃ z : Word, z <:+ pack w c ∧ z.length = i.val := by
  have hm : m ≤ w.length := h.width ▸ (List.takeWhile_prefix Option.isSome).length_le
  have hi := i.isLt
  refine ⟨_, List.drop_suffix ((pack w c).length - i.val) _, ?_⟩
  simp only [List.length_drop, pack, List.length_cons, List.length_append, List.length_map]
  omega

/-- The bit test for Lemma 5.17 checks that the input lists exactly the nonempty faces
of the generated complex, independently of the supplied certificate. -/
theorem closedRows_iff (h : Encodes C w) (h0 : ∅ ∉ C) (c : ProofTape) :
    closedRows (pack w c) ↔ faceTable m C := by
  rw [faceTable_iff_erase h0]
  constructor
  · intro hc σ hσ hn i
    obtain ⟨s, hs, hr, he⟩ := (inputRow_iff h h0 c _).mpr ⟨σ, hσ, rfl⟩
    obtain ⟨z, hz, hi⟩ := suffix_at h c i
    obtain ⟨t, ht, ht', he'⟩ := hc s hs hr (by rwa [he, count_vec]) z hz
    rw [he, hi, vec_set] at he'
    obtain ⟨τ, hτ, hτσ⟩ := (inputRow_iff h h0 c _).mp ⟨t, ht, ht', he'.symm⟩
    exact (vec_eq _ _).mp hτσ ▸ hτ
  · intro hc s hs hr hn z _
    obtain ⟨σ, hσ, he⟩ := (inputRow_iff h h0 c _).mp ⟨s, hs, hr, rfl⟩
    rw [← he, count_vec] at hn
    rw [← he]
    by_cases hi : z.length < m
    · let i : Fin m := ⟨z.length, hi⟩
      obtain ⟨t, ht, ht', he'⟩ := (inputRow_iff h h0 c _).mpr ⟨_, hc σ hσ hn i, rfl⟩
      exact ⟨t, ht, ht', (vec_set σ i).trans he'.symm⟩
    · exact ⟨s, hs, hr, (List.set_eq_of_length_le (by simpa [vec] using le_of_not_gt hi)).trans he⟩

end NeuralCodes.OrderCert
