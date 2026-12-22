module

public import NeuralCodes.LinkSize
public import NeuralCodes.LinkOrder
public import NeuralCodes.LinkPack

/-!
# A single certificate for all missing faces

Choose a collapse for each required link, label its pairs by the missing face
and concatenate the lists. The bound counts pairs of subfaces of the same codeword.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert PreAbstractSimplicialComplex Finset

variable {m k : ℕ} {C : Code m} {w : Tape}

theorem complete (he : Encodes C w) (hk : C.IsSparse k) (hg : C.LocallyGreat) :
    ∃ c : ProofTape, c.length ≤ 4 ^ k * w.length ∧ Accept k (pack w c) := by
  classical
  let S := faceSet C.complex \ C
  have hx (σ : Finset (Fin m)) : ∃ L : List (Entry (Fin m)),
      σ ∈ S → Valid (faceSet (link C.complex σ)) L := by
    by_cases h : σ ∈ S
    · obtain ⟨hs, hnot⟩ := mem_sdiff.mp h
      have hc := (proposition_B_2 _).mp (hg σ (mem_faceSet.mp hs) hnot)
      obtain ⟨L, hl⟩ := (OrderCert.collapsible_iff
        (F := faceSet (link C.complex σ)) (fun _ => mem_faceSet.symm)).mp hc
      exact ⟨L, fun _ => hl⟩
    exact ⟨[], fun hh => (h hh).elim⟩
  choose E hv using hx
  have pair : ∀ σ ∈ S, ∀ p ∈ E σ, p.1 ⊆ p.2 ∧ Disjoint σ p.2 := by
    intro σ hs p hp
    obtain ⟨ho, -, h₂⟩ := (hv σ hs).1 p hp
    refine ⟨?_, (mem_link.mp (mem_faceSet.mp h₂)).2.1.symm⟩
    rcases ho with h | ⟨h, -⟩
    · exact h.subset
    exact h.subset
  have hn (σ) (hσ : σ ∈ S) : E σ ≠ [] := by
    obtain ⟨_, hp, -⟩ := (hv σ hσ).2.2.1
    exact List.ne_nil_of_mem hp
  obtain ⟨c, hc, hgroup⟩ := pack_links w S E pair hn
  refine ⟨c, hc.trans (length_bound he hk S E hv), ?_⟩
  intro s hs hnot
  obtain ⟨σ, hσ, rfl⟩ := (face_iff he hk _).mp hs
  have hmem : σ ∈ S := mem_sdiff.mpr ⟨mem_faceSet.mpr hσ,
    fun hm => hnot ((present_iff he _ hs.1).mpr ⟨σ, hm, rfl⟩)⟩
  exact (good_iff he hk hσ _).mpr ⟨E σ, (hgroup σ hmem).symm, hv σ hmem⟩

theorem iff_certificate (he : Encodes C w) (hk : C.IsSparse k) :
    C.LocallyGreat ↔ ∃ c : ProofTape, c.length ≤ 4 ^ k * w.length ∧ Accept k (pack w c) :=
  ⟨complete he hk, fun ⟨_, _, h⟩ => sound he hk h⟩

end NeuralCodes.LinkCert
