module

public import NeuralCodes.LinkFaces

/-!
# Checking ordered collapses of links

For each missing face, every accepted pair is a pair of faces in its link.
Coverage can be tested by enumerating faces of the input complex, since a face of
a link belongs to that complex. Thus filtering the certificate by a missing face
gives the ordered free-pair conditions for the corresponding link.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert PreAbstractSimplicialComplex

variable {m k : ℕ} {C : Code m} {w : Tape} {c : ProofTape} {σ : Finset (Fin m)}

private theorem decode_rows (he : Encodes C w) (hσ : σ ∈ C.complex) (L : List BitPair)
    (h : ∀ p ∈ L, Fits (pack w c) (vec σ) p.1 ∧ Fits (pack w c) (vec σ) p.2) :
    ∃ E : List (Entry (Fin m)), E.map row = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons p L ih =>
    obtain ⟨ha, hb⟩ := h p List.mem_cons_self
    obtain ⟨a, -, ea⟩ := (fits_iff he hσ _).mp ha
    obtain ⟨b, -, eb⟩ := (fits_iff he hσ _).mp hb
    obtain ⟨E, rfl⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨(a, b) :: E, by simp [row, ea, eb]⟩

private theorem fits_vec (he : Encodes C w) (hσ : σ ∈ C.complex) (τ : Finset (Fin m)) :
    Fits (pack w c) (vec σ) (vec τ) ↔ τ ∈ faceSet (link C.complex σ) := by
  rw [fits_iff he hσ, mem_faceSet]
  simp [vec_eq]

private theorem coverage (he : Encodes C w) (hk : C.IsSparse k) (hσ : σ ∈ C.complex)
    (E : List (Entry (Fin m))) :
    (∀ r, Face k (pack w c) r → Fits (pack w c) (vec σ) r →
      ∃ p ∈ E, r = vec p.1 ∨ r = vec p.2) ↔
      ∀ τ ∈ faceSet (link C.complex σ), ∃ p ∈ E, τ = p.1 ∨ τ = p.2 := by
  constructor
  · intro h τ ht
    have hr := (mem_link.mp (mem_faceSet.mp ht)).1
    have hf := (face_iff (c := c) he hk (vec τ)).mpr ⟨τ, hr, rfl⟩
    simpa only [vec_eq] using h _ hf ((fits_vec he hσ _).mpr ht)
  intro h r _ hfit
  obtain ⟨τ, ht, rfl⟩ := (fits_iff he hσ _).mp hfit
  simpa only [vec_eq] using h τ (mem_faceSet.mpr ht)

private theorem good_map_iff (he : Encodes C w) (hk : C.IsSparse k) (hσ : σ ∈ C.complex)
    (E : List (Entry (Fin m))) :
    Good k (pack w c) (vec σ) (E.map row) ↔ Valid (faceSet (link C.complex σ)) E := by
  have em {P : BitPair → Prop} : (∃ p ∈ E.map row, P p) ↔ ∃ e ∈ E, P (row e) := by
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, hq, h⟩
    rintro ⟨q, hq, h⟩
    exact ⟨_, List.mem_map_of_mem hq, h⟩
  rw [Good, List.forall_mem_map, List.pairwise_map, Valid]
  simp only [bitOK_row, bitBefore_row, em]
  simp only [row, fits_vec he hσ, vec_eq, coverage he hk hσ]

/-- A list of bit pairs passes all checks for one face precisely when it encodes
an ordered collapse of the link of that face. -/
theorem good_iff (he : Encodes C w) (hk : C.IsSparse k) (hσ : σ ∈ C.complex)
    (L : List BitPair) :
    Good k (pack w c) (vec σ) L ↔
      ∃ E : List (Entry (Fin m)), E.map row = L ∧ Valid (faceSet (link C.complex σ)) E := by
  constructor
  · intro h
    obtain ⟨E, rfl⟩ := decode_rows he hσ L (fun p hp => (h.1 p hp).2)
    exact ⟨E, rfl, (good_map_iff he hk hσ E).mp h⟩
  rintro ⟨E, rfl, hv⟩
  exact (good_map_iff he hk hσ E).mpr hv

/-- Every accepted certificate on a sparse code proves local greatness. -/
theorem sound (he : Encodes C w) (hk : C.IsSparse k) (ha : Accept k (pack w c)) :
    C.LocallyGreat := by
  intro σ hσ hm
  have hf := (face_iff (c := c) he hk (vec σ)).mpr ⟨σ, hσ, rfl⟩
  have hn : ¬ present (pack w c) (vec σ) := by
    intro hp
    obtain ⟨τ, ht, heq⟩ := (present_iff he _ hf.1).mp hp
    exact hm ((vec_eq τ σ).mp heq ▸ ht)
  obtain ⟨E, -, hv⟩ := (good_iff he hk hσ _).mp (ha _ hf hn)
  exact (proposition_B_2 _).mpr ((collapsible_iff (fun _ => mem_faceSet.symm)).mpr ⟨E, hv⟩)

end NeuralCodes.LinkCert
