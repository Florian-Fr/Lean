module

public import TopComb.Prescribable.Complex
public import Mathlib.Order.Minimal
public import Mathlib.Order.Antichain

/-!
# Minimal nonfaces and forbidden-face complexes

The generalized Kneser hypergraph in Section 4 of arXiv:1607.01003 has as vertices the
inclusion-minimal faces of `L` outside `K`. Avoiding these faces recovers `K` inside `L`.
Lemma 4.2 identifies the minimal nonfaces of a complex specified by an antichain of forbidden
sets. For a simplex skeleton, the minimal nonfaces have exactly two more vertices than the
skeleton dimension.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Cx

variable {N : ℕ} {K L M : Cx N}
variable {S T : Set (Finset (Fin (N + 1)))} {σ τ : Finset (Fin (N + 1))}

/-- Two complexes with the same faces are equal. -/
theorem eq_of_faces_eq (h : K.faces = L.faces) : K = L := by
  cases K
  cases L
  cases h
  rfl

/-- Every complex on the vertices of `Δ_N` is a subcomplex of `Δ_N`. -/
theorem faces_subset_full (K : Cx N) : K.faces ⊆ (full N).faces :=
  fun σ hσ => K.nonempty_of_mem σ hσ

/-- Inclusion of face families gives inclusion of their geometric realizations. -/
theorem space_mono (hKL : K.faces ⊆ L.faces) : K.space ⊆ L.space :=
  fun _ hx => ⟨hx.1, hx.2.1, hKL hx.2.2⟩

/-- Nonempty vertex sets that are not faces of `K`. -/
def nonfaces (K : Cx N) : Set (Finset (Fin (N + 1))) :=
  {σ | σ.Nonempty ∧ σ ∉ K.faces}

/-- Vertices of the generalized Kneser hypergraph in Section 4 of arXiv:1607.01003. -/
def minNonfaces (K L : Cx N) : Set (Finset (Fin (N + 1))) :=
  {σ | σ ∈ L.faces ∧ σ ∉ K.faces ∧ ∀ τ ⊂ σ, τ.Nonempty → τ ∈ K.faces}

@[simp] theorem mem_minNonfaces : σ ∈ K.minNonfaces L ↔
    σ ∈ L.faces ∧ σ ∉ K.faces ∧ ∀ τ ⊂ σ, τ.Nonempty → τ ∈ K.faces := Iff.rfl

/-- A minimal nonface is nonempty. -/
theorem nonempty_of_mem_minNonfaces (hσ : σ ∈ K.minNonfaces L) : σ.Nonempty :=
  L.nonempty_of_mem σ hσ.1

@[simp] theorem empty_not_mem_minNonfaces (K L : Cx N) :
    ∅ ∉ K.minNonfaces L := fun h => (nonempty_of_mem_minNonfaces h).ne_empty rfl

/-- Distinct minimal nonfaces are incomparable by inclusion. -/
theorem isAntichain_minNonfaces (K L : Cx N) :
    IsAntichain (· ⊆ ·) (K.minNonfaces L) := by
  intro σ hσ τ hτ hne hsub
  exact hσ.2.1 (hτ.2.2 σ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    (nonempty_of_mem_minNonfaces hσ))

/-- The subcomplex of faces containing no member of the forbidden family. -/
def avoid (L : Cx N) (S : Set (Finset (Fin (N + 1)))) : Cx N where
  faces := {σ | σ ∈ L.faces ∧ ∀ τ ∈ S, ¬ τ ⊆ σ}
  nonempty_of_mem σ hσ := L.nonempty_of_mem σ hσ.1
  down_closed σ hσ τ hτσ hτ :=
    ⟨L.down_closed σ hσ.1 τ hτσ hτ, fun υ hυ hυτ => hσ.2 υ hυ (hυτ.trans hτσ)⟩

/-- The complex of nonempty vertex sets containing no forbidden member. -/
abbrev ofMissing (S : Set (Finset (Fin (N + 1)))) : Cx N := (full N).avoid S

@[simp] theorem mem_avoid : σ ∈ (L.avoid S).faces ↔
    σ ∈ L.faces ∧ ∀ τ ∈ S, ¬ τ ⊆ σ := Iff.rfl

@[simp] theorem mem_ofMissing : σ ∈ (ofMissing S).faces ↔
    σ.Nonempty ∧ ∀ τ ∈ S, ¬ τ ⊆ σ := Iff.rfl

/-- Avoiding forbidden sets only removes faces. -/
theorem avoid_faces_subset (L : Cx N) (S : Set (Finset (Fin (N + 1)))) :
    (L.avoid S).faces ⊆ L.faces := fun _ hσ => hσ.1

/-- Avoidance is monotone in the ambient complex. -/
theorem avoid_mono (hKL : K.faces ⊆ L.faces) :
    (K.avoid S).faces ⊆ (L.avoid S).faces := fun _ hσ => ⟨hKL hσ.1, hσ.2⟩

/-- Enlarging the forbidden family removes faces. -/
theorem avoid_antitone (L : Cx N) : Antitone (fun S => (L.avoid S).faces) :=
  fun _ _ hST _ hσ => ⟨hσ.1, fun τ hτ => hσ.2 τ (hST hτ)⟩

@[simp] theorem mem_avoid_space {x : Fin (N + 1) → ℝ} :
    x ∈ (L.avoid S).space ↔ x ∈ L.space ∧ ∀ τ ∈ S, ¬ τ ⊆ supp x := by
  constructor
  · intro hx
    exact ⟨⟨hx.1, hx.2.1, hx.2.2.1⟩, hx.2.2.2⟩
  · rintro ⟨hx, havoid⟩
    exact ⟨hx.1, hx.2.1, hx.2.2, havoid⟩

/-- A face outside `K` contains a minimal nonface, as used in Section 4 of arXiv:1607.01003. -/
theorem exists_minNonfaces_subset (hσ : σ ∈ L.faces) (hσK : σ ∉ K.faces) :
    ∃ τ ∈ K.minNonfaces L, τ ⊆ σ := by
  classical
  obtain ⟨τ, hτσ, hτ, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun τ : Finset (Fin (N + 1)) => τ.Nonempty ∧ τ ∉ K.faces) σ
    ⟨L.nonempty_of_mem σ hσ, hσK⟩
  refine ⟨τ, ⟨L.down_closed σ hσ τ hτσ hτ.1, hτ.2, ?_⟩, hτσ⟩
  intro υ hυ hne
  by_contra hυK
  exact hυ.ne (Subset.antisymm hυ.le (hmin ⟨hne, hυK⟩ hυ.le))

/-- In the setting of Section 4 of arXiv:1607.01003, avoiding the minimal nonfaces recovers
the subcomplex inside the ambient complex. -/
theorem avoid_minNonfaces (hKL : K.faces ⊆ L.faces) : L.avoid (K.minNonfaces L) = K := by
  apply eq_of_faces_eq
  ext σ
  constructor
  · rintro ⟨hσ, havoid⟩
    by_contra hσK
    obtain ⟨τ, hτ, hτσ⟩ := exists_minNonfaces_subset hσ hσK
    exact havoid τ hτ hτσ
  · intro hσ
    refine ⟨hKL hσ, fun τ hτ hτσ => ?_⟩
    exact hτ.2.1 (K.down_closed σ hσ τ hτσ (nonempty_of_mem_minNonfaces hτ))

/-- A complex is determined by all its nonempty nonfaces. -/
@[simp] theorem ofMissing_nonfaces (K : Cx N) : ofMissing K.nonfaces = K := by
  apply eq_of_faces_eq
  ext σ
  constructor
  · rintro ⟨hne, havoid⟩
    by_contra hσ
    exact havoid σ ⟨hne, hσ⟩ subset_rfl
  · intro hσ
    exact ⟨K.nonempty_of_mem σ hσ, fun τ hτ hτσ =>
      hτ.2 (K.down_closed σ hσ τ hτσ hτ.1)⟩

/-- Lemma 4.2 of arXiv:1607.01003: an antichain is the family of minimal nonfaces of its
forbidden-face complex. -/
theorem minNonfaces_ofMissing (hne : ∀ σ ∈ S, σ.Nonempty)
    (hS : IsAntichain (· ⊆ ·) S) : (ofMissing S).minNonfaces (full N) = S := by
  classical
  ext σ
  constructor
  · intro hσ
    by_contra hσS
    apply hσ.2.1
    refine ⟨hσ.1, fun τ hτ hτσ => ?_⟩
    have hne' : τ ≠ σ := fun heq => hσS (heq ▸ hτ)
    have hτface := hσ.2.2 τ (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, hne'⟩) (hne τ hτ)
    exact hτface.2 τ hτ subset_rfl
  · intro hσ
    refine ⟨hne σ hσ, fun h => h.2 σ hσ subset_rfl, ?_⟩
    intro τ hτσ hτ
    refine ⟨hτ, fun υ hυ hυτ => ?_⟩
    have hυσ : υ = σ := hS.eq hυ hσ (hυτ.trans hτσ.le)
    exact hτσ.not_ge (hυσ ▸ hυτ)

/-- For the skeleton in Section 4 of arXiv:1607.01003, minimal nonfaces have `m + 2` vertices. -/
theorem minNonfaces_skel (N m : ℕ) :
    ((full N).skel m).minNonfaces (full N) = {σ | #σ = m + 2} := by
  classical
  ext σ
  constructor
  · intro hσ
    have hlarge : m + 2 ≤ #σ := by
      have hnot : ¬ #σ ≤ m + 1 := fun h => hσ.2.1 ⟨hσ.1, h⟩
      omega
    obtain ⟨τ, hτσ, hcard⟩ := exists_subset_card_eq hlarge
    by_cases heq : τ = σ
    · simpa [heq] using hcard
    · have hτne : τ.Nonempty := card_pos.mp (by omega)
      have hτ := hσ.2.2 τ (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩) hτne
      have hsmall := hτ.2
      omega
  · intro hcard
    change #σ = m + 2 at hcard
    have hne : σ.Nonempty := card_pos.mp (by omega)
    refine ⟨hne, fun h => ?_, ?_⟩
    · have hsmall := h.2
      omega
    · intro τ hτσ hτne
      refine ⟨hτne, ?_⟩
      have hlt := card_lt_card hτσ
      omega

end TopComb.Cx
