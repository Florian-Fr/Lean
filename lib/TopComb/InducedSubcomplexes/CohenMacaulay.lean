module

public import TopComb.InducedSubcomplexes.Acyclicity
public import TopComb.InducedSubcomplexes.Complexes

/-!
# Induced subcomplexes of Cohen–Macaulay complexes

Let `K` be a Cohen–Macaulay complex and `A` a set of vertices such that all maximal faces of `K`
have the same number `m` of vertices in `A`. Then the subcomplex that is induced on `A` is
Cohen–Macaulay. The same holds for homotopy Cohen–Macaulay complexes. The complex may have
infinitely many vertices, and `m` is arbitrary.

* `TopComb.InducedSubcomplexes.HasUniformTrace K A m`: every face of `K` is contained in a face with
  `m` vertices in `A`, and no face has more than `m` vertices in `A`.
* `TopComb.InducedSubcomplexes.isCohenMacaulay_fullSub`,
  `TopComb.InducedSubcomplexes.isHomotopyCohenMacaulay_fullSub`: the two theorems for a complex
  whose faces have at most `N` vertices.
* `TopComb.InducedSubcomplexes.isCohenMacaulay_restrict`,
  `TopComb.InducedSubcomplexes.isHomotopyCohenMacaulay_restrict`: the same for pure complexes and
  for the complex `K.restrict A`, whose vertices are the elements of `A`.

The case of one missing color (`m = d` for pure complexes of dimension `d`) is
`TopComb.IsCohenMacaulay.deletion`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorem 11.13.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Nerve

namespace TopComb.InducedSubcomplexes

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {A : Set ι} {m : ℕ}

open scoped Classical in
variable (K A m) in
/-- Every face of `K` is contained in a face with `m` vertices in `A`, and no face has more than `m`
vertices in `A`. For complexes of finite dimension this means that every maximal face has exactly
`m` vertices in `A`. -/
def HasUniformTrace : Prop :=
  (∀ σ ∈ K, (σ.filter (· ∈ A)).card ≤ m) ∧
    ∀ σ ∈ K, ∃ ρ ∈ K, σ ⊆ ρ ∧ (ρ.filter (· ∈ A)).card = m

/-- In a pure complex of dimension `d` whose facets have `m` vertices in `A`, every face is
contained in a face with `m` vertices in `A`. -/
theorem hasUniformTrace_of_isPure {d : ℕ} (hK : K.IsPure d)
    (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = m) : HasUniformTrace K A m := by
  classical
  have key : ∀ σ ∈ K, ∃ ρ ∈ K, σ ⊆ ρ ∧ (ρ.filter (· ∈ A)).card = m := fun σ hσ => by
    obtain ⟨ρ, hρ, hsub, hc⟩ := hK.exists_coface hσ
    refine ⟨ρ, hρ, hsub, ?_⟩
    rw [← hA ρ hρ hc, ← Set.ncard_coe_finset, coe_filter, Set.inter_comm]
    rfl
  refine ⟨fun σ hσ => ?_, key⟩
  obtain ⟨ρ, -, hsub, hc⟩ := key σ hσ
  exact hc ▸ card_le_card (filter_subset_filter _ hsub)

variable [DecidableEq ι]

/-- The two inputs for the induction of links. If `σ` is a face of the induced subcomplex and `τ` a
face of its link there, then the links in `K` of `σ ∪ π`, for `π` empty or a face of `link K σ`
without vertices in `A`, have faces with at least `|τ|` vertices. -/
theorem HasUniformTrace.exists_mem_link (hA : HasUniformTrace K A m) {σ τ π : Finset ι}
    (hσA : ∀ v ∈ σ, v ∈ A) (hτ : τ ∈ link (fullSub K A) σ) (hπ : π ∈ link K σ)
    (hπA : ∀ v ∈ π, v ∉ A) : ∃ ρ ∈ link K (σ ∪ π), τ.card ≤ ρ.card := by
  classical
  rw [link_fullSub hσA] at hτ
  obtain ⟨hτne, hτσ, hτK⟩ := mem_link_nonempty.1 hτ.1
  obtain ⟨-, hπσ, hπK⟩ := mem_link_nonempty.1 hπ
  obtain ⟨ρ, hρ, hsub, hc⟩ := hA.2 _ hπK
  have h₁ : (τ ∪ σ).card ≤ m := by
    have h := hA.1 _ hτK
    rwa [filter_true_of_mem fun v hv => (mem_union.1 hv).elim (fun h => hτ.2 h) (hσA v)] at h
  rw [card_union_of_disjoint hτσ] at h₁
  have h₂ : (ρ.filter (· ∈ A) \ σ).card = m - σ.card := by
    rw [card_sdiff_of_subset, hc]
    exact fun v hv => mem_filter.2 ⟨hsub (mem_union_right _ hv), hσA v hv⟩
  have h₃ : (ρ.filter (· ∈ A) \ σ) ⊆ ρ \ (σ ∪ π) := fun v hv => by
    obtain ⟨hv, hvσ⟩ := mem_sdiff.1 hv
    obtain ⟨hv, hvA⟩ := mem_filter.1 hv
    exact mem_sdiff.2 ⟨hv, fun h => (mem_union.1 h).elim hvσ fun h => hπA v h hvA⟩
  have h₄ : τ.card ≤ (ρ \ (σ ∪ π)).card := le_trans (by omega) (h₂ ▸ card_le_card h₃)
  refine ⟨_, mem_link_nonempty.2 ⟨card_pos.1 (hτne.card_pos.trans_le h₄), sdiff_disjoint, ?_⟩, h₄⟩
  rwa [sdiff_union_of_subset (union_comm π σ ▸ hsub)]

/-- **Induced subcomplexes of Cohen–Macaulay complexes** (A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, Theorem 11.13). Let `K` be a Cohen–Macaulay complex over `R` whose
faces have at most `N` vertices, and let `A` be a set of vertices such that every maximal face has
exactly `m` vertices in `A`. Then the subcomplex that is induced on `A` is Cohen–Macaulay
over `R`. -/
theorem isCohenMacaulay_fullSub {R : Type*} [CommRing R] (h : IsCohenMacaulay R K) {N : ℕ}
    (hN : ∀ σ ∈ K, σ.card ≤ N) (hA : HasUniformTrace K A m) :
    IsCohenMacaulay R (fullSub K A) := by
  intro σ hσ τ hτ
  obtain ⟨hσK, hσA⟩ := mem_augFaces_fullSub.1 hσ
  have hτ' := hτ
  rw [link_fullSub hσA] at hτ' ⊢
  refine (isAcyclicBelow_fullSub_iff (N := N) (fun π hπ _ => ?_) fun π hπ hπA => ?_).2
    (h σ hσK τ hτ'.1)
  · obtain ⟨-, -, hπK⟩ := mem_link_nonempty.1 hπ
    exact (card_le_card subset_union_left).trans (hN _ hπK)
  · obtain ⟨ρ, hρ, hc⟩ := hA.exists_mem_link hσA hτ hπ hπA
    rw [link_link (mem_link_nonempty.1 hπ).2.1.symm]
    exact (h _ (union_mem_augFaces_of_mem_link hσK (.inr hπ)) ρ hρ).mono hc

/-- **Induced subcomplexes of homotopy Cohen–Macaulay complexes** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 11.13). Let `K` be a homotopy Cohen–Macaulay
complex whose faces have at most `N` vertices, and let `A` be a set of vertices such that every
maximal face has exactly `m` vertices in `A`. Then the subcomplex that is induced on `A` is homotopy
Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_fullSub (h : IsHomotopyCohenMacaulay K) {N : ℕ}
    (hN : ∀ σ ∈ K, σ.card ≤ N) (hA : HasUniformTrace K A m) :
    IsHomotopyCohenMacaulay (fullSub K A) := by
  intro σ hσ τ hτ
  obtain ⟨hσK, hσA⟩ := mem_augFaces_fullSub.1 hσ
  have hτ' := hτ
  rw [link_fullSub hσA] at hτ' ⊢
  refine (isConnBelow_fullSub_iff (N := N) (fun π hπ _ => ?_) (fun π hπ hπA => ?_) le_rfl).2
    (h σ hσK τ hτ'.1)
  · obtain ⟨-, -, hπK⟩ := mem_link_nonempty.1 hπ
    exact (card_le_card subset_union_left).trans (hN _ hπK)
  · obtain ⟨ρ, hρ, hc⟩ := hA.exists_mem_link hσA hτ hπ hπA
    rw [link_link (mem_link_nonempty.1 hπ).2.1.symm]
    exact (h _ (union_mem_augFaces_of_mem_link hσK (.inr hπ)) ρ hρ).mono (by omega)

/-- **Induced subcomplexes of Cohen–Macaulay complexes** (A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, Theorem 11.13). Let `K` be a pure Cohen–Macaulay complex of
dimension `d` and let `A` be a set of vertices such that every facet has exactly `m` vertices in
`A`. Then the subcomplex that is induced on `A` is Cohen–Macaulay. -/
theorem isCohenMacaulay_restrict {R : Type*} [CommRing R] (h : IsCohenMacaulay R K) {d : ℕ}
    (hK : K.IsPure d) (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = m) :
    IsCohenMacaulay R (K.restrict A) := by
  rw [← isCohenMacaulay_map_iff Subtype.val_injective, ← fullSub_eq_map_restrict]
  exact isCohenMacaulay_fullSub h (fun σ hσ => hK.card_le hσ) (hasUniformTrace_of_isPure hK hA)

/-- **Induced subcomplexes of homotopy Cohen–Macaulay complexes** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 11.13). Let `K` be a pure homotopy Cohen–Macaulay
complex of dimension `d` and let `A` be a set of vertices such that every facet has exactly `m`
vertices in `A`. Then the subcomplex that is induced on `A` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_restrict (h : IsHomotopyCohenMacaulay K) {d : ℕ}
    (hK : K.IsPure d) (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = m) :
    IsHomotopyCohenMacaulay (K.restrict A) := by
  rw [← isHomotopyCohenMacaulay_map_iff Subtype.val_injective, ← fullSub_eq_map_restrict]
  exact isHomotopyCohenMacaulay_fullSub h (fun σ hσ => hK.card_le hσ)
    (hasUniformTrace_of_isPure hK hA)

end TopComb.InducedSubcomplexes
