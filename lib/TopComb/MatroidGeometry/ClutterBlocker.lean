module

public import Mathlib.Combinatorics.Matroid.Circuit
import TopComb.MatroidGeometry.BasisCoverings

/-!
# Clutters, blockers and bases of matroids

A clutter is a family of sets such that no set of the family contains another one, and its blocker
consists of the minimal sets that meet every set of the family. The bases of a matroid form a
clutter, and the cocircuits form its blocker (`blocker_isBase`).

* `exists_mem_blocker_inter_eq_singleton`: for every set `H` of a clutter on a finite set and every
  `h ∈ H` there is a set `K` of the blocker with `H ∩ K = {h}`.
* `blocker_blocker`: the blocker of the blocker of a clutter on a finite set is the clutter.
* `exists_isBase_iff_forall_insert_sdiff_mem`: **a nonempty clutter on a finite set is the set of
  bases of a matroid if and only if `(H \ K) ∪ {k}` is in the clutter for all sets `H` of the
  clutter and `K` of the blocker with exactly one common element, and all `k ∈ K`.**

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262.
* J. Edmonds, D. R. Fulkerson, *Bottleneck extrema*, J. Combin. Theory 8 (1970), 299–306.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {E : Type*} {𝒞 : Set (Set E)} {H K : Set E} {h : E}

/-- The blocker of a family of sets: the minimal sets that meet every set of the family. -/
def blocker (𝒞 : Set (Set E)) : Set (Set E) := {K | Minimal (fun K => ∀ H ∈ 𝒞, (K ∩ H).Nonempty) K}

theorem mem_blocker : K ∈ blocker 𝒞 ↔ Minimal (fun K => ∀ H ∈ 𝒞, (K ∩ H).Nonempty) K := Iff.rfl

/-- The cocircuits of a matroid form the blocker of the set of bases. -/
theorem blocker_isBase (M : Matroid E) : blocker {B | M.IsBase B} = {C | M.IsCocircuit C} := by
  ext C
  exact isCocircuit_iff_minimal.symm

/-- For every set `H` of a clutter on a finite set and every `h ∈ H` there is a set `K` of the
blocker such that `h` is the only common element of `H` and `K` (Edmonds and Fulkerson). -/
theorem exists_mem_blocker_inter_eq_singleton [Finite E] (h𝒞 : IsAntichain (· ⊆ ·) 𝒞) (hH : H ∈ 𝒞)
    (hh : h ∈ H) : ∃ K ∈ blocker 𝒞, H ∩ K = {h} := by
  have h1 : ∀ H' ∈ 𝒞, (insert h Hᶜ ∩ H').Nonempty := fun H' hH' => by
    by_cases heq : H' = H
    · exact ⟨h, mem_insert _ _, heq ▸ hh⟩
    · obtain ⟨x, hx, hxH⟩ := not_subset.1 (h𝒞 hH' hH heq)
      exact ⟨x, .inr hxH, hx⟩
  obtain ⟨K, hKs, hK⟩ := (toFinite {K | ∀ H' ∈ 𝒞, (K ∩ H').Nonempty}).exists_le_minimal h1
  refine ⟨K, hK, ?_⟩
  have h2 : H ∩ K ⊆ {h} := fun x hx => (hKs hx.2).resolve_right fun h => h hx.1
  obtain ⟨x, hxK, hxH⟩ := hK.prop H hH
  exact h2.antisymm (singleton_subset_iff.2 (h2 ⟨hxH, hxK⟩ ▸ ⟨hxH, hxK⟩))

/-- The blocker of the blocker of a clutter on a finite set is the clutter. -/
theorem blocker_blocker [Finite E] (h𝒞 : IsAntichain (· ⊆ ·) 𝒞) : blocker (blocker 𝒞) = 𝒞 := by
  -- every set that meets all sets of the blocker contains a set of the clutter
  have h1 : ∀ {H}, (∀ K ∈ blocker 𝒞, (H ∩ K).Nonempty) → ∃ H' ∈ 𝒞, H' ⊆ H := fun {H} hH => by
    by_contra! hcon
    have h2 : ∀ H' ∈ 𝒞, (Hᶜ ∩ H').Nonempty := fun H' hH' =>
      let ⟨x, hx, hxH⟩ := not_subset.1 (hcon H' hH')
      ⟨x, hxH, hx⟩
    obtain ⟨K, hKs, hK⟩ := (toFinite {K | ∀ H' ∈ 𝒞, (K ∩ H').Nonempty}).exists_le_minimal h2
    obtain ⟨x, hxH, hxK⟩ := hH K hK
    exact hKs hxK hxH
  have h3 : ∀ H ∈ 𝒞, ∀ K ∈ blocker 𝒞, (H ∩ K).Nonempty := fun H hH K hK =>
    inter_comm K H ▸ (mem_blocker.1 hK).prop H hH
  ext H
  constructor
  · intro hH
    obtain ⟨H', hH', hs⟩ := h1 (mem_blocker.1 hH).prop
    exact hs.antisymm ((mem_blocker.1 hH).le_of_le (h3 H' hH') hs) ▸ hH'
  · refine fun hH => ⟨h3 H hH, fun H₁ hH₁ hs => ?_⟩
    obtain ⟨H', hH', hs'⟩ := h1 hH₁
    exact h𝒞.eq hH' hH (hs'.trans hs) ▸ hs'

/-- **Clutters of bases of matroids** (Proposition 2.4 of arXiv:1912.11262). A nonempty clutter `𝒞`
on a finite set is the set of bases of a matroid if and only if `(H \ K) ∪ {k}` is in `𝒞` for every
`k ∈ K`, whenever `H ∈ 𝒞` and `K` is in the blocker of `𝒞` with `H ∩ K = {h}` for some `h`. -/
theorem exists_isBase_iff_forall_insert_sdiff_mem [Finite E] (h𝒞 : IsAntichain (· ⊆ ·) 𝒞)
    (hne : 𝒞.Nonempty) :
    (∃ M : Matroid E, M.E = univ ∧ {B | M.IsBase B} = 𝒞) ↔
      ∀ H ∈ 𝒞, ∀ K ∈ blocker 𝒞, ∀ h, H ∩ K = {h} → ∀ k ∈ K, insert k (H \ K) ∈ 𝒞 := by
  constructor
  · rintro ⟨M, -, rfl⟩ H hH K hK h hHK k hk
    rw [blocker_isBase] at hK
    have hhHK : h ∈ H ∩ K := hHK ▸ mem_singleton h
    have h1 : H \ K = H \ {h} := by rw [← sdiff_self_inter, hHK]
    by_cases hkh : k = h
    · rw [hkh, h1, insert_sdiff_singleton, insert_eq_of_mem hhHK.1]
      exact hH
    have hkH : k ∉ H := fun hkH => hkh (hHK ▸ (⟨hkH, hk⟩ : k ∈ H ∩ K) : k ∈ ({h} : Set E))
    rw [h1]
    refine IsBase.exchange_isBase_of_indep hH hkH ((indep_insert_iff_exists_isCocircuit
      (IsBase.indep hH |>.sdiff _) ⟨hK.subset_ground hk, fun h => hkH h.1⟩).2 ⟨K, hK, hk, ?_⟩)
    rw [← h1, inter_sdiff_self]
  · intro hex
    refine ⟨Matroid.ofIsBaseOfFinite (E := univ) finite_univ (· ∈ 𝒞) hne
      (fun H₁ H₂ hH₁ hH₂ e he => ?_) fun _ _ => subset_univ _, rfl, rfl⟩
    obtain ⟨K, hK, hHK⟩ := exists_mem_blocker_inter_eq_singleton h𝒞 hH₁ he.1
    obtain ⟨k, hkK, hkH⟩ := (mem_blocker.1 hK).prop H₂ hH₂
    have h1 : H₁ \ K = H₁ \ {e} := by rw [← sdiff_self_inter, hHK]
    refine ⟨k, ⟨hkH, fun hk₁ => he.2 ?_⟩, h1 ▸ hex H₁ hH₁ K hK e hHK k hkK⟩
    have h2 : k ∈ ({e} : Set E) := hHK ▸ (⟨hk₁, hkK⟩ : k ∈ H₁ ∩ K)
    exact h2 ▸ hkH

end TopComb.MatroidGeometry
