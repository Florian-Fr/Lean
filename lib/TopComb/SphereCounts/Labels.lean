module

public import TopComb.ShellableCount.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Counting complexes up to relabeling

The vertices of the complexes under consideration are exactly the labels
less than `N`. Their combinatorial types are the orbits under permutations
of those labels. The loss in passing to types is at most a factor of `N!`.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex

namespace TopComb.SphereCounts

variable {N : ℕ} {K L : PreAbstractSimplicialComplex ℕ}

/-- A permutation of the first `N` labels, acting trivially on larger labels. -/
def rename (e : Equiv.Perm (Fin N)) (i : ℕ) : ℕ :=
  if h : i < N then (e ⟨i,h⟩).val else i

/-- All labelings of a combinatorial type. -/
def orbit (N : ℕ) (K : PreAbstractSimplicialComplex ℕ) :=
  Set.range (fun e : Equiv.Perm (Fin N) => K.map (rename e))

/-- Number of distinct combinatorial types represented in a finite family. -/
def types (N : ℕ) (S : Set (PreAbstractSimplicialComplex ℕ)) :=
  (orbit N '' S).ncard

theorem self_mem_orbit (N : ℕ) (K : PreAbstractSimplicialComplex ℕ) : K ∈ orbit N K := by
  refine ⟨Equiv.refl _, ?_⟩
  have hid : rename (Equiv.refl (Fin N)) = id := by
    funext i
    simp [rename]
  simp only [hid, map_id]

theorem rename_trans (e f : Equiv.Perm (Fin N)) :
    rename (e.trans f) = rename f ∘ rename e := by
  funext i
  by_cases hi : i < N
  · simp [rename, hi, (e ⟨i,hi⟩).isLt]
  · simp [rename, hi]

theorem orbit_subset (h : L ∈ orbit N K) : orbit N L ⊆ orbit N K := by
  obtain ⟨e,rfl⟩ := h
  rintro _ ⟨f,rfl⟩
  exact ⟨e.trans f, by simp only [map_map, rename_trans]⟩

theorem orbit_eq_iff : orbit N K = orbit N L ↔
    ∃ e : Equiv.Perm (Fin N), K.map (rename e) = L := by
  constructor
  · intro h
    exact show L ∈ orbit N K from h.symm ▸ self_mem_orbit N L
  · rintro h
    refine Set.Subset.antisymm (orbit_subset ?_) (orbit_subset h)
    obtain ⟨e,rfl⟩ := h
    refine ⟨e.symm, ?_⟩
    simp only [map_map, ← rename_trans, Equiv.self_trans_symm]
    have hid : rename (Equiv.refl (Fin N)) = id := by funext i; simp [rename]
    rw [hid, map_id]

variable {S : Set (PreAbstractSimplicialComplex ℕ)}

theorem types_le (N : ℕ) (hs : S.Finite) : types N S ≤ S.ncard :=
  Set.ncard_image_le hs

/-- A code that determines the orbit gives an upper bound even if its value
depends on the choice of representative. -/
theorem types_le_of_code {m : ℕ} (f : PreAbstractSimplicialComplex ℕ → Fin m)
    (h : ∀ K ∈ S, ∀ L ∈ S, f K = f L → ∃ e : Equiv.Perm (Fin N), K.map (rename e) = L) :
    types N S ≤ m := by
  classical
  let g := Function.invFunOn f S
  have hsub : orbit N '' S ⊆ (orbit N ∘ g) '' Set.univ := by
    rintro _ ⟨K,hK,rfl⟩
    have hK' : f K ∈ f '' S := Set.mem_image_of_mem f hK
    exact ⟨f K, Set.mem_univ _, orbit_eq_iff.mpr
      (h _ (Function.invFunOn_mem hK') K hK (Function.invFunOn_eq hK'))⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le (Set.finite_univ)).trans
    (by simp [Set.ncard_univ]))

theorem labeled_le (N : ℕ) (hs : S.Finite) : S.ncard ≤ types N S * N.factorial := by
  classical
  let g := Function.invFunOn (orbit N) S
  let P := (orbit N '' S) ×ˢ (Set.univ : Set (Equiv.Perm (Fin N)))
  have hp : P.Finite := (hs.image _).prod Set.finite_univ
  let f : Set (PreAbstractSimplicialComplex ℕ) × Equiv.Perm (Fin N) →
      PreAbstractSimplicialComplex ℕ := fun p => (g p.1).map (rename p.2)
  have hsub : S ⊆ f '' P := by
    intro K hK
    have hh : orbit N K ∈ orbit N '' S := Set.mem_image_of_mem _ hK
    obtain ⟨e,he⟩ := orbit_eq_iff.mp (Function.invFunOn_eq hh)
    exact ⟨(orbit N K,e),⟨hh, Set.mem_univ _⟩, he⟩
  refine (Set.ncard_le_ncard hsub (hp.image _)).trans ((Set.ncard_image_le hp).trans ?_)
  simp [P, types, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm]

end TopComb.SphereCounts
