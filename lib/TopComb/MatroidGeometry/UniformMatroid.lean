module

public import TopComb.MatroidGeometry.BergmanComplex
public import TopComb.MatroidGeometry.MatroidPolytope

/-!
# Uniform matroids

The uniform matroid of rank `r` on a finite set `α` has the subsets with `r` elements as bases
(`TopComb.MatroidGeometry.uniformMatroid`). It is the basic example for the polytope and the Bergman
complex of a matroid.

* `TopComb.MatroidGeometry.matroidPolytope_uniformMatroid`: the matroid polytope is the hypersimplex
  of the vectors in the cube `[0, 1] ^ α` with coordinate sum `r`.
* `TopComb.MatroidGeometry.mem_bergmanFan_uniformMatroid`: the Bergman fan consists of the vectors
  that attain their minimum at least twice on each set with `r + 1` elements.
* `TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_uniformMatroid`: for rank `d + 2` the
  Bergman complex is homotopy equivalent to a wedge of spheres of dimension `d`.
-/

@[expose] public section

open Set Matroid
open scoped ContinuousMap

namespace TopComb.MatroidGeometry

universe u

variable {α : Type u} [Finite α] {r : ℕ} {I C S : Set α}

/-- **The uniform matroid** of rank `r` on `α`: the bases are the sets with `r` elements. -/
def uniformMatroid (α : Type u) [Finite α] (r : ℕ) (hr : r ≤ Nat.card α) : Matroid α :=
  Matroid.ofIsBaseOfFinite (E := univ) finite_univ (fun B => B.ncard = r)
    (by
      obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Set α)) (n := r)
        (by rwa [ncard_univ])
      exact ⟨B, hB⟩)
    (fun A B hA hB e he => by
      obtain ⟨f, hfB, hfA⟩ : ∃ f ∈ B, f ∉ A := by
        by_contra! h
        exact he.2 (eq_of_subset_of_ncard_le h (hA.trans hB.symm).le (toFinite A) ▸ he.1)
      exact ⟨f, ⟨hfB, hfA⟩, (ncard_exchange hfA he.1).trans hA⟩)
    fun _ _ => subset_univ _

variable {hr : r ≤ Nat.card α}

theorem uniformMatroid_ground : (uniformMatroid α r hr).E = univ := rfl

theorem isBase_uniformMatroid : (uniformMatroid α r hr).IsBase S ↔ S.ncard = r := Iff.rfl

theorem indep_uniformMatroid : (uniformMatroid α r hr).Indep I ↔ I.ncard ≤ r := by
  rw [indep_iff]
  constructor
  · rintro ⟨B, hB, h⟩
    exact (ncard_le_ncard h (toFinite B)).trans (isBase_uniformMatroid.1 hB).le
  · intro h
    obtain ⟨B, hIB, -, hB⟩ := exists_subsuperset_card_eq (subset_univ I) h (by rwa [ncard_univ])
    exact ⟨B, hB, hIB⟩

theorem isCircuit_uniformMatroid : (uniformMatroid α r hr).IsCircuit C ↔ C.ncard = r + 1 := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, indep_uniformMatroid]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    obtain ⟨e, he⟩ : C.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at h1
    have h3 := indep_uniformMatroid.1 (h2 e he)
    rw [ncard_sdiff_singleton_of_mem he] at h3
    omega
  · intro h
    refine ⟨⟨by omega, subset_univ _⟩, fun e he => indep_uniformMatroid.2 ?_⟩
    rw [ncard_sdiff_singleton_of_mem he, h, Nat.add_sub_cancel]

theorem loopless_uniformMatroid (h : 1 ≤ r) : (uniformMatroid α r hr).Loopless := by
  rw [loopless_iff_forall_isNonloop]
  intro e _
  rw [← indep_singleton, indep_uniformMatroid, ncard_singleton]
  exact h

theorem eRank_uniformMatroid : (uniformMatroid α r hr).eRank = r := by
  obtain ⟨B, hB⟩ := (uniformMatroid α r hr).exists_isBase
  rw [← hB.encard_eq_eRank, ← (toFinite B).cast_ncard_eq, isBase_uniformMatroid.1 hB]

/-- **The matroid polytope of the uniform matroid is the hypersimplex.** -/
theorem matroidPolytope_uniformMatroid {α : Type u} [Fintype α] {hr : r ≤ Nat.card α} :
    matroidPolytope (uniformMatroid α r hr) = {x | x ∈ Icc 0 1 ∧ ∑ a, x a = (r : ℝ)} := by
  refine Subset.antisymm (fun x hx => ⟨familyPolytope_subset_Icc _ hx,
    sum_eq_of_mem_familyPolytope (fun B hB => hB) hx⟩) ?_
  rintro x ⟨⟨h0, h1⟩, hsum⟩
  rw [matroidPolytope_eq]
  refine ⟨h0, by rw [hsum, eRank_uniformMatroid]; rfl, fun S => ?_⟩
  obtain ⟨I, hI⟩ := (uniformMatroid α r hr).exists_isBasis S (subset_univ S)
  have hIr : ((uniformMatroid α r hr).eRk S).toNat = I.ncard := by
    rw [← hI.encard_eq_eRk]
    rfl
  rw [hIr]
  by_cases hIS : I = S
  · rw [hIS, ← sum_indicator_one]
    exact Finset.sum_le_sum fun a _ => indicator_le_indicator (h1 a)
  · have h2 : r ≤ I.ncard := by
      by_contra! hlt
      obtain ⟨e, heS, heI⟩ := exists_of_ssubset (hI.subset.ssubset_of_ne hIS)
      refine heI (hI.mem_of_insert_indep heS (indep_uniformMatroid.2 ?_))
      rw [ncard_insert_of_notMem heI]
      omega
    refine le_trans ?_ (hsum.le.trans (Nat.cast_le.2 h2))
    exact Finset.sum_le_sum fun a _ => indicator_le_self' (fun _ _ => h0 a) a

/-- The Bergman fan of the uniform matroid of rank `r`: the minimum is attained at least twice on
every set with `r + 1` elements. -/
theorem mem_bergmanFan_uniformMatroid {w : α → ℝ} :
    w ∈ bergmanFan (uniformMatroid α r hr) ↔
      ∀ C : Set α, C.ncard = r + 1 → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ w a = w b ∧ ∀ c ∈ C, w a ≤ w c := by
  simp only [← isCircuit_uniformMatroid (hr := hr)]
  exact Iff.rfl

/-- **The Bergman complex of a uniform matroid** of rank `d + 2` is homotopy equivalent to a wedge
of spheres of dimension `d`. -/
theorem nonempty_homotopyEquiv_sphereWedge_uniformMatroid {α : Type u} [Fintype α] {d : ℕ}
    {hr : d + 2 ≤ Nat.card α} [LocallyFiniteOrder (Flats (uniformMatroid α (d + 2) hr))]
    [DecidableEq (Flats (uniformMatroid α (d + 2) hr))] :
    Nonempty (bergmanComplex (uniformMatroid α (d + 2) hr) ≃ₕ TopCat.sphereWedge.{u}
      fun _ : ULift.{u} (Fin (IncidenceAlgebra.mu ℤ
        (⊥ : Flats (uniformMatroid α (d + 2) hr)) ⊤).natAbs) => d) :=
  have := loopless_uniformMatroid (hr := hr) (by omega)
  nonempty_homotopyEquiv_sphereWedge_bergmanComplex uniformMatroid_ground
    (by rw [eRank_uniformMatroid]; rfl)

end TopComb.MatroidGeometry
