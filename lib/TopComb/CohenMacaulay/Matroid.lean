module

public import TopComb.CohenMacaulay.TopHomology
public import Mathlib.Combinatorics.Matroid.Loop

/-!
# The complexes of matroids are Cohen–Macaulay

Let `M` be a matroid with a finite ground set, and let `matroidComplex M` be the complex of its
independent sets.

* `TopComb.isHomotopyCohenMacaulay_matroidComplex`, `TopComb.isCohenMacaulay_matroidComplex`: **the
  complex of the independent sets of `M` is homotopy Cohen–Macaulay, hence Cohen–Macaulay over every
  ring.**
* `TopComb.matroidSphereNumber M`: the absolute value of the reduced Euler characteristic of
  `matroidComplex M`.
* `TopComb.nonempty_homotopyEquiv_sphereBouquet_matroidComplex`,
  `TopComb.finrank_reducedSingularHomology_matroidComplex`,
  `TopComb.finrank_redHom_matroidComplex`: if `M` has rank `d + 1`, the complex is homotopy
  equivalent to a wedge of `matroidSphereNumber M` spheres of dimension `d`, and this number is the
  dimension of the homology in degree `d`.
* `TopComb.matroidSphereNumber_of_eRank_eq_zero`, `TopComb.matroidSphereNumber_of_isColoop`,
  `TopComb.matroidSphereNumber_eq_delete_add_contract`: **a recursion for the number of spheres.**
  The number is `1` for a matroid of rank `0`, it is `0` if `M` has a coloop, and otherwise it is the
  sum of the numbers for `M ＼ {e}` and `M ／ {e}`, for every element `e` that is not a loop. These
  rules also determine the value `T_M(0, 1)` of the Tutte polynomial.
* `TopComb.matroidSphereNumber_pos_iff`: the number is positive if and only if `M` has no coloops.

## References

* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, 226–283.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open PreAbstractSimplicialComplex Matroid TauCeti
open scoped ContinuousMap

namespace TopComb

variable {α : Type*} {M : Matroid α} {e : α} {d : ℕ}

/-! ### The Cohen–Macaulay property -/

variable (M) in
/-- **The complex of the independent sets of a finite matroid is homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_matroidComplex [M.Finite] [DecidableEq α] :
    IsHomotopyCohenMacaulay (matroidComplex M) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (M.eRank_ne_top_iff.2 inferInstance)
  cases n with
  | zero => exact matroidComplex_eq_bot_iff.2 hn.symm ▸ isHomotopyCohenMacaulay_bot
  | succ d =>
    exact isHomotopyCohenMacaulay_of_isShellable (isShellable_matroidComplex (by simpa using hn.symm))

variable (M) in
/-- **The complex of the independent sets of a finite matroid is Cohen–Macaulay** over every ring.
-/
theorem isCohenMacaulay_matroidComplex [M.Finite] [DecidableEq α] (R : Type*) [CommRing R] :
    IsCohenMacaulay R (matroidComplex M) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (M.eRank_ne_top_iff.2 inferInstance)
  cases n with
  | zero => exact matroidComplex_eq_bot_iff.2 hn.symm ▸ isCohenMacaulay_bot
  | succ d => exact isCohenMacaulay_of_isShellable (isShellable_matroidComplex (by simpa using hn.symm))

/-! ### The number of spheres -/

variable (M) in
/-- The absolute value of the reduced Euler characteristic of the complex of the independent sets of
`M`. It is the number of spheres in the homotopy type of this complex, see
`TopComb.nonempty_homotopyEquiv_sphereBouquet_matroidComplex`. -/
noncomputable def matroidSphereNumber : ℕ := (matroidComplex M).reducedEulerChar.natAbs

theorem matroidComplex_ne_bot (hd : M.eRank = d + 1) : matroidComplex M ≠ ⊥ := fun h => by
  rw [matroidComplex_eq_bot_iff, hd] at h
  exact absurd h (by simp)

/-- **The homotopy type of the complex of the independent sets of a finite matroid** of rank
`d + 1`: it is a wedge of `matroidSphereNumber M` spheres of dimension `d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_matroidComplex [M.Finite] (hd : M.eRank = d + 1) :
    Nonempty (Nerve.Poly (matroidComplex M) ≃ₕ TopCat.sphereBouquet (matroidSphereNumber M) d) :=
  (nonempty_homotopyEquiv_sphereBouquet_of_isShellable (isShellable_matroidComplex hd)
    (matroidComplex_ne_bot hd)).2

/-- **The reduced singular homology of the complex of the independent sets** of a finite matroid of
rank `d + 1`: it has dimension `matroidSphereNumber M` in degree `d` and vanishes in all other
degrees. -/
theorem finrank_reducedSingularHomology_matroidComplex (k : Type) [Field k] {α : Type}
    {M : Matroid α} [M.Finite] (hd : M.eRank = d + 1) (q : ℕ) :
    Module.finrank k ((reducedSingularHomologyFunctor (ModuleCat.of k k) q).obj
      (TopCat.of (Nerve.Poly (matroidComplex M)))) = if q = d then matroidSphereNumber M else 0 :=
  finrank_reducedSingularHomology_of_isShellable k (isShellable_matroidComplex hd)
    (matroidComplex_ne_bot hd) q

/-- The dimension of the simplicial homology of the complex of the independent sets of a finite
matroid of rank `d + 1` in the top degree `d`. -/
theorem finrank_redHom_matroidComplex [LinearOrder α] {k : Type*} [Field k] [M.Finite]
    (hd : M.eRank = d + 1) :
    Module.finrank k (SetChain.RedHom k (augFaces (matroidComplex M)) d) =
      matroidSphereNumber M := by
  have h₁ := (isCohenMacaulay_matroidComplex M k).finrank_redHom finite_matroidComplex
    (matroidComplex_ne_bot hd) (isPure_matroidComplex hd)
  rw [← natAbs_reducedEulerChar_of_isShellable (isShellable_matroidComplex hd)
    (matroidComplex_ne_bot hd)] at h₁
  exact_mod_cast h₁

/-! ### The recursion -/

/-- The number of spheres and the reduced Euler characteristic differ by the sign `(-1) ^ (r + 1)`,
where `r` is the rank. -/
theorem coe_matroidSphereNumber [M.Finite] {r : ℕ} (hr : M.eRank = r) :
    (matroidSphereNumber M : ℤ) = (-1) ^ (r + 1) * (matroidComplex M).reducedEulerChar := by
  cases r with
  | zero => simp [matroidSphereNumber, matroidComplex_eq_bot_iff.2 hr]
  | succ d =>
    have hd : M.eRank = d + 1 := by simpa using hr
    rw [matroidSphereNumber, natAbs_reducedEulerChar_of_isShellable (isShellable_matroidComplex hd)
      (matroidComplex_ne_bot hd)]
    ring

/-- For a matroid of rank `0` the number is `1`. -/
theorem matroidSphereNumber_of_eRank_eq_zero (h : M.eRank = 0) : matroidSphereNumber M = 1 := by
  simp [matroidSphereNumber, matroidComplex_eq_bot_iff.2 h]

/-- If `M` has a coloop, the complex of the independent sets is a cone, and there are no spheres. -/
theorem matroidSphereNumber_of_isColoop [M.Finite] (he : M.IsColoop e) :
    matroidSphereNumber M = 0 := by
  classical
  have hcone : IsCone (matroidComplex M) e :=
    ⟨singleton_mem_matroidComplex.2 he.isNonloop, fun σ hσ => ⟨Finset.insert_nonempty e σ, by
      rw [Finset.coe_insert]
      exact he.insert_indep_of_indep hσ.2⟩⟩
  rw [matroidSphereNumber, hcone.reducedEulerChar_eq_zero finite_matroidComplex, Int.natAbs_zero]

/-- The deletion of an element that is not a coloop does not change the rank. -/
theorem eRank_deleteElem_of_not_isColoop (he : ¬ M.IsColoop e) : (M ＼ {e}).eRank = M.eRank := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB⟩ := (M ＼ {e}).exists_isBase
    rw [← hB.encard_eq_eRank]
    exact (deleteElem_indep_iff.1 hB.indep).1.encard_le_eRank
  · rw [isColoop_iff_forall_mem_isBase] at he
    push Not at he
    obtain ⟨B, hB, heB⟩ := he
    rw [← hB.encard_eq_eRank]
    exact (deleteElem_indep_iff.2 ⟨hB.indep, heB⟩).encard_le_eRank

/-- The contraction of an element that is not a loop decreases the rank by one. -/
theorem eRank_contractElem_add_one (he : M.IsNonloop e) : (M ／ {e}).eRank + 1 = M.eRank := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB⟩ := (M ／ {e}).exists_isBase
    obtain ⟨heB, hi⟩ := he.contractElem_indep_iff.1 hB.indep
    rw [← hB.encard_eq_eRank, ← Set.encard_insert_of_notMem heB]
    exact hi.encard_le_eRank
  · obtain ⟨B, hB, heB⟩ := he.exists_mem_isBase
    rw [← hB.encard_eq_eRank, ← Set.encard_sdiff_singleton_add_one heB]
    refine add_le_add_left (he.contractElem_indep_iff.2 ⟨by simp, ?_⟩).encard_le_eRank 1
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem heB]
    exact hB.indep

/-- **Deletion and contraction.** If `e` is neither a loop nor a coloop, the number of spheres for
`M` is the sum of the numbers for `M ＼ {e}` and `M ／ {e}`. -/
theorem matroidSphereNumber_eq_delete_add_contract [M.Finite] (he : M.IsNonloop e)
    (he' : ¬ M.IsColoop e) : matroidSphereNumber M =
      matroidSphereNumber (M ＼ {e}) + matroidSphereNumber (M ／ {e}) := by
  classical
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ((M ／ {e}).eRank_ne_top_iff.2 inferInstance)
  have hM : M.eRank = (r + 1 : ℕ) := by rw [← eRank_contractElem_add_one he, ← hr]; rfl
  have h := reducedEulerChar_eq_deletion_sub_link e (finite_matroidComplex (M := M))
    (singleton_mem_matroidComplex.2 he)
  rw [deletion_matroidComplex, link_matroidComplex he] at h
  zify
  rw [coe_matroidSphereNumber hM,
    coe_matroidSphereNumber ((eRank_deleteElem_of_not_isColoop he').trans hM),
    coe_matroidSphereNumber hr.symm, h]
  ring

/-- There are spheres if and only if the matroid has no coloops. -/
theorem matroidSphereNumber_pos_iff [hM : M.Finite] :
    0 < matroidSphereNumber M ↔ ∀ e, ¬ M.IsColoop e := by
  refine ⟨fun h e he => h.ne' (matroidSphereNumber_of_isColoop he), fun h => ?_⟩
  generalize hn : M.E.ncard = n
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hne : ∃ e, M.IsNonloop e
    · obtain ⟨e, he⟩ := hne
      rw [matroidSphereNumber_eq_delete_add_contract he (h e)]
      refine Nat.add_pos_right _ (ih _ ?_ (fun f hf => ?_) rfl)
      · exact hn ▸ Set.ncard_sdiff_singleton_lt_of_mem he.mem_ground M.ground_finite
      · exact h f (contract_isColoop_iff.1 hf).1
    · have h₀ : matroidComplex M = ⊥ := by
        refine eq_bot_iff.2 fun σ hσ => ?_
        obtain ⟨e, he⟩ := hσ.1
        exact (hne ⟨e, hσ.2.isNonloop_of_mem (Finset.mem_coe.2 he)⟩).elim
      rw [matroidSphereNumber_of_eRank_eq_zero (matroidComplex_eq_bot_iff.1 h₀)]
      exact Nat.one_pos

end TopComb
