module

public import TopComb.Cohomology.ModTwo.LocalVanishing
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Simplicial.Stars

@[expose] public section

/-!
# Cup powers of a degree-one mod-2 class and covers

The powers `Height.power a n` of `a ∈ H¹(X; F₂)`, and their vanishing when `X` is covered by `n + 1`
open sets on which `a` restricts to zero (`Height.power_zero`, by relative cup products).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/CupPowers.lean`
(general part).
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Height
open CategoryTheory Limits MonoidalCategory TauCeti
open scoped Simplicial

open TopologicalSpace
variable {X : Type} [TopologicalSpace X]
/-- The (n+1)st power under the Alexander–Whitney cup product in singular cohomology. -/
def power (a : H X 1) (n : ℕ) : ↥(H X (n+1)) := match n with
  | Nat.zero => a
  | Nat.succ n => (TopCat.of X).singularCup F (λ_ R).inv (λ_ R).hom 1 (n+1) (n+1+1) (by omega) a (power a n)

abbrev pair (U : Set X) := TopPair.ofSubset (X := TopCat.of X) U
def lifts (U : Set X) {n : ℕ} (x : H X n) := ∃ z, (pair U).singularCohomologyπ R F R n z = x

theorem lift_one (U : Set X) (a : H X 1) (h : res U a = 0) : lifts U a :=
  (ShortComplex.moduleCat_exact_iff _).mp ((pair U).singularCohomology_exact_space R F R 1) a h

/-- Relative cup products lift powers to the cohomology relative to the union. -/
theorem lift_power (a : H X 1) (n : ℕ) (U : Fin (n+1) → Opens X)
    (h : ∀ i, res (U i : Set X) a = 0) : lifts (⋃ i, (U i : Set X)) (power a n) := by
  induction n with
  | zero =>
    have e : (⋃ i, (U i : Set X)) = U 0 := by ext x; simp [Fin.exists_fin_succ]
    rw [e]; exact lift_one _ _ (h _)
  | succ n ih =>
    let A : Set X := U 0
    let B : Set X := ⋃ j : Fin (n+1), (U j.succ : Set X)
    have he : (⋃ i, (U i : Set X)) = A ∪ B := by
      ext x; simp only [B,mem_union,mem_iUnion,Fin.exists_fin_succ]; rfl
    rw [he]
    have hA : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B)) := (U 0).isOpen.preimage continuous_subtype_val
    have hB : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)) :=
      (isOpen_iUnion fun j : Fin (n+1) => (U j.succ).isOpen).preimage continuous_subtype_val
    obtain ⟨x,hx⟩ := lift_one A a (h 0)
    obtain ⟨y,hy⟩ := ih (fun i => U i.succ) (fun i => h i.succ)
    have H := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of X) F (λ_ R).inv
      (λ_ R).hom A B hA hB 1 (n+1) (n+1+1) (by omega) x y
    exact ⟨_,H.trans (congrArg₂ (fun a b => (TopCat.of X).singularCup F (λ_ R).inv (λ_ R).hom 1 (n+1) (n+1+1) (by omega) a b) hx hy)⟩

theorem power_zero (a : H X 1) (n : ℕ) (U : Fin (n+1) → Opens X) (hc : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ i, res (U i : Set X) a = 0) : power a n = 0 := by
  have he : (⋃ i, (U i : Set X)) = univ := eq_univ_of_forall (fun x => mem_iUnion.mpr (hc x))
  have hh := lift_power a n U h
  rw [he] at hh
  obtain ⟨z,hz⟩ := hh
  rw [← hz]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z

theorem persist (a : H X 1) {n m : ℕ} (hn : power a n = 0) (hl : n ≤ m) : power a m = 0 := by
  induction m,hl using Nat.le_induction with
  | base => exact hn
  | succ k _ ih => rw [power,ih,map_zero]

/-- A complex with at most one vertex has no nonzero degree-one class:
its single open star covers it and is contractible. -/
theorem two_le_card {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (a : H K.Realization 1) (h : a ≠ 0) : 2 ≤ Fintype.card V := by
  classical
  by_contra! hc
  rcases isEmpty_or_nonempty V with e|hne
  · have : IsEmpty K.Realization := ⟨fun x => isEmptyElim (Stars.covered K x).choose⟩
    have : Subsingleton (H K.Realization 1) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_isEmpty R F R (TopCat.of K.Realization) 1)
    exact h (Subsingleton.elim _ _)
  obtain ⟨i⟩ := hne
  have hall (j : V) : j = i := Fintype.card_le_one_iff.mp (by omega) j i
  have := Stars.single K i
  exact h (power_zero a 0 (fun _ => ⟨Stars.star K i,Stars.open_star K i⟩)
    (fun x => ⟨0,by obtain ⟨j,hj⟩ := Stars.covered K x; rw [hall j] at hj; exact hj⟩)
    (fun _ => res_contractible (Stars.star K i) a))

end Height

end TopComb
