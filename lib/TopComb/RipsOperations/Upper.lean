module

public import TopComb.RipsOperations.Homology
public import TopComb.RipsOperations.Lower

/-!
# Distinguishing projective space from the wedge of round spheres

Theorem D of A. M. Medina-Mardones and L. Zhou, arXiv:2503.17130.
In a given positive degree only one sphere in the iterated wedge can
contribute to the comparison object. Its reduced homology has the same
rank as that of the projective space. All comparisons are made over 𝔽₂.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {n m : ℕ}

/-- The reduced homology type of the two spaces in degree `m`. -/
def Betti (n m : ℕ) (A : ModuleCat.{0} F₂) : Prop :=
  if 0 < m ∧ m ≤ n then Nonempty (A ≅ ModuleCat.of F₂ F₂) else IsZero A

theorem Betti.equiv {A B : ModuleCat.{0} F₂} (ha : Betti n m A) (hb : Betti n m B) :
    Nonempty (A ≅ B) := by
  unfold Betti at ha hb
  split at ha <;> rename_i h
  · rw [ite_eq_left h] at hb
    obtain ⟨ea⟩ := ha
    obtain ⟨eb⟩ := hb
    exact ⟨ea ≪≫ eb.symm⟩
  · rw [ite_eq_right h] at hb
    exact ⟨ha.iso hb⟩

/-- Spherical coordinates identify the underlying topological space. -/
def Round.iso (S : Round X n) : TopCat.of X ≅ TopCat.sphere.{0} n :=
  TopCat.isoOfHomeo (S.coord.trans Homeomorph.ulift.symm)

theorem Round.zero (S : Round X n) (h : m ≠ n) :
    IsZero ((rFunctor m).obj (TopCat.of X)) :=
  (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of F₂ F₂) h).of_iso
    ((rFunctor m).mapIso S.iso)

theorem Round.one (S : Round X n) :
    Nonempty ((rFunctor n).obj (TopCat.of X) ≅ ModuleCat.of F₂ F₂) :=
  ⟨(rFunctor n).mapIso S.iso ≪≫ reducedSingularHomologyTopCatSphereIso _ n⟩

theorem Projective.betti (P : Projective X n) (m : ℕ) :
    Betti n m ((rFunctor m).obj (TopCat.of X)) := by
  let i : TopCat.of X ≅ TopCat.of (RealProjectiveSpace n) := TopCat.isoOfHomeo P.coord
  let e := (rFunctor m).mapIso i
  unfold Betti
  split
  next h =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
    let A := (rFunctor (m+1)).obj (TopCat.of (RealProjectiveSpace n))
    have he : Module.finrank F₂ A = 1 := by
      refine ((reducedSingularHomologySuccIso (ModuleCat.of F₂ F₂) m).app
        (TopCat.of (RealProjectiveSpace n))).toLinearEquiv.finrank_eq.trans ?_
      exact (RealProjectiveSpace.finrank_singularHomology_of_two_eq_zero (R := F₂)
        (N := n) (by decide) (m+1)).trans (ite_eq_left h.2)
    have := Module.finite_of_finrank_pos (show 0 < Module.finrank F₂ A by omega)
    let f := LinearEquiv.ofFinrankEq (R := F₂) A F₂ (he.trans (Module.finrank_self F₂).symm)
    exact ⟨e ≪≫ f.toModuleIso⟩
  next h =>
    apply IsZero.of_iso _ e
    cases m with
    | zero => exact isZero_reducedSingularHomologyFunctor_zero _ _
    | succ m =>
      rw [rFunctor, reducedSingularHomologyFunctor_succ]
      exact RealProjectiveSpace.isZero_singularHomology_of_lt F₂ (by omega)

theorem Bouquet.approximation (B : Bouquet n X) (m : ℕ) :
    ∃ A : ModuleCat.{0} F₂, Nonempty (Approximation (homology X m) A) ∧ Betti n m A := by
  induction B with
  | circle S =>
    refine ⟨_, ⟨(S.sampling le_rfl).approximation m⟩, ?_⟩
    unfold Betti
    split
    · have : m = 1 := by omega
      subst m
      exact S.one
    · exact S.zero (by omega)
  | @attach j X Y W _ _ _ x y B S G ih =>
    obtain ⟨A, ⟨D⟩, hA⟩ := ih
    let E := (S.sampling (by omega)).approximation m
    by_cases h : m = j+1
    · have hz : IsZero A := by
        rw [Betti, ite_eq_right (by omega)] at hA
        exact hA
      refine ⟨_, ⟨G.swap.approximation E (D.dead hz)⟩, ?_⟩
      rw [Betti, ite_eq_left (by omega), h]
      exact S.one
    · refine ⟨A, ⟨G.approximation D (E.dead (S.zero h))⟩, ?_⟩
      have he : (0 < m ∧ m ≤ j+1) ↔ (0 < m ∧ m ≤ j) := by omega
      simpa only [Betti, he] using hA

/-- Theorem D(1) of arXiv:2503.17130. The interleaving constructed here
gives the stronger uniform bound π/5 in every degree. -/
theorem homology_distance (hn : 1 ≤ n) (P : Projective X n) (B : Bouquet n Y) (m : ℕ) :
    dI (homology X m) (homology Y m) ≤ ENNReal.ofReal (π / 5) ∧
      dI (homology X m) (homology Y m) < ENNReal.ofReal (π / 4) := by
  obtain ⟨A, ⟨D⟩, hA⟩ := B.approximation m
  obtain ⟨e⟩ := (P.betti m).equiv hA
  exact ((P.sampling hn).approximation m).distance D e

/-- Theorem D. The lower bound is witnessed by the first Steenrod square
on degree one, with no restriction to finitely sampled spaces. -/
theorem separation (hn : 2 ≤ n) (P : Projective X n) (B : Bouquet n Y) :
    (∀ m, dI (homology X m) (homology Y m) < ENNReal.ofReal (π / 4)) ∧
      ENNReal.ofReal (π / 3) ≤ dI (squareImage X) (squareImage Y) :=
  ⟨fun m => (homology_distance (by omega) P B m).2, square_distance hn P B⟩

end TopComb.RipsOperations
