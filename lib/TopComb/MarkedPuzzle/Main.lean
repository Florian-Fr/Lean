module

public import TopComb.MarkedPuzzle.Rounded
public import TopComb.PuzzleStability.Main

/-!
# Degree-zero stability with prescribed rightmost labels

The inclusion into the marked configuration space of points
induces an isomorphism in degree zero throughout the two ranges
of Theorem 4.1.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable (l : Fin m ↪ Fin n)

theorem marked_points_connected : PathConnectedSpace (MarkedPoints l) := by
  let e := forgetEquiv l
  have hp := points_connected (n-m)
  obtain ⟨H⟩ := e.left_inv
  have hu (p : MarkedPoints l) : Joined (e.invFun (e p)) p := by
    exact ⟨⟨⟨fun t => H (t,p),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.map_zero_left p,H.map_one_left p⟩⟩
  exact ⟨hp.nonempty.map e.invFun,fun p q =>
    ((hu p).symm.trans ((hp.joined (e p) (e q)).map e.invFun.continuous)).trans (hu q)⟩

open CategoryTheory AlgebraicTopology

universe u v

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{0} A] [Preadditive A]
    [CategoryWithHomology A] (R : A)

/-- Proposition 2.14 on homology, including the unmarked width-two case. -/
theorem marked_zero (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hm : m ≤ h) (he : m = 0 ∨ 3 ≤ w) :
    IsIso (((singularHomologyFunctor A 0).obj R).map (TopCat.ofHom (marked l w h))) := by
  let : PathConnectedSpace (TopCat.of (MarkedPoints l)) := marked_points_connected l
  let : PathConnectedSpace (TopCat.of (MarkedBoard l w h)) := by
    rcases he with rfl|ht
    · exact empty_connected l hn hw hh
    exact marked_connected l hn ht hh hm
  exact IsIso.of_isIso_fac_right
    (TauCeti.singularHomologyMap_singularHomology₀ε R (TopCat.ofHom (marked l w h)))

/-- The two cases of Theorem 4.1 with `k = 0` and `m = p + 1`. -/
theorem marked_zero_range
    (hs : (h ≥ w ∧ w = 0+2 ∧ w*h-n ≥ (0+1)*(0+2) ∧ m = 0) ∨
      (min (w-1) h ≥ 0+2 ∧ w*h-n ≥ max ((0+1)*(0+2)) (h*0+2) ∧ m ≤ h)) :
    IsIso (((singularHomologyFunctor A 0).obj R).map (TopCat.ofHom (marked l w h))) :=
  marked_zero l R (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Integral singular homology with the hypotheses of Proposition 2.14. -/
theorem integral_marked_zero (hd : 2 ≤ min (w-1) h) (hn : 2 ≤ w*h-n) (hm : m ≤ h) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (marked l w h))) :=
  marked_zero l (ModuleCat.of ℤ ℤ) (by omega) (by omega) (by omega) hm (.inr (by omega))

end TopComb.MarkedPuzzle
