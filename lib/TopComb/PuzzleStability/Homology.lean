module

public import TopComb.PuzzleStability.Round
public import TopComb.PuzzleStability.Deformation
public import TopComb.HomologyInference.HomologyMaps
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Stable homology of the square configuration space

Theorem 1.3 in degree zero and the all-degree range from
Proposition 2.1, including stabilization under board enlargement.
The coefficient object is arbitrary.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory AlgebraicTopology ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- Path connectedness of points by the square-space model. -/
theorem points_connected (n : ℕ) : PathConnectedSpace (Points n) := by
  let d := n+2
  have h : 2 ≤ d := by unfold d; omega
  have hn : n ≤ d := by unfold d; omega
  have hc : n+2 ≤ d*d := Nat.le_mul_of_pos_right d (by omega)
  have hp := connected hc h h
  let e := boardEquiv hn hn
  obtain ⟨H⟩ := e.right_inv
  have hu (p : Points n) : Joined (e (e.invFun p)) p := by
    refine ⟨⟨⟨fun t => H (t,p),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.map_zero_left p,H.map_one_left p⟩⟩
  exact ⟨hp.nonempty.map e,fun p q =>
    ((hu p).symm.trans ((hp.joined (e.invFun p) (e.invFun q)).map e.continuous)).trans (hu q)⟩

universe u v

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{0} A] [Preadditive A]
    [CategoryWithHomology A] (R : A)

/-- Proposition 2.9 and the degree-zero case of Theorem 1.3. -/
theorem zero (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    IsIso (((singularHomologyFunctor A 0).obj R).map (TopCat.ofHom (inclusion n w h))) := by
  let : PathConnectedSpace (TopCat.of (Points n)) := points_connected n
  let : PathConnectedSpace (TopCat.of (Squares n w h)) := connected hn hw hh
  exact IsIso.of_isIso_fac_right
    (TauCeti.singularHomologyMap_singularHomology₀ε R (TopCat.ofHom (inclusion n w h)))

/-- The degree-zero statement with the numerical hypotheses of Theorem 1.3. -/
theorem zero_range (hw : h ≤ w) (hh : 2 ≤ h)
    (hn : max ((0+1)*(0+2)) (h*0+2) ≤ w*h-n) :
    IsIso (((singularHomologyFunctor A 0).obj R).map (TopCat.ofHom (inclusion n w h))) :=
  zero R (by omega) (hh.trans hw) hh

/-- The homology map is an isomorphism in every degree for the range of Proposition 2.1. -/
theorem stable (hw : n ≤ w) (hh : n ≤ h) (k : ℕ) :
    IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (inclusion n w h))) :=
  HomologyInference.isIso_singularHomologyMap A R k ⟨boardEquiv hw hh,rfl⟩

variable {w' h' : ℕ} (hu : w ≤ w') (hv : h ≤ h')

theorem growth (k : ℕ)
    (hx : IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (inclusion n w h))))
    (hy : IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (inclusion n w' h')))) :
    IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (enlarge n hu hv))) := by
  apply IsIso.of_isIso_fac_right (f := _) (g := _) (h := _) (show
    ((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (enlarge n hu hv)) ≫
      ((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (inclusion n w' h')) =
      ((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (inclusion n w h)) by
      rw [← Functor.map_comp]
      rfl)

theorem zero_enlarge (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    IsIso (((singularHomologyFunctor A 0).obj R).map (TopCat.ofHom (enlarge n hu hv))) :=
  growth R hu hv 0 (zero R hn hw hh)
    (zero R (hn.trans (Nat.mul_le_mul hu hv)) (hw.trans hu) (hh.trans hv))

theorem stable_enlarge (hw : n ≤ w) (hh : n ≤ h) (k : ℕ) :
    IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (enlarge n hu hv))) :=
  growth R hu hv k (stable R hw hh k) (stable R (hw.trans hu) (hh.trans hv) k)

end TopComb.PuzzleStability
