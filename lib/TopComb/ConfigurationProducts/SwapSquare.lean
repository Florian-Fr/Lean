module

public import PaperLib.Topology.Homotopy.EquivariantDescent
public import TopComb.LittleCubes.CubeEpicycles
public import TopComb.WreathSquare.Basic

/-!
# The spaces `(X × X) ×_{ℤ/2} E`

For a space `E` with an action of `ℤ/2 = {±1}` let `SwapSquare X E = (X × X) ×_{ℤ/2} E` be the
quotient of `X × X × E` by the involution `(x, y, e) ↦ (y, x, -e)`. For the sphere `E = S^k` with
the antipodal action this is `WreathSquare X k`.

A homotopy equivalence `X → Y` and a `ℤ/2`-homotopy equivalence `E → S^k` induce a homotopy
equivalence `SwapSquare X E → WreathSquare Y k` (`swapSquareEquiv`).
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.Examples TopComb.WreathSquare
open scoped ContinuousMap

namespace TopComb.ConfigurationProducts

/-- The space `X × X × E` with the action of `ℤ/2` for which `-1` exchanges the first two factors
and acts on `E`. -/
def SwapCover (X E : Type) : Type := X × X × E

namespace SwapCover

variable {X Y E : Type} [MulAction ℤˣ E]

/-- The involution `(x, y, e) ↦ (y, x, -e)`. -/
def flip (p : SwapCover X E) : SwapCover X E := (p.2.1, p.1, (-1 : ℤˣ) • p.2.2)

theorem flip_involutive : Function.Involutive (flip (X := X) (E := E)) := fun p ↦
  Prod.ext rfl (Prod.ext rfl ((mul_smul (-1 : ℤˣ) (-1) p.2.2).symm.trans (one_smul ℤˣ p.2.2)))

instance : MulAction ℤˣ (SwapCover X E) := OrbitCover.signs flip flip_involutive

theorem neg_one_smul (p : SwapCover X E) :
    (-1 : ℤˣ) • p = (p.2.1, p.1, (-1 : ℤˣ) • p.2.2) := rfl

instance [TopologicalSpace X] [TopologicalSpace E] : TopologicalSpace (SwapCover X E) :=
  inferInstanceAs (TopologicalSpace (X × X × E))

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

instance [ContinuousConstSMul ℤˣ E] : ContinuousConstSMul ℤˣ (SwapCover X E) := ⟨fun g ↦ by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact continuous_id
  · change Continuous fun p : X × X × E ↦ (p.2.1, p.1, (-1 : ℤˣ) • p.2.2)
    exact (continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).const_smul _))⟩

variable {k : ℕ}

/-- The equivariant map `(x, y, e) ↦ (g x, g y, φ e)`. -/
def toCover (g : C(X, Y)) (φ : EquivariantMap ℤˣ E (Sphere k)) :
    EquivariantMap ℤˣ (SwapCover X E) (Cover Y k) where
  toFun p := (g p.1, g p.2.1, φ p.2.2)
  continuous_toFun := by
    have h : Continuous fun p : X × X × E ↦ (g p.1, g p.2.1, φ p.2.2) :=
      (g.continuous.comp continuous_fst).prodMk ((g.continuous.comp (continuous_fst.comp
        continuous_snd)).prodMk (φ.continuous.comp (continuous_snd.comp continuous_snd)))
    exact h
  map_smul' := map_smul_of_neg_one fun p ↦ Prod.ext rfl (Prod.ext rfl
    ((φ.map_smul (-1) p.2.2).trans (TauCeti.Sphere.neg_one_smul _)))

/-- The equivariant map `(x, y, s) ↦ (g x, g y, ψ s)`. -/
def ofCover (g : C(Y, X)) (ψ : EquivariantMap ℤˣ (Sphere k) E) :
    EquivariantMap ℤˣ (Cover Y k) (SwapCover X E) where
  toFun p := (g p.1, g p.2.1, ψ p.2.2)
  continuous_toFun := by
    have h : Continuous fun p : Y × Y × Sphere k ↦ (g p.1, g p.2.1, ψ p.2.2) :=
      (g.continuous.comp continuous_fst).prodMk ((g.continuous.comp (continuous_fst.comp
        continuous_snd)).prodMk (ψ.continuous.comp (continuous_snd.comp continuous_snd)))
    exact h
  map_smul' := map_smul_of_neg_one fun p ↦ Prod.ext rfl (Prod.ext rfl
    ((congrArg ψ (TauCeti.Sphere.neg_one_smul p.2.2).symm).trans (ψ.map_smul (-1) p.2.2)))

/-- The equivariant homotopy equivalence `(x, y, e) ↦ (g x, g y, φ e)` of the double covers. -/
def coverEquiv (g : X ≃ₕ Y) (φ : EquivariantHomotopyEquiv ℤˣ E (Sphere k)) :
    EquivariantHomotopyEquiv ℤˣ (SwapCover X E) (Cover Y k) where
  toFun := toCover g.toFun φ.toFun
  invFun := ofCover g.invFun φ.invFun
  left_inv := by
    obtain ⟨H⟩ := g.left_inv
    obtain ⟨K⟩ := φ.left_inv
    refine ⟨{
      toFun := fun p ↦ (H (p.1, p.2.1), H (p.1, p.2.2.1), K (p.1, p.2.2.2))
      continuous_toFun := ?_
      map_zero_left := fun p ↦ ?_
      map_one_left := fun p ↦ ?_
      prop' := fun t ↦ ?_ }⟩
    · have h : Continuous fun p : unitInterval × (X × X × E) ↦
          (H (p.1, p.2.1), H (p.1, p.2.2.1), K (p.1, p.2.2.2)) := by fun_prop
      exact h
    · exact Prod.ext (H.apply_zero _) (Prod.ext (H.apply_zero _) (K.apply_zero _))
    · exact Prod.ext (H.apply_one _) (Prod.ext (H.apply_one _) (K.apply_one _))
    · exact map_smul_of_neg_one (X := SwapCover X E) (Y := SwapCover X E)
        (f := fun p ↦ (H (t, p.1), H (t, p.2.1), K (t, p.2.2)))
        fun p ↦ Prod.ext rfl (Prod.ext rfl (K.map_smul t (-1) p.2.2))
  right_inv := by
    obtain ⟨H⟩ := g.right_inv
    obtain ⟨K⟩ := φ.right_inv
    refine ⟨{
      toFun := fun p ↦ (H (p.1, p.2.1), H (p.1, p.2.2.1), K (p.1, p.2.2.2))
      continuous_toFun := ?_
      map_zero_left := fun p ↦ ?_
      map_one_left := fun p ↦ ?_
      prop' := fun t ↦ ?_ }⟩
    · have h : Continuous fun p : unitInterval × (Y × Y × Sphere k) ↦
          (H (p.1, p.2.1), H (p.1, p.2.2.1), K (p.1, p.2.2.2)) := by fun_prop
      exact h
    · exact Prod.ext (H.apply_zero _) (Prod.ext (H.apply_zero _) (K.apply_zero _))
    · exact Prod.ext (H.apply_one _) (Prod.ext (H.apply_one _) (K.apply_one _))
    · refine map_smul_of_neg_one (X := Cover Y k) (Y := Cover Y k)
        (f := fun p ↦ (H (t, p.1), H (t, p.2.1), K (t, p.2.2)))
        fun p ↦ Prod.ext rfl (Prod.ext rfl ?_)
      have h := K.map_smul t (-1) p.2.2
      rw [TauCeti.Sphere.neg_one_smul, TauCeti.Sphere.neg_one_smul] at h
      exact h

end SwapCover

/-- **The space `(X × X) ×_{ℤ/2} E`**, the quotient of `X × X × E` by the involution
`(x, y, e) ↦ (y, x, -e)`. -/
def SwapSquare (X E : Type) [MulAction ℤˣ E] : Type :=
  MulAction.orbitRel.Quotient ℤˣ (SwapCover X E)

namespace SwapSquare

variable {X Y E : Type} [MulAction ℤˣ E] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E]

instance : TopologicalSpace (SwapSquare X E) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient ℤˣ (SwapCover X E)))

/-- The projection `(x, y, e) ↦ [x, y, e]`. -/
def mk : C(X × X × E, SwapSquare X E) := MulAction.orbitProj ℤˣ (SwapCover X E)

theorem isOpenQuotientMap_mk [ContinuousConstSMul ℤˣ E] :
    IsOpenQuotientMap (mk (X := X) (E := E)) :=
  MulAction.isOpenQuotientMap_quotientMk (Γ := ℤˣ) (T := SwapCover X E)

theorem mk_eq_mk_iff {p q : X × X × E} :
    mk p = mk q ↔ p = q ∨ p = (q.2.1, q.1, (-1 : ℤˣ) • q.2.2) := by
  refine (MulAction.orbitProj_eq_iff (G := ℤˣ) (X := SwapCover X E)).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact .inl ((one_smul ℤˣ (show SwapCover X E from q)).symm.trans hg).symm
    · exact .inr hg.symm
  · rintro (h | h)
    · exact ⟨1, (one_smul ℤˣ (show SwapCover X E from q)).trans h.symm⟩
    · exact ⟨-1, (SwapCover.neg_one_smul (X := X) (E := E) q).trans h.symm⟩

end SwapSquare

variable {X Y E : Type} [MulAction ℤˣ E] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] {k : ℕ}

/-- **The homotopy equivalence `(X × X) ×_{ℤ/2} E → (Y × Y) ×_{ℤ/2} S^k`**,
`[x, y, e] ↦ [g x, g y, φ e]`, for a homotopy equivalence `g` and a `ℤ/2`-homotopy equivalence
`φ`. -/
def swapSquareEquiv (g : X ≃ₕ Y) (φ : EquivariantHomotopyEquiv ℤˣ E (Sphere k)) :
    SwapSquare X E ≃ₕ WreathSquare Y k :=
  (SwapCover.coverEquiv g φ).orbitHomotopyEquiv

theorem swapSquareEquiv_mk (g : X ≃ₕ Y) (φ : EquivariantHomotopyEquiv ℤˣ E (Sphere k)) (x y : X)
    (e : E) : swapSquareEquiv g φ (SwapSquare.mk (x, y, e)) = WreathSquare.mk (g x, g y, φ e) :=
  EquivariantMap.orbitMap_mk _ _

theorem swapSquareEquiv_symm_mk (g : X ≃ₕ Y) (φ : EquivariantHomotopyEquiv ℤˣ E (Sphere k))
    (x y : Y) (s : Sphere k) : (swapSquareEquiv g φ).symm (WreathSquare.mk (x, y, s)) =
      SwapSquare.mk (g.symm x, g.symm y, φ.invFun s) :=
  EquivariantMap.orbitMap_mk _ _

end TopComb.ConfigurationProducts
