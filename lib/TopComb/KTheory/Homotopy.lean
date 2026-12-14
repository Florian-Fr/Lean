module

public import TopComb.KTheory.Projection
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

/-!
# Homotopy of families of projections

Homotopy of continuous families of projections (`TopComb.KTheory.Proj.Homotopic`) is an
equivalence relation, compatible with pullback along continuous maps, and homotopic maps pull a
family of projections back to homotopic families.

* `TopComb.KTheory.Proj.Homotopic.refl`, `.symm`, `.trans`, `.equivalence`;
* `TopComb.KTheory.Proj.Homotopic.comp`: pullback of a homotopy;
* `TopComb.KTheory.Proj.homotopic_comp_of_homotopic`: pullbacks along homotopic maps are
  homotopic.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

namespace Proj

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

/-- The slice `x ↦ H (t, x)` of a family of projections on `[0, 1] × X`. -/
def slice (H : Proj (unitInterval × X) N) (t : unitInterval) : Proj X N :=
  H.comp ⟨fun x => (t, x), by fun_prop⟩

@[simp]
theorem slice_apply (H : Proj (unitInterval × X) N) (t : unitInterval) (x : X) :
    H.slice t x = H (t, x) := rfl

/-- The homotopy of continuous maps underlying a homotopy of families of projections. -/
def Homotopic.toHomotopy {P Q : Proj X N} {H : Proj (unitInterval × X) N}
    (h0 : ∀ x, H (0, x) = P x) (h1 : ∀ x, H (1, x) = Q x) :
    ContinuousMap.Homotopy P.toFun Q.toFun where
  toFun := H.toFun
  continuous_toFun := H.toFun.continuous
  map_zero_left := h0
  map_one_left := h1

/-- A homotopy of continuous maps all of whose values are projections is a homotopy of families
of projections. -/
theorem homotopic_of_homotopy {P Q : Proj X N} (F : ContinuousMap.Homotopy P.toFun Q.toFun)
    (hF : ∀ y, F y * F y = F y ∧ (F y)ᴴ = F y) : P.Homotopic Q :=
  ⟨⟨F.toContinuousMap, fun y => (hF y).1, fun y => (hF y).2⟩, fun x => F.apply_zero x,
    fun x => F.apply_one x⟩

theorem Homotopic.refl (P : Proj X N) : P.Homotopic P :=
  homotopic_of_homotopy (ContinuousMap.Homotopy.refl P.toFun) fun y =>
    ⟨P.mul_self y.2, P.conjTranspose_eq y.2⟩

theorem Homotopic.symm {P Q : Proj X N} (h : P.Homotopic Q) : Q.Homotopic P := by
  obtain ⟨H, h0, h1⟩ := h
  exact homotopic_of_homotopy (Homotopic.toHomotopy h0 h1).symm fun y =>
    ⟨H.mul_self _, H.conjTranspose_eq _⟩

theorem Homotopic.trans {P Q R : Proj X N} (h : P.Homotopic Q) (h' : Q.Homotopic R) :
    P.Homotopic R := by
  obtain ⟨H, h0, h1⟩ := h
  obtain ⟨H', h0', h1'⟩ := h'
  refine homotopic_of_homotopy ((Homotopic.toHomotopy h0 h1).trans
    (Homotopic.toHomotopy h0' h1')) fun y => ?_
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact ⟨H.mul_self _, H.conjTranspose_eq _⟩
  · exact ⟨H'.mul_self _, H'.conjTranspose_eq _⟩

theorem Homotopic.equivalence (X : Type*) [TopologicalSpace X] (N : ℕ) :
    Equivalence (@Homotopic X _ N) :=
  ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

/-- Pullback along a continuous map preserves homotopy. -/
theorem Homotopic.comp {Y : Type*} [TopologicalSpace Y] {P Q : Proj X N} (h : P.Homotopic Q)
    (f : C(Y, X)) : (P.comp f).Homotopic (Q.comp f) := by
  obtain ⟨H, h0, h1⟩ := h
  exact ⟨H.comp ⟨fun y => (y.1, f y.2), by fun_prop⟩, fun y => h0 (f y), fun y => h1 (f y)⟩

/-- Pullbacks of a family of projections along homotopic maps are homotopic. -/
theorem homotopic_comp_of_homotopic {Y : Type*} [TopologicalSpace Y] (P : Proj X N)
    {f g : C(Y, X)} (h : f.Homotopic g) : (P.comp f).Homotopic (P.comp g) := by
  obtain ⟨F⟩ := h
  exact ⟨P.comp F.toContinuousMap, fun y => by simp, fun y => by simp⟩

end Proj

end TopComb.KTheory
