module

public import TopologicalFLM.GrassmannPresentation
public import TauCeti.Topology.Grassmannian.Projectivization

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open scoped LinearAlgebra.Projectivization
abbrev Lines (n : ℕ) := ℙ ℝ (Fin n → ℝ)

def sumFamily {k n u v} (A : C(X,RGr k n)) (B : C(X,RGr u v)) : C(X,RGr (k+u) (n+v)) :=
  ⟨fun x => finiteGrassmannian.blockSum (A x) (B x),finiteGrassmannian.continuous_blockSum.comp
    (A.continuous.prodMk B.continuous)⟩
/-- The rational Whitney sum formula in degree four and vanishing
on a trivial bundle. Families are classifying maps to finite Grassmannians. -/
structure Pontryagin where
  p (k n : ℕ) : Class (RGr k n) ℚ 4
  whitney {X : Type} [TopologicalSpace X] {k n u v} (A : C(X,RGr k n)) (B : C(X,RGr u v)) :
    pull (sumFamily A B) _ _ (p _ _) = pull A _ _ (p k n) + pull B _ _ (p u v)
  trivial {X : Type} [TopologicalSpace X] {k n} (W : RGr k n) :
    pull (ContinuousMap.const X W) _ _ (p k n) = 0

theorem Pontryagin.stable (t : Pontryagin) (k n u v) (W : RGr u v) :
    pull (includePlane k n u v W) _ _ (t.p (k+u) (n+v)) = t.p k n := by
  have h := t.whitney (ContinuousMap.id (RGr k n)) (ContinuousMap.const _ W)
  rw [t.trivial,add_zero] at h
  change pull (includePlane k n u v W) _ _ (t.p _ _) = _ at h
  simpa [pull] using h

theorem transfer_power {R : Type} [CommRing R] {p d : ℕ} (e : X ≃ₜ Y) (h : HasPower Y R p d) :
    HasPower X R p d := by
  intro l hl
  obtain ⟨x,hx⟩ := h l hl
  refine ⟨pull e.toHomotopyEquiv.toFun _ _ x,?_⟩
  rw [←power_map]
  exact pull_ne _ hx

structure BorelData extends Pontryagin where
  c (k n : ℕ) : Class (CGr k n) ℚ 2
  plucker (a b l) : a*b=l+1 → posPower (-c a (a+b)) l ≠ 0
  complexRing (a b) : Borel.Chart _ a b 2 (c a (a+b))
  realRing (a b) : Borel.Chart _ a b 4 (p (2*a) (2*a+2*b))
  projective (n) : 0 < n → HasPower (Lines n) (ZMod 2) 1 (n-1)
  duality (k n) : k ≤ n → Nonempty (RGr k n ≃ₜ RGr (n-k) n)

theorem BorelData.lines (t : BorelData) (k n) (hk : k ≤ n) (hl : k=1 ∨ n-k=1) :
    HasPower (RGr k n) (ZMod 2) 1 (k*(n-k)) := by
  have h : HasPower (RGr 1 n) (ZMod 2) 1 (n-1) :=
    transfer_power (finiteGrassmannian.projectivizationHomeomorph ℝ n).symm (t.projective n (by omega))
  rcases hl with rfl|hl
  · simpa using h
  obtain ⟨e⟩ := t.duality k n hk
  rw [hl] at e
  rw [show k*(n-k) = n-1 by rw [hl,mul_one];omega]
  exact transfer_power e h

def BorelData.toGrassmann (t : BorelData) : GrassmannInput where
  p := t.p
  c := t.c
  hyperplane a b l h := (t.complexRing a b).sign l (t.plucker a b l h)
  doubling a b := ⟨Borel.double (t.complexRing a b) (t.realRing a b)⟩
  stable := t.toPontryagin.stable
  lines := t.lines

theorem real_grassmannian_borel (t : BorelData) (k n) (hk : k ≤ n) (e : HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) :=
  real_grassmannian K t.toGrassmann k n hk e
end TopologicalFLM.Geometry
