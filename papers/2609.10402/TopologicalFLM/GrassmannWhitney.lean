module

public import TopologicalFLM.GrassmannTopPower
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

structure BorelData extends Pontryagin where
  c (k n : ℕ) : Class (CGr k n) ℚ 2
  complexRing (a b) : Borel.Chart _ a b 2 (c a (a+b))
  realRing (a b) : Borel.Chart _ a b 4 (p (2*a) (2*a+2*b))
  projective (n) : 0 < n → HasPower (Lines n) (ZMod 2) 1 (n-1) := real_line_powers n
  duality (k n) : k ≤ n → Nonempty (RGr k n ≃ₜ RGr (n-k) n) :=
    fun hk ↦ ⟨grassmannDuality ℝ (by omega)⟩

/-- The Plücker power follows from the complex chart. -/
theorem BorelData.plucker (t : BorelData) (a b l : ℕ) (h : a*b=l+1) :
    posPower (-t.c a (a+b)) l ≠ 0 :=
  (t.complexRing a b).plucker l h

/-- Construct the full data from rational characteristic classes and their two presentations. -/
def BorelData.ofCharts (t : Pontryagin) (c : ∀ k n, Class (CGr k n) ℚ 2)
    (complexRing : ∀ a b, Borel.Chart _ a b 2 (c a (a+b)))
    (realRing : ∀ a b, Borel.Chart _ a b 4 (t.p (2*a) (2*a+2*b))) : BorelData where
  toPontryagin := t
  c := c
  complexRing := complexRing
  realRing := realRing

set_option linter.unusedVariables false in
/-- Compatibility constructor for callers supplying a Plücker power explicitly. -/
def BorelData.ofRational (t : Pontryagin) (c : ∀ k n, Class (CGr k n) ℚ 2)
    (plucker : ∀ a b l, a*b=l+1 → posPower (-c a (a+b)) l ≠ 0)
    (complexRing : ∀ a b, Borel.Chart _ a b 2 (c a (a+b)))
    (realRing : ∀ a b, Borel.Chart _ a b 4 (t.p (2*a) (2*a+2*b))) : BorelData :=
  .ofCharts t c complexRing realRing

theorem BorelData.lines (_t : BorelData) (k n) (hk : k ≤ n) (hl : k=1 ∨ n-k=1) :
    HasPower (RGr k n) (ZMod 2) 1 (k*(n-k)) :=
  real_grassmannian_line_powers k n hk hl

def BorelData.toGrassmann (t : BorelData) : GrassmannInput where
  p := t.p
  c := t.c
  hyperplane a b l h := (t.complexRing a b).top_power l h
  doubling a b := ⟨Borel.double (t.complexRing a b) (t.realRing a b)⟩
  stable := t.toPontryagin.stable

/-- The complex vertex estimate needs only the Borel chart for this rank and corank. -/
theorem complex_grassmannian_of_chart (a b : ℕ) {c : Class (CGr a (a+b)) ℚ 2}
    (C : Borel.Chart _ a b 2 c) (e : HomotopyEquiv K.Realization (CGr a (a+b))) :
    Estimates 2 (2*(a*b)) (Fintype.card V) := by
  have : Nonempty (CGr a (a+b)) := finiteGrassmannian.nonempty_iff_le.mpr (by omega)
  exact power_bound K e (by decide) (fun l h => ⟨c, C.top_power l h⟩ : HasPower _ ℚ 2 (a*b))

/-- The real vertex estimate follows from the stable real Pontryagin class
and the real presentation in even rank and corank. -/
theorem real_grassmannian_of_chart (t : Pontryagin) (k n : ℕ) (hk : k ≤ n)
    (C : Borel.Chart _ (k/2) ((n-k)/2) 4 (t.p (2*(k/2)) (2*(k/2)+2*((n-k)/2))))
    (e : HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) :=
  real_grassmannian_of_power K k n hk (fun l hl => ⟨_, grassmann_power_of_even t.stable
    k n (k/2) ((n-k)/2) (k%2) (k%2+(n-k)%2) l (by omega) (by omega) (by omega) (C.top_power l hl)⟩) e

theorem real_grassmannian_borel (t : BorelData) (k n) (hk : k ≤ n) (e : HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) :=
  real_grassmannian_of_chart K t.toPontryagin k n hk (t.realRing _ _) e
end TopologicalFLM.Geometry
