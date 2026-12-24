module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.CompactOpen

/-!
# The geometric realization of a simplicial space

For a simplicial space `X` the geometric realization `|X|` is the quotient of the disjoint union of
the products `X_n × Δⁿ` by the relation `(X(f) x, t) ~ (x, f_* t)` for all morphisms
`f : [m] → [n]` of the simplex category, faces and degeneracies, with the quotient topology.

* `SimplicialRealization X`, `SimplicialRealization.mk`, `SimplicialRealization.sound`;
* `SimplicialRealization.continuous_iff`, `SimplicialRealization.continuous_prod_iff`: continuity
  of maps on `|X|`, and of maps on `|X| × Y` for a locally compact space `Y`;
* `SimplicialRealization.lift`, `SimplicialRealization.map`: maps out of `|X|` and functoriality.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite Topology

universe u

namespace TopComb

/-- The identifications in the geometric realization. -/
inductive RealizationRel (X : SimplicialObject TopCat.{u}) :
    (Σ n : SimplexCategory, X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) →
      (Σ n : SimplexCategory, X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) → Prop
  | mk {m n : SimplexCategory} (f : m ⟶ n) (x : X.obj (op n))
      (t : StdSimplex ℝ (Fin (m.len + 1))) :
      RealizationRel X ⟨m, X.map f.op x, t⟩ ⟨n, x, t.map f.toOrderHom⟩

/-- **The geometric realization** of a simplicial space. -/
def SimplicialRealization (X : SimplicialObject TopCat.{u}) : Type u := Quot (RealizationRel X)

namespace SimplicialRealization

variable {X Y : SimplicialObject TopCat.{u}}

instance : TopologicalSpace (SimplicialRealization X) :=
  inferInstanceAs (TopologicalSpace (Quot (RealizationRel X)))

/-- The point of `|X|` given by an `n`-simplex and a point of `Δⁿ`. -/
def mk (n : SimplexCategory) (p : X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) :
    SimplicialRealization X :=
  Quot.mk _ ⟨n, p⟩

theorem sound {m n : SimplexCategory} (f : m ⟶ n) (x : X.obj (op n))
    (t : StdSimplex ℝ (Fin (m.len + 1))) :
    mk (X := X) m (X.map f.op x, t) = mk n (x, t.map f.toOrderHom) :=
  Quot.sound (.mk f x t)

theorem ind {P : SimplicialRealization X → Prop} (h : ∀ n p, P (mk n p)) (z) : P z :=
  Quot.ind (fun p => h p.1 p.2) z

theorem isQuotientMap_mk :
    IsQuotientMap fun p : Σ n : SimplexCategory, X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1)) =>
      mk p.1 p.2 :=
  isQuotientMap_quot_mk

theorem continuous_mk (n : SimplexCategory) : Continuous (mk (X := X) n) :=
  isQuotientMap_mk.continuous.comp continuous_sigmaMk

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {g : SimplicialRealization X → Z} :
    Continuous g ↔ ∀ n, Continuous fun p => g (mk n p) := by
  rw [isQuotientMap_mk.continuous_iff, continuous_sigma_iff]
  rfl

/-- Continuity of maps on the product of `|X|` with a locally compact space. -/
theorem continuous_prod_iff {Y Z : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] {g : SimplicialRealization X × Y → Z} :
    Continuous g ↔ ∀ n, Continuous fun p : (X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) × Y =>
      g (mk n p.1, p.2) := by
  refine ⟨fun h n => h.comp (((continuous_mk n).comp continuous_fst).prodMk continuous_snd),
    fun h => isQuotientMap_mk.continuous_lift_prod_left ?_⟩
  rw [← (Homeomorph.sigmaProdDistrib (X := fun n : SimplexCategory =>
    X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) (Y := Y)).symm.comp_continuous_iff',
    continuous_sigma_iff]
  exact h

/-- A compatible family of maps on the products `X_n × Δⁿ` defines a map on `|X|`. -/
def lift {Z : Type*} (g : ∀ n : SimplexCategory, X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1)) → Z)
    (h : ∀ {m n : SimplexCategory} (f : m ⟶ n) x t,
      g m (X.map f.op x, t) = g n (x, t.map f.toOrderHom)) : SimplicialRealization X → Z :=
  Quot.lift (fun p => g p.1 p.2) (by rintro _ _ ⟨f, x, t⟩; exact h f x t)

@[simp]
theorem lift_mk {Z : Type*}
    (g : ∀ n : SimplexCategory, X.obj (op n) × StdSimplex ℝ (Fin (n.len + 1)) → Z)
    (h : ∀ {m n : SimplexCategory} (f : m ⟶ n) x t,
      g m (X.map f.op x, t) = g n (x, t.map f.toOrderHom)) (n p) : lift g h (mk n p) = g n p :=
  rfl

/-- A map of simplicial spaces induces a map of the geometric realizations. -/
def map (φ : X ⟶ Y) : C(SimplicialRealization X, SimplicialRealization Y) where
  toFun := lift (fun n p => mk n (φ.app (op n) p.1, p.2)) fun f x t => by
    rw [← sound f]
    exact congrArg (fun y => mk _ (y, t)) (ConcreteCategory.congr_hom (φ.naturality f.op) x)
  continuous_toFun := continuous_iff.2 fun n =>
    (continuous_mk n).comp (((φ.app (op n)).hom.continuous.comp continuous_fst).prodMk
      continuous_snd)

@[simp]
theorem map_mk (φ : X ⟶ Y) (n p) : map φ (mk n p) = mk n (φ.app (op n) p.1, p.2) := rfl

end SimplicialRealization

end TopComb
