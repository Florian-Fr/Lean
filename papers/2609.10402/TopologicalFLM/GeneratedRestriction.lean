module

public import TopologicalFLM.GradedParts

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Postnikov CategoryTheory MonoidalCategory TauCeti Topology
attribute [local instance 1500] ModuleCat.instLinear
variable {F X Y Z : Type} [Field F] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {V : Type} (K : AbstractSimplicialComplex V)

/-- Singular cohomology as a graded table. We allow any distinguished
degree-zero class, in particular the constant class 1. -/
def coho (u : HF F X 0) : Table F where
  M := HF F X
  one := u
  mul d a b := if h : a+b=d then
    (TopCat.of X).singularCup F (λ_ (RF F)).inv (λ_ (RF F)).hom a b d h else 0

def morph (g : C(X,Y)) (u : HF F Y 0) (v : HF F X 0) (h : restrict g F 0 u = v) :
    (coho u).Hom (coho v) where
  f := restrict g F
  unit := h
  mul d a b x y := by
    change restrict g F d ((coho u).mul d a b x y) = (coho v).mul d a b (restrict g F a x) (restrict g F b y)
    by_cases e : a+b=d
    · simp only [coho,dite_eq_left e];exact prod_map g e x y
    simp only [coho,dite_eq_right e]
    exact map_zero (restrict g F d)

variable [Fintype V] (u : HF F K.Realization 0)
theorem truncation (r : ℕ) (hn : 2 ≤ Fintype.card V) :
    (coho u).Truncates r (dimension r (Fintype.card V)) := by
  obtain ⟨Z,j,_,_,hj⟩ := cohomology_surj K (r := r) hn
  obtain ⟨v,hv⟩ := hj F _ _ 0 (Nat.zero_le _) u
  let t := morph j v u hv
  intro d hd x hx
  obtain ⟨a,_,ha⟩ := t.lift (fun q hq => hj F _ _ _ hq) hx
  have : Subsingleton ((coho v).M d) := field_vanishes Z hd
  rw [← ha,Subsingleton.elim a 0,map_zero]

def skeletalMap (D : ℕ) := morph (inclusion K (D+1)) u (restrict (inclusion K (D+1)) F 0 u) rfl
theorem ring_reduction (r L : ℕ) (hn : 2 ≤ Fintype.card V) (hl : Fintype.card V ≤ L) (k d : ℕ) :
    Function.Bijective ((skeletalMap K u (depth (coeff r) L)).induced r k d) := by
  obtain ⟨h,hr⟩ := enough r _ _ hn hl
  exact Table.Hom.iso _ (fun d hd => truncation K u r hn d (lt_of_le_of_lt h hd)) hr (fun d hd => restriction K _ _ hd)

theorem Table.Hom.nonvanishing {A B : Table F} (t : A.Hom B) {r k} (h : ∀ d,Function.Bijective (t.induced r k d)) :
    A.Nonvanishing r k ↔ B.Nonvanishing r k := by
  constructor
  · rintro ⟨d,hd,x,hx,he⟩
    refine ⟨d,hd,t.f d x,t.map hx,fun he' => ?_⟩
    have h' : t.induced r k d ⟨x,hx⟩ = t.induced r k d 0 := by rw [map_zero];exact Subtype.ext he'
    exact he (congrArg Subtype.val ((h _).1 h'))
  rintro ⟨d,hd,y,hy,he⟩
  obtain ⟨x,hx⟩ := (h d).2 ⟨y,hy⟩
  have eq : t.f d x.val = y := congrArg Subtype.val hx
  exact ⟨d,hd,x.val,x.2,fun e => he (by rw [←eq,e,map_zero])⟩
end TopologicalFLM.Algorithms
