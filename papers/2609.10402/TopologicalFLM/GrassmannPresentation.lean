module

public import TopologicalFLM.Grassmannians
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

namespace Borel
abbrev Vars (a b : ℕ) := Fin a ⊕ Fin b
def wt {a b} : Vars a b → ℕ := Sum.elim (fun i => i.val+1) (fun j => j.val+1)
abbrev Poly (a b) := MvPolynomial (Vars a b) ℚ
def gen {a b r : ℕ} (map : Fin r → Vars a b) : ℕ → Poly a b
  | 0 => 1
  | i+1 => if h : i < r then MvPolynomial.X (map ⟨i,h⟩) else 0
def relation (a b d : ℕ) : Poly a b :=
  ∑ i ∈ Finset.range (d+1), gen Sum.inl i * gen Sum.inr (d-i)
def rel (a b : ℕ) : Ideal (Poly a b) := Ideal.span (Set.range fun d => relation a b (d+1))
abbrev RingQ (a b : ℕ) := Poly a b ⧸ rel a b
abbrev proj (a b) := Ideal.Quotient.mk (rel a b)
abbrev first (a b : ℕ) := proj a b (gen Sum.inl 1)

/-- Images of homogeneous polynomials for the grading by the index. -/
inductive Piece (a b : ℕ) : ℕ → RingQ a b → Prop
  | zero (l) : Piece a b l 0
  | scalar (t : ℚ) : Piece a b 0 (proj a b (MvPolynomial.C t))
  | var (i : Vars a b) : Piece a b (wt i) (proj a b (MvPolynomial.X i))
  | add {l x y} : Piece a b l x → Piece a b l y → Piece a b l (x+y)
  | mul {l m x y} : Piece a b l x → Piece a b m y → Piece a b (l+m) (x*y)

/-- A presentation of the graded cohomology in degrees divisible by s.
The two total classes multiply to one. The first generator corresponds to
the first Chern or Pontryagin class of the tautological bundle. -/
structure Chart (X : Type) [TopologicalSpace X] (a b s : ℕ) (c : Class X ℚ s) where
  coord (l : ℕ) : Class X ℚ (s*l) →+ RingQ a b
  inj (l) : Function.Injective (coord l)
  range_eq (l z) : (∃ x,coord l x=z) ↔ Piece a b l z
  generator : coord 1 (posPower c 0) = first a b
  mul (i j : ℕ) (x : Class X ℚ (s*i)) (y : Class X ℚ (s*j)) :
    coord (i+j) (cup (multiplication ℚ) (Nat.mul_add ..).symm x y) = coord i x * coord j y

variable {a b s t} {c : Class X ℚ s} {p : Class Y ℚ t}
variable (C : Chart X a b s c) (P : Chart Y a b t p)

theorem Chart.matches (l) (x : Class X ℚ (s*l)) : ∃ y,P.coord l y = C.coord l x :=
  (P.range_eq ..).mpr ((C.range_eq ..).mp ⟨x,rfl⟩)

def iso (l : ℕ) : Class X ℚ (s*l) ≃+ Class Y ℚ (t*l) where
  toFun x := (C.matches P l x).choose
  invFun y := (P.matches C l y).choose
  left_inv x := C.inj l ((P.matches C l _).choose_spec.trans (C.matches P l x).choose_spec)
  right_inv y := P.inj l ((C.matches P l _).choose_spec.trans (P.matches C l y).choose_spec)
  map_add' x y := P.inj l (by rw [(C.matches P l _).choose_spec,map_add,map_add,
    (C.matches P l x).choose_spec,(C.matches P l y).choose_spec])

theorem iso_coord (l) (x : Class X ℚ (s*l)) : P.coord l (iso C P l x) = C.coord l x :=
  (C.matches P l x).choose_spec
theorem iso_mul (i j) (x : Class X ℚ (s*i)) (y : Class X ℚ (s*j)) :
    iso C P (i+j) (cup (multiplication ℚ) (Nat.mul_add ..).symm x y) =
    cup (multiplication ℚ) (Nat.mul_add ..).symm (iso C P i x) (iso C P j y) := by
  apply P.inj
  rw [iso_coord,C.mul,P.mul,iso_coord,iso_coord]

theorem iso_first : iso C P 1 (posPower c 0) = posPower p 0 := by
  apply P.inj
  rw [iso_coord,C.generator,P.generator]

def double {c : Class X ℚ 2} {p : Class Y ℚ 4} (C : Chart X a b 2 c) (P : Chart Y a b 4 p) :
    Doubling X Y c p where
  phi l := iso C P (l+1)
  inj l := (iso C P (l+1)).injective
  zero l := map_zero (iso C P (l+1))
  first := iso_first C P
  step l x := by
    have hh := iso_mul C P (l+1) 1 x (posPower c 0)
    rw [iso_first] at hh
    simpa [posPower] using hh

theorem Chart.power2 {c : Class X ℚ 2} (C : Chart X a b 2 c) (v : Class X ℚ 2) (l) :
    C.coord (l+1) (posPower v l) = C.coord 1 v ^ (l+1) := by
  induction l with
  | zero => simp [posPower]
  | succ l ih =>
    rw [posPower,pow_succ,←ih]
    exact C.mul (l+1) 1 _ v

/-- The Plücker class is the negative of the tautological first Chern class. -/
theorem Chart.sign {c : Class X ℚ 2} (C : Chart X a b 2 c) (l) (h : posPower (-c) l ≠ 0) :
    posPower c l ≠ 0 := by
  intro he;apply h;apply C.inj
  have hz : (C.coord 1 c)^(l+1)=0 := by rw [←C.power2,he,map_zero]
  rw [C.power2,map_neg,map_zero]
  change (-(C.coord 1 c) : RingQ a b) ^ _ = 0
  rw [neg_pow (C.coord 1 c),hz,mul_zero]
end Borel
end TopologicalFLM.Geometry
