module

public import TopComb.Cohomology.Powers
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.ModTwo.CupPowers

@[expose] public section

/-!
# The mod-2 cohomology of SO(n)

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/OrthogonalPresentation.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

namespace TruncatedRing
open MvPolynomial
abbrev Vars (n : ℕ) := {i : Fin n // i.val%2=1}
def lead (n : ℕ) (h : 2 ≤ n) : Vars n := ⟨⟨1,h⟩,rfl⟩
/-- The least power of two e with j*e ≥ n. -/
def expo (n : ℕ) (j : Vars n) := 2^Nat.clog 2 ((n+j.val.val-1)/j.val.val)
@[simp] theorem expo_lead (n h) : expo n (lead n h) = maxPow n := by simp [expo,lead]
abbrev P (n : ℕ) := MvPolynomial (Vars n) (ZMod 2)
def forbidden (n : ℕ) := Set.range fun j : Vars n => Finsupp.single j (expo n j)
def rel (n : ℕ) : Ideal (P n) := Ideal.span ((fun v => monomial v 1) '' forbidden n)
abbrev Trunc (n : ℕ) := P n ⧸ rel n
def gen (n : ℕ) (j : Vars n) := Ideal.Quotient.mk (rel n) (MvPolynomial.X j)

theorem gen_ne (n : ℕ) (j : Vars n) (k : ℕ) (hk : k < expo n j) : gen n j ^ k ≠ 0 := by
  intro hz
  rw [gen,←map_pow,Ideal.Quotient.eq_zero_iff_mem,X_pow_eq_monomial,rel,mem_ideal_span_monomial_image] at hz
  obtain ⟨_,⟨i,rfl⟩,he⟩ := hz (Finsupp.single j k) (by simp [support_monomial])
  have hle := he i
  by_cases h : i=j
  · subst i;simp at hle;omega
  have hp : 0 < expo n i := by unfold expo;positivity
  simp [h] at hle
  omega

open MonoidalCategory
/-- Coordinates provided by the classical truncated polynomial
presentation, restricted here to the generator in degree one. -/
structure Chart (n : ℕ) (h : 2 ≤ n) where
  coord (d : ℕ) : Height.H (SO n) d →+ Trunc n
  x : Height.H (SO n) 1
  generator : coord 1 x = gen n (lead n h)
  mul (a b d : ℕ) (e : a+b=d) (v : Height.H (SO n) a) (w : Height.H (SO n) b) :
    coord d ((TopCat.of (SO n)).singularCup Height.F (λ_ Height.R).inv (λ_ Height.R).hom a b d e v w) =
    coord a v * coord b w

theorem Chart.power {n h} (t : Chart n h) (k : ℕ) :
    t.coord (k+1) (Height.power t.x k) = gen n (lead n h)^(k+1) := by
  induction k with
  | zero => simpa [Height.power] using t.generator
  | succ k ih => rw [Height.power,t.mul,t.generator,ih,pow_succ' _ (k+1)]

theorem nonzero (p : ∀ n h,Chart n h) : OrthogonalInput := by
  intro n hn;let t := p n hn
  refine ⟨t.x,fun k hk he => ?_⟩
  have h := t.power k
  rw [he,map_zero] at h
  exact gen_ne n _ _ (by simpa) h.symm
end TruncatedRing

end TopComb.Geometry
