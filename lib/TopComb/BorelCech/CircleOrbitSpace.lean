module

public import TopComb.BorelCech.OrbitSpaceComparison

/-!
# The orbit space of a circle action on a paracompact space

Let the circle act on a paracompact Hausdorff space `X` with fixed set `F`, let `A ⊆ X` be closed
and invariant, and let `M` be a module over a `ℚ`-algebra.

* `BorelCech.bijective_fromOrbits_circle_of_paracompact`: for a closed invariant `B ⊇ F` the map
  `φ^* : Ȟⁿ(X*, B*; M) → Ȟⁿ_G(X, B; M)` of the projection `EG ×_G X → X*` is bijective for all `n`
  (Bredon, *Introduction to Compact Transformation Groups*, Proposition VII.1.1, p. 371, for the
  circle).
* `BorelCech.bijective_fromOrbits_circle_union`: the case `B = A ∪ F`. With
  `TopComb.BorelCech.OrbitSpaceComparison` it gives the exact sequences (1.2) and (1.3) of Bredon,
  Chapter VII, with the maps `BorelCech.circleConnecting`, `BorelCech.circleAct`.

There is no assumption on the orbit space `X*`. **Proof.** For `x ∉ F` the isotropy group is a
finite group `μ_m`, and the fibre of `E_N ×_G X → X*` over the orbit of `x` is `E_N/μ_m`, whose
rational cohomology is that of `E_N`, so that of a point in the degrees `< N`. The theorem of
Vietoris and Begle applies (`BorelCech.bijective_fromOrbits_of_fibres`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages Pointwise

universe v

namespace TopComb.BorelCech

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [ParacompactSpace X] {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R)

/-- **The fibre over an orbit outside the fixed set**: for coefficients in a module over a
`ℚ`-algebra the fibre of `E_N ×_G X → X*` over the orbit of a point `x` with isotropy group other
than `S¹` has the cohomology of a point in the degrees `< N`. -/
theorem isBijectiveOver_toOrbitsOver_singleton {x : X} (hx : stabilizer Circle x ≠ ⊤) (N : ℕ) :
    IsBijectiveOver M (toOrbitsOver Circle (stage Circle N) X).continuous ∅ N
      {orbitMk Circle X x} := by
  have : T2Space (orbitRel.Quotient Circle X) := t2Space_orbitRel_quotient
  obtain ⟨m, hm₀, W, -, hxW, hm⟩ := exists_isOpen_stabilizer_le_circleRoots (x := x) hx
  have : NeZero m := ⟨hm₀.ne'⟩
  exact isBijectiveOver_toOrbitsOver_stage M isClosed_singleton finitistic_of_compactSpace
    (fun y hy => hm y (mem_of_eq_of_mem hy hxW)) isClosed_empty N

/-- **Proposition VII.1.1 for the circle** (Bredon, *Introduction to Compact Transformation Groups*,
p. 371): let the circle act on the paracompact Hausdorff space `X`, let `B ⊆ X` be closed and
invariant with `F ⊆ B`, and let `M` be a module over a `ℚ`-algebra. Then
`φ^* : Ȟⁿ(X*, B*; M) → Ȟⁿ_G(X, B; M)` is bijective for all `n`. -/
theorem bijective_fromOrbits_circle_of_paracompact {B : SubMulAction Circle X}
    (hB : IsClosed (B : Set X)) (hFB : fixedPoints Circle X ⊆ B) (n : ℕ) :
    Function.Bijective (fromOrbits Circle (B : Set X) M n).hom :=
  bijective_fromOrbits_of_fibres M hB n fun _ hx =>
    isBijectiveOver_toOrbitsOver_singleton M (fun h => hx (hFB fun g =>
      (h ▸ Subgroup.mem_top g : g ∈ stabilizer Circle _))) (n + 1)

variable {A : SubMulAction Circle X} (hA : IsClosed (A : Set X)) {S : Set X}
  (hS : (A : Set X) ∪ fixedPoints Circle X = S)

include hA hS in
/-- **Proposition VII.1.1 for the circle and a closed invariant subset** (Bredon, *Introduction to
Compact Transformation Groups*, p. 371): `φ^* : Ȟⁿ(X*, A* ∪ F; M) → Ȟⁿ_G(X, A ∪ F; M)` is
bijective for all `n`. -/
theorem bijective_fromOrbits_circle_union (n : ℕ) :
    Function.Bijective (fromOrbits Circle S M n).hom := by
  subst hS
  exact bijective_fromOrbits_circle_of_paracompact M (B := unionFixed A)
    (hA.union TauCeti.isClosed_fixedPoints_of_continuousConstSMul) subset_union_right n

/-- **The connecting map** `δ^* : Ȟⁿ_G(F, A ∩ F; M) → Ȟⁿ⁺¹(X*, A* ∪ F; M)` of a circle action
(Bredon, *Introduction to Compact Transformation Groups*, (1.3), p. 371): that of the triple
`(X, A ∪ F, A)`, up to excision and Proposition VII.1.1. -/
def circleConnecting (n : ℕ) :
    cohomology Circle (CechBorel.fixedSub Circle X) (Subtype.val ⁻¹' (A : Set X)) M n →ₗ[R]
      Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M (n + 1) :=
  orbitsConnecting (K := CechBorel.fixedSub Circle X) (bijective_fromOrbits_circle_union M hA hS)
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul hA hS n

/-- **The action of** `H^*(BS¹; R)` **on** `Ȟ^*(X*, A* ∪ F; M)`, given by the isomorphism of
Proposition VII.1.1 (Bredon, *Introduction to Compact Transformation Groups*, p. 371). -/
def circleAct {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology Circle R p) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M q →ₗ[R]
      Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M n :=
  orbitsAct (bijective_fromOrbits_circle_union M hA hS) h a

/-- For a finitistic orbit space `BorelCech.circleConnecting` is the map
`BorelCech.circleFixedConnecting`. -/
theorem circleConnecting_eq (hB : Finitistic (orbitRel.Quotient Circle X)) (n : ℕ) :
    circleConnecting M hA hS n = circleFixedConnecting hB hA hS M n :=
  rfl

/-- For a finitistic orbit space `BorelCech.circleAct` is the action
`BorelCech.circleOrbitAct`. -/
theorem circleAct_eq (hB : Finitistic (orbitRel.Quotient Circle X)) {p q n : ℕ} (h : p + q = n)
    (a : classifyingCohomology Circle R p) :
    circleAct M hA hS h a = circleOrbitAct hB hA hS M h a :=
  rfl

/-- **The exact sequence (1.3) for the circle** (Bredon, *Introduction to Compact Transformation
Groups*, p. 371): the sequence `0 → Ȟ⁰(X*, A* ∪ F; M) → ⋯ → Ȟⁿ(X*, A* ∪ F; M) → Ȟⁿ_G(X, A; M) →
Ȟⁿ_G(F, A ∩ F; M) → Ȟⁿ⁺¹(X*, A* ∪ F; M) → ⋯` is exact. -/
theorem exact_circle_sequence (hAS : (A : Set X) ⊆ S) :
    Function.Injective (orbitProjection (G := Circle) hAS M 0).hom ∧
      ∀ n, Function.Exact (orbitProjection (G := Circle) hAS M n).hom
          (fixedRestriction (G := Circle) (A : Set X) M n).hom ∧
        Function.Exact (fixedRestriction (G := Circle) (A : Set X) M n).hom
          (circleConnecting M hA hS n) ∧
        Function.Exact (circleConnecting M hA hS n)
          (orbitProjection (G := Circle) hAS M (n + 1)).hom :=
  have H := bijective_fromOrbits_circle_union M hA hS
  have hF : IsClosed (CechBorel.fixedSub Circle X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  ⟨injective_orbitProjection_zero_of_bijective H hAS, fun n =>
    ⟨exact_orbits₁ (K := CechBorel.fixedSub Circle X) H hF hA hS hAS n,
      exact_orbits₂ (K := CechBorel.fixedSub Circle X) H hF hA hS n,
      exact_orbits₃ (K := CechBorel.fixedSub Circle X) H hF hA hS hAS n⟩⟩

/-- **The maps of the sequence (1.3) are linear over** `H^*(BS¹; R)` (Bredon, *Introduction to
Compact Transformation Groups*, p. 371), the connecting map up to the sign `(−1)ᵖ` for classes of
degree `p`. -/
theorem circle_sequence_act (hAS : (A : Set X) ⊆ S) {p q n : ℕ} (h : p + q = n)
    (h' : p + (q + 1) = n + 1) (a : classifyingCohomology Circle R p) :
    (∀ x, (orbitProjection (G := Circle) hAS M n).hom (circleAct M hA hS h a x) =
        act h a ((orbitProjection (G := Circle) hAS M q).hom x)) ∧
      (∀ x, (fixedRestriction (G := Circle) (A : Set X) M n).hom (act h a x) =
        act h a ((fixedRestriction (G := Circle) (A : Set X) M q).hom x)) ∧
      ∀ y, circleConnecting M hA hS n (act h a y) =
        (-1 : R) ^ p • circleAct M hA hS h' a (circleConnecting M hA hS q y) :=
  ⟨orbitProjection_orbitsAct _ hAS h a, fixedRestriction_act (A : Set X) h a,
    orbitsConnecting_act (K := CechBorel.fixedSub Circle X) _ _ hA hS h h' a⟩

end TopComb.BorelCech
