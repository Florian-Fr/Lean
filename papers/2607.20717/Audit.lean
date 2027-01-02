import SqueezedShellings.Definitions
import SqueezedShellings.CyclicPolytopes
import SqueezedShellings.Shellings
import SqueezedShellings.Ridges
import SqueezedShellings.SqueezedSpheres
import SqueezedShellings.RelativeSpheres
import SqueezedShellings.Links
import SqueezedShellings.Translations
import SqueezedShellings.BallOrder
import SqueezedShellings.Tower
import SqueezedShellings.RestrictionFaces
import SqueezedShellings.RelativeBalls

/-! # Statements and axioms for arXiv:2607.20717

The definitions in the statements, the statement of every formalized result, and a guard on the
axioms of each. At the end, the recursive definitions are restated by their equations, and the
hypotheses of Theorems 3.12 and 4.10 are verified for examples. -/

/--
info: def PreAbstractSimplicialComplex.IsPure.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (n : ℕ) =>
  ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = n + 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsPure

/--
info: 'PreAbstractSimplicialComplex.IsPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsPure

/--
info: def PreAbstractSimplicialComplex.ofFacets.{u_1} : {ι : Type u_1} →
  {m : ℕ} → (Fin m → Finset ι) → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} {m : ℕ} (F : Fin m → Finset ι) =>
  { faces := {σ : Finset ι | σ.Nonempty ∧ ∃ (j : Fin m), σ ⊆ F j}, isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.ofFacets

/--
info: 'PreAbstractSimplicialComplex.ofFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.ofFacets

/--
info: def PreAbstractSimplicialComplex.ofFacetFinset.{u_1} : {ι : Type u_1} →
  Finset (Finset ι) → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} (F : Finset (Finset ι)) =>
  { faces := {ρ : Finset ι | ρ.Nonempty ∧ ∃ φ ∈ F, ρ ⊆ φ}, isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.ofFacetFinset

/--
info: 'PreAbstractSimplicialComplex.ofFacetFinset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.ofFacetFinset

/--
info: def PreAbstractSimplicialComplex.IsShellingOrder.{u_1} : {ι : Type u_1} → ℕ → {m : ℕ} →
    (Fin m → Finset ι) → Prop :=
fun {ι : Type u_1} (d : ℕ) {m : ℕ} (F : Fin m → Finset ι) =>
  (∀ (j : Fin m), (F j).card = d + 1) ∧
    ∀ ⦃i j : Fin m⦄,
      i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧ ↑(F i) ∩ ↑(F j) ⊆ ↑(F k) ∩ ↑(F j) ∧ ↑(F k) ∩ ↑(F
    j) = ↑(F j) \ {x}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsShellingOrder

/--
info: 'PreAbstractSimplicialComplex.IsShellingOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsShellingOrder

/--
info: def PreAbstractSimplicialComplex.IsShellable.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  ∃ (m : ℕ) (F : Fin m → Finset ι),
    PreAbstractSimplicialComplex.IsShellingOrder d F ∧ K = PreAbstractSimplicialComplex.ofFacets F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsShellable

/--
info: 'PreAbstractSimplicialComplex.IsShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsShellable

/--
info: def PreAbstractSimplicialComplex.restrictionSet.{u_1} : {ι : Type u_1} →
  {m : ℕ} → (Fin m → Finset ι) → Fin m → Finset ι :=
fun {ι : Type u_1} {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) => {x ∈ F j | ∃ i < j, ↑(F j) \ {x}
    ⊆ ↑(F i)}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.restrictionSet

/--
info: 'PreAbstractSimplicialComplex.restrictionSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.restrictionSet

/--
info: def PreAbstractSimplicialComplex.IsRidge.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) => ρ ∈ K ∧ ρ.card
    = d
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsRidge

/--
info: 'PreAbstractSimplicialComplex.IsRidge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsRidge

/--
info: def PreAbstractSimplicialComplex.incidentFacets.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Set (Finset ι) :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) =>
  {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ ∧ σ.card = d + 1}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.incidentFacets

/--
info: 'PreAbstractSimplicialComplex.incidentFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.incidentFacets

/--
info: def PreAbstractSimplicialComplex.IsBoundaryRidge.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) =>
  K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsBoundaryRidge

/--
info: 'PreAbstractSimplicialComplex.IsBoundaryRidge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsBoundaryRidge

/--
info: def PreAbstractSimplicialComplex.pseudomanifoldBoundary.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  { faces := {τ : Finset ι | τ.Nonempty ∧ ∃ (ρ : Finset ι), K.IsBoundaryRidge d ρ ∧ τ ⊆ ρ},
    isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.pseudomanifoldBoundary

/--
info: 'PreAbstractSimplicialComplex.pseudomanifoldBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.pseudomanifoldBoundary

/--
info: def PreAbstractSimplicialComplex.faceCount.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → ℕ :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (k : ℕ) => {σ : Finset ι | σ ∈ K ∧ σ.card
    = k + 1}.ncard
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.faceCount

/--
info: 'PreAbstractSimplicialComplex.faceCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.faceCount

/--
info: def PreAbstractSimplicialComplex.augFaceCount.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → ℕ :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (x : ℕ) =>
  match x with
  | 0 => 1
  | i.succ => K.faceCount i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.augFaceCount

/--
info: 'PreAbstractSimplicialComplex.augFaceCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.augFaceCount

/--
info: def PreAbstractSimplicialComplex.hPolynomial.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Polynomial ℤ :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  ∑ i ∈ Finset.range (d + 1), Polynomial.C ↑(K.augFaceCount i) * Polynomial.X ^ i * (1 -
    Polynomial.X) ^ (d - i)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.hPolynomial

/--
info: 'PreAbstractSimplicialComplex.hPolynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.hPolynomial

/--
info: def PreAbstractSimplicialComplex.hNumber.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → ℕ → ℤ :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d k : ℕ) => (K.hPolynomial d).coeff k
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.hNumber

/--
info: 'PreAbstractSimplicialComplex.hNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.hNumber

/--
info: def TopComb.poly.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) → PreAbstractSimplicialComplex ι → Set K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) =>
  {y : K.Realization | (↑y).support ∈ P}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.poly

/--
info: 'TopComb.poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poly

/--
info: @[reducible] def TopComb.Nerve.Poly.{u_1} : {ι : Type u_1} → PreAbstractSimplicialComplex ι
    → Type u_1 :=
fun {ι : Type u_1} (P : PreAbstractSimplicialComplex ι) => ↑(TopComb.poly ⊤ P)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Nerve.Poly

/--
info: 'TopComb.Nerve.Poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Poly

/--
info: def SqueezedShellings.IsSimplicialBall.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.IsPure d ∧ Nonempty (TopComb.Nerve.Poly K ≃ₜ ↑(Metric.closedBall 0 1))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.IsSimplicialBall

/--
info: 'SqueezedShellings.IsSimplicialBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.IsSimplicialBall

/--
info: def SqueezedShellings.IsSimplicialSphere.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.IsPure d ∧ Nonempty (TopComb.Nerve.Poly K ≃ₜ ↑(Metric.sphere 0 1))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.IsSimplicialSphere

/--
info: 'SqueezedShellings.IsSimplicialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.IsSimplicialSphere

/--
info: def SqueezedShellings.facetsOf.{u_1} : {ι : Type u_1} → PreAbstractSimplicialComplex ι →
    Set (Finset ι) :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) => {σ : Finset ι | Maximal (fun (x :
    Finset ι) => x ∈ K) σ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.facetsOf

/--
info: 'SqueezedShellings.facetsOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.facetsOf

/--
info: def SqueezedShellings.IsShellingOf.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → {m : ℕ} → (Fin m → Finset ι) → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) {m : ℕ} (F : Fin m → Finset ι) =>
  PreAbstractSimplicialComplex.IsShellingOrder d F ∧ K = PreAbstractSimplicialComplex.ofFacets F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.IsShellingOf

/--
info: 'SqueezedShellings.IsShellingOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.IsShellingOf

/--
info: def SqueezedShellings.IsIncreasingList.{u_1} : {α : Type u_1} → Set α → (α → α → Prop) → {m
    : ℕ} → (Fin m → α) → Prop :=
fun {α : Type u_1} (S : Set α) (r : α → α → Prop) {m : ℕ} (e : Fin m → α) =>
  Set.range e = S ∧ ∀ (i j : Fin m), i < j → r (e i) (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.IsIncreasingList

/--
info: 'SqueezedShellings.IsIncreasingList' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.IsIncreasingList

/--
info: def TopComb.Squeezed.IsSpaced : {t : ℕ} → (Fin t → ℕ) → Prop :=
fun {t : ℕ} (a : Fin t → ℕ) => ∀ (i j : Fin t), i < j → a i + 1 < a j
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.IsSpaced

/--
info: 'TopComb.Squeezed.IsSpaced' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsSpaced

/--
info: structure TopComb.Squeezed.IsAdmissible {t : ℕ} (a : Fin t → ℕ) : Prop
number of parameters: 2
fields:
  TopComb.Squeezed.IsAdmissible.isSpaced : TopComb.Squeezed.IsSpaced a
  TopComb.Squeezed.IsAdmissible.one_le : ∀ (i : Fin t), 1 ≤ a i
constructor:
  TopComb.Squeezed.IsAdmissible.mk {t : ℕ} {a : Fin t → ℕ} (isSpaced : TopComb.Squeezed.IsSpaced
    a)
    (one_le : ∀ (i : Fin t), 1 ≤ a i) : TopComb.Squeezed.IsAdmissible a
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.IsAdmissible

/--
info: 'TopComb.Squeezed.IsAdmissible' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsAdmissible

/--
info: def TopComb.Squeezed.vertex : {t : ℕ} → (Fin t → ℕ) → Fin t × Bool → ℕ :=
fun {t : ℕ} (a : Fin t → ℕ) (p : Fin t × Bool) => a p.1 + if p.2 = true then 1 else 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.vertex

/--
info: 'TopComb.Squeezed.vertex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.vertex

/--
info: def TopComb.Squeezed.facet : {t : ℕ} → (Fin t → ℕ) → Finset ℕ :=
fun {t : ℕ} (a : Fin t → ℕ) => Finset.image (TopComb.Squeezed.vertex a) Finset.univ
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.facet

/--
info: 'TopComb.Squeezed.facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.facet

/--
info: def TopComb.Squeezed.RevLex.{u_1} : {t : ℕ} → {α : Type u_1} → [LT α] → (Fin t → α) → (Fin
    t → α) → Prop :=
fun {t : ℕ} {α : Type u_1} [LT α] (b a : Fin t → α) => ∃ (p : Fin t), b p < a p ∧ ∀ (q : Fin t),
    p < q → b q = a q
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.RevLex

/--
info: 'TopComb.Squeezed.RevLex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.RevLex

/--
info: structure TopComb.Squeezed.IsLinearExtension {t : ℕ} (S : Finset (Fin t → ℕ)) (r : (Fin t →
    ℕ) → (Fin t → ℕ) → Prop) :
  Prop
number of parameters: 3
fields:
  TopComb.Squeezed.IsLinearExtension.irrefl : ∀ a ∈ S, ¬r a a
  TopComb.Squeezed.IsLinearExtension.trans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c
  TopComb.Squeezed.IsLinearExtension.total : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a
  TopComb.Squeezed.IsLinearExtension.of_lt : ∀ a ∈ S, ∀ b ∈ S, a < b → r a b
constructor:
  TopComb.Squeezed.IsLinearExtension.mk {t : ℕ} {S : Finset (Fin t → ℕ)} {r : (Fin t → ℕ) → (Fin
    t → ℕ) → Prop}
    (irrefl : ∀ a ∈ S, ¬r a a) (trans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (total : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) (of_lt : ∀ a ∈ S, ∀ b ∈ S, a < b → r a b) :
    TopComb.Squeezed.IsLinearExtension S r
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.IsLinearExtension

/--
info: 'TopComb.Squeezed.IsLinearExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsLinearExtension

/--
info: def SqueezedShellings.family : ℕ → (t : ℕ) → Finset (Fin t → ℕ) :=
fun (n t : ℕ) =>
  {a ∈ Fintype.piFinset fun (x : Fin t) => Finset.Icc 1 n |
    (∀ (i j : Fin t), i < j → a i + 1 < a j) ∧ ∀ (i : Fin t), a i + 1 ≤ n}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.family

/--
info: 'SqueezedShellings.family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.family

/--
info: SqueezedShellings.mem_family {t n : ℕ} {a : Fin t → ℕ} :
  a ∈ SqueezedShellings.family n t ↔ TopComb.Squeezed.IsAdmissible a ∧ ∀ (i : Fin t), a i + 1 ≤ n
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.mem_family

/--
info: 'SqueezedShellings.mem_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mem_family

/--
info: def SqueezedShellings.ideal : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) => ⋯.toFinset
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.ideal

/--
info: 'SqueezedShellings.ideal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.ideal

/--
info: SqueezedShellings.mem_ideal {t : ℕ} {I : Finset (Fin t → ℕ)} {a : Fin t → ℕ} :
  a ∈ SqueezedShellings.ideal I ↔ TopComb.Squeezed.IsAdmissible a ∧ ∃ b ∈ I, a ≤ b
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.mem_ideal

/--
info: 'SqueezedShellings.mem_ideal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mem_ideal

/--
info: def SqueezedShellings.ball : {t : ℕ} → Finset (Fin t → ℕ) → PreAbstractSimplicialComplex ℕ
    :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) =>
  PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet
    (SqueezedShellings.ideal I))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.ball

/--
info: 'SqueezedShellings.ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.ball

/--
info: def SqueezedShellings.sphere : {t : ℕ} → Finset (Fin t → ℕ) → PreAbstractSimplicialComplex
    ℕ :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) => (SqueezedShellings.ball I).pseudomanifoldBoundary (2 * t
    - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.sphere

/--
info: 'SqueezedShellings.sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.sphere

/--
info: def SqueezedShellings.sub : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) =>
  Finset.image (fun (x : Fin t → ℕ) (i : Fin t) => x i - 1) ({x ∈ I | ∀ (i : Fin t), 1 < x i})
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.sub

/--
info: 'SqueezedShellings.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.sub

/--
info: SqueezedShellings.sub_subset_family {t n : ℕ} {I : Finset (Fin t → ℕ)} (hI : I ⊆
    SqueezedShellings.family n t) :
  SqueezedShellings.sub I ⊆ SqueezedShellings.family n t
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.sub_subset_family

/--
info: 'SqueezedShellings.sub_subset_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.sub_subset_family

/--
info: SqueezedShellings.isAntichain_sub {t : ℕ} {I : Finset (Fin t → ℕ)}
  (hI : IsAntichain (fun (x1 x2 : Fin t → ℕ) => x1 ≤ x2) ↑I) :
  IsAntichain (fun (x1 x2 : Fin t → ℕ) => x1 ≤ x2) ↑(SqueezedShellings.sub I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isAntichain_sub

/--
info: 'SqueezedShellings.isAntichain_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isAntichain_sub

/--
info: def SqueezedShellings.Prec : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → Prop :=
fun {t : ℕ} (J I : Finset (Fin t → ℕ)) => SqueezedShellings.ideal J ⊆ SqueezedShellings.ideal
    (SqueezedShellings.sub I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.Prec

/--
info: 'SqueezedShellings.Prec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.Prec

/--
info: def SqueezedShellings.relBall : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) →
    PreAbstractSimplicialComplex ℕ :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) =>
  PreAbstractSimplicialComplex.ofFacetFinset
    (Finset.image TopComb.Squeezed.facet (SqueezedShellings.ideal I \ SqueezedShellings.ideal J))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.relBall

/--
info: 'SqueezedShellings.relBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.relBall

/--
info: def SqueezedShellings.relSphere : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) →
    PreAbstractSimplicialComplex ℕ :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) => (SqueezedShellings.relBall I J).pseudomanifoldBoundary
    (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.relSphere

/--
info: 'SqueezedShellings.relSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.relSphere

/--
info: SqueezedShellings.facetsOf_ball {t : ℕ} (ht : 1 ≤ t) (I : Finset (Fin t → ℕ)) :
  SqueezedShellings.facetsOf (SqueezedShellings.ball I) = TopComb.Squeezed.facet ''
    ↑(SqueezedShellings.ideal I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.facetsOf_ball

/--
info: 'SqueezedShellings.facetsOf_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.facetsOf_ball

/--
info: SqueezedShellings.facetsOf_relBall {t : ℕ} (ht : 1 ≤ t) (I J : Finset (Fin t → ℕ)) :
  SqueezedShellings.facetsOf (SqueezedShellings.relBall I J) =
    SqueezedShellings.facetsOf (SqueezedShellings.ball I) \ SqueezedShellings.facetsOf
    (SqueezedShellings.ball J)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.facetsOf_relBall

/--
info: 'SqueezedShellings.facetsOf_relBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.facetsOf_relBall

/--
info: def SqueezedShellings.vtx : {t : ℕ} → (Fin t → ℕ) → Fin (2 * t) → ℕ :=
fun {t : ℕ} (a : Fin t → ℕ) (k : Fin (2 * t)) => a ⟨↑k / 2, ⋯⟩ + ↑k % 2
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.vtx

/--
info: 'SqueezedShellings.vtx' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.vtx

/--
info: def SqueezedShellings.del : {t : ℕ} → (Fin t → ℕ) × Fin (2 * t) → Finset ℕ :=
fun {t : ℕ} (x : (Fin t → ℕ) × Fin (2 * t)) => (TopComb.Squeezed.facet x.1).erase
    (SqueezedShellings.vtx x.1 x.2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.del

/--
info: 'SqueezedShellings.del' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.del

/--
info: def SqueezedShellings.ell : Finset ℕ → ℕ → ℕ :=
fun (F : Finset ℕ) (j : ℕ) => sSup {i : ℕ | i < j ∧ i ∉ F}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.ell

/--
info: 'SqueezedShellings.ell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.ell

/--
info: def SqueezedShellings.setL : Finset ℕ → ℕ → Finset ℕ :=
fun (F : Finset ℕ) (j : ℕ) => insert (SqueezedShellings.ell F j) (F.erase j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.setL

/--
info: 'SqueezedShellings.setL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.setL

/--
info: def SqueezedShellings.arr : Finset ℕ → ℕ → ℕ :=
fun (F : Finset ℕ) (j : ℕ) => sInf {i : ℕ | j < i ∧ i ∉ F}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.arr

/--
info: 'SqueezedShellings.arr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.arr

/--
info: def SqueezedShellings.setR : Finset ℕ → ℕ → Finset ℕ :=
fun (F : Finset ℕ) (j : ℕ) => insert (SqueezedShellings.arr F j) (F.erase j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.setR

/--
info: 'SqueezedShellings.setR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.setR

/--
info: structure TopComb.Cx (N : ℕ) : Type
number of parameters: 1
fields:
  TopComb.Cx.faces : Set (Finset (Fin (N + 1)))
  TopComb.Cx.nonempty_of_mem : ∀ σ ∈ self.faces, σ.Nonempty
  TopComb.Cx.down_closed : ∀ σ ∈ self.faces, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ self.faces
constructor:
  TopComb.Cx.mk {N : ℕ} (faces : Set (Finset (Fin (N + 1)))) (nonempty_of_mem : ∀ σ ∈ faces,
    σ.Nonempty)
    (down_closed : ∀ σ ∈ faces, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ faces) : TopComb.Cx N
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Cx

/--
info: 'TopComb.Cx' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx

/--
info: def TopComb.Polytope.InSupportingFace.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → {N : ℕ} → (Fin (N + 1) → E) → Finset (Fin
    (N + 1)) → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} (p : Fin (N + 1) → E) (σ :
    Finset (Fin (N + 1))) =>
  ∃ (ℓ : E →L[ℝ] ℝ), ℓ ≠ 0 ∧ ∀ (v w : Fin (N + 1)), w ∈ σ → ℓ (p v) ≤ ℓ (p w)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytope.InSupportingFace

/--
info: 'TopComb.Polytope.InSupportingFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.InSupportingFace

/--
info: def TopComb.Polytope.boundaryCx.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → {N : ℕ} → (Fin (N + 1) → E) → TopComb.Cx N
    :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} (p : Fin (N + 1) → E) =>
  { faces := {σ : Finset (Fin (N + 1)) | σ.Nonempty ∧ TopComb.Polytope.InSupportingFace p σ},
    nonempty_of_mem := ⋯,
    down_closed := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytope.boundaryCx

/--
info: 'TopComb.Polytope.boundaryCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.boundaryCx

/--
info: def TopComb.MomentCurve.point : (d : ℕ) → ℝ → Fin d → ℝ :=
fun (d : ℕ) (s : ℝ) (i : Fin d) => s ^ (↑i + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.MomentCurve.point

/--
info: 'TopComb.MomentCurve.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentCurve.point

/--
info: def TopComb.Polytope.momentPt : (D : ℕ) → ℝ → EuclideanSpace ℝ (Fin D) :=
fun (D : ℕ) (s : ℝ) => WithLp.toLp 2 (TopComb.MomentCurve.point D s)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytope.momentPt

/--
info: 'TopComb.Polytope.momentPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.momentPt

/--
info: def TopComb.Polytope.cyclicPts : {N : ℕ} → (D : ℕ) → (Fin (N + 1) → ℝ) → Fin (N + 1) →
    EuclideanSpace ℝ (Fin D) :=
fun {N : ℕ} (D : ℕ) (t : Fin (N + 1) → ℝ) (v : Fin (N + 1)) => TopComb.Polytope.momentPt D (t v)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytope.cyclicPts

/--
info: 'TopComb.Polytope.cyclicPts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.cyclicPts

/--
info: SqueezedShellings.lemma_2_3 {N d : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u) (hd : 1 ≤
    d) (hdN : d ≤ N)
  {σ : Finset (Fin (N + 1))} (hcard : σ.card = d) :
  σ ∈ (TopComb.Polytope.boundaryCx (TopComb.Polytope.cyclicPts d u)).faces ↔
    ∀ (i j : Fin (N + 1)), i ∉ σ → j ∉ σ → i < j → Even {k ∈ σ | i < k ∧ k < j}.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_2_3

/--
info: 'SqueezedShellings.lemma_2_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_2_3

/--
info: def SqueezedShellings.leftSet : Finset ℕ → Finset ℕ :=
fun (F : Finset ℕ) => {y ∈ F | Finset.Icc 1 y ⊆ F}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.leftSet

/--
info: 'SqueezedShellings.leftSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.leftSet

/--
info: def SqueezedShellings.rightSet : ℕ → Finset ℕ → Finset ℕ :=
fun (n : ℕ) (F : Finset ℕ) => {y ∈ F | Finset.Icc y n ⊆ F}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.rightSet

/--
info: 'SqueezedShellings.rightSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.rightSet

/--
info: def SqueezedShellings.labels : {N : ℕ} → Finset (Fin (N + 1)) → Finset ℕ :=
fun {N : ℕ} (σ : Finset (Fin (N + 1))) => Finset.image (fun (v : Fin (N + 1)) => ↑v + 1) σ
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.labels

/--
info: 'SqueezedShellings.labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.labels

/--
info: SqueezedShellings.mem_image_family_iff_even {n t : ℕ} {F : Finset ℕ} :
  F ∈ Finset.image TopComb.Squeezed.facet (SqueezedShellings.family n t) ↔
    F ⊆ Finset.Icc 1 n ∧ F.card = 2 * t ∧ ∀ y ∈ Finset.Icc 1 n, y ∉ F → Even {x ∈ F | x < y}.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.mem_image_family_iff_even

/--
info: 'SqueezedShellings.mem_image_family_iff_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mem_image_family_iff_even

/--
info: SqueezedShellings.mem_image_family_iff {t N : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u)
    (ht : 1 ≤ t)
  (htN : 2 * t ≤ N) {σ : Finset (Fin (N + 1))} (hcard : σ.card = 2 * t) :
  SqueezedShellings.labels σ ∈ Finset.image TopComb.Squeezed.facet (SqueezedShellings.family (N +
    1) t) ↔
    σ ∈ (TopComb.Polytope.boundaryCx (TopComb.Polytope.cyclicPts (2 * t) u)).faces ∧
      Even (SqueezedShellings.leftSet (SqueezedShellings.labels σ)).card ∧
        Even (SqueezedShellings.rightSet (N + 1) (SqueezedShellings.labels σ)).card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.mem_image_family_iff

/--
info: 'SqueezedShellings.mem_image_family_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mem_image_family_iff

/--
info: structure TopComb.Shelling.IsRestrictionFace.{u_1} {ι : Type u_1} [DecidableEq ι] {m : ℕ}
    (F : Fin m → Finset ι)
  (j : Fin m) (X : Finset ι) : Prop
number of parameters: 6
fields:
  TopComb.Shelling.IsRestrictionFace.subset : X ⊆ F j
  TopComb.Shelling.IsRestrictionFace.exists_lt : ∀ x ∈ X, ∃ i < j, (F j).erase x ⊆ F i
  TopComb.Shelling.IsRestrictionFace.not_subset : ∀ i < j, ¬X ⊆ F i
constructor:
  TopComb.Shelling.IsRestrictionFace.mk.{u_1} {ι : Type u_1} [DecidableEq ι] {m : ℕ} {F : Fin m →
    Finset ι} {j : Fin m}
    {X : Finset ι} (subset : X ⊆ F j) (exists_lt : ∀ x ∈ X, ∃ i < j, (F j).erase x ⊆ F i)
    (not_subset : ∀ i < j, ¬X ⊆ F i) : TopComb.Shelling.IsRestrictionFace F j X
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Shelling.IsRestrictionFace

/--
info: 'TopComb.Shelling.IsRestrictionFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.IsRestrictionFace

/--
info: SqueezedShellings.isShellingOrder_iff_intersections.{u_1} {ι : Type u_1} [DecidableEq ι] {d
    m : ℕ} (hd : 1 ≤ d)
  {F : Fin m → Finset ι} (hcard : ∀ (j : Fin m), (F j).card = d + 1) (hinj : Function.Injective
    F) :
  PreAbstractSimplicialComplex.IsShellingOrder d F ↔
    ∀ (j : Fin m),
      0 < ↑j →
        (∃ (ρ : Finset ι), ρ.Nonempty ∧ ρ ⊆ F j ∧ ∃ i < j, ρ ⊆ F i) ∧
          ∀ (σ : Finset ι),
            σ.Nonempty →
              σ ⊆ F j → (∃ i < j, σ ⊆ F i) → ∃ (ρ : Finset ι), σ ⊆ ρ ∧ ρ.card = d ∧ ρ ⊆ F j ∧ ∃ i
    < j, ρ ⊆ F i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isShellingOrder_iff_intersections

/--
info: 'SqueezedShellings.isShellingOrder_iff_intersections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isShellingOrder_iff_intersections

/--
info: SqueezedShellings.lemma_2_2.{u_1} {ι : Type u_1} [DecidableEq ι] {d m : ℕ} {F : Fin m →
    Finset ι}
  (hcard : ∀ (j : Fin m), (F j).card = d + 1) :
  (∀ (j : Fin m), ∃ (X : Finset ι), TopComb.Shelling.IsRestrictionFace F j X) ↔
    PreAbstractSimplicialComplex.IsShellingOrder d F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_2_2

/--
info: 'SqueezedShellings.lemma_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_2_2

/--
info: TopComb.IsShellable.isConstructible.{u_1} {ι : Type u_1} {K : PreAbstractSimplicialComplex
    ι} {d : ℕ}
  (h : K.IsShellable d) (hK : K ≠ ⊥) : TopComb.IsConstructible K (d + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.IsShellable.isConstructible

/--
info: 'TopComb.IsShellable.isConstructible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.isConstructible

/--
info: SqueezedShellings.added_iff_mem_interval.{u_1} {ι : Type u_1} [DecidableEq ι] {d m : ℕ} {F
    : Fin m → Finset ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F) {j : Fin m} {X : Finset ι}
  (hX : TopComb.Shelling.IsRestrictionFace F j X) {σ : Finset ι} : (σ ⊆ F j ∧ ∀ i < j, ¬σ ⊆ F i)
    ↔ X ⊆ σ ∧ σ ⊆ F j
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.added_iff_mem_interval

/--
info: 'SqueezedShellings.added_iff_mem_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.added_iff_mem_interval

/--
info: SqueezedShellings.hNumber_eq_card.{u_1} {ι : Type u_1} [DecidableEq ι] {d m : ℕ} {K :
    PreAbstractSimplicialComplex ι}
  {F : Fin m → Finset ι} (hm : 0 < m) (hF : SqueezedShellings.IsShellingOf K d F) {X : Fin m →
    Finset ι}
  (hX : ∀ (j : Fin m), TopComb.Shelling.IsRestrictionFace F j (X j)) (i : ℕ) :
  K.hNumber (d + 1) i = ↑{j : Fin m | (X j).card = i}.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.hNumber_eq_card

/--
info: 'SqueezedShellings.hNumber_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.hNumber_eq_card

/--
info: SqueezedShellings.lemma_A_1.{u_1} {ι : Type u_1} [DecidableEq ι] {d m n r : ℕ}
  {Δ Δ₁ Δ₂ Δ' : PreAbstractSimplicialComplex ι} {F : Fin (m + n) → Finset ι} {G : Fin r → Finset
    ι} (hm : 1 ≤ m)
  (hΔ : SqueezedShellings.IsSimplicialSphere Δ d ∨ SqueezedShellings.IsSimplicialBall Δ d)
  (hF : SqueezedShellings.IsShellingOf Δ d F) (_hΔ₁ : SqueezedShellings.IsSimplicialBall Δ₁ d)
  (h₁ : Δ₁ = PreAbstractSimplicialComplex.ofFacets fun (i : Fin m) => F (Fin.castAdd n i))
  (_hΔ₂ : SqueezedShellings.IsSimplicialBall Δ₂ d) (hG : SqueezedShellings.IsShellingOf Δ₂ d G)
  (hbd : Δ₂.pseudomanifoldBoundary d = Δ₁.pseudomanifoldBoundary d)
  (h' : Δ' = Δ₂ ⊔ PreAbstractSimplicialComplex.ofFacets fun (j : Fin n) => F (Fin.natAdd m j))
  (hΔ' : SqueezedShellings.IsSimplicialBall Δ' d ∨ SqueezedShellings.IsSimplicialSphere Δ' d)
  (hne : ∀ (i : Fin r) (j : Fin n), G i ≠ F (Fin.natAdd m j)) :
  SqueezedShellings.IsShellingOf Δ' d (Fin.append G fun (j : Fin n) => F (Fin.natAdd m j))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_A_1

/--
info: 'SqueezedShellings.lemma_A_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_A_1

/--
info: SqueezedShellings.lemma_A_2.{u_1} {ι : Type u_1} [DecidableEq ι] {d m : ℕ} {Δ :
    PreAbstractSimplicialComplex ι}
  {F : Fin m → Finset ι} (hΔ : SqueezedShellings.IsSimplicialSphere Δ d) (hF :
    SqueezedShellings.IsShellingOf Δ d F) :
  SqueezedShellings.IsShellingOf Δ d fun (j : Fin m) => F j.rev
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_A_2

/--
info: 'SqueezedShellings.lemma_A_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_A_2

/--
info: def SqueezedShellings.U₁ : {t : ℕ} → Finset (Fin t → ℕ) → Set (Finset ℕ) :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) =>
  {ρ : Finset ℕ |
    ∃ a ∈ SqueezedShellings.ideal I,
      ∃ (k : Fin (2 * t)),
        Even (↑k + 1) ∧
          SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I ∧
            SqueezedShellings.del (a, k) = ρ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.U₁

/--
info: 'SqueezedShellings.U₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.U₁

/--
info: def SqueezedShellings.U₂ : {t : ℕ} → Finset (Fin t → ℕ) → Set (Finset ℕ) :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) =>
  {ρ : Finset ℕ |
    ∃ a ∈ SqueezedShellings.ideal I,
      ∃ (k : Fin (2 * t)),
        Odd (↑k + 1) ∧
          SqueezedShellings.setR (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I ∧
            SqueezedShellings.del (a, k) = ρ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.U₂

/--
info: 'SqueezedShellings.U₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.U₂

/--
info: def SqueezedShellings.U₁₁ : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → Set (Finset
    ℕ) :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) =>
  {ρ : Finset ℕ |
    ∃ a ∈ SqueezedShellings.ideal I,
      ∃ (k : Fin (2 * t)),
        Even (↑k + 1) ∧
          SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I ∧
            TopComb.Squeezed.facet a ∈ SqueezedShellings.ball J ∧ SqueezedShellings.del (a, k) =
    ρ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.U₁₁

/--
info: 'SqueezedShellings.U₁₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.U₁₁

/--
info: def SqueezedShellings.U₁₂ : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → Set (Finset
    ℕ) :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) =>
  {ρ : Finset ℕ |
    ∃ a ∈ SqueezedShellings.ideal I,
      ∃ (k : Fin (2 * t)),
        Even (↑k + 1) ∧
          SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I ∧
            TopComb.Squeezed.facet a ∉ SqueezedShellings.ball J ∧ SqueezedShellings.del (a, k) =
    ρ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.U₁₂

/--
info: 'SqueezedShellings.U₁₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.U₁₂

/--
info: def SqueezedShellings.W₁ : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → Set (Finset
    ℕ) :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) =>
  {ρ : Finset ℕ |
    ∃ a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J,
      ∃ (k : Fin (2 * t)),
        Even (↑k + 1) ∧
          SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∈
    SqueezedShellings.ball J ∧
            SqueezedShellings.del (a, k) = ρ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.W₁

/--
info: 'SqueezedShellings.W₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.W₁

/--
info: def SqueezedShellings.W₂ : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → Set (Finset
    ℕ) :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) =>
  {ρ : Finset ℕ |
    ∃ a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J,
      ∃ (k : Fin (2 * t)),
        Even (↑k + 1) ∧
          SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I ∧
            SqueezedShellings.del (a, k) = ρ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.W₂

/--
info: 'SqueezedShellings.W₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.W₂

/--
info: def SqueezedShellings.W₃ : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → Set (Finset
    ℕ) :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) =>
  {ρ : Finset ℕ |
    ∃ a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J,
      ∃ (k : Fin (2 * t)),
        Odd (↑k + 1) ∧
          SqueezedShellings.setR (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
              SqueezedShellings.relBall I J ∧
            SqueezedShellings.del (a, k) = ρ}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.W₃

/--
info: 'SqueezedShellings.W₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.W₃

/--
info: SqueezedShellings.proposition_3_1 {t : ℕ} {I : Finset (Fin t → ℕ)} {a : Fin t → ℕ} (ha : a
    ∈ SqueezedShellings.ideal I)
  (k : Fin (2 * t)) :
  SqueezedShellings.del (a, k) ∈ SqueezedShellings.facetsOf (SqueezedShellings.sphere I) ↔
    Even (↑k + 1) ∧
        SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I ∨
      Odd (↑k + 1) ∧
        SqueezedShellings.setR (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_1

/--
info: 'SqueezedShellings.proposition_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_1

/--
info: SqueezedShellings.proposition_3_1_left {t : ℕ} {I : Finset (Fin t → ℕ)} {a : Fin t → ℕ} {k
    : Fin (2 * t)}
  (ha : a ∈ SqueezedShellings.ideal I) (hk : Even (↑k + 1))
  (h : SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I) :
  SqueezedShellings.vtx a k ∈ SqueezedShellings.leftSet (TopComb.Squeezed.facet a)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_1_left

/--
info: 'SqueezedShellings.proposition_3_1_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_1_left

/--
info: SqueezedShellings.facetsOf_sphere {t : ℕ} (ht : 1 ≤ t) (I : Finset (Fin t → ℕ)) :
  SqueezedShellings.facetsOf (SqueezedShellings.sphere I) = SqueezedShellings.U₁ I ∪
    SqueezedShellings.U₂ I
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.facetsOf_sphere

/--
info: 'SqueezedShellings.facetsOf_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.facetsOf_sphere

/--
info: SqueezedShellings.del_injOn {t : ℕ} (I : Finset (Fin t → ℕ)) :
  Set.InjOn SqueezedShellings.del
    {x : (Fin t → ℕ) × Fin (2 * t) |
      x.1 ∈ SqueezedShellings.ideal I ∧
        SqueezedShellings.del x ∈ SqueezedShellings.facetsOf (SqueezedShellings.sphere I)}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.del_injOn

/--
info: 'SqueezedShellings.del_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.del_injOn

/--
info: SqueezedShellings.disjoint_U₁_U₂ {t : ℕ} (I : Finset (Fin t → ℕ)) :
  Disjoint (SqueezedShellings.U₁ I) (SqueezedShellings.U₂ I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.disjoint_U₁_U₂

/--
info: 'SqueezedShellings.disjoint_U₁_U₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.disjoint_U₁_U₂

/--
info: SqueezedShellings.proposition_3_10 {t : ℕ} {I J : Finset (Fin t → ℕ)} {a : Fin t → ℕ}
  (ha : a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J) (k : Fin (2 * t)) :
  SqueezedShellings.del (a, k) ∈ SqueezedShellings.facetsOf (SqueezedShellings.relSphere I J) ↔
    Even (↑k + 1) ∧
        SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∈
    SqueezedShellings.ball J ∨
      Even (↑k + 1) ∧
          SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I ∨
        Odd (↑k + 1) ∧
          SqueezedShellings.setR (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.relBall I J
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_10

/--
info: 'SqueezedShellings.proposition_3_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_10

/--
info: SqueezedShellings.proposition_3_10_right {t : ℕ} {I J : Finset (Fin t → ℕ)} {a : Fin t → ℕ}
    {k : Fin (2 * t)}
  (ha : a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J) (hk : Odd (↑k + 1)) :
  SqueezedShellings.setR (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.relBall I J ↔
    SqueezedShellings.setR (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_10_right

/--
info: 'SqueezedShellings.proposition_3_10_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_10_right

/--
info: SqueezedShellings.proposition_3_10_left {t : ℕ} {I J : Finset (Fin t → ℕ)} {a : Fin t → ℕ}
    {k : Fin (2 * t)}
  (ha : a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J) (hk : Even (↑k + 1))
  (h : SqueezedShellings.setL (TopComb.Squeezed.facet a) (SqueezedShellings.vtx a k) ∉
    SqueezedShellings.ball I) :
  SqueezedShellings.vtx a k ∈ SqueezedShellings.leftSet (TopComb.Squeezed.facet a)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_10_left

/--
info: 'SqueezedShellings.proposition_3_10_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_10_left

/--
info: SqueezedShellings.facetsOf_relSphere {t : ℕ} (ht : 1 ≤ t) (I J : Finset (Fin t → ℕ)) :
  SqueezedShellings.facetsOf (SqueezedShellings.relSphere I J) =
    SqueezedShellings.W₁ I J ∪ SqueezedShellings.W₂ I J ∪ SqueezedShellings.W₃ I J
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.facetsOf_relSphere

/--
info: 'SqueezedShellings.facetsOf_relSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.facetsOf_relSphere

/--
info: SqueezedShellings.W₂_eq {t : ℕ} (ht : 1 ≤ t) (I J : Finset (Fin t → ℕ)) :
  SqueezedShellings.W₂ I J = SqueezedShellings.U₁₂ I J
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.W₂_eq

/--
info: 'SqueezedShellings.W₂_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.W₂_eq

/--
info: SqueezedShellings.proposition_3_11 {t : ℕ} {I J : Finset (Fin t → ℕ)} (ht : 1 ≤ t) (hJI :
    SqueezedShellings.Prec J I) :
  SqueezedShellings.W₁ I J = SqueezedShellings.U₂ J ∧
    SqueezedShellings.W₂ I J = SqueezedShellings.U₁₂ I J ∧
      SqueezedShellings.W₃ I J = SqueezedShellings.U₂ I ∧ SqueezedShellings.U₁₁ I J =
    SqueezedShellings.U₁ J
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_11

/--
info: 'SqueezedShellings.proposition_3_11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_11

/--
info: def SqueezedShellings.agreeIndex : {t : ℕ} → (Fin t → ℕ) → (Fin t → ℕ) → ℕ :=
fun {t : ℕ} (a b : Fin t → ℕ) =>
  sInf {j : ℕ | ∀ (i : Fin (2 * t)), j ≤ ↑i + 1 → SqueezedShellings.vtx a i =
    SqueezedShellings.vtx b i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.agreeIndex

/--
info: 'SqueezedShellings.agreeIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.agreeIndex

/--
info: def SqueezedShellings.sphereLT : {t : ℕ} →
  ((Fin t → ℕ) → (Fin t → ℕ) → Prop) → (Fin t → ℕ) × Fin (2 * t) → (Fin t → ℕ) × Fin (2 * t) →
    Prop :=
fun {t : ℕ} (tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (y x : (Fin t → ℕ) × Fin (2 * t)) =>
  have k := ↑x.2 + 1;
  have l := ↑y.2 + 1;
  have r := SqueezedShellings.agreeIndex x.1 y.1;
  Odd k ∧ Even l ∨
    Even k ∧ Even l ∧ tot y.1 x.1 ∨
      Even k ∧ Even l ∧ y.1 = x.1 ∧ k < l ∨
        Odd k ∧ Odd l ∧ k = l ∧ r ≤ k ∧ TopComb.Squeezed.RevLex y.1 x.1 ∨
          Odd k ∧ Odd l ∧ k < l ∧ r ≤ k ∨
            Odd k ∧ Odd l ∧ r ≤ l ∧ k < r ∨ Odd k ∧ Odd l ∧ k < r ∧ l < r ∧
    TopComb.Squeezed.RevLex x.1 y.1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.sphereLT

/--
info: 'SqueezedShellings.sphereLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.sphereLT

/--
info: def SqueezedShellings.sphereIndex : {t : ℕ} → Finset (Fin t → ℕ) → Set ((Fin t → ℕ) × Fin
    (2 * t)) :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) =>
  {x : (Fin t → ℕ) × Fin (2 * t) |
    x.1 ∈ SqueezedShellings.ideal I ∧ SqueezedShellings.del x ∈ SqueezedShellings.facetsOf
    (SqueezedShellings.sphere I)}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.sphereIndex

/--
info: 'SqueezedShellings.sphereIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.sphereIndex

/--
info: SqueezedShellings.exists_sphere_list {t : ℕ} {I : Finset (Fin t → ℕ)} {tot : (Fin t → ℕ) →
    (Fin t → ℕ) → Prop}
  (h : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) tot) :
  ∃ (m : ℕ) (e : Fin m → (Fin t → ℕ) × Fin (2 * t)),
    SqueezedShellings.IsIncreasingList (SqueezedShellings.sphereIndex I)
    (SqueezedShellings.sphereLT tot) e
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.exists_sphere_list

/--
info: 'SqueezedShellings.exists_sphere_list' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.exists_sphere_list

/--
info: def SqueezedShellings.sphereRestriction : {t : ℕ} → (Fin t → ℕ) × Fin (2 * t) → Finset ℕ :=
fun {t : ℕ} (x : (Fin t → ℕ) × Fin (2 * t)) =>
  Finset.image (SqueezedShellings.vtx x.1)
    {i : Fin (2 * t) |
      Even (↑x.2 + 1) ∧ Even (↑i + 1) ∧ x.2 < i ∨
        Odd (↑x.2 + 1) ∧ Even (↑i + 1) ∧ ↑i ≤ ↑x.2 + 1 ∨
          Odd (↑x.2 + 1) ∧ Odd (↑i + 1) ∧ x.2 < i ∨
            Odd (↑x.2 + 1) ∧
              Even (↑i + 1) ∧ x.2 < i ∧ SqueezedShellings.vtx x.1 i = SqueezedShellings.vtx x.1
    x.2 + (↑i - ↑x.2)}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.sphereRestriction

/--
info: 'SqueezedShellings.sphereRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.sphereRestriction

/--
info: SqueezedShellings.isLinearExtension_ideal {t : ℕ} {I : Finset (Fin t → ℕ)} {tot : (Fin t →
    ℕ) → (Fin t → ℕ) → Prop}
  {n : ℕ} (hI : I ⊆ SqueezedShellings.family n t)
  (h : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.family n t) tot) :
  TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) tot
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isLinearExtension_ideal

/--
info: 'SqueezedShellings.isLinearExtension_ideal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isLinearExtension_ideal

/--
info: SqueezedShellings.isStrictTotalOrder_sphereLT {t : ℕ} {I : Finset (Fin t → ℕ)} {tot : (Fin
    t → ℕ) → (Fin t → ℕ) → Prop}
  (h : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) tot) :
  IsStrictTotalOrder ↑(SqueezedShellings.sphereIndex I) fun (y x :
    ↑(SqueezedShellings.sphereIndex I)) =>
    SqueezedShellings.sphereLT tot ↑y ↑x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isStrictTotalOrder_sphereLT

/--
info: 'SqueezedShellings.isStrictTotalOrder_sphereLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isStrictTotalOrder_sphereLT

/--
info: SqueezedShellings.remark_3_3 {t : ℕ} {I : Finset (Fin t → ℕ)} {tot : (Fin t → ℕ) → (Fin t →
    ℕ) → Prop}
  {x y : (Fin t → ℕ) × Fin (2 * t)} (hx : x ∈ SqueezedShellings.sphereIndex I)
  (hy : y ∈ SqueezedShellings.sphereIndex I) (hx' : SqueezedShellings.del x ∈
    SqueezedShellings.U₂ I)
  (hy' : SqueezedShellings.del y ∈ SqueezedShellings.U₁ I) : SqueezedShellings.sphereLT tot y x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.remark_3_3

/--
info: 'SqueezedShellings.remark_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.remark_3_3

/--
info: SqueezedShellings.theorem_3_5 {t : ℕ} {I : Finset (Fin t → ℕ)} {tot : (Fin t → ℕ) → (Fin t
    → ℕ) → Prop} (ht : 1 ≤ t)
  (htot : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) tot) {m : ℕ}
  {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
  (he : SqueezedShellings.IsIncreasingList (SqueezedShellings.sphereIndex I)
    (SqueezedShellings.sphereLT tot) e) :
  SqueezedShellings.IsShellingOf (SqueezedShellings.sphere I) (2 * t - 2) fun (j : Fin m) =>
    SqueezedShellings.del (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_3_5

/--
info: 'SqueezedShellings.theorem_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_3_5

/--
info: SqueezedShellings.isRestrictionFace_sphereRestriction {t : ℕ} {I : Finset (Fin t → ℕ)}
  {tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop} (htot : TopComb.Squeezed.IsLinearExtension
    (SqueezedShellings.ideal I) tot)
  {m : ℕ} {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
  (he : SqueezedShellings.IsIncreasingList (SqueezedShellings.sphereIndex I)
    (SqueezedShellings.sphereLT tot) e)
  (j : Fin m) :
  TopComb.Shelling.IsRestrictionFace (fun (j : Fin m) => SqueezedShellings.del (e j)) j
    (SqueezedShellings.sphereRestriction (e j))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isRestrictionFace_sphereRestriction

/--
info: 'SqueezedShellings.isRestrictionFace_sphereRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isRestrictionFace_sphereRestriction

/--
info: SqueezedShellings.theorem_3_4 {t : ℕ} {I : Finset (Fin t → ℕ)} (ht : 1 ≤ t) {m : ℕ}
  {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
  (he :
    SqueezedShellings.IsIncreasingList (SqueezedShellings.sphereIndex I)
      (SqueezedShellings.sphereLT TopComb.Squeezed.RevLex) e) :
  SqueezedShellings.IsShellingOf (SqueezedShellings.sphere I) (2 * t - 2) fun (j : Fin m) =>
    SqueezedShellings.del (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_3_4

/--
info: 'SqueezedShellings.theorem_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_3_4

/--
info: SqueezedShellings.theorem_2_5 {t : ℕ} (ht : 1 ≤ t) (I : Finset (Fin t → ℕ)) :
  (SqueezedShellings.sphere I).IsShellable (2 * t - 2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_2_5

/--
info: 'SqueezedShellings.theorem_2_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_2_5

/--
info: inductive TopComb.IsConstructible.{u_1} : {ι : Type u_1} → PreAbstractSimplicialComplex ι →
    ℕ → Prop
number of parameters: 1
constructors:
TopComb.IsConstructible.simplex : ∀ {ι : Type u_1} (V : Finset ι),
  TopComb.IsConstructible (PreAbstractSimplicialComplex.simplex V) V.card
TopComb.IsConstructible.sup : ∀ {ι : Type u_1} {Y Z : PreAbstractSimplicialComplex ι} {n : ℕ},
  TopComb.IsConstructible Y (n + 1) →
    TopComb.IsConstructible Z (n + 1) → TopComb.IsConstructible (Y ⊓ Z) n →
    TopComb.IsConstructible (Y ⊔ Z) (n + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.IsConstructible

/--
info: 'TopComb.IsConstructible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible

/--
info: def SqueezedShellings.orderJ : {t : ℕ} →
  ((Fin t → ℕ) → (Fin t → ℕ) → Prop) → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → (Fin t → ℕ) →
    (Fin t → ℕ) → Prop :=
fun {t : ℕ} (r : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (I J : Finset (Fin t → ℕ)) (b a : Fin t → ℕ) =>
  b ∈ SqueezedShellings.ideal J ∧ a ∉ SqueezedShellings.ideal J ∨
    b ∈ SqueezedShellings.ideal J ∧ a ∈ SqueezedShellings.ideal J ∧ r b a ∨
      b ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J ∧
        a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J ∧ r b a
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.orderJ

/--
info: 'SqueezedShellings.orderJ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.orderJ

/--
info: SqueezedShellings.proposition_3_7 {t : ℕ} (I J : Finset (Fin t → ℕ)) :
  TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) (SqueezedShellings.orderJ
    TopComb.Squeezed.RevLex I J)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_7

/--
info: 'SqueezedShellings.proposition_3_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_7

/--
info: SqueezedShellings.remark_3_8 {t : ℕ} {I J : Finset (Fin t → ℕ)} {r : (Fin t → ℕ) → (Fin t →
    ℕ) → Prop}
  (hr : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) r) :
  TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) (SqueezedShellings.orderJ r I J)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.remark_3_8

/--
info: 'SqueezedShellings.remark_3_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.remark_3_8

/--
info: SqueezedShellings.proposition_3_9 {t : ℕ} (ht : 1 ≤ t) (I J : Finset (Fin t → ℕ)) :
  ∃ (m : ℕ) (F : Fin m → Finset ℕ),
    SqueezedShellings.IsShellingOf (SqueezedShellings.sphere I) (2 * t - 2) F ∧
      (∀ (j : Fin m),
          F j ∈ SqueezedShellings.U₁₁ I J ∨ F j ∈ SqueezedShellings.U₁₂ I J ∨ F j ∈
    SqueezedShellings.U₂ I) ∧
        (∀ (i j : Fin m), F i ∈ SqueezedShellings.U₁₁ I J → F j ∈ SqueezedShellings.U₁₂ I J → i <
    j) ∧
          ∀ (i j : Fin m),
            F i ∈ SqueezedShellings.U₁₁ I J ∨ F i ∈ SqueezedShellings.U₁₂ I J → F j ∈
    SqueezedShellings.U₂ I → i < j
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_3_9

/--
info: 'SqueezedShellings.proposition_3_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_3_9

/--
info: SqueezedShellings.theorem_2_7 {t : ℕ} {I J : Finset (Fin t → ℕ)} (ht : 1 ≤ t) (hJI :
    SqueezedShellings.Prec J I)
  (hne : (SqueezedShellings.ideal I).Nonempty) :
  SqueezedShellings.IsSimplicialBall (SqueezedShellings.relBall I J) (2 * t - 1) ∧
    TopComb.IsConstructible (SqueezedShellings.relBall I J) (2 * t)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_2_7

/--
info: 'SqueezedShellings.theorem_2_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_2_7

/--
info: SqueezedShellings.isSimplicialBall_ball {t : ℕ} {I : Finset (Fin t → ℕ)} (ht : 1 ≤ t)
  (hne : (SqueezedShellings.ideal I).Nonempty) :
  SqueezedShellings.IsSimplicialBall (SqueezedShellings.ball I) (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isSimplicialBall_ball

/--
info: 'SqueezedShellings.isSimplicialBall_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isSimplicialBall_ball

/--
info: SqueezedShellings.theorem_3_12_order {t : ℕ} {I J : Finset (Fin t → ℕ)} (ht : 1 ≤ t) (hJI :
    SqueezedShellings.Prec J I)
  (hJ : (SqueezedShellings.ideal J).Nonempty) {r r' : (Fin t → ℕ) → (Fin t → ℕ) → Prop}
  (hr : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal J) r)
  (hr' : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.ideal I) r') {k n : ℕ}
  {g : Fin k → (Fin t → ℕ) × Fin (2 * t)} {e : Fin n → (Fin t → ℕ) × Fin (2 * t)}
  (hg :
    SqueezedShellings.IsIncreasingList
      {x : (Fin t → ℕ) × Fin (2 * t) |
        x ∈ SqueezedShellings.sphereIndex J ∧ SqueezedShellings.del x ∈ SqueezedShellings.U₂ J}
      (SqueezedShellings.sphereLT r) g)
  (he :
    SqueezedShellings.IsIncreasingList
      {x : (Fin t → ℕ) × Fin (2 * t) |
        x ∈ SqueezedShellings.sphereIndex I ∧ SqueezedShellings.del x ∉ SqueezedShellings.U₁₁ I J}
      (SqueezedShellings.sphereLT (SqueezedShellings.orderJ r' I J)) e) :
  SqueezedShellings.IsShellingOf (SqueezedShellings.relSphere I J) (2 * t - 2)
    (Fin.append (fun (i : Fin k) => SqueezedShellings.del (g i.rev)) fun (j : Fin n) =>
    SqueezedShellings.del (e j))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_3_12_order

/--
info: 'SqueezedShellings.theorem_3_12_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_3_12_order

/--
info: SqueezedShellings.theorem_3_12 {t : ℕ} {I J : Finset (Fin t → ℕ)} (ht : 1 ≤ t) (hJI :
    SqueezedShellings.Prec J I)
  (hne : (SqueezedShellings.ideal I).Nonempty) :
  SqueezedShellings.IsSimplicialSphere (SqueezedShellings.relSphere I J) (2 * t - 2) ∧
    (SqueezedShellings.relSphere I J).IsShellable (2 * t - 2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_3_12

/--
info: 'SqueezedShellings.theorem_3_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_3_12

/--
info: SqueezedShellings.isSimplicialSphere_relSphere {t : ℕ} {I J : Finset (Fin t → ℕ)} (ht : 1 ≤
    t)
  (hJI : SqueezedShellings.Prec J I) (hne : (SqueezedShellings.ideal I).Nonempty) :
  SqueezedShellings.IsSimplicialSphere (SqueezedShellings.relSphere I J) (2 * t - 2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isSimplicialSphere_relSphere

/--
info: 'SqueezedShellings.isSimplicialSphere_relSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isSimplicialSphere_relSphere

/--
info: def SqueezedShellings.tailFrom : {s : ℕ} → (j : ℕ) → (Fin (s + j) → ℕ) → Fin s → ℕ :=
fun {s : ℕ} (j : ℕ) (a : Fin (s + j) → ℕ) (q : Fin s) => a (q.addNat j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.tailFrom

/--
info: 'SqueezedShellings.tailFrom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.tailFrom

/--
info: def SqueezedShellings.pre : {t : ℕ} → ℕ → (Fin t → ℕ) → Finset ℕ :=
fun {t : ℕ} (j : ℕ) (a : Fin t → ℕ) => Finset.image (TopComb.Squeezed.vertex a) {q : Fin t × Bool
    | ↑q.1 < j}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.pre

/--
info: 'SqueezedShellings.pre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.pre

/--
info: def SqueezedShellings.lastVtx : {t : ℕ} → ℕ → (Fin t → ℕ) → ℕ :=
fun {t : ℕ} (j : ℕ) (a : Fin t → ℕ) => (SqueezedShellings.pre j a).sup id
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.lastVtx

/--
info: 'SqueezedShellings.lastVtx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lastVtx

/--
info: def SqueezedShellings.extensions : {t : ℕ} → (s : ℕ) → Finset ℕ → Finset (Fin t → ℕ) → Set
    (Fin s → ℕ) :=
fun {t : ℕ} (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t → ℕ)) =>
  {c : Fin s → ℕ |
    TopComb.Squeezed.IsAdmissible c ∧
      (∀ x ∈ M, ∀ y ∈ TopComb.Squeezed.facet c, x < y) ∧
        ∃ b ∈ SqueezedShellings.ideal I, TopComb.Squeezed.facet b = M ∪ TopComb.Squeezed.facet c}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.extensions

/--
info: 'SqueezedShellings.extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.extensions

/--
info: def SqueezedShellings.restrict : {t : ℕ} → (s : ℕ) → Finset ℕ → Finset (Fin t → ℕ) → Finset
    (Fin s → ℕ) :=
fun {t : ℕ} (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t → ℕ)) => ⋯.toFinset
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.restrict

/--
info: 'SqueezedShellings.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.restrict

/--
info: SqueezedShellings.mem_restrict {s t : ℕ} {M : Finset ℕ} {I : Finset (Fin t → ℕ)} {c : Fin s
    → ℕ} :
  c ∈ SqueezedShellings.restrict s M I ↔ Maximal (fun (x : Fin s → ℕ) => x ∈
    SqueezedShellings.extensions s M I) c
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.mem_restrict

/--
info: 'SqueezedShellings.mem_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mem_restrict

/--
info: SqueezedShellings.isAntichain_restrict {t : ℕ} (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t →
    ℕ)) :
  IsAntichain (fun (x1 x2 : Fin s → ℕ) => x1 ≤ x2) ↑(SqueezedShellings.restrict s M I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isAntichain_restrict

/--
info: 'SqueezedShellings.isAntichain_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isAntichain_restrict

/--
info: def SqueezedShellings.idealFrom : {t : ℕ} → Finset (Fin t → ℕ) → ℕ → Finset (Fin t → ℕ) :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) (k : ℕ) => {a ∈ SqueezedShellings.ideal I | ∀ (i : Fin t), k
    ≤ a i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.idealFrom

/--
info: 'SqueezedShellings.idealFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.idealFrom

/--
info: SqueezedShellings.mem_idealFrom {t k : ℕ} {I : Finset (Fin t → ℕ)} {a : Fin t → ℕ} :
  a ∈ SqueezedShellings.idealFrom I k ↔ a ∈ SqueezedShellings.ideal I ∧ ∀ (i : Fin t), k ≤ a i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.mem_idealFrom

/--
info: 'SqueezedShellings.mem_idealFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mem_idealFrom

/--
info: def SqueezedShellings.ballFrom : {t : ℕ} → Finset (Fin t → ℕ) → ℕ →
    PreAbstractSimplicialComplex ℕ :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) (k : ℕ) =>
  PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet
    (SqueezedShellings.idealFrom I k))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.ballFrom

/--
info: 'SqueezedShellings.ballFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.ballFrom

/--
info: SqueezedShellings.mem_idealFrom_restrict_iff {s j : ℕ} {I : Finset (Fin (s + j) → ℕ)} {a b
    : Fin (s + j) → ℕ}
  (hb : TopComb.Squeezed.IsAdmissible b) (hab : ∀ (q : Fin (s + j)), ↑q < j → b q = a q) :
  SqueezedShellings.tailFrom j b ∈
      SqueezedShellings.idealFrom (SqueezedShellings.restrict s (SqueezedShellings.pre j a) I)
        (SqueezedShellings.lastVtx j a + 1) ↔
    b ∈ SqueezedShellings.ideal I
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.mem_idealFrom_restrict_iff

/--
info: 'SqueezedShellings.mem_idealFrom_restrict_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mem_idealFrom_restrict_iff

/--
info: def SqueezedShellings.phi : {t : ℕ} → ℕ → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) :=
fun {t : ℕ} (k : ℕ) (I : Finset (Fin t → ℕ)) =>
  Finset.image (fun (x : Fin t → ℕ) (i : Fin t) => x i - k) ({x ∈ I | ∀ (i : Fin t), k + 1 ≤ x i})
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.phi

/--
info: 'SqueezedShellings.phi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.phi

/--
info: SqueezedShellings.isAntichain_phi {t : ℕ} {I : Finset (Fin t → ℕ)}
  (hI : IsAntichain (fun (x1 x2 : Fin t → ℕ) => x1 ≤ x2) ↑I) (k : ℕ) :
  IsAntichain (fun (x1 x2 : Fin t → ℕ) => x1 ≤ x2) ↑(SqueezedShellings.phi k I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isAntichain_phi

/--
info: 'SqueezedShellings.isAntichain_phi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isAntichain_phi

/--
info: def SqueezedShellings.relBallFrom : {t : ℕ} →
  Finset (Fin t → ℕ) → Finset (Fin t → ℕ) → ℕ → PreAbstractSimplicialComplex ℕ :=
fun {t : ℕ} (I J : Finset (Fin t → ℕ)) (k : ℕ) =>
  PreAbstractSimplicialComplex.ofFacetFinset
    (Finset.image TopComb.Squeezed.facet (SqueezedShellings.idealFrom I k \
    SqueezedShellings.idealFrom J k))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.relBallFrom

/--
info: 'SqueezedShellings.relBallFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.relBallFrom

/--
info: SqueezedShellings.proposition_4_5 {t : ℕ} (k : ℕ) (I : Finset (Fin t → ℕ)) :
  Set.InjOn (fun (x : ℕ) => x - k) {v : ℕ | {v} ∈ SqueezedShellings.ballFrom I (k + 1)} ∧
    ((SqueezedShellings.ballFrom I (k + 1)).map fun (x : ℕ) => x - k) =
      SqueezedShellings.ball (SqueezedShellings.phi k I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_4_5

/--
info: 'SqueezedShellings.proposition_4_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_4_5

/--
info: SqueezedShellings.corollary_4_6 {t : ℕ} {I J : Finset (Fin t → ℕ)} (hJI :
    SqueezedShellings.Prec J I) (k : ℕ) :
  SqueezedShellings.Prec (SqueezedShellings.phi k J) (SqueezedShellings.phi k I) ∧
    Set.InjOn (fun (x : ℕ) => x - k) {v : ℕ | {v} ∈ SqueezedShellings.relBallFrom I J (k + 1)} ∧
      ((SqueezedShellings.relBallFrom I J (k + 1)).map fun (x : ℕ) => x - k) =
        SqueezedShellings.relBall (SqueezedShellings.phi k I) (SqueezedShellings.phi k J)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.corollary_4_6

/--
info: 'SqueezedShellings.corollary_4_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.corollary_4_6

/--
info: def TopComb.Squeezed.shiftTail : {t : ℕ} → (Fin (t + 1) → ℕ) → Fin t → ℕ :=
fun {t : ℕ} (a : Fin (t + 1) → ℕ) (q : Fin t) => a q.succ - (a 0 + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.shiftTail

/--
info: 'TopComb.Squeezed.shiftTail' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.shiftTail

/--
info: def TopComb.Squeezed.consShift : {t : ℕ} → ℕ → (Fin t → ℕ) → Fin (t + 1) → ℕ :=
fun {t : ℕ} (k : ℕ) (c : Fin t → ℕ) => Fin.cons k fun (q : Fin t) => c q + (k + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.consShift

/--
info: 'TopComb.Squeezed.consShift' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.consShift

/--
info: def SqueezedShellings.next : {t : ℕ} → ℕ → Finset (Fin (t + 1) → ℕ) → Finset (Fin t → ℕ) :=
fun {t : ℕ} (k : ℕ) (I : Finset (Fin (t + 1) → ℕ)) =>
  SqueezedShellings.phi (k + 1) (SqueezedShellings.restrict t {k, k + 1} I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.next

/--
info: 'SqueezedShellings.next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.next

/--
info: SqueezedShellings.facet_shiftTail {t : ℕ} {a : Fin (t + 1) → ℕ} (ha :
    TopComb.Squeezed.IsSpaced a) :
  TopComb.Squeezed.facet (TopComb.Squeezed.shiftTail a) =
    Finset.image (fun (x : ℕ) => x - (a 0 + 1)) (TopComb.Squeezed.facet a \ {a 0, a 0 + 1})
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.facet_shiftTail

/--
info: 'SqueezedShellings.facet_shiftTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.facet_shiftTail

/--
info: SqueezedShellings.shiftTail_mem_next {t : ℕ} {I : Finset (Fin (t + 1) → ℕ)} {a : Fin (t +
    1) → ℕ}
  (ha : a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal (SqueezedShellings.sub I)) :
  TopComb.Squeezed.shiftTail a ∈
    SqueezedShellings.ideal (SqueezedShellings.next (a 0) I) \
      SqueezedShellings.ideal (SqueezedShellings.next (a 0) (SqueezedShellings.sub I))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.shiftTail_mem_next

/--
info: 'SqueezedShellings.shiftTail_mem_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.shiftTail_mem_next

/--
info: SqueezedShellings.prec_next {t : ℕ} (k : ℕ) (I : Finset (Fin (t + 1) → ℕ)) :
  SqueezedShellings.Prec (SqueezedShellings.next k (SqueezedShellings.sub I))
    (SqueezedShellings.next k I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.prec_next

/--
info: 'SqueezedShellings.prec_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.prec_next

/--
info: def SqueezedShellings.IsTotalOrderFamily : ℕ → ℕ → (List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin s
    → ℕ) → Prop) → Prop :=
fun (n t : ℕ) (tot : List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin s → ℕ) → Prop) =>
  ∀ (l : List ℕ) (s : ℕ),
    (∀ k ∈ l, 1 ≤ k) →
      1 ≤ s →
        s + l.length = t →
          TopComb.Squeezed.IsLinearExtension (SqueezedShellings.family (n - (List.map (fun (x :
    ℕ) => x + 1) l).sum) s)
            (tot l s)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.IsTotalOrderFamily

/--
info: 'SqueezedShellings.IsTotalOrderFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.IsTotalOrderFamily

/--
info: SqueezedShellings.isTotalOrderFamily_const {t n : ℕ} {r : (s : ℕ) → (Fin s → ℕ) → (Fin s →
    ℕ) → Prop}
  (hr : ∀ (s : ℕ), 1 ≤ s → s ≤ t → TopComb.Squeezed.IsLinearExtension (SqueezedShellings.family n
    s) (r s)) :
  SqueezedShellings.IsTotalOrderFamily n t fun (x : List ℕ) => r
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isTotalOrderFamily_const

/--
info: 'SqueezedShellings.isTotalOrderFamily_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isTotalOrderFamily_const

/--
info: SqueezedShellings.isTotalOrderFamily_induced {t n : ℕ} {r : (Fin t → ℕ) → (Fin t → ℕ) →
    Prop}
  (hr : TopComb.Squeezed.IsLinearExtension (SqueezedShellings.family n t) r) :
  SqueezedShellings.IsTotalOrderFamily n t (SqueezedShellings.induced t r)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isTotalOrderFamily_induced

/--
info: 'SqueezedShellings.isTotalOrderFamily_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isTotalOrderFamily_induced

/--
info: SqueezedShellings.isStrictTotalOrder_ballLT {t n : ℕ} {tot : List ℕ → (s : ℕ) → (Fin s → ℕ)
    → (Fin s → ℕ) → Prop}
  {I : Finset (Fin t → ℕ)} (hI : I ⊆ SqueezedShellings.family n t) (h :
    SqueezedShellings.IsTotalOrderFamily n t tot)
  (J : Finset (Fin t → ℕ)) :
  IsStrictTotalOrder ↥(SqueezedShellings.ideal I \ SqueezedShellings.ideal J)
    fun (b a : ↥(SqueezedShellings.ideal I \ SqueezedShellings.ideal J)) =>
    SqueezedShellings.ballLT t tot I ↑b ↑a
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isStrictTotalOrder_ballLT

/--
info: 'SqueezedShellings.isStrictTotalOrder_ballLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isStrictTotalOrder_ballLT

/--
info: SqueezedShellings.remark_4_8 {n : ℕ} {tot : List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin s → ℕ) →
    Prop}
  {I : Finset (Fin 1 → ℕ)} (hI : I ⊆ SqueezedShellings.family n 1) (h :
    SqueezedShellings.IsTotalOrderFamily n 1 tot)
  {a b : Fin 1 → ℕ} (ha : a ∈ SqueezedShellings.ideal I) (hb : b ∈ SqueezedShellings.ideal I) :
  SqueezedShellings.ballLT 1 tot I b a ↔ a 0 < b 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.remark_4_8

/--
info: 'SqueezedShellings.remark_4_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.remark_4_8

/--
info: SqueezedShellings.notation_4_9 {s n j : ℕ} {I : Finset (Fin (s + j) → ℕ)} {a : Fin (s + j)
    → ℕ}
  (hI : I ⊆ SqueezedShellings.family n (s + j)) (hanti : IsAntichain (fun (x1 x2 : Fin (s + j) →
    ℕ) => x1 ≤ x2) ↑I)
  (ha : a ∈ SqueezedShellings.family n (s + j)) :
  (SqueezedShellings.towerTuple j a = fun (q : Fin s) =>
      SqueezedShellings.tailFrom j a q - SqueezedShellings.lastVtx j a) ∧
    SqueezedShellings.towerAntichain j I a =
      SqueezedShellings.phi (SqueezedShellings.lastVtx j a) (SqueezedShellings.restrict s
    (SqueezedShellings.pre j a) I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.notation_4_9

/--
info: 'SqueezedShellings.notation_4_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.notation_4_9

/--
info: def TopComb.Squeezed.raiseFrom : {t : ℕ} → ℕ → (Fin t → ℕ) → Fin t → ℕ :=
fun {t : ℕ} (i : ℕ) (a : Fin t → ℕ) (q : Fin t) => if ↑q < i then a q else a q + 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.raiseFrom

/--
info: 'TopComb.Squeezed.raiseFrom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.raiseFrom

/--
info: def SqueezedShellings.mIndex : {t : ℕ} → Finset (Fin t → ℕ) → (Fin t → ℕ) → ℕ :=
fun {t : ℕ} (I : Finset (Fin t → ℕ)) (a : Fin t → ℕ) =>
  sInf {i : ℕ | TopComb.Squeezed.raiseFrom i a ∈ SqueezedShellings.ideal I}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SqueezedShellings.mIndex

/--
info: 'SqueezedShellings.mIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.mIndex

/--
info: SqueezedShellings.lemma_B_1 {s j : ℕ} {I : Finset (Fin (s + j) → ℕ)} {a : Fin (s + j) → ℕ}
  (ha : a ∈ SqueezedShellings.ideal I) :
  (j < SqueezedShellings.mIndex I a →
      SqueezedShellings.tailFrom j a ∈
        SqueezedShellings.idealFrom (SqueezedShellings.restrict s (SqueezedShellings.pre j a) I)
            (SqueezedShellings.lastVtx j a + 1) \
          SqueezedShellings.idealFrom
            (SqueezedShellings.sub (SqueezedShellings.restrict s (SqueezedShellings.pre j a) I))
            (SqueezedShellings.lastVtx j a + 1)) ∧
    (j = SqueezedShellings.mIndex I a →
      SqueezedShellings.tailFrom j a ∈
        SqueezedShellings.idealFrom (SqueezedShellings.sub (SqueezedShellings.restrict s
    (SqueezedShellings.pre j a) I))
          (SqueezedShellings.lastVtx j a + 1))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_B_1

/--
info: 'SqueezedShellings.lemma_B_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_B_1

/--
info: SqueezedShellings.lemma_B_2 {s j : ℕ} {I : Finset (Fin (s + j) → ℕ)} {a b : Fin (s + j) →
    ℕ} {p : Fin (s + j)}
  (ha : a ∈ SqueezedShellings.ideal I)
  (hcase : ¬(a ∉ SqueezedShellings.ideal (SqueezedShellings.sub I) ∧ 1 ∈ TopComb.Squeezed.facet
    a))
  (hp : ↑p + 1 < SqueezedShellings.mIndex I a) (hb : TopComb.Squeezed.IsSpaced b)
  (hG : TopComb.Squeezed.facet b = SqueezedShellings.GB (s + j) I a (a p + 1))
  (hj : ∀ (q : Fin (s + j)), ↑q < j → b q = a q) :
  SqueezedShellings.tailFrom j b ∈
    SqueezedShellings.idealFrom (SqueezedShellings.restrict s (SqueezedShellings.pre j a) I)
        (SqueezedShellings.lastVtx j a + 1) \
      SqueezedShellings.idealFrom (SqueezedShellings.sub (SqueezedShellings.restrict s
    (SqueezedShellings.pre j a) I))
        (SqueezedShellings.lastVtx j a + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_B_2

/--
info: 'SqueezedShellings.lemma_B_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_B_2

/--
info: SqueezedShellings.lemma_B_3 {s j : ℕ} {I J : Finset (Fin (s + j) → ℕ)} {a b : Fin (s + j) →
    ℕ} {p : Fin (s + j)}
  (ha : a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J)
  (hcase : ¬(a ∉ SqueezedShellings.ideal (SqueezedShellings.sub I) ∧ 1 ∈ TopComb.Squeezed.facet
    a))
  (hp : SqueezedShellings.mIndex I a < ↑p + 1) (hb : TopComb.Squeezed.IsSpaced b)
  (hG : TopComb.Squeezed.facet b = SqueezedShellings.GB (s + j) I a (a p))
  (hj : ∀ (q : Fin (s + j)), ↑q < j → b q = a q) :
  SqueezedShellings.tailFrom j b ∈
      SqueezedShellings.idealFrom (SqueezedShellings.restrict s (SqueezedShellings.pre j a) I)
          (SqueezedShellings.lastVtx j a + 1) \
        SqueezedShellings.idealFrom (SqueezedShellings.restrict s (SqueezedShellings.pre j a) J)
          (SqueezedShellings.lastVtx j a + 1) ∧
    (j < SqueezedShellings.mIndex I a →
      SqueezedShellings.tailFrom j b ∈
        SqueezedShellings.idealFrom (SqueezedShellings.restrict s (SqueezedShellings.pre j a) I)
            (SqueezedShellings.lastVtx j a + 1) \
          SqueezedShellings.idealFrom
            (SqueezedShellings.sub (SqueezedShellings.restrict s (SqueezedShellings.pre j a) I))
            (SqueezedShellings.lastVtx j a + 1))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_B_3

/--
info: 'SqueezedShellings.lemma_B_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_B_3

/--
info: SqueezedShellings.lemma_B_4 {t : ℕ} {I : Finset (Fin (t + 1) → ℕ)} {a b : Fin (t + 1) → ℕ}
  (ha : a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal (SqueezedShellings.sub I)) (h1 :
    1 < a 0)
  (hb : b ∈ SqueezedShellings.ideal I) (hX : SqueezedShellings.XB (t + 1) I a ⊆
    TopComb.Squeezed.facet b)
  (h0 : b 0 < a 0) : b ∈ SqueezedShellings.ideal (SqueezedShellings.sub I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.lemma_B_4

/--
info: 'SqueezedShellings.lemma_B_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.lemma_B_4

/--
info: SqueezedShellings.proposition_4_13 {t n : ℕ} {tot : List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin s
    → ℕ) → Prop}
  {I J : Finset (Fin t → ℕ)} {a : Fin t → ℕ} (hI : I ⊆ SqueezedShellings.family n t) (hJI :
    SqueezedShellings.Prec J I)
  (h : SqueezedShellings.IsTotalOrderFamily n t tot) (ha : a ∈ SqueezedShellings.ideal I \
    SqueezedShellings.ideal J)
  {x : ℕ} (hx : x ∈ SqueezedShellings.XB t I a) :
  ∃ b ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J,
    TopComb.Squeezed.facet b = SqueezedShellings.GB t I a x ∧
      (TopComb.Squeezed.facet a).erase x ⊆ TopComb.Squeezed.facet b ∧ SqueezedShellings.ballLT t
    tot I b a
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_4_13

/--
info: 'SqueezedShellings.proposition_4_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_4_13

/--
info: SqueezedShellings.proposition_4_14 {t n : ℕ} {tot : List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin s
    → ℕ) → Prop}
  {I J : Finset (Fin t → ℕ)} {a b : Fin t → ℕ} (hI : I ⊆ SqueezedShellings.family n t)
  (h : SqueezedShellings.IsTotalOrderFamily n t tot) (ha : a ∈ SqueezedShellings.ideal I \
    SqueezedShellings.ideal J)
  (hb : b ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J) (hlt :
    SqueezedShellings.ballLT t tot I b a) :
  ¬SqueezedShellings.XB t I a ⊆ TopComb.Squeezed.facet b
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.proposition_4_14

/--
info: 'SqueezedShellings.proposition_4_14' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.proposition_4_14

/--
info: SqueezedShellings.isRestrictionFace_XB {t n : ℕ} {I J : Finset (Fin t → ℕ)}
  {tot : List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin s → ℕ) → Prop} (ht : 1 ≤ t) (hI : I ⊆
    SqueezedShellings.family n t)
  (hJI : SqueezedShellings.Prec J I) (h : SqueezedShellings.IsTotalOrderFamily n t tot) {m : ℕ}
    {e : Fin m → Fin t → ℕ}
  (he :
    SqueezedShellings.IsIncreasingList (↑(SqueezedShellings.ideal I \ SqueezedShellings.ideal J))
      (SqueezedShellings.ballLT t tot I) e)
  (j : Fin m) :
  TopComb.Shelling.IsRestrictionFace (fun (j : Fin m) => TopComb.Squeezed.facet (e j)) j
    (SqueezedShellings.XB t I (e j))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.isRestrictionFace_XB

/--
info: 'SqueezedShellings.isRestrictionFace_XB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.isRestrictionFace_XB

/--
info: SqueezedShellings.theorem_4_10 {t n : ℕ} {I J : Finset (Fin t → ℕ)}
  {tot : List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin s → ℕ) → Prop} (ht : 1 ≤ t) (hI : I ⊆
    SqueezedShellings.family n t)
  (hne : I.Nonempty) (hJI : SqueezedShellings.Prec J I) (h : SqueezedShellings.IsTotalOrderFamily
    n t tot) :
  SqueezedShellings.IsSimplicialBall (SqueezedShellings.relBall I J) (2 * t - 1) ∧
    (SqueezedShellings.relBall I J).IsShellable (2 * t - 1) ∧
      (IsStrictTotalOrder ↥(SqueezedShellings.ideal I \ SqueezedShellings.ideal J)
          fun (b a : ↥(SqueezedShellings.ideal I \ SqueezedShellings.ideal J)) =>
          SqueezedShellings.ballLT t tot I ↑b ↑a) ∧
        ∀ (m : ℕ) (e : Fin m → Fin t → ℕ),
          SqueezedShellings.IsIncreasingList (↑(SqueezedShellings.ideal I \
    SqueezedShellings.ideal J))
              (SqueezedShellings.ballLT t tot I) e →
            SqueezedShellings.IsShellingOf (SqueezedShellings.relBall I J) (2 * t - 1) fun (j :
    Fin m) =>
              TopComb.Squeezed.facet (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_4_10

/--
info: 'SqueezedShellings.theorem_4_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_4_10

/--
info: TopComb.Squeezed.isCombinatorialBall_relativeBall {t : ℕ} {D E : Finset (Fin t → ℕ)}
  (hD : TopComb.Squeezed.IsInitialSet D) (hE : TopComb.Squeezed.IsInitialSet E) (hED : E ⊆
    TopComb.Squeezed.lowered D)
  (ht : 1 ≤ t) (hne : D.Nonempty) :
  (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E))).IsCombinatorialBall
    (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isCombinatorialBall_relativeBall

/--
info: 'TopComb.Squeezed.isCombinatorialBall_relativeBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isCombinatorialBall_relativeBall

/--
info: TopComb.Squeezed.isCombinatorialSphere_boundary {t : ℕ} {D E : Finset (Fin t → ℕ)}
  (hD : TopComb.Squeezed.IsInitialSet D) (hE : TopComb.Squeezed.IsInitialSet E) (hED : E ⊆
    TopComb.Squeezed.lowered D)
  (ht : 1 ≤ t) (hne : D.Nonempty) :
  ((PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E))).pseudomanifoldBoundary
        (2 * t - 1)).IsCombinatorialSphere
    (2 * t - 2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isCombinatorialSphere_boundary

/--
info: 'TopComb.Squeezed.isCombinatorialSphere_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isCombinatorialSphere_boundary

/--
info: SqueezedShellings.theorem_2_4 {t : ℕ} (ht : 1 ≤ t) (I : Finset (Fin t → ℕ)) :
  (SqueezedShellings.ball I).IsShellable (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.theorem_2_4

/--
info: 'SqueezedShellings.theorem_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.theorem_2_4

/--
info: SqueezedShellings.remark_4_15 {t : ℕ} {I J : Finset (Fin t → ℕ)} (ht : 1 ≤ t) (hJI :
    SqueezedShellings.Prec J I)
  (hne : (SqueezedShellings.ideal I).Nonempty) :
  (∀ a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal J, (SqueezedShellings.XB t I a).card
    ≤ t) ∧
    (∀ (i : ℕ), t < i → (SqueezedShellings.relBall I J).hNumber (2 * t) i = 0) ∧
      ∀ σ ∈ SqueezedShellings.relBall I J, σ.card + t + 1 ≤ 2 * t → σ ∈
    SqueezedShellings.relSphere I J
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.remark_4_15

/--
info: 'SqueezedShellings.remark_4_15' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.remark_4_15

/--
info: SqueezedShellings.remark_4_15_sub {t : ℕ} {I : Finset (Fin t → ℕ)} (ht : 1 ≤ t)
  (hne : (SqueezedShellings.ideal I).Nonempty) :
  (∀ a ∈ SqueezedShellings.ideal I \ SqueezedShellings.ideal (SqueezedShellings.sub I),
      (SqueezedShellings.XB t I a).card < t) ∧
    (∀ (i : ℕ), t ≤ i → (SqueezedShellings.relBall I (SqueezedShellings.sub I)).hNumber (2 * t) i
    = 0) ∧
      ∀ σ ∈ SqueezedShellings.relBall I (SqueezedShellings.sub I),
        σ.card + (t - 1) + 1 ≤ 2 * t → σ ∈ SqueezedShellings.relSphere I (SqueezedShellings.sub I)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check SqueezedShellings.remark_4_15_sub

/--
info: 'SqueezedShellings.remark_4_15_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SqueezedShellings.remark_4_15_sub

/-! ### The equations of the recursive definitions -/

namespace SqueezedShellings

open Finset TopComb.Squeezed

variable {s t : ℕ} (tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop)

example (I : Finset (Fin 0 → ℕ)) (b a : Fin 0 → ℕ) : ballLT 0 tot I b a ↔ False := Iff.rfl

example (I : Finset (Fin (t + 1) → ℕ)) (b a : Fin (t + 1) → ℕ) : ballLT (t + 1) tot I b a ↔
    (b ∉ ideal (sub I) ∧ a ∈ ideal (sub I)) ∨
    (b ∈ ideal (sub I) ∧ a ∈ ideal (sub I) ∧ tot [] (t + 1) a b) ∨
    (b ∉ ideal (sub I) ∧ a ∉ ideal (sub I) ∧ b 0 < a 0) ∨
    (b ∉ ideal (sub I) ∧ a ∉ ideal (sub I) ∧ b 0 = a 0 ∧
      ballLT t (fun l => tot (a 0 :: l)) (next (a 0) I) (shiftTail b) (shiftTail a)) := Iff.rfl

example (I : Finset (Fin 0 → ℕ)) (a : Fin 0 → ℕ) : XB 0 I a = ∅ := rfl

open Classical in
example (I : Finset (Fin (t + 1) → ℕ)) (a : Fin (t + 1) → ℕ) : XB (t + 1) I a =
    if a ∉ ideal (sub I) ∧ a 0 = 1 then (XB t (next 1 I) (shiftTail a)).image (· + 2)
    else ((univ.filter fun p : Fin (t + 1) => (p : ℕ) + 1 < mIndex I a).image fun p => a p + 1) ∪
      (univ.filter fun p : Fin (t + 1) => mIndex I a < (p : ℕ) + 1).image a := by
  rw [XB]

example (I : Finset (Fin 0 → ℕ)) (a : Fin 0 → ℕ) (x : ℕ) : GB 0 I a x = ∅ := rfl

open Classical in
example (I : Finset (Fin (t + 1) → ℕ)) (a : Fin (t + 1) → ℕ) (x : ℕ) : GB (t + 1) I a x =
    if a ∉ ideal (sub I) ∧ a 0 = 1 then
      {1, 2} ∪ (GB t (next 1 I) (shiftTail a) (x - 2)).image (· + 2)
    else if ∃ p : Fin (t + 1), (p : ℕ) + 1 < mIndex I a ∧ x = a p + 1 then setL (facet a) x
    else setR (facet a) x := rfl

/-! The order on the tuples of length `s` that is induced by an order on the tuples of length `t`
after the removal of the pairs with the left ends `l`. -/

example (r : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (b a : Fin t → ℕ) :
    induced t r [] t b a ↔ r b a := by
  rw [induced.eq_def]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

example (r : (Fin (t + 1) → ℕ) → (Fin (t + 1) → ℕ) → Prop) (k : ℕ) (l : List ℕ) (b a : Fin s → ℕ) :
    induced (t + 1) r (k :: l) s b a ↔
      induced t (fun b a => r (consShift k b) (consShift k a)) l s b a := Iff.rfl

example (a : Fin (s + 0) → ℕ) : towerTuple 0 a = a := rfl

example (j : ℕ) (a : Fin (s + (j + 1)) → ℕ) :
    towerTuple (j + 1) a = towerTuple j (shiftTail (t := s + j) a) := rfl

example (I : Finset (Fin (s + 0) → ℕ)) (a : Fin (s + 0) → ℕ) : towerAntichain 0 I a = I := rfl

example (j : ℕ) (I : Finset (Fin (s + (j + 1)) → ℕ)) (a : Fin (s + (j + 1)) → ℕ) :
    towerAntichain (j + 1) I a =
      towerAntichain j (next (t := s + j) (a 0) I) (shiftTail (t := s + j) a) := rfl

/-! ### An example that satisfies the hypotheses of Theorems 3.12 and 4.10

Here `t = 2`, `n = 5`, the antichain `I` consists of `{2, 3, 4, 5}` and `J` of `{1, 2, 3, 4}`. -/

/-- The antichain with the element `{2, 3, 4, 5}`. -/
def exampleI : Finset (Fin 2 → ℕ) := {![2, 4]}

/-- The antichain with the element `{1, 2, 3, 4}`. -/
def exampleJ : Finset (Fin 2 → ℕ) := {![1, 3]}

theorem exampleI_subset : exampleI ⊆ family 5 2 := by decide +kernel

theorem exampleJ_subset : exampleJ ⊆ family 5 2 := by decide +kernel

theorem exampleJ_prec : Prec exampleJ exampleI := by
  have h : sub exampleI = exampleJ := by decide +kernel
  rw [Prec, h]

theorem mem_ideal_singleton {a b : Fin 2 → ℕ} (n : ℕ) (h : a ∈ family n 2) :
    a ∈ ideal {b} ↔ a ≤ b := by
  rw [mem_ideal]
  exact ⟨fun ⟨_, c, hc, h⟩ => Finset.mem_singleton.1 hc ▸ h,
    fun h' => ⟨(mem_family.1 h).1, b, Finset.mem_singleton_self b, h'⟩⟩

/-- The facet `{1, 2, 4, 5}` belongs to `B(I, J)`. -/
theorem example_mem : (![1, 4] : Fin 2 → ℕ) ∈ ideal exampleI \ ideal exampleJ := by
  have h : ![1, 4] ∈ family 5 2 := by decide +kernel
  rw [mem_sdiff, exampleI, exampleJ, mem_ideal_singleton 5 h, mem_ideal_singleton 5 h]
  decide

/-- The facet `{1, 2, 3, 4}` belongs to `B(J)`. -/
theorem exampleJ_nonempty : (ideal exampleJ).Nonempty :=
  ideal_nonempty exampleJ_subset (by decide)

theorem example_totalOrder : IsTotalOrderFamily 5 2 fun _ _ => RevLex :=
  isTotalOrderFamily_const fun _ _ _ => isLinearExtension_revLex _

/-- The hypotheses of Theorem 4.10 hold, there is an enumeration of the facets, and it is a shelling
order. -/
example : ∃ (m : ℕ) (e : Fin m → Fin 2 → ℕ),
    IsIncreasingList (ideal exampleI \ ideal exampleJ : Finset _)
      (ballLT 2 (fun _ _ => RevLex) exampleI) e ∧
    IsShellingOf (relBall exampleI exampleJ) 3 fun j => facet (e j) := by
  obtain ⟨m, e, he⟩ := exists_ball_list exampleI_subset example_totalOrder exampleJ
  exact ⟨m, e, he, (theorem_4_10 (by decide) exampleI_subset (by decide) exampleJ_prec
    example_totalOrder).2.2.2 m e he⟩

/-- The hypotheses of Theorem 3.12 hold. -/
example : IsSimplicialSphere (relSphere exampleI exampleJ) 2 :=
  (theorem_3_12 (by decide) exampleJ_prec ⟨_, (mem_sdiff.1 example_mem).1⟩).1

/-- A subset of the facets of a squeezed sphere has an increasing list. -/
theorem exists_list {I : Finset (Fin t → ℕ)} {r : (Fin t → ℕ) → (Fin t → ℕ) → Prop}
    (h : IsLinearExtension (ideal I) r) (P : (Fin t → ℕ) × Fin (2 * t) → Prop) :
    ∃ m, ∃ e : Fin m → (Fin t → ℕ) × Fin (2 * t),
      IsIncreasingList {x ∈ sphereIndex I | P x} (sphereLT r) e := by
  obtain ⟨m, e, he⟩ := exists_sphere_list h
  have hfin : (sphereIndex I).Finite := he.1 ▸ Set.finite_range e
  have := isStrictTotalOrder_sphereLT h
  refine exists_isIncreasingList (hfin.subset (Set.sep_subset _ _)) ?_
  exact RelEmbedding.isStrictTotalOrder
    (s := fun y x : sphereIndex I => sphereLT r y.1 x.1)
    ⟨⟨fun x => ⟨x.1, x.2.1⟩, fun x y h => Subtype.ext (congrArg (fun z => z.1) h)⟩, Iff.rfl⟩

/-- The hypotheses of the version of Theorem 3.12 with the shelling order hold: the two lists of
facets exist, and together they form a shelling order. -/
example : ∃ (k n : ℕ) (g : Fin k → (Fin 2 → ℕ) × Fin (2 * 2))
    (e : Fin n → (Fin 2 → ℕ) × Fin (2 * 2)),
    IsIncreasingList {x ∈ sphereIndex exampleJ | del x ∈ U₂ exampleJ} (sphereLT RevLex) g ∧
    IsIncreasingList {x ∈ sphereIndex exampleI | del x ∉ U₁₁ exampleI exampleJ}
      (sphereLT (orderJ RevLex exampleI exampleJ)) e ∧
    IsShellingOf (relSphere exampleI exampleJ) 2
      (Fin.append (fun i => del (g i.rev)) fun j => del (e j)) := by
  obtain ⟨k, g, hg⟩ := exists_list (isLinearExtension_revLex (ideal exampleJ)) fun x =>
    del x ∈ U₂ exampleJ
  obtain ⟨n, e, he⟩ := exists_list (proposition_3_7 exampleI exampleJ) fun x =>
    del x ∉ U₁₁ exampleI exampleJ
  exact ⟨k, n, g, e, hg, he, theorem_3_12_order (by decide) exampleJ_prec exampleJ_nonempty
    (isLinearExtension_revLex _) (isLinearExtension_revLex _) hg he⟩

/-! ### An example with empty `J`

Here `t = 2`, `n = 6`, the antichain `I` consists of `{3, 4, 5, 6}`, and `J` is empty. Conditions 1, 2
and 3 of Definition 4.7 occur. -/

/-- The antichain with the element `{3, 4, 5, 6}`. -/
def exampleK : Finset (Fin 2 → ℕ) := {![3, 5]}

theorem exampleK_subset : exampleK ⊆ family 6 2 := by decide +kernel

theorem example_totalOrder' : IsTotalOrderFamily 6 2 fun _ _ => RevLex :=
  isTotalOrderFamily_const fun _ _ _ => isLinearExtension_revLex _

/-- The hypotheses of Theorem 4.10 hold for empty `J`. -/
example : ∃ (m : ℕ) (e : Fin m → Fin 2 → ℕ),
    IsIncreasingList (ideal exampleK \ ideal ∅ : Finset _)
      (ballLT 2 (fun _ _ => RevLex) exampleK) e ∧
    IsShellingOf (relBall exampleK ∅) 3 fun j => facet (e j) := by
  obtain ⟨m, e, he⟩ := exists_ball_list exampleK_subset example_totalOrder' ∅
  exact ⟨m, e, he, (theorem_4_10 (by decide) exampleK_subset (by decide) (prec_empty _)
    example_totalOrder').2.2.2 m e he⟩

theorem mem_exampleK {a : Fin 2 → ℕ} (h : a ∈ family 6 2) : a ∈ ideal exampleK \ ideal ∅ ↔
    a ≤ ![3, 5] := by
  rw [ideal_empty, sdiff_empty, exampleK, mem_ideal_singleton 6 h]

theorem mem_sub_exampleK {a : Fin 2 → ℕ} (h : a ∈ family 6 2) : a ∈ ideal (sub exampleK) ↔
    a ≤ ![2, 4] := by
  rw [show sub exampleK = {![2, 4]} by decide +kernel, mem_ideal_singleton 6 h]

/-- The sets `{1, 2, 3, 4}`, `{1, 2, 4, 5}`, `{1, 2, 5, 6}`, `{2, 3, 5, 6}` are facets of `B(I)`, and
the first two belong to `B(I - 1)`. -/
theorem exampleK_facets :
    (∀ a ∈ ({![1, 3], ![1, 4], ![1, 5], ![2, 5]} : Finset (Fin 2 → ℕ)),
      a ∈ ideal exampleK \ ideal ∅) ∧
    ![1, 3] ∈ ideal (sub exampleK) ∧ ![1, 4] ∈ ideal (sub exampleK) ∧
      ![1, 5] ∉ ideal (sub exampleK) ∧ ![2, 5] ∉ ideal (sub exampleK) := by
  have h : ∀ a ∈ ({![1, 3], ![1, 4], ![1, 5], ![2, 5]} : Finset (Fin 2 → ℕ)),
      a ∈ family 6 2 ∧ a ≤ ![3, 5] := by decide +kernel
  refine ⟨fun a ha => (mem_exampleK (h a ha).1).2 (h a ha).2, ?_⟩
  rw [mem_sub_exampleK (h _ (by simp)).1, mem_sub_exampleK (h _ (by simp)).1,
    mem_sub_exampleK (h _ (by simp)).1, mem_sub_exampleK (h _ (by simp)).1]
  decide

/-- Condition 1 of Definition 4.7: `{1, 2, 5, 6} <_B {1, 2, 4, 5}`. -/
example : ballLT 2 (fun _ _ => RevLex) exampleK ![1, 5] ![1, 4] :=
  .inl ⟨exampleK_facets.2.2.2.1, exampleK_facets.2.2.1⟩

/-- Condition 2 of Definition 4.7: `{1, 2, 4, 5} <_B {1, 2, 3, 4}`. -/
example : ballLT 2 (fun _ _ => RevLex) exampleK ![1, 4] ![1, 3] :=
  .inr (.inl ⟨exampleK_facets.2.2.1, exampleK_facets.2.1, 1, by decide, by decide⟩)

/-- Condition 3 of Definition 4.7: `{1, 2, 5, 6} <_B {2, 3, 5, 6}`. -/
example : ballLT 2 (fun _ _ => RevLex) exampleK ![1, 5] ![2, 5] :=
  .inr (.inr (.inl ⟨exampleK_facets.2.2.2.1, exampleK_facets.2.2.2.2, by decide⟩))

end SqueezedShellings
