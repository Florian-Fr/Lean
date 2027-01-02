import TopComb.SqueezedComplexes.Boundary
import TopComb.SqueezedComplexes.SphereShelling
import TopComb.SqueezedComplexes.BallShelling
import TopComb.SqueezedComplexes.RelativeBalls
import TopComb.SqueezedComplexes.RelativeSpheres
import TopComb.SqueezedComplexes.Stacked

/-! # Statements and axioms: squeezed balls and spheres

The statements of the principal results on relative squeezed balls and spheres, the definitions in
them, and the axioms of each. From the formalization of arXiv:2607.20717. -/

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
info: def PreAbstractSimplicialComplex.IsWeakPseudomanifold.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, K.IsRidge d ρ → (K.incidentFacets d ρ).encard ≤ 2
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsWeakPseudomanifold

/--
info: 'PreAbstractSimplicialComplex.IsWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsWeakPseudomanifold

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
info: def TopComb.Squeezed.pushLeft : {t : ℕ} → (Fin t → ℕ) → Fin t → Fin t → ℕ :=
fun {t : ℕ} (a : Fin t → ℕ) (i p : Fin t) => if p ≤ i ∧ a p + 2 * (↑i - ↑p) = a i then a p - 1
    else a p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.pushLeft

/--
info: 'TopComb.Squeezed.pushLeft' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.pushLeft

/--
info: def TopComb.Squeezed.pushRight : {t : ℕ} → (Fin t → ℕ) → Fin t → Fin t → ℕ :=
fun {t : ℕ} (a : Fin t → ℕ) (i p : Fin t) => if i ≤ p ∧ a p = a i + 2 * (↑p - ↑i) then a p + 1
    else a p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.pushRight

/--
info: 'TopComb.Squeezed.pushRight' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.pushRight

/--
info: def TopComb.Squeezed.ridge : {t : ℕ} → (Fin t → ℕ) × Fin t × Bool → Finset ℕ :=
fun {t : ℕ} (x : (Fin t → ℕ) × Fin t × Bool) => (TopComb.Squeezed.facet x.1).erase
    (TopComb.Squeezed.vertex x.1 x.2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.ridge

/--
info: 'TopComb.Squeezed.ridge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.ridge

/--
info: def TopComb.Squeezed.neighbor : {t : ℕ} → (Fin t → ℕ) × Fin t × Bool → Fin t → ℕ :=
fun {t : ℕ} (x : (Fin t → ℕ) × Fin t × Bool) =>
  if x.2.2 = true then TopComb.Squeezed.pushLeft x.1 x.2.1 else TopComb.Squeezed.pushRight x.1
    x.2.1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.neighbor

/--
info: 'TopComb.Squeezed.neighbor' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.neighbor

/--
info: def TopComb.Squeezed.boundaryRidges : {t : ℕ} → Finset (Fin t → ℕ) → Finset ((Fin t → ℕ) ×
    Fin t × Bool) :=
fun {t : ℕ} (A : Finset (Fin t → ℕ)) => {x ∈ A ×ˢ Finset.univ | TopComb.Squeezed.neighbor x ∉ A}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.boundaryRidges

/--
info: 'TopComb.Squeezed.boundaryRidges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.boundaryRidges

/--
info: TopComb.Squeezed.isWeakPseudomanifold_complex {t : ℕ} {A : Finset (Fin t → ℕ)}
  (hA : ∀ a ∈ A, TopComb.Squeezed.IsAdmissible a) (ht : 1 ≤ t) :
  (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet
    A)).IsWeakPseudomanifold (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isWeakPseudomanifold_complex

/--
info: 'TopComb.Squeezed.isWeakPseudomanifold_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isWeakPseudomanifold_complex

/--
info: TopComb.Squeezed.pseudomanifoldBoundary_complex {t : ℕ} {A : Finset (Fin t → ℕ)}
  (hA : ∀ a ∈ A, TopComb.Squeezed.IsAdmissible a) (ht : 1 ≤ t) :
  (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet
    A)).pseudomanifoldBoundary
      (2 * t - 1) =
    PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.ridge
    (TopComb.Squeezed.boundaryRidges A))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.pseudomanifoldBoundary_complex

/--
info: 'TopComb.Squeezed.pseudomanifoldBoundary_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.pseudomanifoldBoundary_complex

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
info: structure TopComb.Squeezed.IsInitialSet {t : ℕ} (D : Finset (Fin t → ℕ)) : Prop
number of parameters: 2
fields:
  TopComb.Squeezed.IsInitialSet.isAdmissible : ∀ a ∈ D, TopComb.Squeezed.IsAdmissible a
  TopComb.Squeezed.IsInitialSet.mem_of_le : ∀ a ∈ D, ∀ (b : Fin t → ℕ),
    TopComb.Squeezed.IsAdmissible b → b ≤ a → b ∈ D
constructor:
  TopComb.Squeezed.IsInitialSet.mk {t : ℕ} {D : Finset (Fin t → ℕ)}
    (isAdmissible : ∀ a ∈ D, TopComb.Squeezed.IsAdmissible a)
    (mem_of_le : ∀ a ∈ D, ∀ (b : Fin t → ℕ), TopComb.Squeezed.IsAdmissible b → b ≤ a → b ∈ D) :
    TopComb.Squeezed.IsInitialSet D
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.IsInitialSet

/--
info: 'TopComb.Squeezed.IsInitialSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsInitialSet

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
info: TopComb.Squeezed.isLinearExtension_revLex {t : ℕ} (S : Finset (Fin t → ℕ)) :
  TopComb.Squeezed.IsLinearExtension S TopComb.Squeezed.RevLex
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isLinearExtension_revLex

/--
info: 'TopComb.Squeezed.isLinearExtension_revLex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isLinearExtension_revLex

/--
info: def TopComb.Squeezed.AgreeFrom : {t : ℕ} → Fin t → (Fin t → ℕ) → (Fin t → ℕ) → Prop :=
fun {t : ℕ} (i : Fin t) (b a : Fin t → ℕ) => ∀ (p : Fin t), i ≤ p → b p = a p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.AgreeFrom

/--
info: 'TopComb.Squeezed.AgreeFrom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.AgreeFrom

/--
info: def TopComb.Squeezed.ridgeLT : {t : ℕ} →
  ((Fin t → ℕ) → (Fin t → ℕ) → Prop) → (Fin t → ℕ) × Fin t × Bool → (Fin t → ℕ) × Fin t × Bool →
    Prop :=
fun {t : ℕ} (tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (y x : (Fin t → ℕ) × Fin t × Bool) =>
  x.2.2 = false ∧ y.2.2 = true ∨
    x.2.2 = true ∧ y.2.2 = true ∧ tot y.1 x.1 ∨
      x.2.2 = true ∧ y.2.2 = true ∧ y.1 = x.1 ∧ x.2.1 < y.2.1 ∨
        x.2.2 = false ∧
            y.2.2 = false ∧ x.2.1 = y.2.1 ∧ TopComb.Squeezed.AgreeFrom y.2.1 y.1 x.1 ∧
    TopComb.Squeezed.RevLex y.1 x.1 ∨
          x.2.2 = false ∧ y.2.2 = false ∧ x.2.1 < y.2.1 ∧ TopComb.Squeezed.AgreeFrom x.2.1 y.1
    x.1 ∨
            x.2.2 = false ∧
                y.2.2 = false ∧ TopComb.Squeezed.AgreeFrom y.2.1 y.1 x.1 ∧
    ¬TopComb.Squeezed.AgreeFrom x.2.1 y.1 x.1 ∨
              x.2.2 = false ∧
                y.2.2 = false ∧
                  ¬TopComb.Squeezed.AgreeFrom x.2.1 y.1 x.1 ∧
                    ¬TopComb.Squeezed.AgreeFrom y.2.1 y.1 x.1 ∧ TopComb.Squeezed.RevLex x.1 y.1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.ridgeLT

/--
info: 'TopComb.Squeezed.ridgeLT' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.ridgeLT

/--
info: TopComb.Squeezed.isStrictTotalOrder_ridgeLT {t : ℕ} {tot : (Fin t → ℕ) → (Fin t → ℕ) →
    Prop} {D : Finset (Fin t → ℕ)}
  (h : TopComb.Squeezed.IsLinearExtension D tot) :
  IsStrictTotalOrder ↥(TopComb.Squeezed.boundaryRidges D) fun (y x :
    ↥(TopComb.Squeezed.boundaryRidges D)) =>
    TopComb.Squeezed.ridgeLT tot ↑y ↑x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isStrictTotalOrder_ridgeLT

/--
info: 'TopComb.Squeezed.isStrictTotalOrder_ridgeLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isStrictTotalOrder_ridgeLT

/--
info: def TopComb.Squeezed.InRun : {t : ℕ} → (Fin t → ℕ) → Fin t → Fin t → Prop :=
fun {t : ℕ} (a : Fin t → ℕ) (i p : Fin t) => i ≤ p ∧ a p = a i + 2 * (↑p - ↑i)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.InRun

/--
info: 'TopComb.Squeezed.InRun' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.InRun

/--
info: def TopComb.Squeezed.sphereFace : {t : ℕ} → (Fin t → ℕ) × Fin t × Bool → Finset ℕ :=
fun {t : ℕ} (x : (Fin t → ℕ) × Fin t × Bool) =>
  if x.2.2 = true then Finset.image (fun (p : Fin t) => x.1 p + 1) {p : Fin t | x.2.1 < p}
  else
    Finset.image (fun (p : Fin t) => x.1 p + 1) {p : Fin t | p ≤ x.2.1 ∨ TopComb.Squeezed.InRun
    x.1 x.2.1 p} ∪
      Finset.image x.1 {p : Fin t | x.2.1 < p}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.sphereFace

/--
info: 'TopComb.Squeezed.sphereFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.sphereFace

/--
info: TopComb.Squeezed.IsInitialSet.isShellingOrder_ridge {t : ℕ} {D : Finset (Fin t → ℕ)}
  {tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop} (hD : TopComb.Squeezed.IsInitialSet D)
  (htot : TopComb.Squeezed.IsLinearExtension D tot) {m : ℕ} {e : Fin m → (Fin t → ℕ) × Fin t ×
    Bool}
  (he : Set.range e = ↑(TopComb.Squeezed.boundaryRidges D))
  (hlt : ∀ (j k : Fin m), j < k → TopComb.Squeezed.ridgeLT tot (e j) (e k)) :
  (PreAbstractSimplicialComplex.IsShellingOrder (2 * t - 2) fun (j : Fin m) =>
    TopComb.Squeezed.ridge (e j)) ∧
    ∀ (j : Fin m),
      PreAbstractSimplicialComplex.restrictionSet (fun (j : Fin m) => TopComb.Squeezed.ridge (e
    j)) j =
        TopComb.Squeezed.sphereFace (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.IsInitialSet.isShellingOrder_ridge

/--
info: 'TopComb.Squeezed.IsInitialSet.isShellingOrder_ridge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsInitialSet.isShellingOrder_ridge

/--
info: TopComb.Squeezed.IsInitialSet.exists_ridge_enumeration {t : ℕ} {D : Finset (Fin t → ℕ)}
  {tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop} (htot : TopComb.Squeezed.IsLinearExtension D tot) :
  ∃ (e : Fin (TopComb.Squeezed.boundaryRidges D).card → (Fin t → ℕ) × Fin t × Bool),
    Set.range e = ↑(TopComb.Squeezed.boundaryRidges D) ∧
      ∀ (j k : Fin (TopComb.Squeezed.boundaryRidges D).card), j < k → TopComb.Squeezed.ridgeLT
    tot (e j) (e k)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.IsInitialSet.exists_ridge_enumeration

/--
info: 'TopComb.Squeezed.IsInitialSet.exists_ridge_enumeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsInitialSet.exists_ridge_enumeration

/--
info: TopComb.Squeezed.IsInitialSet.boundary_eq_ofFacets {t : ℕ} {D : Finset (Fin t → ℕ)}
  (hD : TopComb.Squeezed.IsInitialSet D) (ht : 1 ≤ t) {m : ℕ} {e : Fin m → (Fin t → ℕ) × Fin t ×
    Bool}
  (he : Set.range e = ↑(TopComb.Squeezed.boundaryRidges D)) :
  (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet
    D)).pseudomanifoldBoundary
      (2 * t - 1) =
    PreAbstractSimplicialComplex.ofFacets fun (j : Fin m) => TopComb.Squeezed.ridge (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.IsInitialSet.boundary_eq_ofFacets

/--
info: 'TopComb.Squeezed.IsInitialSet.boundary_eq_ofFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsInitialSet.boundary_eq_ofFacets

/--
info: TopComb.Squeezed.IsInitialSet.isShellable_boundary {t : ℕ} {D : Finset (Fin t → ℕ)}
  (hD : TopComb.Squeezed.IsInitialSet D) (ht : 1 ≤ t) :
  ((PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet
    D)).pseudomanifoldBoundary
        (2 * t - 1)).IsShellable
    (2 * t - 2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.IsInitialSet.isShellable_boundary

/--
info: 'TopComb.Squeezed.IsInitialSet.isShellable_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.IsInitialSet.isShellable_boundary

/--
info: def TopComb.Squeezed.lowered : {t : ℕ} → Finset (Fin t → ℕ) → Finset (Fin t → ℕ) :=
fun {t : ℕ} (D : Finset (Fin t → ℕ)) => {a ∈ D | (fun (q : Fin t) => a q + 1) ∈ D}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.lowered

/--
info: 'TopComb.Squeezed.lowered' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.lowered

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
info: def TopComb.Squeezed.slice : {t : ℕ} → Finset (Fin (t + 1) → ℕ) → ℕ → Finset (Fin t → ℕ) :=
fun {t : ℕ} (D : Finset (Fin (t + 1) → ℕ)) (k : ℕ) => Finset.image TopComb.Squeezed.shiftTail ({a
    ∈ D | a 0 = k})
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.slice

/--
info: 'TopComb.Squeezed.slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.slice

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
info: TopComb.Squeezed.isStrictTotalOrder_ballLT {t : ℕ} {tot : List ℕ → (s : ℕ) → (Fin s → ℕ) →
    (Fin s → ℕ) → Prop}
  {D S : Finset (Fin t → ℕ)} (hD : TopComb.Squeezed.IsInitialSet D) (h :
    TopComb.Squeezed.IsCompatible t tot D)
  (hS : S ⊆ D) : IsStrictTotalOrder ↥S fun (b a : ↥S) => TopComb.Squeezed.ballLT t tot D ↑b ↑a
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isStrictTotalOrder_ballLT

/--
info: 'TopComb.Squeezed.isStrictTotalOrder_ballLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isStrictTotalOrder_ballLT

/--
info: def TopComb.Squeezed.upperFace : {t : ℕ} → Finset (Fin t → ℕ) → (Fin t → ℕ) → Finset ℕ :=
fun {t : ℕ} (D : Finset (Fin t → ℕ)) (a : Fin t → ℕ) =>
  Finset.image (fun (p : Fin t) => a p + 1) {p : Fin t | TopComb.Squeezed.raiseFrom (↑p + 1) a ∉
    D} ∪
    Finset.image a {p : Fin t | TopComb.Squeezed.raiseFrom (↑p) a ∈ D}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.upperFace

/--
info: 'TopComb.Squeezed.upperFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.upperFace

/--
info: TopComb.Squeezed.isShellingOrder_facet {t : ℕ} {tot : List ℕ → (s : ℕ) → (Fin s → ℕ) → (Fin
    s → ℕ) → Prop}
  {D E : Finset (Fin t → ℕ)} (hD : TopComb.Squeezed.IsInitialSet D) (h :
    TopComb.Squeezed.IsCompatible t tot D)
  (hE : E ⊆ TopComb.Squeezed.lowered D) (hE' : ∀ b ∈ E, ∀ a ∈ D, a ≤ b → a ∈ E) (ht : 1 ≤ t) {m :
    ℕ}
  {e : Fin m → Fin t → ℕ} (he : Set.range e = ↑(D \ E))
  (hlt : ∀ (j k : Fin m), j < k → TopComb.Squeezed.ballLT t tot D (e j) (e k)) :
  (PreAbstractSimplicialComplex.IsShellingOrder (2 * t - 1) fun (j : Fin m) =>
    TopComb.Squeezed.facet (e j)) ∧
    ∀ (j : Fin m),
      PreAbstractSimplicialComplex.restrictionSet (fun (j : Fin m) => TopComb.Squeezed.facet (e
    j)) j =
        TopComb.Squeezed.ballFace t D (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isShellingOrder_facet

/--
info: 'TopComb.Squeezed.isShellingOrder_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isShellingOrder_facet

/--
info: TopComb.Squeezed.isCompatible_revLex {t : ℕ} {D : Finset (Fin t → ℕ)} (hD :
    TopComb.Squeezed.IsInitialSet D) :
  TopComb.Squeezed.IsCompatible t (fun (x : List ℕ) (x_1 : ℕ) => TopComb.Squeezed.RevLex) D
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isCompatible_revLex

/--
info: 'TopComb.Squeezed.isCompatible_revLex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isCompatible_revLex

/--
info: TopComb.Squeezed.isShellable_relativeBall {t : ℕ} {D E : Finset (Fin t → ℕ)} (hD :
    TopComb.Squeezed.IsInitialSet D)
  (hE : TopComb.Squeezed.IsInitialSet E) (hED : E ⊆ TopComb.Squeezed.lowered D) (ht : 1 ≤ t) :
  (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E))).IsShellable (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isShellable_relativeBall

/--
info: 'TopComb.Squeezed.isShellable_relativeBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isShellable_relativeBall

/--
info: def PreAbstractSimplicialComplex.IsCombinatorialBall.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (n : ℕ) =>
  ∃ (V : Finset ι), V.card = n + 1 ∧ K.StellarEquivalentUpToRelabeling
    (PreAbstractSimplicialComplex.simplex V)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsCombinatorialBall

/--
info: 'PreAbstractSimplicialComplex.IsCombinatorialBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsCombinatorialBall

/--
info: def PreAbstractSimplicialComplex.IsCombinatorialSphere.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (n : ℕ) =>
  ∃ (V : Finset ι), V.card = n + 2 ∧ K.StellarEquivalentUpToRelabeling
    (PreAbstractSimplicialComplex.simplexBoundary V)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsCombinatorialSphere

/--
info: 'PreAbstractSimplicialComplex.IsCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsCombinatorialSphere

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
info: def TopComb.Squeezed.blockOrder : {t : ℕ} →
  Finset (Fin t → ℕ) → ((Fin t → ℕ) → (Fin t → ℕ) → Prop) → (Fin t → ℕ) → (Fin t → ℕ) → Prop :=
fun {t : ℕ} (E : Finset (Fin t → ℕ)) (r : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (b a : Fin t → ℕ) =>
  b ∈ E ∧ a ∉ E ∨ b ∈ E ∧ a ∈ E ∧ r b a ∨ b ∉ E ∧ a ∉ E ∧ r b a
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Squeezed.blockOrder

/--
info: 'TopComb.Squeezed.blockOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.blockOrder

/--
info: TopComb.Squeezed.mem_ridges_sdiff_iff {t : ℕ} {D E : Finset (Fin t → ℕ)} (hD :
    TopComb.Squeezed.IsInitialSet D)
  (hE : TopComb.Squeezed.IsInitialSet E) (hED : E ⊆ TopComb.Squeezed.lowered D) (ρ : Finset ℕ) :
  (∃ x ∈ TopComb.Squeezed.boundaryRidges (D \ E), TopComb.Squeezed.ridge x = ρ) ↔
    (∃ x ∈ TopComb.Squeezed.boundaryRidges E, x.2.2 = false ∧ TopComb.Squeezed.ridge x = ρ) ∨
      ∃ x ∈ TopComb.Squeezed.boundaryRidges D, ¬(x.1 ∈ E ∧ x.2.2 = true) ∧ TopComb.Squeezed.ridge
    x = ρ
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.mem_ridges_sdiff_iff

/--
info: 'TopComb.Squeezed.mem_ridges_sdiff_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.mem_ridges_sdiff_iff

/--
info: TopComb.Squeezed.isShellingOrder_relativeSphere {t : ℕ} {D E : Finset (Fin t → ℕ)}
  {r r' : (Fin t → ℕ) → (Fin t → ℕ) → Prop} (hD : TopComb.Squeezed.IsInitialSet D)
  (hE : TopComb.Squeezed.IsInitialSet E) (hED : E ⊆ TopComb.Squeezed.lowered D) (ht : 1 ≤ t) (hne
    : E.Nonempty)
  (hr : TopComb.Squeezed.IsLinearExtension E r) (hr' : TopComb.Squeezed.IsLinearExtension D r')
    {k n : ℕ}
  {g : Fin k → (Fin t → ℕ) × Fin t × Bool} {e : Fin n → (Fin t → ℕ) × Fin t × Bool}
  (hg : Set.range g = {x : (Fin t → ℕ) × Fin t × Bool | x ∈ TopComb.Squeezed.boundaryRidges E ∧
    x.2.2 = false})
  (hg' : ∀ (i j : Fin k), i < j → TopComb.Squeezed.ridgeLT r (g i) (g j))
  (he :
    Set.range e = {x : (Fin t → ℕ) × Fin t × Bool | x ∈ TopComb.Squeezed.boundaryRidges D ∧ ¬(x.1
    ∈ E ∧ x.2.2 = true)})
  (he' : ∀ (i j : Fin n), i < j → TopComb.Squeezed.ridgeLT (TopComb.Squeezed.blockOrder E r') (e
    i) (e j)) :
  PreAbstractSimplicialComplex.IsShellingOrder (2 * t - 2)
      (Fin.append (fun (i : Fin k) => TopComb.Squeezed.ridge (g i.rev)) fun (j : Fin n) =>
        TopComb.Squeezed.ridge (e j)) ∧
    PreAbstractSimplicialComplex.ofFacets
        (Fin.append (fun (i : Fin k) => TopComb.Squeezed.ridge (g i.rev)) fun (j : Fin n) =>
          TopComb.Squeezed.ridge (e j)) =
      (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E))).pseudomanifoldBoundary
        (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isShellingOrder_relativeSphere

/--
info: 'TopComb.Squeezed.isShellingOrder_relativeSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isShellingOrder_relativeSphere

/--
info: TopComb.Squeezed.isShellable_relativeSphere {t : ℕ} {D E : Finset (Fin t → ℕ)} (hD :
    TopComb.Squeezed.IsInitialSet D)
  (hE : TopComb.Squeezed.IsInitialSet E) (hED : E ⊆ TopComb.Squeezed.lowered D) (ht : 1 ≤ t) :
  ((PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E))).pseudomanifoldBoundary
        (2 * t - 1)).IsShellable
    (2 * t - 2)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.isShellable_relativeSphere

/--
info: 'TopComb.Squeezed.isShellable_relativeSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.isShellable_relativeSphere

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
info: TopComb.Squeezed.card_ballFace_le {t : ℕ} {D : Finset (Fin t → ℕ)} {a : Fin t → ℕ}
  (hD : TopComb.Squeezed.IsInitialSet D) (ha : a ∈ D) : (TopComb.Squeezed.ballFace t D a).card ≤ t
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.card_ballFace_le

/--
info: 'TopComb.Squeezed.card_ballFace_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.card_ballFace_le

/--
info: TopComb.Squeezed.card_ballFace_lt {t : ℕ} {D : Finset (Fin t → ℕ)} {a : Fin t → ℕ}
  (hD : TopComb.Squeezed.IsInitialSet D) (ha : a ∈ D) (haL : a ∉ TopComb.Squeezed.lowered D) :
  (TopComb.Squeezed.ballFace t D a).card < t
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.card_ballFace_lt

/--
info: 'TopComb.Squeezed.card_ballFace_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.card_ballFace_lt

/--
info: TopComb.Squeezed.hNumber_relativeBall_eq_zero {t : ℕ} {D E : Finset (Fin t → ℕ)} (hD :
    TopComb.Squeezed.IsInitialSet D)
  (hE : TopComb.Squeezed.IsInitialSet E) (hED : E ⊆ TopComb.Squeezed.lowered D) (ht : 1 ≤ t) (hne
    : D.Nonempty) {k : ℕ}
  (hk : t < k) :
  (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E))).hNumber (2 * t) k = 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.hNumber_relativeBall_eq_zero

/--
info: 'TopComb.Squeezed.hNumber_relativeBall_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.hNumber_relativeBall_eq_zero

/--
info: TopComb.Squeezed.hNumber_lowered_eq_zero {t : ℕ} {D : Finset (Fin t → ℕ)} (hD :
    TopComb.Squeezed.IsInitialSet D)
  (ht : 1 ≤ t) (hne : D.Nonempty) {k : ℕ} (hk : t ≤ k) :
  (PreAbstractSimplicialComplex.ofFacetFinset
          (Finset.image TopComb.Squeezed.facet (D \ TopComb.Squeezed.lowered D))).hNumber
      (2 * t) k =
    0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.hNumber_lowered_eq_zero

/--
info: 'TopComb.Squeezed.hNumber_lowered_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.hNumber_lowered_eq_zero

/--
info: TopComb.Squeezed.mem_boundary_of_card_lt {t : ℕ} {D E : Finset (Fin t → ℕ)} {σ : Finset ℕ}
  (hD : TopComb.Squeezed.IsInitialSet D) (ht : 1 ≤ t)
  (hσ : σ ∈ PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E)))
  (hc : σ.card < t) :
  σ ∈
    (PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    E))).pseudomanifoldBoundary
      (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.mem_boundary_of_card_lt

/--
info: 'TopComb.Squeezed.mem_boundary_of_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.mem_boundary_of_card_lt

/--
info: TopComb.Squeezed.mem_boundary_of_card_le {t : ℕ} {D : Finset (Fin t → ℕ)} {σ : Finset ℕ}
  (hD : TopComb.Squeezed.IsInitialSet D) (ht : 1 ≤ t)
  (hσ :
    σ ∈
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.image TopComb.Squeezed.facet (D \
    TopComb.Squeezed.lowered D)))
  (hc : σ.card ≤ t) :
  σ ∈
    (PreAbstractSimplicialComplex.ofFacetFinset
          (Finset.image TopComb.Squeezed.facet (D \ TopComb.Squeezed.lowered
    D))).pseudomanifoldBoundary
      (2 * t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Squeezed.mem_boundary_of_card_le

/--
info: 'TopComb.Squeezed.mem_boundary_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Squeezed.mem_boundary_of_card_le

/-! ### The equations of the recursive definitions -/

namespace TopComb.Squeezed

variable {t : ℕ} (tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop)

example (D : Finset (Fin 0 → ℕ)) (b a : Fin 0 → ℕ) : ballLT 0 tot D b a ↔ False := Iff.rfl

example (D : Finset (Fin (t + 1) → ℕ)) (b a : Fin (t + 1) → ℕ) : ballLT (t + 1) tot D b a ↔
    (b ∉ lowered D ∧ a ∈ lowered D) ∨
    (b ∈ lowered D ∧ a ∈ lowered D ∧ tot [] (t + 1) a b) ∨
    (b ∉ lowered D ∧ a ∉ lowered D ∧ b 0 < a 0) ∨
    (b ∉ lowered D ∧ a ∉ lowered D ∧ b 0 = a 0 ∧
      ballLT t (fun l => tot (a 0 :: l)) (slice D (a 0)) (shiftTail b) (shiftTail a)) := Iff.rfl

example (D : Finset (Fin 0 → ℕ)) : IsCompatible 0 tot D := trivial

example (D : Finset (Fin (t + 1) → ℕ)) : IsCompatible (t + 1) tot D ↔
    IsLinearExtension (lowered D) (tot [] (t + 1)) ∧
      ∀ k, IsCompatible t (fun l => tot (k :: l)) (slice D k) := Iff.rfl

example (D : Finset (Fin 0 → ℕ)) (a : Fin 0 → ℕ) : ballFace 0 D a = ∅ := rfl

example (D : Finset (Fin (t + 1) → ℕ)) (a : Fin (t + 1) → ℕ) : ballFace (t + 1) D a =
    if a ∉ lowered D ∧ a 0 = 1 then (ballFace t (slice D 1) (shiftTail a)).image (· + 2)
    else upperFace D a := rfl

end TopComb.Squeezed
