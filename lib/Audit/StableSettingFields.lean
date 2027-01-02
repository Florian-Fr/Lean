module

import TopComb.Cohomology.ModTwo.Basic
import TopComb.Cohomology.Singular
import TopComb.Cohomology.ModTwo.CupAction
import TopComb.Cohomology.Steenrod.Cochains
import TopComb.Cohomology.SteenrodSquares.NormalizedDiagonals
import TopComb.Cohomology.ModTwo.CochainFamilies
import TopComb.Cohomology.ModTwo.SteenrodSquares

/-! Pins the fields of the stable setting, their definitions, and the model of the formal part.

The fields `action_mul` and `cohomologyEquiv_action` together contain the Adem relations for the
squares `Height.sq`, a theorem of Steenrod and Epstein. For this reason the definition of
`Height.sq` by cup-`i` products of singular cochains is pinned here, with the statements that
characterize the squares: they are natural and additive, `Sq⁰` is the identity, `Sq^q` is the cup
square on `H^q`, `Sqⁱ` vanishes on `H^q` for `i > q`, and the Cartan formula holds. -/

/--
info: @[reducible] def TopComb.Height.F : Type :=
ZMod 2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.F

/--
info: 'TopComb.Height.F' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.F

/--
info: @[reducible] def TopComb.Height.R : ModuleCat TopComb.Height.F :=
↧TopComb.Height.F
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.R

/--
info: 'TopComb.Height.R' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.R

/--
info: @[reducible] def TopComb.Height.Sing : (X : Type) → [TopologicalSpace X] → SSet :=
fun X [TopologicalSpace X] => TopCat.toSSet.obj ↧X
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.Sing

/--
info: 'TopComb.Height.Sing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.Sing

/--
info: @[reducible] def TopComb.Height.H : (X : Type) → [TopologicalSpace X] → ℕ → ModuleCat
    TopComb.Height.F :=
fun X [TopologicalSpace X] d => TopCat.singularCohomology TopComb.Height.R TopComb.Height.F
    TopComb.Height.R (↧X) d
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.H

/--
info: 'TopComb.Height.H' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.H

/--
info: def TopComb.Postnikov.pull : {X Y : Type} →
  [inst : TopologicalSpace X] →
    [inst_1 : TopologicalSpace Y] →
      {R : Type} →
        [inst_2 : CommRing R] →
          C(X, Y) → (M : ModuleCat R) → (n : ℕ) → TopComb.Postnikov.H Y M n ⟶ TopComb.Postnikov.H
    X M n :=
fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] {R} [CommRing R] f M n =>
  TopCat.singularCohomologyMap (TopCat.ofHom f) n
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Postnikov.pull

/--
info: 'TopComb.Postnikov.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Postnikov.pull

/--
info: @[reducible] def TopComb.Height.cup : {X : Type} →
  [inst : TopologicalSpace X] →
    {p q n : ℕ} →
      p + q = n →
        ↑(TopCat.singularCohomology (CategoryTheory.MonoidalCategoryStruct.tensorUnit (ModuleCat
    TopComb.Height.F))
              TopComb.Height.F (CategoryTheory.MonoidalCategoryStruct.tensorUnit (ModuleCat
    TopComb.Height.F)) (↧X)
              p) →ₗ[TopComb.Height.F]
          ↑(TopCat.singularCohomology TopComb.Height.R TopComb.Height.F TopComb.Height.R (↧X) q)
    →ₗ[TopComb.Height.F]
            ↑(TopCat.singularCohomology TopComb.Height.R TopComb.Height.F TopComb.Height.R (↧X)
    n) :=
fun {X} [TopologicalSpace X] {p q n} h =>
  (↧X).singularCup TopComb.Height.F (CategoryTheory.MonoidalCategoryStruct.leftUnitor
    TopComb.Height.R).inv
    (CategoryTheory.MonoidalCategoryStruct.leftUnitor TopComb.Height.R).hom p q n h
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.cup

/--
info: 'TopComb.Height.cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.cup

/--
info: @[reducible] def TopComb.Steenrod.Cochains.{u} : SSet → Type u :=
fun K => (p : ℕ) → K.obj (Opposite.op { len := p }) → ZMod 2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Steenrod.Cochains

/--
info: 'TopComb.Steenrod.Cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.Cochains

/--
info: def TopComb.Steenrod.cobd.{u} : {K : SSet} → TopComb.Steenrod.Cochains K →ₗ[ZMod 2]
    TopComb.Steenrod.Cochains K :=
fun {K} => { toFun := TopComb.Steenrod.cobdFun, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Steenrod.cobd

/--
info: 'TopComb.Steenrod.cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cobd

/--
info: def TopComb.Steenrod.cupWith.{u} : {K : SSet} →
  (ℕ → (n : ℕ) → TopComb.Steenrod.PC n) →
    ℕ → TopComb.Steenrod.Cochains K → TopComb.Steenrod.Cochains K → TopComb.Steenrod.Cochains K :=
fun {K} x i a b n σ => (TopComb.Steenrod.pr σ a b) (x i n)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Steenrod.cupWith

/--
info: 'TopComb.Steenrod.cupWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith

/--
info: @[irreducible] def TopComb.Steenrod.ndiag : ℕ → (n : ℕ) → TopComb.Steenrod.PC n :=
fun a n => TopComb.Steenrod.ndiag._unary ⟨a, n⟩
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Steenrod.ndiag

/--
info: 'TopComb.Steenrod.ndiag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ndiag

/--
info: def TopComb.Height.famClass : {X : Type} →
  [inst : TopologicalSpace X] →
    (n : ℕ) →
      (c : TopComb.Steenrod.Cochains (TopComb.Height.Sing X)) → TopComb.Steenrod.cobd c = 0 →
    ↑(TopComb.Height.H X n) :=
fun {X} [TopologicalSpace X] n c h =>
  (CategoryTheory.ConcreteCategory.hom (HomologicalComplex.homologyπ (TopComb.Height.Cx
    (TopComb.Height.Sing X)) n))
    (TopComb.Height.famCycle n c h)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.famClass

/--
info: 'TopComb.Height.famClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.famClass

/--
info: TopComb.Height.exists_famClass_eq {X : Type} [TopologicalSpace X] {n : ℕ} (x :
    ↑(TopComb.Height.H X n)) :
  ∃ c, ∃ (_ : ∀ (m : ℕ), m ≠ n → c m = 0) (h : TopComb.Steenrod.cobd c = 0),
    TopComb.Height.famClass n c h = x
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.exists_famClass_eq

/--
info: 'TopComb.Height.exists_famClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.exists_famClass_eq

/--
info: TopComb.Height.ndiag_rel (i n : ℕ) :
  (TopComb.Steenrod.D n) (TopComb.Steenrod.ndiag i n) =
    TopComb.Steenrod.prevSym TopComb.Steenrod.ndiag i n + TopComb.Steenrod.prevFace
    TopComb.Steenrod.ndiag i n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.ndiag_rel

/--
info: 'TopComb.Height.ndiag_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.ndiag_rel

/--
info: def TopComb.Height.sq : {X : Type} →
  [inst : TopologicalSpace X] → {q : ℕ} → (i : ℕ) → ↑(TopComb.Height.H X q) → ↑(TopComb.Height.H
    X (q + i)) :=
fun {X} [TopologicalSpace X] {q} i x =>
  TopComb.Height.famClass (q + i) (TopComb.Steenrod.cupWith TopComb.Steenrod.ndiag (q - i)
    ⋯.choose ⋯.choose) ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.sq

/--
info: 'TopComb.Height.sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq

/--
info: def TopComb.Height.sqHom : (X : Type) →
  [inst : TopologicalSpace X] → (q i : ℕ) → ↑(TopComb.Height.H X q) →+ ↑(TopComb.Height.H X (q +
    i)) :=
fun X [TopologicalSpace X] q i => AddMonoidHom.mk' (TopComb.Height.sq i) ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Height.sqHom

/--
info: 'TopComb.Height.sqHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sqHom

/--
info: TopComb.Height.sq_famClass {X : Type} [TopologicalSpace X] {q : ℕ} (i : ℕ)
  {z : TopComb.Steenrod.Cochains (TopComb.Height.Sing X)} (hz : ∀ (m : ℕ), m ≠ q → z m = 0)
  (h : TopComb.Steenrod.cobd z = 0) :
  TopComb.Height.sq i (TopComb.Height.famClass q z h) =
    TopComb.Height.famClass (q + i) (TopComb.Steenrod.cupWith TopComb.Steenrod.ndiag (q - i) z z)
    ⋯
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.sq_famClass

/--
info: 'TopComb.Height.sq_famClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_famClass

/--
info: TopComb.Height.sq_add {X : Type} [TopologicalSpace X] {q : ℕ} (i : ℕ) (x y :
    ↑(TopComb.Height.H X q)) :
  TopComb.Height.sq i (x + y) = TopComb.Height.sq i x + TopComb.Height.sq i y
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.sq_add

/--
info: 'TopComb.Height.sq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_add

/--
info: TopComb.Height.pull_sq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ} (f :
    C(X, Y)) (i : ℕ)
  (x : ↑(TopComb.Height.H Y q)) :
  (CategoryTheory.ConcreteCategory.hom (TopComb.Postnikov.pull f TopComb.Height.R (q + i)))
    (TopComb.Height.sq i x) =
    TopComb.Height.sq i ((CategoryTheory.ConcreteCategory.hom (TopComb.Postnikov.pull f
    TopComb.Height.R q)) x)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.pull_sq

/--
info: 'TopComb.Height.pull_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pull_sq

/--
info: TopComb.Height.sq_zero_eq {X : Type} [TopologicalSpace X] {q : ℕ} (x : ↑(TopComb.Height.H X
    q)) :
  TopComb.Height.sq 0 x = x
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.sq_zero_eq

/--
info: 'TopComb.Height.sq_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_zero_eq

/--
info: TopComb.Height.sq_self {X : Type} [TopologicalSpace X] {q : ℕ} (x : ↑(TopComb.Height.H X
    q)) :
  TopComb.Height.sq q x = ((TopComb.Height.cup ⋯) x) x
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.sq_self

/--
info: 'TopComb.Height.sq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_self

/--
info: TopComb.Height.sq_eq_zero_of_lt {X : Type} [TopologicalSpace X] {q i : ℕ} (hi : q < i) (x :
    ↑(TopComb.Height.H X q)) :
  TopComb.Height.sq i x = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.sq_eq_zero_of_lt

/--
info: 'TopComb.Height.sq_eq_zero_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_eq_zero_of_lt

/--
info: TopComb.Height.cls_sq_cup {X : Type} [TopologicalSpace X] {q r n : ℕ} (i : ℕ) (hn : q + r =
    n)
  (a : ↑(TopComb.Height.H X q)) (b : ↑(TopComb.Height.H X r)) :
  (TopComb.Height.cls (n + i)) (TopComb.Height.sq i (((TopComb.Height.cup hn) a) b)) =
    ∑ s ∈ Finset.antidiagonal i,
      (TopComb.Height.cls (q + s.1)) (TopComb.Height.sq s.1 a) *
        (TopComb.Height.cls (r + s.2)) (TopComb.Height.sq s.2 b)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Height.cls_sq_cup

/--
info: 'TopComb.Height.cls_sq_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.cls_sq_cup
