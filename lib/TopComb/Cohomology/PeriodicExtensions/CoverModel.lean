module

public import TopComb.Cohomology.PeriodicExtensions.TransferInvariants
public import TopComb.Cohomology.BorelCyclicLocalization

/-!
# Invariant classes for a map that is a finite covering up to cohomology

Let `C → O → B` be continuous maps such that `C → O` is an isomorphism in cohomology with
coefficients in `𝔽_p` and `O → B` is the quotient covering map of a free action of a finite
group `Q` of order prime to `p`. This is the situation for the restriction from a group `G` to a
normal subgroup `N` with quotient `Q`, where `C` and `B` are the Borel constructions for `N` and
`G`. The group `Q` acts on `H*(C; 𝔽_p)` by ring automorphisms (`CoverModel.act`), the pullback
`CoverModel.res : H*(B) → H*(C)` is injective with image the invariant classes
(`CoverModel.mem_range_res_iff`), and `CoverModel.average` is a left inverse of it which is
linear over `H*(B)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity (Fp)
open BorelCyclicDegrees (H)

variable (p : ℕ)

section Pull

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pullback in cohomology with coefficients in `𝔽_p`. -/
def pull (f : C(X, Y)) (i : ℕ) : H p (TopCat.of Y) i →ₗ[ZMod p] H p (TopCat.of X) i :=
  (TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p) (TopCat.ofHom f) i).hom

/-- The cup product in cohomology with coefficients in `𝔽_p`. -/
abbrev cupH (X : Type) [TopologicalSpace X] (i j n : ℕ) (h : i + j = n) :
    H p (TopCat.of X) i →ₗ[ZMod p] H p (TopCat.of X) j →ₗ[ZMod p] H p (TopCat.of X) n :=
  (TopCat.of X).singularCup (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom i j n h

theorem pull_comp (g : C(Y, Z)) (f : C(X, Y)) (i : ℕ) (x : H p (TopCat.of Z) i) :
    pull p (g.comp f) i x = pull p f i (pull p g i x) := by
  refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := Fp p) (M := Fp p)
    (k := ZMod p) (TopCat.ofHom f) (TopCat.ofHom g) i) x).trans ?_
  rfl

theorem pull_id (i : ℕ) (x : H p (TopCat.of X) i) : pull p (ContinuousMap.id X) i x = x :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (TopCat.of X) i) x

theorem pull_cup (f : C(X, Y)) (i j n : ℕ) (h : i + j = n) (x : H p (TopCat.of Y) i)
    (y : H p (TopCat.of Y) j) :
    pull p f n (cupH p Y i j n h x y) = cupH p X i j n h (pull p f i x) (pull p f j y) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom
    i j n h x y).symm

end Pull

/-- A factorization `C → O → B` into an isomorphism in cohomology with coefficients in `𝔽_p` and
the quotient covering map of an action of `Q`. -/
structure CoverModel (Q : Type) [Group Q] (C B : Type) [TopologicalSpace C]
    [TopologicalSpace B] where
  /-- The intermediate space. -/
  Orbits : Type
  /-- The topology of the intermediate space. -/
  [top : TopologicalSpace Orbits]
  /-- The action on the intermediate space. -/
  [action : MulAction Q Orbits]
  /-- The covering map. -/
  toBase : C(Orbits, B)
  cover : IsQuotientCoveringMap toBase Q
  /-- The comparison map. -/
  compare : C(C, Orbits)
  bijective (i : ℕ) : Function.Bijective (pull p compare i)

namespace CoverModel

attribute [instance] CoverModel.top CoverModel.action

variable {p} {Q : Type} [Group Q] {C B : Type} [TopologicalSpace C] [TopologicalSpace B]
  (D : CoverModel p Q C B)

/-- The comparison of the cohomology of `O` and `C`. -/
def equiv (i : ℕ) : H p (TopCat.of D.Orbits) i ≃ₗ[ZMod p] H p (TopCat.of C) i :=
  LinearEquiv.ofBijective _ (D.bijective i)

theorem equiv_apply (i : ℕ) (x : H p (TopCat.of D.Orbits) i) :
    D.equiv i x = pull p D.compare i x := rfl

theorem equiv_cup (i j n : ℕ) (h : i + j = n) (x : H p (TopCat.of D.Orbits) i)
    (y : H p (TopCat.of D.Orbits) j) :
    D.equiv n (cupH p _ i j n h x y) = cupH p C i j n h (D.equiv i x) (D.equiv j y) :=
  pull_cup p _ i j n h x y

theorem equiv_symm_cup (i j n : ℕ) (h : i + j = n) (x : H p (TopCat.of C) i)
    (y : H p (TopCat.of C) j) :
    (D.equiv n).symm (cupH p C i j n h x y) =
      cupH p _ i j n h ((D.equiv i).symm x) ((D.equiv j).symm y) := by
  rw [LinearEquiv.symm_apply_eq, equiv_cup, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The map `C → B`. -/
def map : C(C, B) := D.toBase.comp D.compare

/-- The pullback `H*(B) → H*(C)`. -/
def res (i : ℕ) : H p (TopCat.of B) i →ₗ[ZMod p] H p (TopCat.of C) i := pull p D.map i

theorem res_apply (i : ℕ) (x : H p (TopCat.of B) i) :
    D.res i x = D.equiv i (pull p D.toBase i x) := pull_comp p _ _ i x

theorem res_cup (i j n : ℕ) (h : i + j = n) (x : H p (TopCat.of B) i)
    (y : H p (TopCat.of B) j) :
    D.res n (cupH p B i j n h x y) = cupH p C i j n h (D.res i x) (D.res j y) :=
  pull_cup p _ i j n h x y

/-- Translation by an element of `Q`. -/
def shift (g : Q) : C(D.Orbits, D.Orbits) := ⟨(g • ·), D.cover.continuous_const_smul g⟩

/-- The action of `Q` on the cohomology of `C`. The element `g` acts by the pullback along the
translation by `g`. -/
def act (g : Q) (i : ℕ) : H p (TopCat.of C) i →ₗ[ZMod p] H p (TopCat.of C) i :=
  (D.equiv i).toLinearMap.comp ((pull p (D.shift g) i).comp (D.equiv i).symm.toLinearMap)

theorem act_equiv (g : Q) (i : ℕ) (x : H p (TopCat.of D.Orbits) i) :
    D.act g i (D.equiv i x) = D.equiv i (pull p (D.shift g) i x) := by
  change D.equiv i (pull p (D.shift g) i ((D.equiv i).symm (D.equiv i x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem act_one (i : ℕ) (x : H p (TopCat.of C) i) : D.act 1 i x = x := by
  obtain ⟨x, rfl⟩ := (D.equiv i).surjective x
  rw [act_equiv, show D.shift 1 = ContinuousMap.id _ from
    ContinuousMap.ext fun z => one_smul Q z, pull_id]

theorem act_mul (g h : Q) (i : ℕ) (x : H p (TopCat.of C) i) :
    D.act (g * h) i x = D.act h i (D.act g i x) := by
  obtain ⟨x, rfl⟩ := (D.equiv i).surjective x
  rw [act_equiv, act_equiv, act_equiv, ← pull_comp, show D.shift (g * h) =
    (D.shift g).comp (D.shift h) from ContinuousMap.ext fun z => mul_smul g h z]

theorem act_cup (g : Q) (i j n : ℕ) (h : i + j = n) (x : H p (TopCat.of C) i)
    (y : H p (TopCat.of C) j) :
    D.act g n (cupH p C i j n h x y) = cupH p C i j n h (D.act g i x) (D.act g j y) := by
  obtain ⟨x, rfl⟩ := (D.equiv i).surjective x
  obtain ⟨y, rfl⟩ := (D.equiv j).surjective y
  rw [← equiv_cup, act_equiv, act_equiv, act_equiv, pull_cup, equiv_cup]

theorem act_res (g : Q) (i : ℕ) (x : H p (TopCat.of B) i) : D.act g i (D.res i x) = D.res i x := by
  rw [res_apply, act_equiv, ← pull_comp, show D.toBase.comp (D.shift g) = D.toBase from
    ContinuousMap.ext fun z => D.cover.map_smul g]

variable [Fintype Q] [Invertible (Fintype.card Q : ZMod p)]

/-- The averaging map `H*(C) → H*(B)`. -/
def average (i : ℕ) : H p (TopCat.of C) i →ₗ[ZMod p] H p (TopCat.of B) i :=
  (PeriodicExtensions.average (p := TopCat.ofHom D.toBase) D.cover (Fp p) (Fp p) i).comp
    (D.equiv i).symm.toLinearMap

theorem average_res (i : ℕ) (x : H p (TopCat.of B) i) : D.average i (D.res i x) = x := by
  rw [res_apply]
  change PeriodicExtensions.average (p := TopCat.ofHom D.toBase) D.cover (Fp p) (Fp p) i
    ((D.equiv i).symm (D.equiv i (pull p D.toBase i x))) = x
  rw [LinearEquiv.symm_apply_apply]
  exact average_map (p := TopCat.ofHom D.toBase) D.cover (Fp p) (Fp p) i x

theorem res_average (i : ℕ) (y : H p (TopCat.of C) i) :
    D.res i (D.average i y) = ⅟(Fintype.card Q : ZMod p) • ∑ g : Q, D.act g i y := by
  obtain ⟨y, rfl⟩ := (D.equiv i).surjective y
  rw [res_apply]
  have h := map_average (p := TopCat.ofHom D.toBase) D.cover (Fp p) (Fp p) i y
  change D.equiv i (pull p D.toBase i (PeriodicExtensions.average (p := TopCat.ofHom D.toBase)
    D.cover (Fp p) (Fp p) i ((D.equiv i).symm (D.equiv i y)))) = _
  rw [LinearEquiv.symm_apply_apply]
  refine (congrArg (D.equiv i) h).trans ?_
  rw [map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => (D.act_equiv g i y).symm)

theorem injective_res (i : ℕ) : Function.Injective (D.res i) :=
  Function.LeftInverse.injective (D.average_res i)

theorem res_average_of_invariant (i : ℕ) (y : H p (TopCat.of C) i) (hy : ∀ g, D.act g i y = y) :
    D.res i (D.average i y) = y := by
  rw [res_average, Finset.sum_congr rfl fun g _ => hy g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul, invOf_mul_self, one_smul]

/-- **The image of the restriction consists of the invariant classes.** -/
theorem mem_range_res_iff (i : ℕ) (y : H p (TopCat.of C) i) :
    (∃ x, D.res i x = y) ↔ ∀ g, D.act g i y = y :=
  ⟨by rintro ⟨x, rfl⟩ g; exact D.act_res g i x, fun h => ⟨_, D.res_average_of_invariant i y h⟩⟩

/-- The averaging map is linear over the cohomology of `B`. -/
theorem average_cup (i j n : ℕ) (h : i + j = n) (x : H p (TopCat.of B) i)
    (y : H p (TopCat.of C) j) :
    D.average n (cupH p C i j n h (D.res i x) y) = cupH p B i j n h x (D.average j y) := by
  apply D.injective_res n
  rw [res_average, res_cup, res_average, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => by rw [act_cup, act_res])

end CoverModel

end TopComb.PeriodicExtensions
