module

public import TopComb.MomentAngleTor.CircleStep
public import TopComb.MomentAngleTor.ClassMap
public import TopComb.MomentAngleTor.Words

/-!
# Letters in the cochains of `ℂ^ι`

A cocycle that represents the generator of `H¹(ℂ ∖ {0}; R)` extends to a cochain `u` of `ℂ`. The
pullbacks `u i` of `u` and `v i` of its coboundary along the coordinates are letters in the ring of
cochains of `ℂ^ι`: they commute up to the homotopies given by cup-one products, and `v i` vanishes
on the set of the points whose coordinate `i` is not zero.

## Main definitions and statements

* `TopComb.MomentAngleTor.letterU`, `TopComb.MomentAngleTor.letterV`: the cochains.
* `TopComb.MomentAngleTor.letters`: the system of letters.
* `TopComb.MomentAngleTor.cochPull_letterU_of_const`: the letters vanish on maps with a constant
  coordinate.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Opposite Simplicial

namespace TopComb.MomentAngleTor

variable (R : Type) [CommRing R]

/-! ### Cocycles of degree one and constant maps -/

variable {R} in
/-- A cocycle of degree one vanishes on constant simplices. -/
theorem cochPull_eq_zero_of_const {X Y : TopCat.{0}} (f : X ⟶ Y) (y : Y) (hf : ∀ x, f x = y)
    {z : Coch R Y 1} (hz : cochDeg 1 z = 0) : cochPull f 1 z = 0 := by
  have hf' {n : ℕ} (s s' : (TopCat.toSSet.obj X) _⦋n⦌) :
      (TopCat.toSSet.map f).app _ s = (TopCat.toSSet.map f).app _ s' := by
    apply (Y.toSSetObjEquiv _).injective
    ext t
    exact (hf _).trans (hf _).symm
  refine (cochValues 1).injective (funext fun s => ?_)
  rw [cochValues_pull, map_zero]
  have h := cochainValuesEquiv_d_two_one R (ModuleCat.of R R) (TopCat.toSSet.obj Y) z
    ((TopCat.toSSet.map f).app _ ((TopCat.toSSet.obj X).σ 0 s))
  have h₀ : cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj Y) 2
      ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)).d 2 1) ≫ z) = 0 := by
    have : (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)).d 2 1) ≫ z = 0 := hz
    rw [this, map_zero]
  rw [h₀, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply,
    hf' _ s, hf' ((TopCat.toSSet.obj X).δ 1 _) s, hf' ((TopCat.toSSet.obj X).δ 2 _) s, sub_self,
    zero_add] at h
  rw [cochValues, coe_cochainValuesLinearEquiv]
  exact h.symm

/-! ### The cochains of the plane -/

/-- A cocycle for the generator of `H¹(ℂ ∖ {0}; R)`. -/
def puncturedCocycle : Coch R Punctured 1 := (exists_cochClass_eq (puncturedClass R)).choose

theorem cochDeg_puncturedCocycle : cochDeg 1 (puncturedCocycle R) = 0 :=
  (exists_cochClass_eq (puncturedClass R)).choose_spec.choose

theorem cochClass_puncturedCocycle :
    cochClass (puncturedCocycle R) (cochDeg_puncturedCocycle R) = puncturedClass R :=
  (exists_cochClass_eq (puncturedClass R)).choose_spec.choose_spec

/-- An extension of the cocycle to the plane. -/
def planeU : Coch R (TopCat.of ℂ) 1 :=
  (cochPull_subtypeVal_surjective (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) 1
    (puncturedCocycle R)).choose

theorem cochPull_planeU :
    cochPull (subIncl (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)) 1 (planeU R) = puncturedCocycle R :=
  (cochPull_subtypeVal_surjective (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) 1
    (puncturedCocycle R)).choose_spec

/-! ### The letters -/

variable {ι : Type}

/-- The space `ℂ^ι`. -/
abbrev Affine (ι : Type) : TopCat.{0} := TopCat.of (ι → ℂ)

/-- The coordinate `i`. -/
def coordMap (i : ι) : Affine ι ⟶ TopCat.of ℂ := TopCat.ofHom ⟨fun x => x i, continuous_apply i⟩

/-- The cochain `u i` of `ℂ^ι`. -/
def letterU (i : ι) : Coch R (Affine ι) 1 := cochPull (coordMap i) 1 (planeU R)

/-- The cochain `v i = d (u i)` of `ℂ^ι`. -/
def letterV (i : ι) : Coch R (Affine ι) 2 := cochDeg 1 (letterU R i)

/-- The pullback of `u i` along a map whose coordinate `i` has no zero. -/
theorem cochPull_letterU {X : TopCat.{0}} (f : X ⟶ Affine ι) (i : ι) (g : X ⟶ Punctured)
    (hg : ∀ x, (g x).1 = f x i) :
    cochPull f 1 (letterU R i) = cochPull g 1 (puncturedCocycle R) := by
  have h : f ≫ coordMap i = g ≫ subIncl (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) := by
    ext x
    exact (hg x).symm
  rw [letterU, ← cochPull_comp, h, cochPull_comp, cochPull_planeU]

/-- The letters `v i` vanish where the coordinate `i` is not zero. -/
theorem cochPull_letterV {X : TopCat.{0}} (f : X ⟶ Affine ι) (i : ι) (h : ∀ x, f x i ≠ 0) :
    cochPull f 2 (letterV R i) = 0 := by
  let g : X ⟶ Punctured := TopCat.ofHom ⟨fun x => ⟨f x i, h x⟩,
    ((continuous_apply i).comp f.hom.continuous).subtype_mk _⟩
  rw [letterV, cochPull_cochDeg, cochPull_letterU R f i g fun _ => rfl, ← cochPull_cochDeg,
    cochDeg_puncturedCocycle, map_zero]

/-- The letters `u i` vanish on maps whose coordinate `i` is constant and not zero. -/
theorem cochPull_letterU_of_const {X : TopCat.{0}} (f : X ⟶ Affine ι) (i : ι) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x, f x i = c) : cochPull f 1 (letterU R i) = 0 := by
  let g : X ⟶ Punctured := TopCat.ofHom ⟨fun _ => ⟨c, hc⟩, continuous_const⟩
  rw [cochPull_letterU R f i g fun x => (h x).symm]
  exact cochPull_eq_zero_of_const g ⟨c, hc⟩ (fun _ => rfl) (cochDeg_puncturedCocycle R)

theorem cochDeg_letterV (i : ι) : cochDeg 2 (letterV R i) = 0 := cochDeg_cochDeg 1 _

/-- The points of `ℂ^ι` whose coordinate `i` is not zero. -/
def coordNe (i : ι) : Set (ι → ℂ) := {x | x i ≠ 0}

/-- **The system of letters** in the ring of cochains of `ℂ^ι`. -/
def letters (ι : Type) : LetterSystem ι R (CochRing R (Affine ι))
    (fun i => CochRing R (TopCat.of (coordNe i))) where
  d := cochD
  ε := cochEps
  u i := cochOf 1 (letterU R i)
  v i := cochOf 2 (letterV R i)
  hvv i j := cochOf 3 (cupOne 3 (letterV R i) (letterV R j))
  huv i j := cochOf 2 (cupOne 2 (letterU R i) (letterV R j))
  hvu i j := cochOf 2 (cupOne 2 (letterV R i) (letterU R j))
  huu i j := cochOf 1 (cupOne 1 (letterU R i) (letterU R j))
  π i := (cochMap (subIncl (X := Affine ι) (coordNe i))).toRingHom
  d_mul := cochD_mul
  d_u i := cochD_of 1 _
  d_v i := by rw [cochD_of, cochDeg_letterV, map_zero]
  ε_u i := by rw [cochEps_of, pow_one, neg_one_smul]
  ε_v i := by rw [cochEps_of, neg_one_sq, one_smul]
  ε_hvv i j := by rw [cochEps_of, Odd.neg_one_pow (by decide), neg_one_smul]
  ε_huv i j := by rw [cochEps_of, neg_one_sq, one_smul]
  ε_hvu i j := by rw [cochEps_of, neg_one_sq, one_smul]
  ε_huu i j := by rw [cochEps_of, pow_one, neg_one_smul]
  v_mul_v i j := by
    have h := congrArg (cochOf 4) (cochCup_comm (p := 2) (q := 2) (n := 3) rfl
      (letterV R i) (letterV R j))
    rw [cochDeg_letterV, cochDeg_letterV, cupOne_zero_left, cupOne_zero_right, smul_zero, add_zero,
      add_zero, Even.neg_one_pow (by decide), one_smul, map_add] at h
    rw [cochOf_mul (n := 4) rfl, cochOf_mul (n := 4) rfl, cochD_of, h]
    abel
  u_mul_v i j := by
    have h := congrArg (cochOf 3) (cochCup_comm (p := 1) (q := 2) (n := 2) rfl
      (letterU R i) (letterV R j))
    rw [cochDeg_letterV, cupOne_zero_right, smul_zero, add_zero,
      Even.neg_one_pow (by decide), one_smul, map_add, map_add] at h
    rw [cochOf_mul (n := 3) rfl, cochOf_mul (n := 3) rfl, cochD_of, h]
    change _ = -_ - cochOf 3 (cupOne 3 (cochDeg 1 (letterU R i)) (letterV R j))
    abel
  v_mul_u i j := by
    have h := congrArg (cochOf 3) (cochCup_comm (p := 2) (q := 1) (n := 2) rfl
      (letterV R i) (letterU R j))
    rw [cochDeg_letterV, cupOne_zero_left, zero_add, Even.neg_one_pow (by decide),
      one_smul, one_smul, map_add, map_add] at h
    rw [cochOf_mul (n := 3) rfl, cochOf_mul (n := 3) rfl, cochD_of, h]
    change _ = -_ - cochOf 3 (cupOne 3 (letterV R i) (cochDeg 1 (letterU R j)))
    abel
  u_mul_u i j := by
    have h := congrArg (cochOf 2) (cochCup_comm (p := 1) (q := 1) (n := 1) rfl
      (letterU R i) (letterU R j))
    rw [pow_one, neg_one_smul, neg_one_smul, map_neg, map_add, map_add, map_add, map_neg] at h
    rw [cochOf_mul (n := 2) rfl, cochOf_mul (n := 2) rfl, cochD_of, ← neg_neg (cochOf 2 (cochCup _
      (letterU R j) (letterU R i))), h]
    change _ = -_ - cochOf 2 (cupOne 2 (cochDeg 1 (letterU R i)) (letterU R j)) +
      cochOf 2 (cupOne 2 (letterU R i) (cochDeg 1 (letterU R j)))
    abel
  π_v i := (cochMap_of _ _ _).trans (by
    rw [cochPull_letterV R (subIncl (X := Affine ι) (coordNe i)) i
      fun x : coordNe i => x.2, map_zero])
  π_hvv i j := by
    constructor
    · refine (cochMap_of _ _ _).trans ?_
      rw [cochPull_cupOne, cochPull_letterV R (subIncl (X := Affine ι) (coordNe i)) i
      fun x : coordNe i => x.2, cupOne_zero_left, map_zero]
    · refine (cochMap_of _ _ _).trans ?_
      rw [cochPull_cupOne, cochPull_letterV R (subIncl (X := Affine ι) (coordNe i)) i
      fun x : coordNe i => x.2, cupOne_zero_right, map_zero]
  π_huv i j := by
    refine (cochMap_of _ _ _).trans ?_
    rw [cochPull_cupOne, cochPull_letterV R (subIncl (X := Affine ι) (coordNe i)) i
      fun x : coordNe i => x.2, cupOne_zero_right, map_zero]
  π_hvu i j := by
    refine (cochMap_of _ _ _).trans ?_
    rw [cochPull_cupOne, cochPull_letterV R (subIncl (X := Affine ι) (coordNe i)) i
      fun x : coordNe i => x.2, cupOne_zero_left, map_zero]

end TopComb.MomentAngleTor
