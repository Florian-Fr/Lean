module

public import TopComb.Cohomology.ModTwo.SteenrodSquares
public import TopComb.Cohomology.Steenrod.Squares

@[expose] public section

/-!
# The two versions of the Steenrod squares

The cohomology of a space `X` with coefficients in `𝔽₂` appears in the library with coefficients in
the `ℤ`-module `𝔽₂` (`Geometry.CupOne.Class X F`) and in the field `𝔽₂` (`Height.H X`). The
isomorphism `Height.classEquiv` between the two groups sends the class of a cocycle to the class of
the cocycle with the same values (`classEquiv_classOf`), and it takes the Steenrod squares
`Geometry.CupOne.sq` of `Cohomology/Steenrod/Squares.lean` to the squares `Height.sq` of
`Cohomology/ModTwo/SteenrodSquares.lean` (`classEquiv_sq`).
-/

noncomputable section

namespace TopComb.Height

open Steenrod (Cochains cobd ndiag cupWith)
open TopComb.Geometry (Class)
open Geometry.CupOne (Co d classOf vals fam val d_val fam_ne fam_self fam_add fam_d fam_zero)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem cobd_fam {a : Co X n} (ha : d a = 0) : cobd (fam a) = 0 :=
  Geometry.CupOne.cobd_fam_of_closed a ha

theorem fam_concentrated (a : Co X n) : ∀ m ≠ n, fam a m = 0 := fun _ h => fam_ne a h

theorem famClass_fam_eq_iff {a b : Co X n} (ha : d a = 0) (hb : d b = 0) :
    famClass n (fam a) (cobd_fam ha) = famClass n (fam b) (cobd_fam hb) ↔
      classOf a ha = classOf b hb := by
  have hab : d (a + b) = 0 := by
    rw [show d (a + b) = d a + d b from CategoryTheory.Preadditive.comp_add .., ha, hb, add_zero]
  have h2 : famClass n (fam (a + b)) (cobd_fam hab) =
      famClass n (fam a) (cobd_fam ha) + famClass n (fam b) (cobd_fam hb) := by
    rw [← famClass_add n (cobd_fam ha) (cobd_fam hb) (by rw [← fam_add]; exact cobd_fam hab)]
    exact famClass_congr n (by rw [fam_add]) _ _
  have h3 : classOf (a + b) hab = classOf a ha + classOf b hb :=
    Geometry.CupOne.classOf_add a b ha hb
  have t1 (x y : H X n) : x = y ↔ x + y = 0 := by
    have : y + y = 0 := by
      rw [← two_smul F y, show (2 : F) = 0 by decide, zero_smul]
    exact ⟨fun h => h ▸ this, fun h => add_right_cancel (h.trans this.symm)⟩
  have t2 (y : Class X F n) : y + y = 0 := by
    obtain ⟨z, rfl⟩ := (Geometry.CupOne.cochains X).moduleCat_homologyπ_surjective _ y
    have hz : val z + val z = 0 := vals.injective (by
      rw [map_add, map_zero]
      exact Steenrod.add_self_mod_two _)
    rw [← Geometry.CupOne.classOf_val z, ← Geometry.CupOne.classOf_add _ _ _ _,
      Geometry.CupOne.classOf_congr hz, Geometry.CupOne.classOf_zero]
  have t2' (x y : Class X F n) : x = y ↔ x + y = 0 :=
    ⟨fun h => h ▸ t2 x, fun h => add_right_cancel (h.trans (t2 y).symm)⟩
  rw [t1, t2', ← h2, ← h3]
  constructor
  · intro h
    have h0 : cobd (0 : Cochains (Sing X)) = 0 := map_zero _
    obtain ⟨v, hv⟩ := exists_cobd_of_famClass_eq (fam_concentrated (a + b)) (fun _ _ => rfl)
      (h' := h0) (h.trans (famClass_zero n rfl h0).symm)
    refine Geometry.CupOne.classOf_eq_zero_of_cobd _ hab v ?_
    rw [← fam_self, hv]
    exact zero_add _
  · intro h
    cases n with
    | zero =>
      let z := (Geometry.CupOne.cochains X).moduleCatCyclesMk (a + b) 1 (by simp) hab
      have vz : val z = a + b := HomologicalComplex.iCycles_moduleCatCyclesMk ..
      have hz : (Geometry.CupOne.cochains X).homologyπ 0 z = 0 := by
        rw [← Geometry.CupOne.classOf_val z]
        exact (Geometry.CupOne.classOf_congr vz _).trans h
      have e := Geometry.CupOne.iCycles_eq_of_d_eq_zero (K := Geometry.CupOne.cochains X) (q := 0)
        (m := 0) (by simp) ((Geometry.CupOne.cochains X).shape _ _ (by simp)) z 0
        (hz.trans (map_zero _).symm)
      have e' : a + b = 0 := vz.symm.trans (e.trans (map_zero _))
      exact famClass_zero 0 (by rw [e', fam_zero]; rfl) _
    | succ n =>
      obtain ⟨v, hv⟩ := (Geometry.CupOne.classOf_eq_zero_iff _ hab).mp h
      exact famClass_cobd _ (v := fam v) (by rw [← fam_d, hv]) _

/-- The isomorphism between the cohomology groups with coefficients in the `ℤ`-module `𝔽₂` and in
the field `𝔽₂`. -/
def classMap (x : Class X F n) : H X n :=
  famClass n (fam (val ((Geometry.CupOne.cochains X).moduleCat_homologyπ_surjective _ x).choose))
    (cobd_fam (d_val _))

theorem classMap_classOf (a : Co X n) (ha : d a = 0) :
    classMap (classOf a ha) = famClass n (fam a) (cobd_fam ha) := by
  refine (famClass_fam_eq_iff (d_val _) ha).mpr ?_
  rw [Geometry.CupOne.classOf_val]
  exact ((Geometry.CupOne.cochains X).moduleCat_homologyπ_surjective _ (classOf a ha)).choose_spec

theorem exists_classOf_eq (x : Class X F n) : ∃ (a : Co X n) (ha : d a = 0), classOf a ha = x := by
  obtain ⟨z, rfl⟩ := (Geometry.CupOne.cochains X).moduleCat_homologyπ_surjective _ x
  exact ⟨val z, d_val z, Geometry.CupOne.classOf_val z⟩

theorem classMap_bijective : Function.Bijective (classMap (X := X) (n := n)) := by
  constructor
  · intro x y e
    obtain ⟨a, ha, rfl⟩ := exists_classOf_eq x
    obtain ⟨b, hb, rfl⟩ := exists_classOf_eq y
    rw [classMap_classOf, classMap_classOf] at e
    exact (famClass_fam_eq_iff ha hb).mp e
  · intro y
    obtain ⟨c, hc, h, rfl⟩ := exists_famClass_eq y
    have e : fam (vals.symm (c n) : Co X n) = c := by
      funext m
      by_cases hm : m = n
      · subst hm
        rw [fam_self, LinearEquiv.apply_symm_apply]
      · rw [fam_ne _ hm, hc m hm]
    have ha : d (vals.symm (c n) : Co X n) = 0 := vals.injective (by
      rw [Geometry.CupOne.vals_d, LinearEquiv.apply_symm_apply, map_zero]
      exact congrFun h (n + 1))
    refine ⟨classOf _ ha, ?_⟩
    rw [classMap_classOf]
    exact famClass_congr n (by rw [e]) _ _

theorem classMap_add (x y : Class X F n) : classMap (x + y) = classMap x + classMap y := by
  obtain ⟨a, ha, rfl⟩ := exists_classOf_eq x
  obtain ⟨b, hb, rfl⟩ := exists_classOf_eq y
  have hab : d (a + b) = 0 := by
    rw [show d (a + b) = d a + d b from CategoryTheory.Preadditive.comp_add .., ha, hb, add_zero]
  rw [← Geometry.CupOne.classOf_add a b ha hb, classMap_classOf, classMap_classOf, classMap_classOf,
    ← famClass_add n (cobd_fam ha) (cobd_fam hb) (by rw [← fam_add]; exact cobd_fam hab)]
  exact famClass_congr n (by rw [fam_add]) _ _

/-- **The isomorphism `Hⁿ(X; 𝔽₂) ≅ Hⁿ(X; 𝔽₂)`** between the cohomology with coefficients in the
`ℤ`-module `𝔽₂` and in the field `𝔽₂`, given by the values of the cocycles. -/
def classEquiv (X : Type) [TopologicalSpace X] (n : ℕ) : Class X F n ≃+ H X n :=
  { Equiv.ofBijective classMap classMap_bijective with map_add' := classMap_add }

theorem classEquiv_classOf (a : Co X n) (ha : d a = 0) :
    classEquiv X n (classOf a ha) = famClass n (fam a) (cobd_fam ha) := classMap_classOf a ha

/-- **The two versions of the Steenrod squares agree.** -/
theorem classEquiv_sq (i : ℕ) (x : Class X F n) :
    classEquiv X (n + i) (Geometry.CupOne.sq i x) = sq i (classEquiv X n x) := by
  obtain ⟨a, ha, rfl⟩ := exists_classOf_eq x
  rw [Geometry.CupOne.sq_eq_cupIWith Steenrod.isHigherDiagonals_ndiag, classEquiv_classOf,
    classEquiv_classOf, sq_famClass i (fam_concentrated a)]
  refine famClass_congr _ ?_ _ _
  rw [fam_self, Geometry.CupOne.cupIWith, LinearEquiv.apply_symm_apply]

end TopComb.Height
