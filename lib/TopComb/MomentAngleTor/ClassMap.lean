module

public import TopComb.MomentAngleTor.Cochains

/-!
# The cohomology ring as the cohomology of the ring of cochains

The classes of the cocycles in the ring of singular cochains `T = ⨁ Cⁿ(X; R)`. The map from the
cocycles of `T` to the singular cohomology ring is surjective and multiplicative, and its kernel
consists of the coboundaries.

## Main definitions and statements

* `TopComb.MomentAngleTor.cohClass`: the class of a cocycle.
* `TopComb.MomentAngleTor.cohClass_mul`, `TopComb.MomentAngleTor.exists_cohClass_eq`,
  `TopComb.MomentAngleTor.cohClass_eq_zero_iff`.
* `TopComb.MomentAngleTor.cohomologyRingMap_cohClass`: naturality.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex TauCeti DirectSum

namespace TopComb.MomentAngleTor

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

theorem cochClass_zero {n : ℕ} (h : cochDeg n (0 : Coch R X n) = 0) : cochClass 0 h = 0 := by
  have := cochClass_add (0 : Coch R X n) 0 h h
  simp only [add_zero] at this
  exact left_eq_add.mp this

theorem cochClass_eq_zero_iff_zero (z : Coch R X 0) (hz : cochDeg 0 z = 0) :
    cochClass z hz = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact cochClass_zero hz⟩
  unfold cochClass at h
  rw [(X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_zero)] at h
  obtain ⟨y, hy⟩ := h
  have := congrArg ((X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).iCycles 0) hy
  rw [moduleCat_iCycles_toCycles_apply] at this
  erw [iCycles_moduleCatCyclesMk] at this
  rw [HomologicalComplex.shape _ _ _ (by simp)] at this
  exact this.symm

open Classical in
/-- The class of a cochain of degree `n`; it is zero if the cochain is not a cocycle. -/
def cochClassAux (n : ℕ) (a : Coch R X n) : CohomologyGroup R X n :=
  if h : cochDeg n a = 0 then cochClass a h else 0

theorem cochClassAux_of {n : ℕ} {a : Coch R X n} (h : cochDeg n a = 0) :
    cochClassAux n a = cochClass a h := dite_eq_left h

theorem cochClassAux_zero (n : ℕ) : cochClassAux n (0 : Coch R X n) = 0 := by
  rw [cochClassAux_of (map_zero _), cochClass_zero]

/-- The class of a cocycle in the ring of cochains. -/
def cohClass (a : CochRing R X) : CohomologyRing R X :=
  DFinsupp.mapRange (fun n => cochClassAux n) (fun n => cochClassAux_zero n) a

theorem cohClass_apply (a : CochRing R X) (n : ℕ) : cohClass a n = cochClassAux n (a n) :=
  DFinsupp.mapRange_apply _ _ _ _

theorem cochDeg_eq_zero {a : CochRing R X} (h : cochD a = 0) (n : ℕ) : cochDeg n (a n) = 0 := by
  rw [← cochD_apply_succ, h, DirectSum.zero_apply]

theorem cohClass_add {a b : CochRing R X} (ha : cochD a = 0) (hb : cochD b = 0) :
    cohClass (a + b) = cohClass a + cohClass b := by
  refine DFinsupp.ext fun n => ?_
  have ha' := cochDeg_eq_zero ha n
  have hb' := cochDeg_eq_zero hb n
  change cohClass (a + b) n = cohClass a n + cohClass b n
  rw [cohClass_apply, cohClass_apply, cohClass_apply, cochClassAux_of ha', cochClassAux_of hb',
    ← cochClass_add _ _ ha' hb']
  exact cochClassAux_of _

theorem cohClass_smul (r : R) {a : CochRing R X} (ha : cochD a = 0) :
    cohClass (r • a) = r • cohClass a := by
  refine DFinsupp.ext fun n => ?_
  have ha' := cochDeg_eq_zero ha n
  change cohClass (r • a) n = r • cohClass a n
  rw [cohClass_apply, cohClass_apply, cochClassAux_of ha', ← cochClass_smul _ _ ha']
  exact cochClassAux_of _

/-- The class of a cocycle as a linear map. -/
def cohClassHom : LinearMap.ker (cochD (R := R) (X := X)) →ₗ[R] CohomologyRing R X where
  toFun a := cohClass a.1
  map_add' a b := cohClass_add a.2 b.2
  map_smul' r a := cohClass_smul r a.2

theorem cohClassHom_apply (a : LinearMap.ker (cochD (R := R) (X := X))) :
    cohClassHom a = cohClass a.1 := rfl

theorem cohClass_sub {a b : CochRing R X} (ha : cochD a = 0) (hb : cochD b = 0) :
    cohClass (a - b) = cohClass a - cohClass b :=
  map_sub (cohClassHom (R := R) (X := X)) ⟨a, ha⟩ ⟨b, hb⟩

theorem cohClass_of {n : ℕ} (a : Coch R X n) (h : cochDeg n a = 0) :
    cohClass (cochOf n a) = cohomologyOf n (cochClass a h) := by
  rw [← cochClassAux_of h]
  exact DFinsupp.mapRange_single

theorem cochD_of_eq_zero {n : ℕ} {a : Coch R X n} (h : cochDeg n a = 0) :
    cochD (cochOf n a) = 0 := by rw [cochD_of, h, map_zero]

/-- Induction for cocycles. -/
theorem cocycle_induction {p : CochRing R X → Prop} (h₀ : p 0)
    (hof : ∀ n (a : Coch R X n), cochDeg n a = 0 → p (cochOf n a))
    (hadd : ∀ a b, cochD a = 0 → cochD b = 0 → p a → p b → p (a + b)) {a : CochRing R X}
    (ha : cochD a = 0) : p a := by
  classical
  have key : ∀ s : Finset ℕ, cochD (∑ n ∈ s, cochOf n (a n)) = 0 ∧
      p (∑ n ∈ s, cochOf n (a n)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h₀
    | insert n s hn ih =>
      have h := cochDeg_eq_zero ha n
      rw [Finset.sum_insert hn, map_add, ih.1, cochD_of_eq_zero h, add_zero]
      exact ⟨rfl, hadd _ _ (cochD_of_eq_zero h) ih.1 (hof n _ h) ih.2⟩
  have := (key (DFinsupp.support a)).2
  rwa [show ∑ n ∈ DFinsupp.support a, cochOf n (a n) = a from DirectSum.sum_support_of a] at this

theorem mul_cocycle {a b : CochRing R X} (ha : cochD a = 0) (hb : cochD b = 0) :
    cochD (a * b) = 0 := by rw [cochD_mul, ha, hb, zero_mul, mul_zero, add_zero]

/-- **The class of a product.** -/
theorem cohClass_mul {a b : CochRing R X} (ha : cochD a = 0) (hb : cochD b = 0) :
    cohClass (a * b) = cohClass a * cohClass b := by
  have h₀ : cohClass (0 : CochRing R X) = 0 := map_zero (cohClassHom (R := R) (X := X))
  refine cocycle_induction (p := fun a => cohClass (a * b) = cohClass a * cohClass b) ?_ ?_ ?_ ha
  · rw [zero_mul, h₀, zero_mul]
  · intro p a ha
    have ha₁ := cochD_of_eq_zero ha
    refine cocycle_induction (p := fun b => cohClass (cochOf p a * b) =
      cohClass (cochOf p a) * cohClass b) ?_ ?_ ?_ hb
    · rw [mul_zero, h₀, mul_zero]
    · intro q b hb
      rw [cochOf_mul rfl, cohClass_of a ha, cohClass_of b hb, cohomologyOf_mul rfl,
        ← cochClass_cup rfl a b ha hb]
      exact cohClass_of _ _
    · intro b b' hb hb' h h'
      rw [mul_add, cohClass_add (mul_cocycle ha₁ hb) (mul_cocycle ha₁ hb'), h, h',
        cohClass_add hb hb', mul_add]
  · intro a a' ha ha' h h'
    rw [add_mul, cohClass_add (mul_cocycle ha hb) (mul_cocycle ha' hb), h, h', cohClass_add ha ha',
      add_mul]

/-- Each class is the class of a cocycle. -/
theorem exists_cohClass_eq (z : CohomologyRing R X) :
    ∃ a : CochRing R X, cochD a = 0 ∧ cohClass a = z := by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _, map_zero (cohClassHom (R := R) (X := X))⟩
  | of n z =>
    obtain ⟨a, ha, rfl⟩ := exists_cochClass_eq z
    exact ⟨cochOf n a, cochD_of_eq_zero ha, cohClass_of a ha⟩
  | add y z hy hz =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, rfl⟩ := hz
    exact ⟨a + b, by rw [map_add, ha, hb, add_zero], cohClass_add ha hb⟩

/-- **The class of a cocycle is zero if and only if it is a coboundary.** -/
theorem cohClass_eq_zero_iff {a : CochRing R X} (ha : cochD a = 0) :
    cohClass a = 0 ↔ ∃ e, cochD e = a := by
  classical
  constructor
  · intro h
    suffices h' : a ∈ LinearMap.range (cochD (R := R) (X := X)) from h'
    rw [← DirectSum.sum_support_of a]
    refine Submodule.sum_mem _ fun n _ => ?_
    have hn : cochClass (a n) (cochDeg_eq_zero ha n) = 0 := by
      rw [← cochClassAux_of, ← cohClass_apply, h, DirectSum.zero_apply]
    cases n with
    | zero =>
      rw [cochClass_eq_zero_iff_zero] at hn
      rw [hn, map_zero]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨c, hc⟩ := (cochClass_eq_zero_iff_succ _ _).mp hn
      exact ⟨cochOf n c, (cochD_of n c).trans (congrArg _ hc)⟩
  · rintro ⟨e, rfl⟩
    refine DFinsupp.ext fun n => ?_
    change cohClass (cochD e) n = 0
    rw [cohClass_apply, cochClassAux_of (cochDeg_eq_zero ha n)]
    cases n with
    | zero => exact (cochClass_eq_zero_iff_zero _ _).mpr (cochD_apply_zero e)
    | succ n => exact (cochClass_eq_zero_iff_succ _ _).mpr ⟨e n, (cochD_apply_succ e n).symm⟩

/-- Naturality of the classes of cocycles. -/
theorem cohomologyRingMap_cohClass (f : X ⟶ Y) {a : CochRing R Y} (ha : cochD a = 0) :
    cohomologyRingMap f (cohClass a) = cohClass (cochMap f a) := by
  have ha' : cochD (cochMap f a) = 0 := by rw [← cochMap_cochD, ha, map_zero]
  refine DFinsupp.ext fun n => ?_
  change cohomologyRingMap f (cohClass a) n = cohClass (cochMap f a) n
  rw [cohomologyRingMap_apply, cohClass_apply, cohClass_apply,
    cochClassAux_of (cochDeg_eq_zero ha n), cochClassAux_of (cochDeg_eq_zero ha' n),
    cohomologyMap_cochClass]
  congr 1
  exact (cochMap_apply f a n).symm

theorem cohClass_one : cohClass (1 : CochRing R X) = 1 := by
  have h : cochD (1 : CochRing R X) = 0 := by
    have := cochD_mul (1 : CochRing R X) 1
    rw [map_one cochEps, one_mul, mul_one, one_mul] at this
    exact left_eq_add.mp this
  -- the class of the unit is a left unit
  obtain ⟨a, ha, ha'⟩ := exists_cohClass_eq (1 : CohomologyRing R X)
  have := cohClass_mul h ha
  rw [one_mul, ha', mul_one] at this
  exact this.symm

end TopComb.MomentAngleTor
