module

public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength
public import TopComb.OrderedCellComplexes.CochainValues

/-!
# Products of families of cohomology classes

Let `k` be a commutative ring and let `αᵢ ∈ H^{dᵢ}(X; k)` for `i < n`.

* `TopComb.cupProd d α`: the cup product `α₀ ⌣ α₁ ⌣ ⋯ ⌣ αₙ₋₁ ∈ H^{∑ dᵢ}(X; k)`;
* `TopComb.singularCohomologyMap_cupProd`: it is natural;
* `TopComb.cupProd_eq_zero_of_eq`: if `2` is invertible in `k`, the degrees are equal and odd, and
  two of the classes are equal, then the product is zero;
* `TopComb.GluingData.exists_cocycle_cupProd`: on a simplex of a trisp, a cocycle of the product is
  the product of the values of cocycles of the classes on faces of the simplex.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet TauCeti MonoidalCategory

namespace TopComb

section

variable (X : TopCat.{u}) (k : Type u) [CommRing k]

/-- The singular cohomology `Hᵈ(X; k)` with coefficients in a commutative ring `k`. -/
abbrev RingCohomology (d : ℕ) : ModuleCat.{u} k :=
  X.singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d

variable {X k}

/-- The cup product of two classes with coefficients in a commutative ring. -/
abbrev ringCup {p q n : ℕ} (h : p + q = n) (a : RingCohomology X k p) (b : RingCohomology X k q) :
    RingCohomology X k n :=
  X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b

/-- The unit class, in a degree which is equal to zero. -/
def degreeZeroUnit {m : ℕ} (h : 0 = m) : RingCohomology X k m :=
  h ▸ (X.singularCohomologyZeroOne : RingCohomology X k 0)

/-- The unit class is natural. -/
theorem singularCohomologyMap_degreeZeroUnit {Y : TopCat.{u}} (f : X ⟶ Y) {m : ℕ} (h : 0 = m) :
    TopCat.singularCohomologyMap f m (degreeZeroUnit (X := Y) (k := k) h) = degreeZeroUnit h := by
  subst h
  exact singularCohomologyMap_singularCohomologyZeroOne f

/-- The unit class is a unit for the cup product. -/
theorem ringCup_degreeZeroUnit {p m n : ℕ} (h : 0 = m) (h' : p + m = p) (e : p = n)
    (h'' : p + m = n)
    (a : RingCohomology X k p) : ringCup h'' a (degreeZeroUnit h) = e ▸ a := by
  subst h e
  exact X.singularCup_singularCohomologyZeroOne_right h' a

/-- Cup products are natural. -/
theorem singularCohomologyMap_ringCup {Y : TopCat.{u}} (f : X ⟶ Y) {p q n : ℕ} (h : p + q = n)
    (a : RingCohomology Y k p) (b : RingCohomology Y k q) :
    TopCat.singularCohomologyMap f n (ringCup h a b) =
      ringCup h (TopCat.singularCohomologyMap f p a) (TopCat.singularCohomologyMap f q b) :=
  (TopCat.singularCup_naturality f k _ _ p q n h a b).symm

/-- **The cup product `α₀ ⌣ α₁ ⌣ ⋯ ⌣ αₙ₋₁`** of classes `αᵢ ∈ H^{dᵢ}(X; k)`, with the unit class as
the product of the empty family. -/
def cupProd : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ i, RingCohomology X k (d i)) →
    RingCohomology X k (∑ i, d i)
  | 0, d, _ => degreeZeroUnit (Fin.sum_univ_zero d).symm
  | _ + 1, d, α => ringCup (Fin.sum_univ_succ d).symm (α 0)
      (cupProd (fun i ↦ d i.succ) fun i ↦ α i.succ)

/-- The first factor of a product. -/
theorem cupProd_succ {n : ℕ} (d : Fin (n + 1) → ℕ) (α : ∀ i, RingCohomology X k (d i)) :
    cupProd d α = ringCup (Fin.sum_univ_succ d).symm (α 0)
      (cupProd (fun i ↦ d i.succ) fun i ↦ α i.succ) := rfl

/-- Cup products of families are natural. -/
theorem singularCohomologyMap_cupProd {Y : TopCat.{u}} (f : X ⟶ Y) : ∀ {n : ℕ} (d : Fin n → ℕ)
    (α : ∀ i, RingCohomology Y k (d i)),
    TopCat.singularCohomologyMap f (∑ i, d i) (cupProd d α) =
      cupProd d fun i ↦ TopCat.singularCohomologyMap f (d i) (α i)
  | 0, _, _ => singularCohomologyMap_degreeZeroUnit f _
  | _ + 1, d, α => (singularCohomologyMap_ringCup f _ _ _).trans
      (congrArg _ (singularCohomologyMap_cupProd f (fun i ↦ d i.succ) fun i ↦ α i.succ))

/-! ### Products of classes of equal odd degree -/

/-- The multiplication of the ring of coefficients is commutative. -/
theorem braiding_leftUnitor_hom : (β_ (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))).hom ≫
    (λ_ (𝟙_ (ModuleCat.{u} k))).hom = (λ_ (𝟙_ (ModuleCat.{u} k))).hom := by
  rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id, Category.comp_id]

/-- The square of a class of odd degree is zero if `2` is invertible. -/
theorem ringCup_self [Invertible (2 : k)] {d n : ℕ} (hd : Odd d) (h : d + d = n)
    (a : RingCohomology X k d) : ringCup h a a = 0 :=
  X.singularCup_self_eq_zero_of_odd k
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    braiding_leftUnitor_hom hd h a

/-- A class of odd degree has product zero with each multiple of itself if `2` is invertible. -/
theorem ringCup_ringCup_self [Invertible (2 : k)] {d q m n : ℕ} (hd : Odd d) (h : d + q = m)
    (h' : d + m = n) (a : RingCohomology X k d) (b : RingCohomology X k q) :
    ringCup h' a (ringCup h a b) = 0 := by
  refine (X.singularCup_assoc_unit k rfl (by omega) h h' a a b).symm.trans ?_
  have h0 : X.singularCup k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom
      d d (d + d) rfl a a = 0 := ringCup_self hd rfl a
  rw [h0, map_zero, LinearMap.zero_apply]

/-- If the product of `a` and `c` is zero, then so is the product of `a`, `b` and `c`. -/
theorem ringCup_ringCup_eq_zero {p q r m m' n : ℕ} (hm : p + r = m) (hm' : q + r = m')
    (hn : p + m' = n) (a : RingCohomology X k p) (b : RingCohomology X k q)
    (c : RingCohomology X k r) (h : ringCup hm a c = 0) :
    ringCup hn a (ringCup hm' b c) = 0 := by
  have h1 := X.singularCup_left_comm_tensorUnit k braiding_leftUnitor_hom (by monoidal) hm
    (show q + m = n by omega) hm' hn b a c
  refine h1.trans ?_
  have h2 : X.singularCup k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom
      p r m hm a c = 0 := h
  rw [h2, map_zero, smul_zero]

/-- The product of a class `a` of odd degree with a product of classes of the same degree which
contains `a` is zero if `2` is invertible. -/
theorem ringCup_cupProd_eq_zero [Invertible (2 : k)] {d : ℕ} (hd : Odd d) :
    ∀ {n m : ℕ} (h : d + ∑ _ : Fin n, d = m) (β : Fin n → RingCohomology X k d) (j : Fin n),
      ringCup h (β j) (cupProd (fun _ ↦ d) β) = 0
  | n + 1, m, h, β, j => by
    rw [cupProd_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact ringCup_ringCup_self hd _ _ _ _
    · exact ringCup_ringCup_eq_zero rfl _ _ _ _ _
        (ringCup_cupProd_eq_zero hd rfl (fun i ↦ β i.succ) j)

/-- **The product of classes of the same odd degree vanishes if two of them are equal**, if `2` is
invertible in the ring of coefficients. -/
theorem cupProd_eq_zero_of_eq [Invertible (2 : k)] {d : ℕ} (hd : Odd d) :
    ∀ {n : ℕ} (α : Fin n → RingCohomology X k d) {i j : Fin n}, i ≠ j → α i = α j →
      cupProd (fun _ ↦ d) α = 0
  | n + 1, α, i, j, hij, h => by
    rw [cupProd_succ]
    induction i using Fin.cases with
    | zero =>
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hij.symm
      rw [h]
      exact ringCup_cupProd_eq_zero hd _ (fun i ↦ α i.succ) j
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [← h]
        exact ringCup_cupProd_eq_zero hd _ (fun i ↦ α i.succ) i
      | succ j =>
        have h1 := cupProd_eq_zero_of_eq hd (fun i ↦ α i.succ)
          (fun h' ↦ hij (congrArg Fin.succ h')) h
        exact (congrArg _ h1).trans (map_zero _)

/-! ### Products of classes of positive degree -/

/-- A product of `n` classes of positive degree in the sense of the cup length is the cup product of
a family of `n` classes of positive degree. -/
theorem exists_cupProd_of_isPositiveDegreeCupProduct {X : Type u} [TopologicalSpace X] {n D : ℕ}
    {x : RingCohomology (TopCat.of X) k D} (hx : IsPositiveDegreeCupProduct X k n x) :
    ∃ (d : Fin n → ℕ) (α : ∀ i, RingCohomology (TopCat.of X) k (d i)) (h : ∑ i, d i = D),
      (∀ i, d i ≠ 0) ∧ h ▸ cupProd d α = x := by
  induction hx with
  | @single p hp a =>
    refine ⟨fun _ ↦ p, fun _ ↦ a, by simp, fun _ ↦ hp, ?_⟩
    have h1 := ringCup_degreeZeroUnit (X := TopCat.of X) (k := k) (p := p)
      (Fin.sum_univ_zero fun _ : Fin 0 ↦ p).symm (by simp) (n := ∑ _ : Fin 1, p) (by simp)
      (Fin.sum_univ_succ fun _ : Fin 1 ↦ p).symm a
    rw [show cupProd (fun _ : Fin 1 ↦ p) (fun _ ↦ a) = _ from h1]
  | @cup n p q D hp h a y hy ih =>
    obtain ⟨d, α, rfl, hd, rfl⟩ := ih
    subst h
    have e : ∑ i, (Fin.cons p d : Fin (n + 1) → ℕ) i = p + ∑ i, d i := Fin.sum_univ_succ _
    refine ⟨Fin.cons p d, Fin.cons (α := fun i ↦ RingCohomology (TopCat.of X) k
      ((Fin.cons p d : Fin (n + 1) → ℕ) i)) a α, e, Fin.cases hp hd, ?_⟩
    have h1 : ∀ (m : ℕ) (h : p + ∑ i, d i = m) (h' : m = p + ∑ i, d i),
        h' ▸ ringCup h a (cupProd d α) = ringCup rfl a (cupProd d α) := by
      rintro _ rfl _
      rfl
    exact h1 _ e.symm e

end

/-! ### Values on the simplices of a trisp -/

namespace GluingData

variable (S : GluingData.{u}) (k : Type u) [CommRing k]

/-- The class of a singular cocycle of the space of a trisp. -/
abbrev cycleClass {n : ℕ} (z : (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles n) :
    RingCohomology S.Space k n :=
  (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).homologyπ n z

/-- Every class is the class of a cocycle. -/
theorem exists_cycleClass_eq {n : ℕ} (a : RingCohomology S.Space k n) :
    ∃ z, cycleClass S k z = a :=
  HomologicalComplex.moduleCat_homologyπ_surjective _ n a

/-- **Cup products on the simplices of a trisp.** Let `D = ∑ dᵢ`. For each simplex `s` of dimension
`D` and each `i` there is a face `φᵢ(s)` of dimension `dᵢ` such that, for all cocycles `zᵢ` of
degree `dᵢ`, the product of the classes of the `zᵢ` is the class of a cocycle whose value on `s` is
the product of the values of the `zᵢ` on the faces `φᵢ(s)`. -/
theorem exists_cocycle_cupProd : ∀ {n : ℕ} (d : Fin n → ℕ),
    ∃ φ : ∀ i, S.Simplex (∑ i, d i) → S.Simplex (d i),
      ∀ z : ∀ i, (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles (d i),
        ∃ w, cycleClass S k w = cupProd d (fun i ↦ cycleClass S k (z i)) ∧
          ∀ s, cellValues w s = ∏ i, cellValues (z i) (φ i s)
  | 0, d => by
    refine ⟨fun i ↦ i.elim0, fun z ↦ ?_⟩
    have h : ∀ (m : ℕ) (h : 0 = m),
        ∃ w : (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles m,
          cycleClass S k w = degreeZeroUnit h ∧ ∀ s, cellValues w s = 1 := by
      rintro _ rfl
      exact ⟨S.Space.constSingularCocycle k (𝟙 (𝟙_ (ModuleCat.{u} k))),
        (TopCat.singularCohomologyZeroOne_def (k := k) S.Space).symm,
        cellValues_constSingularCocycle⟩
    obtain ⟨w, h1, h2⟩ := h _ (Fin.sum_univ_zero d).symm
    exact ⟨w, h1, fun s ↦ (h2 s).trans (Fin.prod_univ_zero _).symm⟩
  | n + 1, d => by
    obtain ⟨φ, hφ⟩ := exists_cocycle_cupProd fun i ↦ d i.succ
    have h : d 0 + ∑ i, d (Fin.succ i) = ∑ i, d i := (Fin.sum_univ_succ d).symm
    refine ⟨Fin.cons (α := fun i ↦ S.Simplex (∑ i, d i) → S.Simplex (d i))
      (face (SimplexCategory.subinterval 0 (d 0) (by omega))) fun i s ↦
        φ i (face (SimplexCategory.subinterval (d 0) (∑ i, d (Fin.succ i)) (by omega)) s),
      fun z ↦ ?_⟩
    obtain ⟨w, h1, h2⟩ := hφ fun i ↦ z i.succ
    refine ⟨_, ((congrArg (ringCup h (cycleClass S k (z 0))) h1).symm.trans
      (TopCat.singularCup_homologyπ S.Space k _ _ _ _ _ h (z 0) w)).symm, fun s ↦ ?_⟩
    refine (cellValues_cupCycles h (z 0) w s).trans ?_
    rw [Fin.prod_univ_succ, h2]
    rfl

end GluingData

end TopComb
