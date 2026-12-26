module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

/-!
# Cohomology rings of algebras with a derivation

An algebra `A` with an automorphism `ε` of order two (the sign of the degree) and an `ε`-derivation
`d` with `d² = 0` and `d ε = -ε d` has a cohomology ring, the quotient of the algebra of the
cocycles by the two-sided ideal of the coboundaries. This is the cohomology ring of a differential
graded algebra, without reference to the grading.

## Main definitions and statements

* `TopComb.MomentAngleTor.DGData`: the data; `TopComb.MomentAngleTor.DGData.Cohomology`.
* `TopComb.MomentAngleTor.DGData.lift`: the ring isomorphism that a surjective map with the kernel
  of the coboundaries induces.
-/

@[expose] public section

namespace TopComb.MomentAngleTor

/-- An `ε`-derivation `d` with `d² = 0` on an algebra `A`. -/
structure DGData (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- the differential -/
  d : A →ₗ[R] A
  /-- the sign of the degree -/
  ε : A →ₐ[R] A
  d_mul : ∀ a b, d (a * b) = d a * b + ε a * d b
  d_d : ∀ a, d (d a) = 0
  d_ε : ∀ a, d (ε a) = -ε (d a)
  ε_ε : ∀ a, ε (ε a) = a

namespace DGData

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (D : DGData R A)

theorem d_one : D.d 1 = 0 := by
  have := D.d_mul 1 1
  rw [map_one D.ε, one_mul, mul_one, one_mul] at this
  exact left_eq_add.mp this

/-- The algebra of the cocycles. -/
def cocycles : Subalgebra R A where
  carrier := {a | D.d a = 0}
  mul_mem' {a b} ha hb := by
    change D.d (a * b) = 0
    rw [D.d_mul, show D.d a = 0 from ha, show D.d b = 0 from hb, zero_mul, mul_zero, add_zero]
  add_mem' {a b} ha hb := by
    change D.d (a + b) = 0
    rw [map_add, show D.d a = 0 from ha, show D.d b = 0 from hb, add_zero]
  algebraMap_mem' r := by
    change D.d (algebraMap R A r) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, D.d_one, smul_zero]

theorem mem_cocycles {a : A} : a ∈ D.cocycles ↔ D.d a = 0 := Iff.rfl

/-- The ideal of the coboundaries in the algebra of the cocycles. -/
def coboundaries : Ideal D.cocycles where
  carrier := {a | ∃ x, D.d x = a.1}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy]; rfl⟩
  smul_mem' := by
    rintro c a ⟨x, hx⟩
    refine ⟨D.ε c.1 * x, ?_⟩
    rw [D.d_mul, D.d_ε, D.mem_cocycles.mp c.2, map_zero, neg_zero, zero_mul, zero_add, D.ε_ε, hx]
    rfl

theorem mem_coboundaries {a : D.cocycles} : a ∈ D.coboundaries ↔ ∃ x, D.d x = a.1 := Iff.rfl

instance : D.coboundaries.IsTwoSided := ⟨by
  rintro a c ⟨x, hx⟩
  refine ⟨x * c.1, ?_⟩
  rw [D.d_mul, D.mem_cocycles.mp c.2, mul_zero, add_zero, hx]
  rfl⟩

/-- **The cohomology ring**: the cocycles modulo the coboundaries. -/
abbrev Cohomology : Type _ := D.cocycles ⧸ D.coboundaries

/-- The class of a cocycle. -/
def cls (a : D.cocycles) : D.Cohomology := Ideal.Quotient.mk D.coboundaries a

theorem cls_surjective : Function.Surjective D.cls := Ideal.Quotient.mk_surjective

theorem cls_eq_zero_iff (a : D.cocycles) : D.cls a = 0 ↔ ∃ x, D.d x = a.1 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The class of a cocycle as a linear map. -/
def clsHom : D.cocycles →ₗ[R] D.Cohomology :=
  (Ideal.Quotient.mkₐ R D.coboundaries).toLinearMap

theorem clsHom_apply (a : D.cocycles) : D.clsHom a = D.cls a := rfl

/-- The class of a sum of cocycles. -/
theorem sum_cls {κ : Type*} (s : Finset κ) (f : κ → A) (hf : ∀ k, f k ∈ D.cocycles)
    (h : ∑ k ∈ s, f k ∈ D.cocycles) : ∑ k ∈ s, D.cls ⟨f k, hf k⟩ = D.cls ⟨∑ k ∈ s, f k, h⟩ := by
  refine (map_sum D.clsHom (fun k => ⟨f k, hf k⟩) s).symm.trans (congrArg D.cls (Subtype.ext ?_))
  rw [AddSubmonoidClass.coe_finsetSum]

/-- A surjective map of algebras on the cocycles whose kernel consists of the coboundaries induces
an isomorphism of the cohomology ring. -/
noncomputable def lift {H : Type*} [Ring H] [Algebra R H] (f : D.cocycles →ₐ[R] H)
    (hf : ∀ a, f a = 0 ↔ ∃ x, D.d x = a.1) (hs : Function.Surjective f) : D.Cohomology ≃ₐ[R] H :=
  AlgEquiv.ofBijective (Ideal.Quotient.liftₐ D.coboundaries f fun a ha => (hf a).mpr ha) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨a, rfl⟩ := D.cls_surjective x
      exact (D.cls_eq_zero_iff a).mpr ((hf a).mp hx)
    · intro y
      obtain ⟨a, rfl⟩ := hs y
      exact ⟨D.cls a, rfl⟩

@[simp] theorem lift_cls {H : Type*} [Ring H] [Algebra R H] (f : D.cocycles →ₐ[R] H)
    (hf : ∀ a, f a = 0 ↔ ∃ x, D.d x = a.1) (hs : Function.Surjective f) (a : D.cocycles) :
    D.lift f hf hs (D.cls a) = f a := rfl

/-! ### Maps -/

variable {A' : Type*} [Ring A'] [Algebra R A'] (D' : DGData R A')

/-- **A surjective map of differential algebras with an acyclic kernel induces an isomorphism** of
the cohomology rings. -/
noncomputable def cohomologyEquiv (f : A →ₐ[R] A') (hd : ∀ a, f (D.d a) = D'.d (f a))
    (hs : Function.Surjective f) (hk : ∀ a, f a = 0 → D.d a = 0 → ∃ x, f x = 0 ∧ D.d x = a) :
    D.Cohomology ≃ₐ[R] D'.Cohomology :=
  D.lift ((Ideal.Quotient.mkₐ R D'.coboundaries).comp
      ((f.comp D.cocycles.val).codRestrict D'.cocycles fun a => by
        change D'.d (f a.1) = 0
        rw [← hd, D.mem_cocycles.mp a.2, map_zero]))
    (fun a => by
      refine (D'.cls_eq_zero_iff _).trans ⟨?_, ?_⟩
      · rintro ⟨x', hx'⟩
        obtain ⟨x, rfl⟩ := hs x'
        change D'.d (f x) = f a.1 at hx'
        obtain ⟨y, -, hy⟩ := hk (a.1 - D.d x) (by rw [map_sub, hd, hx', sub_self])
          (by rw [map_sub, D.d_d, D.mem_cocycles.mp a.2, sub_zero])
        exact ⟨x + y, by rw [map_add, hy, add_sub_cancel]⟩
      · rintro ⟨x, hx⟩
        exact ⟨f x, by rw [← hd, hx]; rfl⟩)
    (by
      intro y
      obtain ⟨⟨a', ha'⟩, rfl⟩ := D'.cls_surjective y
      obtain ⟨a, rfl⟩ := hs a'
      obtain ⟨x, hx, hx'⟩ := hk (D.d a) (by rw [hd]; exact ha') (D.d_d a)
      refine ⟨⟨a - x, ?_⟩, ?_⟩
      · change D.d (a - x) = 0
        rw [map_sub, hx', sub_self]
      · refine congrArg D'.cls (Subtype.ext ?_)
        change f (a - x) = f a
        rw [map_sub, hx, sub_zero])

theorem cohomologyEquiv_cls (f : A →ₐ[R] A') (hd : ∀ a, f (D.d a) = D'.d (f a))
    (hs : Function.Surjective f) (hk : ∀ a, f a = 0 → D.d a = 0 → ∃ x, f x = 0 ∧ D.d x = a)
    (a : D.cocycles) : D.cohomologyEquiv D' f hd hs hk (D.cls a) = D'.cls ⟨f a.1, by
      change D'.d (f a.1) = 0
      rw [← hd, D.mem_cocycles.mp a.2, map_zero]⟩ := rfl

/-! ### Quotients -/

/-- The quotient by a two-sided ideal that is closed under the differential and the sign. -/
def quotient (I : Ideal A) [I.IsTwoSided] (hd : ∀ a ∈ I, D.d a ∈ I) (hε : ∀ a ∈ I, D.ε a ∈ I) :
    DGData R (A ⧸ I) where
  d := (I.restrictScalars R).mapQ (I.restrictScalars R) D.d fun a ha => hd a ha
  ε := Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R I).comp D.ε) fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hε a ha)
  d_mul x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (Ideal.Quotient.mk I) (D.d_mul a b)
  d_d x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I) (D.d_d a)
  d_ε x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I) (D.d_ε a)
  ε_ε x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I) (D.ε_ε a)

theorem quotient_d_mk (I : Ideal A) [I.IsTwoSided] (hd : ∀ a ∈ I, D.d a ∈ I)
    (hε : ∀ a ∈ I, D.ε a ∈ I) (a : A) :
    (D.quotient I hd hε).d (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (D.d a) := rfl

end DGData

end TopComb.MomentAngleTor
