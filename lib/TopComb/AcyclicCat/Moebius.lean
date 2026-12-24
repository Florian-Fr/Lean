module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Set.Card
public import TopComb.AcyclicCat.Intervals

/-!
# The incidence algebra and the Möbius function of an acyclic category

The functions on the arrows of an acyclic category `C` with values in a ring `k` form a ring under
the convolution `(α * β) m = ∑ α m₁ * β m₂`, the sum over all factorisations `m = m₁ ≫ m₂`. For a
poset this is the incidence algebra. The function `ζ` with the value `1` on all arrows is
invertible; its inverse is the Möbius function (D. Kozlov, *Combinatorial Algebraic Topology*,
Section 10.6).

All that is needed is that every arrow has only finitely many factorisations. This holds for
finite categories and for locally finite posets, and it passes to products.

## Main definitions and results

* `TopComb.AcyclicCat.IsIntervalFinite`: every arrow has only finitely many factorisations.
* `TopComb.AcyclicCat.IncidenceAlg`: the ring of functions on the arrows, with convolution; it is a
  `k`-algebra for a commutative ring `k`. For posets it is Mathlib's `IncidenceAlgebra`
  (`incidenceAlgEquiv`).
* `TopComb.AcyclicCat.moebius`: the Möbius function; `moebius_mul_zeta`, `zeta_mul_moebius` and the
  uniqueness `mul_zeta_eq_one_iff`, `zeta_mul_eq_one_iff`; the recursions `moebius_eq_neg_sum` and
  `moebius_eq_neg_sum'`. For posets it is `IncidenceAlgebra.mu` (`moebius_eq_mu`).
* `TopComb.AcyclicCat.IncidenceAlg.toEnd`: the representation of the algebra on functions on the
  objects, and **Möbius inversion** `moebius_inversion`.
* `TopComb.AcyclicCat.moebius_prod`: `μ (α, β) = μ α * μ β` in a product of two categories.
* `TopComb.AcyclicCat.eq_moebius_of_isTerminal`: for a terminal object `t`, the values of `μ` on the
  arrows to `t` are given by the recursion over the objects.
-/

@[expose] public section

open CategoryTheory

universe v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section Finiteness

/-- A category is **interval finite** if every arrow has only finitely many factorisations into two
arrows. -/
class IsIntervalFinite (C : Type u) [Category.{v} C] : Prop where
  /-- The interval of an arrow has finitely many objects. -/
  finite_factorisation {x y : C} (m : x ⟶ y) : Finite (Factorisation m)

instance [IsIntervalFinite C] {x y : C} (m : x ⟶ y) : Finite (Factorisation m) :=
  IsIntervalFinite.finite_factorisation m

/-- The factorisations of an arrow of an interval finite category, as a finite type. -/
noncomputable instance [IsIntervalFinite C] {x y : C} (m : x ⟶ y) : Fintype (Factorisation m) :=
  Fintype.ofFinite _

/-- In a finite category only finitely many arrows start at a given object. -/
instance finite_under [Finite C] [∀ x y : C, Finite (x ⟶ y)] (x : C) : Finite (Under x) :=
  Finite.of_injective (β := Σ y, x ⟶ y) (fun f => ⟨f.right, f.hom⟩) fun f g h => by
    obtain ⟨⟨⟨⟩⟩, a, p⟩ := f
    obtain ⟨⟨⟨⟩⟩, b, q⟩ := g
    cases h
    rfl

/-- A category in which only finitely many arrows start at every object is interval finite. -/
instance [∀ x : C, Finite (Under x)] : IsIntervalFinite C where
  finite_factorisation {x _} m :=
    Finite.of_injective (β := Σ f : Under x, Under f.right)
      (fun d => ⟨Under.mk d.ι, Under.mk d.π⟩) fun d e h => by
        obtain ⟨z, a, b, hd⟩ := d
        obtain ⟨w, a', b', he⟩ := e
        cases h
        rfl

/-- A locally finite poset is an interval finite category. -/
instance {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] : IsIntervalFinite P where
  finite_factorisation {x y} m :=
    Finite.of_injective (β := Set.Icc x y) (fun d => ⟨d.mid, leOfHom d.ι, leOfHom d.π⟩)
      fun d e h => by
        obtain ⟨z, a, b, hd⟩ := d
        obtain ⟨w, a', b', he⟩ := e
        obtain rfl : z = w := congrArg Subtype.val h
        obtain rfl : a = a' := Subsingleton.elim _ _
        obtain rfl : b = b' := Subsingleton.elim _ _
        rfl

/-- A factorisation of an arrow in a product is a pair of factorisations. -/
def factorisationProdEquiv {x y : C × D} (m : x ⟶ y) :
    Factorisation m ≃ Factorisation m.1 × Factorisation m.2 where
  toFun d := (⟨d.mid.1, d.ι.1, d.π.1, congrArg Prod.fst d.ι_π⟩,
    ⟨d.mid.2, d.ι.2, d.π.2, congrArg Prod.snd d.ι_π⟩)
  invFun d := ⟨(d.1.mid, d.2.mid), (d.1.ι, d.2.ι), (d.1.π, d.2.π), Prod.ext d.1.ι_π d.2.ι_π⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [IsIntervalFinite C] [IsIntervalFinite D] : IsIntervalFinite (C × D) where
  finite_factorisation m := Finite.of_equiv _ (factorisationProdEquiv m).symm

/-- A factorisation whose first arrow is an identity is the initial one. -/
theorem factorisation_eq_initial {x y : C} {m : x ⟶ y} {d : Factorisation m}
    (hd : MorphismProperty.identities C d.ι) : d = Factorisation.initial := by
  obtain ⟨z, a, b, h⟩ := d
  dsimp only at hd
  obtain ⟨_⟩ := hd
  obtain rfl : b = m := (Category.id_comp b).symm.trans h
  rfl

/-- A factorisation whose second arrow is an identity is the terminal one. -/
theorem factorisation_eq_terminal {x y : C} {m : x ⟶ y} {d : Factorisation m}
    (hd : MorphismProperty.identities C d.π) : d = Factorisation.terminal := by
  obtain ⟨z, a, b, h⟩ := d
  dsimp only at hd
  obtain ⟨_⟩ := hd
  obtain rfl : a = m := (Category.comp_id a).symm.trans h
  rfl

end Finiteness

section Algebra

/-- The functions on the arrows of the category `C` with values in `k`. With pointwise addition and
the convolution product they form the **incidence algebra** of `C`. -/
structure IncidenceAlg (k : Type*) (C : Type u) [Category.{v} C] where
  /-- The value of the function at an arrow. -/
  toFun : ∀ ⦃x y : C⦄, (x ⟶ y) → k

variable {k : Type*}

namespace IncidenceAlg

instance : CoeFun (IncidenceAlg k C) fun _ => ∀ ⦃x y : C⦄, (x ⟶ y) → k := ⟨toFun⟩

theorem toFun_injective :
    Function.Injective (toFun : IncidenceAlg k C → ∀ (x y : C), (x ⟶ y) → k) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg mk h

@[ext]
theorem ext {α β : IncidenceAlg k C} (h : ∀ ⦃x y : C⦄ (m : x ⟶ y), α m = β m) : α = β :=
  toFun_injective (funext fun _ => funext fun _ => funext fun m => h m)

instance [Zero k] : Zero (IncidenceAlg k C) := ⟨⟨fun _ _ _ => 0⟩⟩
instance [Add k] : Add (IncidenceAlg k C) := ⟨fun α β => ⟨fun _ _ m => α m + β m⟩⟩
instance [Neg k] : Neg (IncidenceAlg k C) := ⟨fun α => ⟨fun _ _ m => -α m⟩⟩
instance [Sub k] : Sub (IncidenceAlg k C) := ⟨fun α β => ⟨fun _ _ m => α m - β m⟩⟩
instance {R : Type*} [SMul R k] : SMul R (IncidenceAlg k C) := ⟨fun c α => ⟨fun _ _ m => c • α m⟩⟩

instance [AddCommMonoid k] : AddCommMonoid (IncidenceAlg k C) :=
  toFun_injective.addCommMonoid _ rfl (fun _ _ => rfl) fun _ _ => rfl

instance [AddCommGroup k] : AddCommGroup (IncidenceAlg k C) :=
  toFun_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

/-- The value at an arrow as a homomorphism. -/
def evalHom [AddCommMonoid k] {x y : C} (m : x ⟶ y) : IncidenceAlg k C →+ k where
  toFun α := α m
  map_zero' := rfl
  map_add' _ _ := rfl

instance {R : Type*} [Semiring R] [AddCommMonoid k] [Module R k] : Module R (IncidenceAlg k C) :=
  toFun_injective.module R ⟨⟨toFun, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

@[simp]
protected theorem zero_apply [Zero k] {x y : C} (m : x ⟶ y) : (0 : IncidenceAlg k C) m = 0 := rfl

@[simp]
protected theorem add_apply [Add k] (α β : IncidenceAlg k C) {x y : C} (m : x ⟶ y) :
    (α + β) m = α m + β m := rfl

@[simp]
protected theorem neg_apply [Neg k] (α : IncidenceAlg k C) {x y : C} (m : x ⟶ y) :
    (-α) m = -α m := rfl

@[simp]
protected theorem sub_apply [Sub k] (α β : IncidenceAlg k C) {x y : C} (m : x ⟶ y) :
    (α - β) m = α m - β m := rfl

@[simp]
protected theorem smul_apply {R : Type*} [SMul R k] (c : R) (α : IncidenceAlg k C) {x y : C}
    (m : x ⟶ y) : (c • α) m = c • α m := rfl

@[simp]
protected theorem sum_apply [AddCommMonoid k] {ι : Type*} (s : Finset ι) (α : ι → IncidenceAlg k C)
    {x y : C} (m : x ⟶ y) : (∑ i ∈ s, α i) m = ∑ i ∈ s, α i m :=
  map_sum (evalHom m) α s

open Classical in
/-- The unit of the convolution: `1` on the identities and `0` on all other arrows. -/
noncomputable instance [Zero k] [One k] : One (IncidenceAlg k C) where
  one := ⟨fun _ _ m => if MorphismProperty.identities C m then 1 else 0⟩

open Classical in
protected theorem one_apply [Zero k] [One k] {x y : C} (m : x ⟶ y) :
    (1 : IncidenceAlg k C) m = if MorphismProperty.identities C m then 1 else 0 := rfl

@[simp]
theorem one_id [Zero k] [One k] (x : C) : (1 : IncidenceAlg k C) (𝟙 x) = 1 :=
  ite_eq_left ⟨x⟩

theorem one_of_not [Zero k] [One k] {x y : C} {m : x ⟶ y}
    (hm : ¬ MorphismProperty.identities C m) : (1 : IncidenceAlg k C) m = 0 :=
  ite_eq_right hm

open Classical in
/-- In an acyclic category the function `1` has the value `1` on the arrows with equal source and
target. -/
theorem one_apply_eq [Zero k] [One k] [IsAcyclicCat C] {x y : C} (m : x ⟶ y) :
    (1 : IncidenceAlg k C) m = if x = y then 1 else 0 := by
  rw [IncidenceAlg.one_apply]
  exact if_congr (identities_iff m) rfl rfl

section Mul

variable [IsIntervalFinite C]

/-- The convolution `(α * β) m = ∑ α m₁ * β m₂`, the sum over all factorisations `m = m₁ ≫ m₂`. -/
noncomputable instance [NonUnitalNonAssocSemiring k] : Mul (IncidenceAlg k C) where
  mul α β := ⟨fun _ _ m => ∑ d : Factorisation m, α d.ι * β d.π⟩

protected theorem mul_apply [NonUnitalNonAssocSemiring k] (α β : IncidenceAlg k C) {x y : C}
    (m : x ⟶ y) :
    (α * β) m = ∑ d : Factorisation m, α d.ι * β d.π := rfl

/-- The convolution as a sum over the pairs of composable arrows with composition `m`. -/
theorem mul_apply_finsum [NonUnitalNonAssocSemiring k] (α β : IncidenceAlg k C) {x y : C}
    (m : x ⟶ y) : (α * β) m = ∑ᶠ p : {p : Σ z, (x ⟶ z) × (z ⟶ y) // p.2.1 ≫ p.2.2 = m},
      α p.1.2.1 * β p.1.2.2 := by
  rw [IncidenceAlg.mul_apply, ← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv (factorisationEquivPairs m)
    (f := fun p => α p.1.2.1 * β p.1.2.2)

/-- The function `1` is a left unit for the convolution. -/
protected theorem one_convolution [NonAssocSemiring k] (α : IncidenceAlg k C) : 1 * α = α := by
  ext x y m
  rw [IncidenceAlg.mul_apply, Finset.sum_eq_single (Factorisation.initial : Factorisation m)]
  · exact (congrArg (· * α m) (one_id x)).trans (one_mul _)
  · exact fun d _ hd => by rw [one_of_not fun h => hd (factorisation_eq_initial h), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The function `1` is a right unit for the convolution. -/
protected theorem convolution_one [NonAssocSemiring k] (α : IncidenceAlg k C) : α * 1 = α := by
  ext x y m
  rw [IncidenceAlg.mul_apply, Finset.sum_eq_single (Factorisation.terminal : Factorisation m)]
  · exact (congrArg (α m * ·) (one_id y)).trans (mul_one _)
  · exact fun d _ hd => by rw [one_of_not fun h => hd (factorisation_eq_terminal h), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [IsIntervalFinite C] in
private theorem factorisationAssoc_aux₁ {x y z w : C} {m : x ⟶ y} {a : x ⟶ z} {b : z ⟶ y}
    {c : x ⟶ w} {d : w ⟶ z} (h : a ≫ b = m) (h' : c ≫ d = a) :
    (⟨⟨z, c ≫ d, b, by rw [h', h]⟩, ⟨w, c, d, rfl⟩⟩ :
      Σ d : Factorisation m, Factorisation d.ι) = ⟨⟨z, a, b, h⟩, ⟨w, c, d, h'⟩⟩ := by
  subst h'
  rfl

omit [IsIntervalFinite C] in
private theorem factorisationAssoc_aux₂ {x y z w : C} {m : x ⟶ y} {a : x ⟶ z} {b : z ⟶ y}
    {c : z ⟶ w} {d : w ⟶ y} (h : a ≫ b = m) (h' : c ≫ d = b) :
    (⟨⟨z, a, c ≫ d, by rw [h', h]⟩, ⟨w, c, d, rfl⟩⟩ :
      Σ d : Factorisation m, Factorisation d.π) = ⟨⟨z, a, b, h⟩, ⟨w, c, d, h'⟩⟩ := by
  subst h'
  rfl

/-- The two ways to write a factorisation into three arrows. -/
private def factorisationAssoc {x y : C} (m : x ⟶ y) :
    (Σ d : Factorisation m, Factorisation d.ι) ≃ Σ d : Factorisation m, Factorisation d.π where
  toFun p := ⟨⟨p.2.mid, p.2.ι, p.2.π ≫ p.1.π, by rw [p.2.ι_π_assoc, p.1.ι_π]⟩,
    ⟨p.1.mid, p.2.π, p.1.π, rfl⟩⟩
  invFun p := ⟨⟨p.2.mid, p.1.ι ≫ p.2.ι, p.2.π, by rw [Category.assoc, p.2.ι_π, p.1.ι_π]⟩,
    ⟨p.1.mid, p.1.ι, p.2.ι, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨z, a, b, h⟩, ⟨w, c, d, h'⟩⟩
    exact factorisationAssoc_aux₁ h h'
  right_inv := by
    rintro ⟨⟨z, a, b, h⟩, ⟨w, c, d, h'⟩⟩
    exact factorisationAssoc_aux₂ h h'

/-- **The convolution is associative.** Both products are the sum of `α m₁ * β m₂ * γ m₃` over all
factorisations `m = m₁ ≫ m₂ ≫ m₃`. -/
protected theorem convolution_assoc [NonUnitalSemiring k] (α β γ : IncidenceAlg k C) :
    α * β * γ = α * (β * γ) := by
  ext x y m
  simp only [IncidenceAlg.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma',
    Finset.univ_sigma_univ]
  exact Fintype.sum_equiv (factorisationAssoc m) _ _ fun p => mul_assoc _ _ _

noncomputable instance [Semiring k] : Semiring (IncidenceAlg k C) where
  __ := (inferInstance : AddCommMonoid (IncidenceAlg k C))
  mul := (· * ·)
  one := 1
  one_mul := IncidenceAlg.one_convolution
  mul_one := IncidenceAlg.convolution_one
  mul_assoc := IncidenceAlg.convolution_assoc
  zero_mul α := by ext; simp [IncidenceAlg.mul_apply]
  mul_zero α := by ext; simp [IncidenceAlg.mul_apply]
  left_distrib α β γ := by ext; simp [IncidenceAlg.mul_apply, mul_add, Finset.sum_add_distrib]
  right_distrib α β γ := by ext; simp [IncidenceAlg.mul_apply, add_mul, Finset.sum_add_distrib]

noncomputable instance [Ring k] : Ring (IncidenceAlg k C) where
  __ := (inferInstance : Semiring (IncidenceAlg k C))
  __ := (inferInstance : AddCommGroup (IncidenceAlg k C))

/-- **The incidence algebra** of an interval finite category over a commutative ring. -/
noncomputable instance [CommSemiring k] : Algebra k (IncidenceAlg k C) :=
  Algebra.ofModule
    (fun c α β => by ext; simp [IncidenceAlg.mul_apply, Finset.mul_sum, mul_assoc])
    (fun c α β => by ext; simp [IncidenceAlg.mul_apply, Finset.mul_sum, mul_left_comm])

end Mul

/-- The function `ζ` with the value `1` on every arrow. -/
def zeta (k : Type*) [One k] (C : Type u) [Category.{v} C] : IncidenceAlg k C :=
  ⟨fun _ _ _ => 1⟩

@[simp]
protected theorem zeta_apply [One k] {x y : C} (m : x ⟶ y) : zeta k C m = 1 := rfl

end IncidenceAlg

end Algebra

section Moebius

open IncidenceAlg

variable {k : Type*} [Ring k] [IsIntervalFinite C]

/-- The middle objects of the factorisations of an arrow, the objects of its interval. -/
def mids {x y : C} (m : x ⟶ y) : Set C := Set.range fun d : Factorisation m => d.mid

theorem finite_mids {x y : C} (m : x ⟶ y) : (mids m).Finite := Set.finite_range _

/-- If `m = m₁ ≫ m₂` and `m₂` is not an identity, then the interval of `m₁` has fewer objects than
the interval of `m`. -/
theorem ncard_mids_ι_lt [IsAcyclicCat C] {x y : C} {m : x ⟶ y} (d : Factorisation m)
    (hd : ¬ MorphismProperty.identities C d.π) : (mids d.ι).ncard < (mids m).ncard := by
  refine Set.ncard_lt_ncard ⟨?_, fun h => ?_⟩ (finite_mids m)
  · rintro _ ⟨e, rfl⟩
    exact ⟨⟨e.mid, e.ι, e.π ≫ d.π, by rw [e.ι_π_assoc, d.ι_π]⟩, rfl⟩
  · obtain ⟨e, he⟩ := h ⟨Factorisation.terminal, rfl⟩
    exact hd ((identities_iff _).2 (IsAcyclicCat.obj_eq d.π (eqToHom he.symm ≫ e.π)))

theorem ncard_mids_ι_le [IsAcyclicCat C] {x y : C} {m : x ⟶ y} (d : Factorisation m) :
    (mids d.ι).ncard ≤ (mids m).ncard := by
  by_cases hd : MorphismProperty.identities C d.π
  · obtain ⟨z, a, b, h⟩ := d
    dsimp only at hd
    obtain ⟨_⟩ := hd
    obtain rfl : a = m := (Category.comp_id a).symm.trans h
    exact le_rfl
  · exact (ncard_mids_ι_lt d hd).le

theorem ncard_mids_π_le {x y : C} {m : x ⟶ y} (d : Factorisation m) :
    (mids d.π).ncard ≤ (mids m).ncard := by
  refine Set.ncard_le_ncard ?_ (finite_mids m)
  rintro _ ⟨e, rfl⟩
  exact ⟨⟨e.mid, d.ι ≫ e.ι, e.π, by rw [Category.assoc, e.ι_π, d.ι_π]⟩, rfl⟩

variable (k) in
/-- The function `1 - ζ` is nilpotent at every arrow. -/
theorem one_sub_zeta_pow_apply [IsAcyclicCat C] (i : ℕ) {x y : C} (m : x ⟶ y)
    (h : (mids m).ncard ≤ i) : ((1 - zeta k C) ^ i) m = 0 := by
  induction i generalizing x y with
  | zero =>
    have := (Set.ncard_pos (finite_mids m)).2 ⟨y, Factorisation.terminal, rfl⟩
    omega
  | succ i ih =>
    rw [pow_succ, IncidenceAlg.mul_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : MorphismProperty.identities C d.π
    · rw [IncidenceAlg.sub_apply, IncidenceAlg.one_apply, ite_eq_left hd,
        IncidenceAlg.zeta_apply, sub_self, mul_zero]
    · rw [ih _ (by have := ncard_mids_ι_lt d hd; omega), zero_mul]

/-- **The Möbius function** of an interval finite acyclic category, the inverse of `ζ` in the
incidence algebra. It is given by the geometric series `∑ (1 - ζ) ^ i`, which is finite at every
arrow. -/
noncomputable def moebius (k : Type*) [Ring k] (C : Type u) [Category.{v} C] [IsIntervalFinite C] :
    IncidenceAlg k C :=
  ⟨fun _ _ m => ∑ i ∈ Finset.range (mids m).ncard, ((1 - zeta k C) ^ i) m⟩

theorem moebius_eq_sum [IsAcyclicCat C] {x y : C} (m : x ⟶ y) {N : ℕ} (h : (mids m).ncard ≤ N) :
    moebius k C m = (∑ i ∈ Finset.range N, (1 - zeta k C) ^ i) m := by
  rw [IncidenceAlg.sum_apply]
  refine Finset.sum_subset (Finset.range_subset_range.2 h) fun i _ hi => ?_
  exact one_sub_zeta_pow_apply k i m (by simpa using hi)

/-- The Möbius function is a left inverse of `ζ`. -/
theorem moebius_mul_zeta (k : Type*) [Ring k] (C : Type u) [Category.{v} C]
    [IsIntervalFinite C] [IsAcyclicCat C] : moebius k C * zeta k C = 1 := by
  ext x y m
  have h : (moebius k C * zeta k C) m =
      ((∑ i ∈ Finset.range (mids m).ncard, (1 - zeta k C) ^ i) * zeta k C) m := by
    simp only [IncidenceAlg.mul_apply]
    exact Finset.sum_congr rfl fun d _ => by rw [moebius_eq_sum _ (ncard_mids_ι_le d)]
  have h' := geom_sum_mul_neg (1 - zeta k C) (mids m).ncard
  rw [sub_sub_cancel] at h'
  rw [h, h', IncidenceAlg.sub_apply, one_sub_zeta_pow_apply k _ m le_rfl, sub_zero]

/-- **The Möbius function is the inverse of `ζ`** on both sides. -/
theorem zeta_mul_moebius (k : Type*) [Ring k] (C : Type u) [Category.{v} C]
    [IsIntervalFinite C] [IsAcyclicCat C] : zeta k C * moebius k C = 1 := by
  ext x y m
  have h : (zeta k C * moebius k C) m =
      (zeta k C * ∑ i ∈ Finset.range (mids m).ncard, (1 - zeta k C) ^ i) m := by
    simp only [IncidenceAlg.mul_apply]
    exact Finset.sum_congr rfl fun d _ => by rw [moebius_eq_sum _ (ncard_mids_π_le d)]
  have h' := mul_neg_geom_sum (1 - zeta k C) (mids m).ncard
  rw [sub_sub_cancel] at h'
  rw [h, h', IncidenceAlg.sub_apply, one_sub_zeta_pow_apply k _ m le_rfl, sub_zero]

/-- The equation `α * ζ = 1` has the Möbius function as its only solution. -/
theorem mul_zeta_eq_one_iff [IsAcyclicCat C] {α : IncidenceAlg k C} :
    α * zeta k C = 1 ↔ α = moebius k C :=
  ⟨fun h => left_inv_eq_right_inv h (zeta_mul_moebius k C), fun h => h ▸ moebius_mul_zeta k C⟩

/-- The equation `ζ * α = 1` has the Möbius function as its only solution. -/
theorem zeta_mul_eq_one_iff [IsAcyclicCat C] {α : IncidenceAlg k C} :
    zeta k C * α = 1 ↔ α = moebius k C :=
  ⟨fun h => (left_inv_eq_right_inv (moebius_mul_zeta k C) h).symm,
    fun h => h ▸ zeta_mul_moebius k C⟩

/-- The Möbius function has the value `1` on the identities. -/
@[simp]
theorem moebius_id [IsAcyclicCat C] (x : C) : moebius k C (𝟙 x) = 1 := by
  have h := congrArg (fun α : IncidenceAlg k C => α (𝟙 x)) (moebius_mul_zeta k C)
  rw [IncidenceAlg.one_id, IncidenceAlg.mul_apply,
    Finset.sum_eq_single (Factorisation.terminal : Factorisation (𝟙 x))] at h
  · exact (mul_one _).symm.trans h
  · refine fun d _ hd => absurd (factorisation_eq_terminal ((identities_iff _).2 ?_)) hd
    exact IsAcyclicCat.obj_eq d.π d.ι
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The recursion for the Möbius function**: if `m` is not an identity, then `μ m = -∑ μ m₁`, the
sum over all factorisations `m = m₁ ≫ m₂` in which `m₂` is not an identity. -/
theorem moebius_eq_neg_sum [IsAcyclicCat C] {x y : C} {m : x ⟶ y}
    (hm : ¬ MorphismProperty.identities C m) : moebius k C m =
      -∑ᶠ d : {d : Factorisation m // ¬ MorphismProperty.identities C d.π}, moebius k C d.1.ι := by
  classical
  have h := congrArg (fun α : IncidenceAlg k C => α m) (moebius_mul_zeta k C)
  simp only [IncidenceAlg.one_of_not hm, IncidenceAlg.mul_apply, IncidenceAlg.zeta_apply,
    mul_one] at h
  have : Fintype {d : Factorisation m // ¬ MorphismProperty.identities C d.π} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, eq_neg_iff_add_eq_zero, ← h,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Factorisation.terminal : Factorisation m))]
  congr 1
  refine (Finset.sum_subtype _ (fun d => ?_) (fun d : Factorisation m => moebius k C d.ι)).symm
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine not_congr ⟨?_, factorisation_eq_terminal⟩
  rintro rfl
  exact ⟨y⟩

/-- **The dual recursion for the Möbius function**: if `m` is not an identity, then `μ m = -∑ μ m₂`,
the sum over all factorisations `m = m₁ ≫ m₂` in which `m₁` is not an identity. -/
theorem moebius_eq_neg_sum' [IsAcyclicCat C] {x y : C} {m : x ⟶ y}
    (hm : ¬ MorphismProperty.identities C m) : moebius k C m =
      -∑ᶠ d : {d : Factorisation m // ¬ MorphismProperty.identities C d.ι}, moebius k C d.1.π := by
  classical
  have h := congrArg (fun α : IncidenceAlg k C => α m) (zeta_mul_moebius k C)
  simp only [IncidenceAlg.one_of_not hm, IncidenceAlg.mul_apply, IncidenceAlg.zeta_apply,
    one_mul] at h
  have : Fintype {d : Factorisation m // ¬ MorphismProperty.identities C d.ι} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, eq_neg_iff_add_eq_zero, ← h,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Factorisation.initial : Factorisation m))]
  congr 1
  refine (Finset.sum_subtype _ (fun d => ?_) (fun d : Factorisation m => moebius k C d.π)).symm
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine not_congr ⟨?_, factorisation_eq_initial⟩
  rintro rfl
  exact ⟨x⟩

/-- The Möbius function with values in a ring `k` is the image of the integral one. -/
theorem moebius_eq_intCast [IsAcyclicCat C] {x y : C} (m : x ⟶ y) :
    moebius k C m = (moebius ℤ C m : k) := by
  let α : IncidenceAlg k C := ⟨fun _ _ m => (moebius ℤ C m : k)⟩
  have h : α * zeta k C = 1 := by
    ext x y m
    have h' := congrArg (fun α : IncidenceAlg ℤ C => ((α m : ℤ) : k)) (moebius_mul_zeta ℤ C)
    simp only [IncidenceAlg.mul_apply, IncidenceAlg.zeta_apply, mul_one, Int.cast_sum,
      IncidenceAlg.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero] at h' ⊢
    exact h'
  exact congrArg (fun α : IncidenceAlg k C => α m) (mul_zeta_eq_one_iff.1 h).symm

/-- **The Möbius function of a product** of two categories: `μ (α, β) = μ α * μ β`. -/
theorem moebius_prod [IsAcyclicCat C] [IsAcyclicCat D] [IsIntervalFinite D] {x y : C × D}
    (m : x ⟶ y) : moebius k (C × D) m = moebius k C m.1 * moebius k D m.2 := by
  let α : IncidenceAlg k (C × D) :=
    ⟨fun _ _ m => moebius k C m.1 * moebius k D m.2⟩
  have h : α * zeta k (C × D) = 1 := by
    ext x y m
    have h₁ := congrArg (fun α : IncidenceAlg k C => α m.1) (moebius_mul_zeta k C)
    have h₂ := congrArg (fun α : IncidenceAlg k D => α m.2) (moebius_mul_zeta k D)
    simp only [IncidenceAlg.mul_apply, IncidenceAlg.zeta_apply, mul_one] at h₁ h₂ ⊢
    refine (Fintype.sum_equiv (factorisationProdEquiv m) _
      (fun d => moebius k C d.1.ι * moebius k D d.2.ι) fun _ => rfl).trans ?_
    refine (Fintype.sum_prod_type _).trans
      ((Fintype.sum_mul_sum (fun d : Factorisation m.1 => moebius k C d.ι)
        fun d : Factorisation m.2 => moebius k D d.ι).symm.trans ?_)
    rw [h₁, h₂]
    rw [one_apply_eq, one_apply_eq, one_apply_eq]
    by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;> simp [h₁, h₂, Prod.ext_iff]
  exact congrArg (fun α : IncidenceAlg k (C × D) => α m) (mul_zeta_eq_one_iff.1 h).symm

end Moebius

section Posets

open IncidenceAlg

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

/-- An element of the incidence algebra of a poset as a function on the arrows. -/
def toIncidenceAlg {k P : Type*} [Zero k] [PartialOrder P] (f : IncidenceAlgebra k P) :
    IncidenceAlg k P :=
  ⟨fun x y _ => f x y⟩

@[simp]
theorem toIncidenceAlg_apply {k P : Type*} [Zero k] [PartialOrder P] (f : IncidenceAlgebra k P)
    {x y : P} (m : x ⟶ y) : toIncidenceAlg f m = f x y := rfl

/-- **For a locally finite poset the incidence algebra of the category is the incidence algebra of
the poset**. -/
noncomputable def incidenceAlgEquiv (k : Type*) [Ring k] (P : Type*) [PartialOrder P]
    [LocallyFiniteOrder P] : IncidenceAlgebra k P ≃+* IncidenceAlg k P where
  toFun f := toIncidenceAlg f
  invFun α := ⟨fun x y => open Classical in if h : x ≤ y then α (homOfLE h) else 0,
    fun _ _ h => dite_eq_right h⟩
  left_inv f := by
    ext x y h
    exact dite_eq_left h
  right_inv α := by
    ext x y m
    exact (dite_eq_left (leOfHom m)).trans rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    ext x y m
    rw [IncidenceAlg.mul_apply, toIncidenceAlg_apply, IncidenceAlgebra.mul_apply]
    exact (Finset.sum_bij' (fun d _ => d.mid)
      (fun z hz => ⟨z, homOfLE (Finset.mem_Icc.1 hz).1, homOfLE (Finset.mem_Icc.1 hz).2,
        Subsingleton.elim _ _⟩)
      (fun d _ => Finset.mem_Icc.2 ⟨leOfHom d.ι, leOfHom d.π⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl).symm

omit [DecidableEq P] in
@[simp]
theorem incidenceAlgEquiv_apply {k : Type*} [Ring k] (f : IncidenceAlgebra k P) {x y : P}
    (m : x ⟶ y) : incidenceAlgEquiv k P f m = f x y := rfl

/-- **For a locally finite poset, the Möbius function of the category is the Möbius function of the
poset.** -/
theorem moebius_eq_mu (k : Type*) [Ring k] {x y : P} (m : x ⟶ y) :
    moebius k P m = IncidenceAlgebra.mu k x y := by
  classical
  have h : incidenceAlgEquiv k P (IncidenceAlgebra.mu k) * zeta k P = 1 := by
    have : zeta k P = incidenceAlgEquiv k P (IncidenceAlgebra.zeta k) := by
      ext x y m
      exact (IncidenceAlgebra.zeta_of_le (leOfHom m)).symm
    rw [this, ← map_mul, IncidenceAlgebra.mu_mul_zeta, map_one]
  exact congrArg (fun α : IncidenceAlg k P => α m) (mul_zeta_eq_one_iff.1 h).symm

end Posets

section Inversion

open IncidenceAlg

variable [∀ x : C, Finite (Under x)] {M : Type*} [AddCommGroup M]

omit [∀ x : C, Finite (Under x)] in
theorem under_eq_mk_id {x : C} {u : Under x} (h : MorphismProperty.identities C u.hom) :
    u = Under.mk (𝟙 x) := by
  obtain ⟨⟨⟨⟩⟩, a, p⟩ := u
  have h' : MorphismProperty.identities C p := h
  obtain ⟨_⟩ := h'
  rfl

omit [∀ x : C, Finite (Under x)] in
/-- The pairs of composable arrows from `x`, by the composition and by the first arrow. -/
def underFactorisationEquiv (x : C) :
    (Σ u : Under x, Factorisation u.hom) ≃ Σ u : Under x, Under u.right where
  toFun p := ⟨Under.mk p.2.ι, Under.mk p.2.π⟩
  invFun p := ⟨Under.mk (p.1.hom ≫ p.2.hom), ⟨p.1.right, p.1.hom, p.2.hom, rfl⟩⟩
  left_inv := by
    have key {a z : C} {p : x ⟶ a} {i : x ⟶ z} {q : z ⟶ a} (h : i ≫ q = p) :
        (⟨Under.mk (i ≫ q), ⟨z, i, q, rfl⟩⟩ : Σ u : Under x, Factorisation u.hom) =
          ⟨Under.mk p, ⟨z, i, q, h⟩⟩ := by
      subst h
      rfl
    rintro ⟨⟨⟨⟨⟩⟩, a, p⟩, ⟨z, i, q, h⟩⟩
    exact key h
  right_inv := by
    rintro ⟨⟨⟨⟨⟩⟩, a, p⟩, ⟨⟨⟨⟩⟩, b, q⟩⟩
    rfl

/-- **The representation of the incidence algebra** on the functions on the objects:
`(α f) x = ∑ α m • f y`, the sum over all arrows `m : x ⟶ y` from `x`. -/
noncomputable def IncidenceAlg.toEnd (k : Type*) [CommRing k] (C : Type u) [Category.{v} C]
    [∀ x : C, Finite (Under x)] (M : Type*) [AddCommGroup M] [Module k M] :
    IncidenceAlg k C →ₐ[k] Module.End k (C → M) :=
  AlgHom.ofLinearMap
    { toFun := fun α =>
        { toFun := fun f x => ∑ᶠ u : Under x, α u.hom • f u.right
          map_add' := fun f g => funext fun x => by
            simp only [Pi.add_apply, smul_add]
            exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
          map_smul' := fun c f => funext fun x => by
            simp only [Pi.smul_apply, RingHom.id_apply]
            rw [smul_finsum' c (Set.toFinite _)]
            exact finsum_congr fun u => smul_comm _ _ _ }
      map_add' := fun α β => LinearMap.ext fun f => funext fun x => by
        simp only [IncidenceAlg.add_apply, add_smul]
        exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
      map_smul' := fun c α => LinearMap.ext fun f => funext fun x => by
        simp only [IncidenceAlg.smul_apply, smul_assoc]
        exact (smul_finsum' c (Set.toFinite _)).symm }
    (LinearMap.ext fun f => funext fun x => by
      refine (finsum_eq_single _ (Under.mk (𝟙 x)) fun u hu => ?_).trans ?_
      · rw [IncidenceAlg.one_of_not, zero_smul]
        exact fun h => hu (under_eq_mk_id h)
      · exact (congrArg (· • f x) (one_id x)).trans (one_smul _ _))
    (fun α β => LinearMap.ext fun f => funext fun x => by
      have (y : C) : Fintype (Under y) := Fintype.ofFinite _
      change ∑ᶠ u : Under x, (α * β) u.hom • f u.right =
        ∑ᶠ u : Under x, α u.hom • ∑ᶠ w : Under u.right, β w.hom • f w.right
      simp only [finsum_eq_sum_of_fintype, IncidenceAlg.mul_apply, Finset.sum_smul,
        Finset.smul_sum, Finset.sum_sigma', Finset.univ_sigma_univ, ← mul_smul]
      exact Fintype.sum_equiv (underFactorisationEquiv x) _ _ fun p => rfl)

theorem IncidenceAlg.toEnd_apply {k : Type*} [CommRing k] [Module k M] (α : IncidenceAlg k C)
    (f : C → M) (x : C) : toEnd k C M α f x = ∑ᶠ u : Under x, α u.hom • f u.right := rfl

/-- **Möbius inversion for acyclic categories.** For functions `f`, `g` on the objects, `g x` is the
sum of the values `f y` over all arrows `x ⟶ y` if and only if `f x` is the sum of the values
`μ m • g y` over all arrows `m : x ⟶ y`. -/
theorem moebius_inversion (k : Type*) [CommRing k] [Module k M] [IsAcyclicCat C] (f g : C → M) :
    (∀ x, g x = ∑ᶠ u : Under x, f u.right) ↔
      ∀ x, f x = ∑ᶠ u : Under x, moebius k C u.hom • g u.right := by
  have h₁ : (∀ x, g x = ∑ᶠ u : Under x, f u.right) ↔ g = toEnd k C M (zeta k C) f := by
    simp only [funext_iff, toEnd_apply, IncidenceAlg.zeta_apply, one_smul]
  have h₂ : (∀ x, f x = ∑ᶠ u : Under x, moebius k C u.hom • g u.right) ↔
      f = toEnd k C M (moebius k C) g := by
    simp only [funext_iff, toEnd_apply]
  have h₃ (α β : IncidenceAlg k C) (h : α * β = 1) (f : C → M) :
      toEnd k C M α (toEnd k C M β f) = f := by
    rw [← mul_apply_eq_comp, ← map_mul, h, map_one, one_apply_eq_self]
  rw [h₁, h₂]
  constructor
  · rintro rfl
    exact (h₃ _ _ (moebius_mul_zeta k C) f).symm
  · rintro rfl
    exact (h₃ _ _ (zeta_mul_moebius k C) g).symm

/-- The sum over all arrows from `x` consists of the value for the identity and of the sum over the
arrows that are not identities. -/
theorem finsum_under (x : C) (f : C → M) : ∑ᶠ u : Under x, f u.right =
    f x + ∑ᶠ u : {u : Under x // ¬ MorphismProperty.identities C u.hom}, f u.1.right := by
  classical
  have : Fintype (Under x) := Fintype.ofFinite _
  have : Fintype {u : Under x // ¬ MorphismProperty.identities C u.hom} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Under.mk (𝟙 x)))]
  congr 1
  refine Finset.sum_subtype _ (fun u => ?_) (fun u : Under x => f u.right)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine not_congr ⟨?_, under_eq_mk_id⟩
  rintro rfl
  exact ⟨x⟩

/-- **The Möbius function on the objects.** Let `t` be a terminal object. There is exactly one
function `f` on the objects with `f t = 1` and `f x = -∑ f y` for `x ≠ t`, the sum over all arrows
`x ⟶ y` that are not identities; its value at `x` is the value of the Möbius function at the arrow
`x ⟶ t`. -/
theorem eq_moebius_iff_of_isTerminal {k : Type*} [CommRing k] [IsAcyclicCat C] {t : C}
    (ht : Limits.IsTerminal t) (f : C → k) : (∀ x, f x = moebius k C (ht.from x)) ↔
      f t = 1 ∧ ∀ x, x ≠ t →
        f x = -∑ᶠ u : {u : Under x // ¬ MorphismProperty.identities C u.hom}, f u.1.right := by
  classical
  have h₁ : (∀ x, f x = moebius k C (ht.from x)) ↔
      ∀ x, f x = ∑ᶠ u : Under x, moebius k C u.hom • (if u.right = t then (1 : k) else 0) := by
    refine forall_congr' fun x => ?_
    rw [finsum_eq_single _ (Under.mk (ht.from x))]
    · simp
    · intro u hu
      rw [ite_eq_right, smul_zero]
      intro h
      refine hu ?_
      obtain ⟨⟨⟨⟩⟩, a, p⟩ := u
      obtain rfl : a = t := h
      exact congrArg Under.mk (ht.hom_ext p (ht.from x))
  rw [h₁, ← moebius_inversion k f fun x => if x = t then (1 : k) else 0]
  have h₂ : ∑ᶠ u : {u : Under t // ¬ MorphismProperty.identities C u.hom}, f u.1.right = 0 := by
    have : IsEmpty {u : Under t // ¬ MorphismProperty.identities C u.hom} :=
      ⟨fun u => u.2 ((identities_iff _).2 (IsAcyclicCat.obj_eq u.1.hom (ht.from _)))⟩
    exact finsum_of_isEmpty _
  constructor
  · intro h
    refine ⟨?_, fun x hx => ?_⟩
    · have := h t
      rw [ite_eq_left rfl, finsum_under, h₂, add_zero] at this
      exact this.symm
    · have := h x
      rw [ite_eq_right hx, finsum_under] at this
      exact eq_neg_of_add_eq_zero_left this.symm
  · rintro ⟨h, h'⟩ x
    rw [finsum_under]
    split_ifs with hx
    · subst hx
      rw [h₂, h, add_zero]
    · rw [h' x hx, neg_add_cancel]

end Inversion

end TopComb.AcyclicCat
