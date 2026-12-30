module

public import TopComb.RelativePersistence.Matching
public import TopComb.PersistenceModules.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotients of two filtrations with a common basis

For two increasing families of subspaces `B t ≤ Z t`, the inclusions induce a persistence
module on `Z t / B t`. If a single basis restricts to bases of both families at all times,
its surviving vectors represent the interval summands. Endpoints in `WithTop τ` allow a bar
to persist through every remaining index.
-/

@[expose] public section

noncomputable section

open Finsupp Set Submodule Module CategoryTheory
open TopComb.PersistenceModules

namespace TopComb.RelativePersistence

variable {K V ι τ : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder τ]

/-- Two filtrations of subspaces, with a pointwise inclusion. -/
structure FilteredQuotient (K V τ : Type*) [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder τ] where
  /-- The subspaces in the numerators. -/
  Z : τ → Submodule K V
  /-- The subspaces in the denominators. -/
  B : τ → Submodule K V
  monoZ : Monotone Z
  monoB : Monotone B
  le (t : τ) : B t ≤ Z t

namespace FilteredQuotient

variable (Q : FilteredQuotient K V τ)

/-- The denominator viewed inside the numerator. -/
def denominator (t : τ) := (Q.B t).comap (Q.Z t).subtype

/-- The quotient at one time. -/
abbrev space (t : τ) := (Q.Z t) ⧸ Q.denominator t

/-- The class of a vector in the quotient. -/
def classOf (t : τ) (x : V) (hx : x ∈ Q.Z t) : Q.space t :=
  Submodule.Quotient.mk (⟨x, hx⟩ : Q.Z t)

theorem classOf_eq_zero {t : τ} {x : V} (hx : x ∈ Q.Z t) :
    Q.classOf t x hx = 0 ↔ x ∈ Q.B t :=
  Submodule.Quotient.mk_eq_zero _

/-- The map on quotients induced by the inclusions. -/
def transition {s t : τ} (h : s ≤ t) : Q.space s →ₗ[K] Q.space t :=
  (Q.denominator s).mapQ (Q.denominator t) (Submodule.inclusion (Q.monoZ h))
    fun _ hx ↦ Q.monoB h hx

theorem transition_classOf {s t : τ} (h : s ≤ t) {x : V} (hx : x ∈ Q.Z s) :
    Q.transition h (Q.classOf s x hx) = Q.classOf t x (Q.monoZ h hx) := rfl

/-- The persistence module of the quotients. -/
def persistence : τ ⥤ ModuleCat K where
  obj t := ModuleCat.of K (Q.space t)
  map h := ModuleCat.ofHom (Q.transition (leOfHom h))
  map_id t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Submodule.Quotient.induction_on (Q.denominator t) x fun _ ↦ rfl
  map_comp {s t u} _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Submodule.Quotient.induction_on (Q.denominator s) x fun _ ↦ rfl

/-- At each time, the columns selected by the two lower sets span the two spaces. -/
structure Adapted (A : (ι →₀ K) ≃ₗ[K] V) (b d : ι → WithTop τ) : Prop where
  cycles (t : τ) : Q.Z t = columns A {i | b i ≤ t}
  boundaries (t : τ) : Q.B t = columns A {i | d i ≤ t}

end FilteredQuotient

/-- Keep the positive-length bars, retaining distinct indices for repeated intervals. -/
abbrev Bar (b d : ι → WithTop τ) := {i // b i < d i}

/-- The half-open interval on the original time line, with an optional infinite endpoint. -/
def interval {b d : ι → WithTop τ} (i : Bar b d) : Set τ :=
  {t | b i.val ≤ t ∧ (t : WithTop τ) < d i.val}

theorem interval_nonempty {b d : ι → WithTop τ} (i : Bar b d) :
    (interval i).Nonempty := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt i.property)
  exact ⟨t, ht.ge, ht.trans_lt i.property⟩

theorem interval_essential {b d : ι → WithTop τ} (i : Bar b d) (h : d i.val = ⊤) :
    interval i = {t : τ | b i.val ≤ t} := by
  ext t
  simp [interval, h]

namespace FilteredQuotient.Adapted

variable {Q : FilteredQuotient K V τ} {A : (ι →₀ K) ≃ₗ[K] V} {b d : ι → WithTop τ}
variable (H : Q.Adapted A b d)

/-- Forget the proofs that a bar is nonempty and alive at `t`. -/
def index (t : τ) (a : {i : Bar b d // t ∈ interval i}) : ι := a.val.val

theorem index_injective (t : τ) :
    Function.Injective (index (b := b) (d := d) t) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

include H in
theorem mem_cycles {t : τ} (i : ι) : A (single i 1) ∈ Q.Z t ↔ b i ≤ t := by
  rw [H.cycles, mem_columns]
  rfl

include H in
theorem mem_boundaries {t : τ} (i : ι) : A (single i 1) ∈ Q.B t ↔ d i ≤ t := by
  rw [H.boundaries, mem_columns]
  rfl

/-- Coordinates of a class, restricted to the columns that survive in the quotient. -/
def coordinates (t : τ) :
    Q.space t →ₗ[K] ({i : Bar b d // t ∈ interval i} →₀ K) :=
  (Q.denominator t).liftQ
    (lcomapDomain (index t) (index_injective t) ∘ₗ A.symm.toLinearMap ∘ₗ (Q.Z t).subtype)
    (by
      intro x hx
      change x.val ∈ Q.B t at hx
      rw [H.boundaries, columns, mem_map_equiv] at hx
      apply LinearMap.mem_ker.mpr
      ext a
      exact (mem_supported' K _).mp hx (index t a) (not_le.mpr a.property.2))

theorem coordinates_classOf {t : τ} (x : V) (hx : x ∈ Q.Z t) (a : {i : Bar b d // t ∈ interval i}) :
    H.coordinates t (Q.classOf t x hx) a = A.symm x (index t a) := rfl

theorem coordinates_column (t : τ) (i : Bar b d) (hi : t ∈ interval i) :
    H.coordinates t (Q.classOf t (A (single i.val 1)) ((H.mem_cycles _).mpr hi.1)) =
      single ⟨i, hi⟩ 1 := by
  rw [classOf, coordinates, liftQ_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change lcomapDomain _ _ (A.symm (A (single i.val 1))) = _
  rw [LinearEquiv.symm_apply_apply, lcomapDomain_apply]
  exact comapDomain_single (index t) ⟨i, hi⟩ 1 _

/-- The quotient has arbitrary and unique coordinates on the surviving columns. -/
theorem coordinates_bijective (t : τ) : Function.Bijective (H.coordinates t) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x
    refine Submodule.Quotient.induction_on (Q.denominator t) x ?_
    rintro ⟨x, hx⟩ hz
    change H.coordinates t (Q.classOf t x hx) = 0 at hz
    apply (Q.classOf_eq_zero hx).mpr
    have hc := hx
    rw [H.cycles, columns, mem_map_equiv] at hc
    rw [H.boundaries, columns, mem_map_equiv]
    refine (mem_supported K _).mpr fun i hi ↦ ?_
    have hb : b i ≤ t := (mem_supported K _).mp hc hi
    by_contra hd
    have hlt : (t : WithTop τ) < d i := lt_of_not_ge hd
    let a : Bar b d := ⟨i, lt_of_le_of_lt hb hlt⟩
    have hzero := H.coordinates_classOf x hx (⟨a, hb, hlt⟩ : {i : Bar b d // t ∈ interval i})
    rw [hz] at hzero
    exact (mem_support_iff.mp hi) hzero.symm
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← supported_univ, supported_eq_span_single,
      span_le]
    rintro _ ⟨⟨i, hi⟩, _, rfl⟩
    exact ⟨_, H.coordinates_column t i hi⟩

/-- The basis of the quotient indexed by bars alive at `t`. -/
def basis (t : τ) : Basis {i : Bar b d // t ∈ interval i} K (Q.space t) :=
  Basis.ofRepr (LinearEquiv.ofBijective _ (H.coordinates_bijective t))

theorem basis_apply (t : τ) (i : Bar b d) (hi : t ∈ interval i) :
    H.basis t ⟨i, hi⟩ = Q.classOf t (A (single i.val 1)) ((H.mem_cycles _).mpr hi.1) := by
  apply (H.basis t).repr.injective
  rw [Basis.repr_self]
  exact (H.coordinates_column t i hi).symm

/-- The difference of the two nested sets of columns represents the interval decomposition
of the quotient filtration, as in the proof of Theorem 14 of arXiv:2602.03163. -/
def decomposition : IntervalDecomposition Q.persistence (interval (b := b) (d := d)) where
  basis := H.basis
  map_basis_of_mem {s t} h i hs ht := by
    change Q.transition h (H.basis s ⟨i, hs⟩) = H.basis t ⟨i, ht⟩
    rw [H.basis_apply, H.basis_apply, transition_classOf]
  map_basis_of_notMem {s t} h i hs ht := by
    change Q.transition h (H.basis s ⟨i, hs⟩) = 0
    rw [H.basis_apply, transition_classOf, classOf_eq_zero, H.mem_boundaries]
    exact le_of_not_gt fun hlt ↦ ht ⟨hs.1.trans (WithTop.coe_le_coe.mpr h), hlt⟩

end FilteredQuotient.Adapted

end TopComb.RelativePersistence
