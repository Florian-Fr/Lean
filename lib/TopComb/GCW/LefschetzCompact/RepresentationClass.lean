module

public import TopComb.Cech.GradedFinite
public import TopComb.GCW.Lefschetz.CellPermutation
public import TauCeti.RepresentationTheory.RepresentationRing.Injective

@[expose] public section

/-!
# Classes of graded representations in the representation ring

Let `k` be a field and `G` a group.

* `classOfRep ρ`: the class in `R(G; k)` of a finite-dimensional representation `ρ` of `G` on a
  `k`-vector space of any universe; it is `0` for infinite-dimensional representations;
* `character_classOfRep`: its character is the character of `ρ`;
* `repEulerClass ρ = ∑ᵢ (-1)ⁱ [ρᵢ]` for a sequence `ρ₀, ρ₁, …` of representations, and its
  character `∑ᵢ (-1)ⁱ Tr(ρᵢ(g))` (`character_repEulerClass`), if almost all `ρᵢ` are zero;
* `character_classOfRep_leftRegular`: the character of the regular representation of a finite group
  is `|G|` at `1` and `0` elsewhere.
-/

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

variable {k : Type u} [Field k] {G : Type v} [Group G]

section Single

variable {V : Type w} [AddCommGroup V] [Module k V]

/-- A finite-dimensional representation in coordinates, on `kⁿ`. -/
def coordinateRep [Module.Finite k V] (ρ : Representation k G V) :
    Representation k G (Fin (Module.finrank k V) → k) :=
  ((Module.finBasis k V).equivFun.conjAlgEquiv k : _ →* _).comp ρ

open scoped Classical in
/-- **The class of a representation** `ρ` of `G` on a finite-dimensional vector space in the
representation ring `R(G; k)`, computed in coordinates; it is `0` if the space is not
finite-dimensional. -/
def classOfRep (ρ : Representation k G V) : repRing k G :=
  if _h : Module.Finite k V then
    SplitK0.of (FDRep.of (coordinateRep ρ))
  else 0

/-- **The character of the class of `ρ`** is the character of `ρ`. -/
theorem character_classOfRep [Module.Finite k V] (ρ : Representation k G V) (g : G) :
    repRingCharacter k G (classOfRep ρ) g = ρ.character g := by
  rw [classOfRep, dite_eq_left ‹_›, repRingCharacter_of]
  exact LinearMap.trace_conj' (ρ g) (Module.finBasis k V).equivFun

/-- The class of a representation on the space `0` is `0`. -/
theorem classOfRep_eq_zero [Finite G] [CharZero k] [Subsingleton V] (ρ : Representation k G V) :
    classOfRep ρ = 0 := by
  refine repRingCharacter_injective (funext fun g => ?_)
  rw [character_classOfRep, map_zero, Pi.zero_apply,
    show ρ.character g = LinearMap.trace k V (ρ g) from rfl,
    show ρ g = 0 from LinearMap.ext fun x => Subsingleton.elim _ _, map_zero]

/-- For a representation on a vector space in the universe of `k` the class `classOfRep ρ` is the
class of the object `ρ` of the category of finite-dimensional representations. -/
theorem classOfRep_eq_of [Finite G] [CharZero k] {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : Representation k G V) :
    classOfRep ρ = SplitK0.of (FDRep.of ρ) := by
  refine repRingCharacter_injective (funext fun g => ?_)
  rw [character_classOfRep, repRingCharacter_of]
  rfl

end Single

section Graded

variable {V : ℕ → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- **The class of a graded representation** `∑ᵢ (-1)ⁱ [ρᵢ]` in the representation ring. -/
def repEulerClass (ρ : ∀ i, Representation k G (V i)) : repRing k G :=
  ∑ᶠ i, (-1 : ℤ) ^ i • classOfRep (ρ i)

variable [Finite G] [CharZero k]

/-- The class of a graded representation as a finite sum. -/
theorem repEulerClass_eq_sum (ρ : ∀ i, Representation k G (V i)) {N : ℕ}
    (hN : ∀ i, N ≤ i → Subsingleton (V i)) :
    repEulerClass ρ = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • classOfRep (ρ i) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra hi'
  have := hN i (by simpa using hi')
  refine hi ?_
  change (-1 : ℤ) ^ i • classOfRep (ρ i) = 0
  rw [classOfRep_eq_zero, smul_zero]

/-- **The character of the class of a graded representation**: `∑ᵢ (-1)ⁱ Tr(ρᵢ(g))`. -/
theorem character_repEulerClass (ρ : ∀ i, Representation k G (V i)) (h : Cech.GradedFG k V)
    (g : G) :
    repRingCharacter k G (repEulerClass ρ) g = ∑ᶠ i, (-1) ^ i * (ρ i).character g := by
  obtain ⟨hf, n, hn⟩ := h
  have hN : ∀ i, n + 1 ≤ i → Subsingleton (V i) := fun i hi => hn i (by omega)
  rw [repEulerClass_eq_sum ρ hN, map_sum, Finset.sum_apply,
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Pi.smul_apply, character_classOfRep, zsmul_eq_mul]
    push_cast
    rfl
  · by_contra hi'
    have := hN i (by simpa using hi')
    refine hi ?_
    change (-1) ^ i * LinearMap.trace k (V i) (ρ i g) = 0
    rw [show ρ i g = 0 from LinearMap.ext fun x => Subsingleton.elim _ _, map_zero, mul_zero]

end Graded

section Regular

variable [Finite G]

/-- **The character of the regular representation** `kG` of a finite group: `|G|` at `1`, and `0` at
the other elements. -/
theorem character_classOfRep_leftRegular [DecidableEq G] (g : G) :
    repRingCharacter k G (classOfRep (Representation.leftRegular k G)) g =
      if g = 1 then (Nat.card G : k) else 0 := by
  have : Module.Finite k (MonoidAlgebra k G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G k)
  rw [character_classOfRep]
  refine (trace_eq_card_fixed_basis (MonoidAlgebra.basis G k)
    (Representation.leftRegular k G g) (fun i => g * i) fun i => ?_).trans ?_
  · simp
  · split_ifs with hg
    · subst hg
      simp
    · have : IsEmpty {i : G // g * i = i} := ⟨fun i => hg (mul_eq_right.1 i.2)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]

end Regular

end TopComb
