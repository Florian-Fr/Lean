module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# The monoid of isomorphism classes of complex representations

`TopComb.ComplexRepClass G` is the set of isomorphism classes of finite dimensional complex
representations of `G`, with the addition given by the direct sum. A class of representations which
contains `0`, is closed under direct sums and is closed under isomorphisms is the same as a
submonoid of this commutative monoid; these are the classes for which T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 194, forms the localization of a stable equivariant theory at the
Euler classes.

For a finite group `G` the map to the representation ring is injective
(`TopComb.ComplexRepClass.toRepRing_injective`), so that `ComplexRepClass G` is cancellative.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v

namespace TopComb

namespace ComplexRep

variable {G : Type v} [Group G]

/-- Two complex representations are isomorphic. -/
def IsIsomorphic (U V : ComplexRep G) : Prop :=
  ∃ e : U ≃ₗ[ℂ] V, ∀ (g : G) u, e (g • u) = g • e u

theorem IsIsomorphic.refl (V : ComplexRep G) : IsIsomorphic V V := ⟨.refl ℂ V, fun _ _ ↦ rfl⟩

theorem IsIsomorphic.symm {U V : ComplexRep G} (h : IsIsomorphic U V) : IsIsomorphic V U := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g v ↦ e.injective ?_⟩
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

theorem IsIsomorphic.trans {U V W : ComplexRep G} (h : IsIsomorphic U V) (h' : IsIsomorphic V W) :
    IsIsomorphic U W := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun g u ↦ ?_⟩
  rw [LinearEquiv.trans_apply, he, he', LinearEquiv.trans_apply]

/-- The representation `0`. -/
def zero (G : Type v) [Group G] : ComplexRep G := ⟨PUnit⟩

instance : Subsingleton (zero G) := inferInstanceAs (Subsingleton PUnit)

theorem IsIsomorphic.prod {U V U' V' : ComplexRep G} (h : IsIsomorphic U U')
    (h' : IsIsomorphic V V') : IsIsomorphic (U.prod V) (U'.prod V') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.prodCongr e', fun g p ↦ Prod.ext (he g p.1) (he' g p.2)⟩

theorem isIsomorphic_prod_comm (U V : ComplexRep G) : IsIsomorphic (U.prod V) (V.prod U) :=
  ⟨LinearEquiv.prodComm ℂ U V, fun _ _ ↦ rfl⟩

theorem isIsomorphic_prod_assoc (U V W : ComplexRep G) :
    IsIsomorphic ((U.prod V).prod W) (U.prod (V.prod W)) :=
  ⟨LinearEquiv.prodAssoc ℂ U V W, fun _ _ ↦ rfl⟩

theorem isIsomorphic_zero_prod (V : ComplexRep G) : IsIsomorphic ((zero G).prod V) V :=
  ⟨{  toFun := fun p ↦ p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ (0, v)
      left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl }, fun _ _ ↦ rfl⟩

/-- For a finite group, representations with the same class in `R(G)` are isomorphic. -/
theorem isIsomorphic_of_repClass_eq [Finite G] {U V : ComplexRep G}
    (h : U.repClass = V.repClass) : IsIsomorphic U V := by
  have h1 : (FDRep.of (Representation.ofDistribMulAction ℂ G U)).character =
      (FDRep.of (Representation.ofDistribMulAction ℂ G V)).character := by
    have h2 := congrArg (repRingCharacter ℂ G) h
    rwa [repClass, repClass, repRingCharacter_of, repRingCharacter_of] at h2
  obtain ⟨i⟩ := FDRep.nonempty_iso_of_character_eq _ _ h1
  refine ⟨FDRep.isoToLinearEquiv i, fun g u ↦ ?_⟩
  have h3 := LinearMap.congr_fun (FDRep.Iso.conj_ρ i g) (FDRep.isoToLinearEquiv i u)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h3
  exact h3.symm

variable (G) in
/-- The equivalence relation of isomorphism of complex representations. -/
def isoSetoid : Setoid (ComplexRep G) where
  r := IsIsomorphic
  iseqv := ⟨.refl, .symm, .trans⟩

end ComplexRep

open ComplexRep

/-- **The isomorphism classes of complex representations of `G`** of finite dimension. -/
def ComplexRepClass (G : Type v) [Group G] : Type (max v 1) := Quotient (isoSetoid G)

namespace ComplexRepClass

variable {G : Type v} [Group G]

/-- The isomorphism class of a representation. -/
def mk (V : ComplexRep G) : ComplexRepClass G := Quotient.mk _ V

theorem mk_eq_mk_iff {U V : ComplexRep G} : mk U = mk V ↔ IsIsomorphic U V := Quotient.eq

@[elab_as_elim]
theorem induction {p : ComplexRepClass G → Prop} (h : ∀ V, p (mk V)) (n) : p n :=
  Quotient.inductionOn n h

instance : Zero (ComplexRepClass G) := ⟨mk (.zero G)⟩

instance : Add (ComplexRepClass G) :=
  ⟨Quotient.map₂ ComplexRep.prod fun _ _ h _ _ h' ↦ h.prod h'⟩

/-- The classes of representations form a commutative monoid under direct sums. -/
instance : AddCommMonoid (ComplexRepClass G) where
  nsmul := nsmulRec
  add_assoc a b c := by
    induction a using induction with | _ U
    induction b using induction with | _ V
    induction c using induction with | _ W
    exact mk_eq_mk_iff.2 (isIsomorphic_prod_assoc U V W)
  zero_add a := by
    induction a using induction with | _ V
    exact mk_eq_mk_iff.2 (isIsomorphic_zero_prod V)
  add_zero a := by
    induction a using induction with | _ V
    exact mk_eq_mk_iff.2 ((isIsomorphic_prod_comm _ _).trans (isIsomorphic_zero_prod V))
  add_comm a b := by
    induction a using induction with | _ U
    induction b using induction with | _ V
    exact mk_eq_mk_iff.2 (isIsomorphic_prod_comm U V)

theorem mk_prod (U V : ComplexRep G) : mk (U.prod V) = mk U + mk V := rfl

theorem mk_zero : mk (.zero G) = 0 := rfl

variable [Finite G]

/-- **The homomorphism from the monoid of isomorphism classes to the representation ring.** -/
def toRepRing : ComplexRepClass G →+ repRing ℂ G where
  toFun := Quotient.lift repClass fun _ _ ⟨e, he⟩ ↦ repClass_congr e he
  map_zero' := by
    have h : (ComplexRep.zero G).repClass =
        (ComplexRep.zero G).repClass + (ComplexRep.zero G).repClass := by
      obtain ⟨e, he⟩ := isIsomorphic_zero_prod (ComplexRep.zero G)
      rw [← repClass_prod, repClass_congr e he]
    exact left_eq_add.1 h
  map_add' a b := by
    induction a using induction with | _ U
    induction b using induction with | _ V
    exact repClass_prod U V

theorem toRepRing_mk (V : ComplexRep G) : toRepRing (mk V) = V.repClass := rfl

/-- **A representation of a finite group is determined by its class in `R(G)`.** -/
theorem toRepRing_injective : Function.Injective (toRepRing (G := G)) := by
  intro a b h
  induction a using induction with | _ U
  induction b using induction with | _ V
  exact mk_eq_mk_iff.2 (isIsomorphic_of_repClass_eq h)

instance : IsCancelAdd (ComplexRepClass G) := toRepRing_injective.isCancelAdd _ (map_add toRepRing)

end ComplexRepClass

end TopComb
