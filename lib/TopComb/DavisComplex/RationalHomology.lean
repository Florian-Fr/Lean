module

public import TopComb.DavisComplex.EquivariantHomology
public import TopComb.DavisComplex.OrbitSpace
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The rational homology of a Coxeter group

Let `cs : CoxeterSystem M W` be a Coxeter system and let `k` be a commutative ring in which the
orders of all finite standard parabolic subgroups are units, for example a field of characteristic
zero.

* `TopComb.DavisComplex.nonempty_groupHomologyIso`: the homology of a subgroup `Γ` of `W` with
  coefficients in `k` is the singular homology of the orbit space of `Γ` on the Davis complex.
* `TopComb.DavisComplex.isZero_groupHomology_coxeterGroup`: **the homology of `W` with coefficients
  in `k` vanishes in positive degrees**, since the orbit space of `W` is contractible.
* `TopComb.DavisComplex.isZero_groupHomology_coxeterGroup_of_charZero`: this holds for fields of
  characteristic zero.

## References

* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MulAction TauCeti AbstractSimplicialComplex

universe u v

namespace TopComb.DavisComplex

variable {B : Type v} {W : Type u} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open SphericalCoset

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

variable {cs} in
/-- The order of the stabilizer of a vertex in a subgroup of `W` is invertible, if the orders of the
finite standard parabolic subgroups are. -/
theorem isUnit_natCard_stabilizer {k : Type*} [CommRing k]
    (hk : ∀ T, IsSpherical cs T → IsUnit (Nat.card (cs.parabolic T) : k)) (Γ : Subgroup W)
    (C : SphericalCoset cs) :
    Finite (stabilizer Γ C) ∧ IsUnit (Nat.card (stabilizer Γ C) : k) := by
  obtain ⟨w, T, hT, rfl⟩ := C.exists_eq_mk
  have : Finite (cs.parabolic T) := hT
  let f : stabilizer Γ (mk w T hT) →* cs.parabolic T :=
    { toFun x := ⟨w⁻¹ * x.1 * w, mem_stabilizer_mk_iff.mp x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := Subtype.ext (by simp [mul_assoc]) }
  have hf : Function.Injective f := fun x y h => by
    have h' : w⁻¹ * (x.1 : W) * w = w⁻¹ * (y.1 : W) * w := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (by simpa using h'))
  refine ⟨Finite.of_injective f hf, ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_injective f hf
  have h := hk T hT
  rw [hm, Nat.cast_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- **The homology of a subgroup of a Coxeter group** with coefficients in which the orders of the
finite standard parabolic subgroups are invertible is the homology of the orbit space on the Davis
complex. -/
theorem nonempty_groupHomologyIso (Γ : Subgroup W) (k : Type u) [CommRing k]
    (hk : ∀ T, IsSpherical cs T → IsUnit (Nat.card (cs.parabolic T) : k)) (n : ℕ) :
    Nonempty (groupHomology (Rep.trivial k Γ k) n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (orbitRel.Quotient Γ (davisComplex cs).Realization))) :=
  have := contractibleSpace_davisComplex cs
  nonempty_groupHomologyIsoOrbitSpace (davisComplex cs) Γ k (isUnit_natCard_stabilizer hk Γ) n

/-- **The homology of a Coxeter group vanishes in positive degrees** for coefficients in which the
orders of the finite standard parabolic subgroups are invertible. -/
theorem isZero_groupHomology_coxeterGroup (k : Type u) [CommRing k]
    (hk : ∀ T, IsSpherical cs T → IsUnit (Nat.card (cs.parabolic T) : k)) {n : ℕ} (hn : n ≠ 0) :
    IsZero (groupHomology (Rep.trivial k W k) n) := by
  have := contractibleSpace_orbitSpace_top cs
  obtain ⟨e⟩ := nonempty_groupHomologyIso cs ⊤ k hk n
  have h := (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k)
    (TopCat.of (orbitRel.Quotient (⊤ : Subgroup W) (davisComplex cs).Realization)) hn).of_iso e
  have := ModuleCat.subsingleton_of_isZero h
  have := (Subgroup.topEquiv (G := W)).symm.subsingleton_groupHomology (R := k) (n := n)
  exact ModuleCat.isZero_of_subsingleton _

include cs in
/-- **The homology of a Coxeter group with coefficients in a field of characteristic zero vanishes
in positive degrees.** -/
theorem isZero_groupHomology_coxeterGroup_of_charZero (k : Type u) [Field k] [CharZero k] {n : ℕ}
    (hn : n ≠ 0) : IsZero (groupHomology (Rep.trivial k W k) n) :=
  isZero_groupHomology_coxeterGroup cs k (fun T hT => by
    have : Finite (cs.parabolic T) := hT
    exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hn

end TopComb.DavisComplex
