module

public import TopComb.EquivariantHomotopy.AdmissibleStable.AdmissibleClasses
public import TopComb.EquivariantHomotopy.StableTheories.VirtualDegrees
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# The Grothendieck group of a class of representations

Let `𝒜` be a class of complex representations of a group `G` (`TopComb.AdmissibleReps`), for
example the class of the continuous representations of a compact Lie group. The Grothendieck group
`TopComb.AdmissibleReps.RepGroup 𝒜` of the monoid of isomorphism classes of representations in `𝒜`
is the group in which the degrees of a stable equivariant theory are formed: for the continuous
representations of a compact Lie group it is the additive group of the representation ring `R(G)`;
see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8), p. 144.

* `TopComb.AdmissibleReps.classOf hV`: the class of `V ∈ 𝒜`;
* `TopComb.AdmissibleReps.classOf_eq_iff`: two representations have the same class if and only if
  they become isomorphic after the addition of a representation of the class `𝒜`;
* `TopComb.AdmissibleReps.lift`: the universal property;
* `TopComb.AdmissibleReps.topRepGroupEquiv`: for a finite group and the class of all
  representations the group is `R(G)`.
-/

@[expose] public section

noncomputable section

open TauCeti Algebra

universe u v

namespace TopComb

open ComplexRep

namespace AdmissibleReps

variable {G : Type v} [Group G] {𝒜 ℬ : AdmissibleReps G} {U V W : ComplexRep G}

variable (𝒜) in
/-- **The Grothendieck group** of the isomorphism classes of representations of the class `𝒜` with
the direct sum. For a compact Lie group and its continuous representations this is `R(G)`. -/
@[no_expose] def RepGroup : Type _ := GrothendieckAddGroup 𝒜.toAddSubmonoid

@[no_expose] instance : AddCommGroup 𝒜.RepGroup :=
  inferInstanceAs (AddCommGroup (GrothendieckAddGroup 𝒜.toAddSubmonoid))

/-- **The class of a representation** `V ∈ 𝒜` in the Grothendieck group. -/
@[no_expose] def classOf (hV : V ∈ 𝒜) : 𝒜.RepGroup :=
  GrothendieckAddGroup.of (M := 𝒜.toAddSubmonoid) ⟨ComplexRepClass.mk V, hV⟩

theorem classOf_prod (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (h : U.prod V ∈ 𝒜) :
    classOf h = classOf hU + classOf hV :=
  (GrothendieckAddGroup.of (M := 𝒜.toAddSubmonoid)).map_add ⟨ComplexRepClass.mk U, hU⟩
    ⟨ComplexRepClass.mk V, hV⟩

theorem classOf_zero (h : ComplexRep.zero G ∈ 𝒜) : classOf h = 0 :=
  (GrothendieckAddGroup.of (M := 𝒜.toAddSubmonoid)).map_zero

/-- Isomorphic representations have the same class. -/
theorem classOf_congr (h : IsIsomorphic U V) (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) :
    classOf hU = classOf hV :=
  congrArg (GrothendieckAddGroup.of (M := 𝒜.toAddSubmonoid))
    (Subtype.ext (ComplexRepClass.mk_eq_mk_iff.2 h))

/-- **Equality in the Grothendieck group**: two representations have the same class if and only if
they become isomorphic after the addition of a representation of the class. -/
theorem classOf_eq_iff (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) :
    classOf hU = classOf hV ↔ ∃ W ∈ 𝒜, IsIsomorphic (W.prod U) (W.prod V) := by
  refine ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid 𝒜.toAddSubmonoid)).eq_iff_exists).trans
    ⟨?_, ?_⟩
  · rintro ⟨⟨⟨w, hw⟩, _⟩, h⟩
    induction w using ComplexRepClass.induction with | _ W
    exact ⟨W, hw, ComplexRepClass.mk_eq_mk_iff.1 (congrArg Subtype.val h)⟩
  · rintro ⟨W, hW, h⟩
    exact ⟨⟨⟨ComplexRepClass.mk W, hW⟩, trivial⟩, Subtype.ext (ComplexRepClass.mk_eq_mk_iff.2 h)⟩

/-- Each element of the Grothendieck group is a difference of two classes. -/
theorem exists_eq_classOf_sub (x : 𝒜.RepGroup) :
    ∃ (U V : ComplexRep G) (hU : U ∈ 𝒜) (hV : V ∈ 𝒜), x = classOf hU - classOf hV := by
  induction x using AddLocalization.ind with | _ p
  obtain ⟨⟨u, hu⟩, ⟨⟨v, hv⟩, h⟩⟩ := p
  induction u using ComplexRepClass.induction with | _ U
  induction v using ComplexRepClass.induction with | _ V
  refine ⟨U, V, hu, hv, Eq.symm ?_⟩
  refine (GrothendieckAddGroup.mk_sub_mk (M := 𝒜.toAddSubmonoid) ⟨ComplexRepClass.mk U, hu⟩
    ⟨ComplexRepClass.mk V, hv⟩ 0 0).trans ?_
  refine congrArg₂ AddLocalization.mk (add_zero _) (Subtype.ext (zero_add _))

/-- Homomorphisms on the Grothendieck group agree if they agree on the classes of
representations. -/
theorem repGroup_hom_ext {A : Type*} [AddCommGroup A] {f g : 𝒜.RepGroup →+ A}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜), f (classOf hV) = g (classOf hV)) : f = g := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨U, V, hU, hV, rfl⟩ := exists_eq_classOf_sub x
  rw [map_sub, map_sub, h, h]

/-- **The universal property**: a homomorphism from the monoid of isomorphism classes to an abelian
group extends to the Grothendieck group. -/
@[no_expose] def lift {A : Type*} [AddCommGroup A] (f : ComplexRepClass G →+ A) : 𝒜.RepGroup →+ A :=
  GrothendieckAddGroup.lift (f.comp 𝒜.toAddSubmonoid.subtype)

@[simp]
theorem lift_classOf {A : Type*} [AddCommGroup A] (f : ComplexRepClass G →+ A) (hV : V ∈ 𝒜) :
    lift f (classOf hV) = f (ComplexRepClass.mk V) :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid 𝒜.toAddSubmonoid)).lift_eq _
    ⟨ComplexRepClass.mk V, hV⟩

/-- The homomorphism of Grothendieck groups for classes `𝒜 ≤ ℬ`. -/
@[no_expose] def repGroupMap (h : 𝒜 ≤ ℬ) : 𝒜.RepGroup →+ ℬ.RepGroup :=
  GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := ℬ.toAddSubmonoid)).comp
    (AddSubmonoid.inclusion fun n hn ↦ by
      induction n using ComplexRepClass.induction with | _ V
      exact h (V := V) hn))

@[simp]
theorem repGroupMap_classOf (h : 𝒜 ≤ ℬ) (hV : V ∈ 𝒜) :
    repGroupMap h (classOf hV) = classOf (h hV) :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid 𝒜.toAddSubmonoid)).lift_eq _
    ⟨ComplexRepClass.mk V, hV⟩

/-! ### Finite groups -/

section Finite

variable [Finite G]

/-- **The comparison with the representation ring** `R(G)` of a finite group. -/
def toRepRing (𝒜 : AdmissibleReps G) : 𝒜.RepGroup →+ repRing ℂ G := lift ComplexRepClass.toRepRing

@[simp]
theorem toRepRing_classOf (hV : V ∈ 𝒜) : 𝒜.toRepRing (classOf hV) = V.repClass := lift_classOf _ hV

theorem injective_toRepRing : Function.Injective 𝒜.toRepRing := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨U, V, hU, hV, rfl⟩ := exists_eq_classOf_sub x
  rw [map_sub, toRepRing_classOf, toRepRing_classOf, sub_eq_zero] at hx
  rw [classOf_congr (isIsomorphic_of_repClass_eq hx) hU hV, sub_self]

/-- **For a finite group** and the class of all representations the Grothendieck group is the
additive group of the representation ring `R(G)`. -/
def topRepGroupEquiv : (⊤ : AdmissibleReps G).RepGroup ≃+ repRing ℂ G :=
  AddEquiv.ofBijective (toRepRing ⊤) ⟨injective_toRepRing, fun r ↦ by
    obtain ⟨P, hP⟩ := DegreePair.exists_degree_eq (G := G) (r, 0)
    refine ⟨classOf (mem_top P.1.rep) - classOf (mem_top P.2.rep), ?_⟩
    rw [map_sub, toRepRing_classOf, toRepRing_classOf]
    exact congrArg Prod.fst hP⟩

theorem topRepGroupEquiv_classOf (hV : V ∈ (⊤ : AdmissibleReps G)) :
    topRepGroupEquiv (classOf hV) = V.repClass := toRepRing_classOf hV

end Finite

end AdmissibleReps

end TopComb
