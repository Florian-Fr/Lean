module

public import TopComb.TransformationGroups.OrbitCategoryOrder.SimplyConnectedFixedPoints

/-!
# Irreducible morphisms of the change of groups on discrete fundamental categories

Let `H` be a closed subgroup of finite index of a compact group `G` and let `X` be a `G`-space. By
(11.40) of Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), the functor from
the discrete fundamental category of the `H`-space `X` to the one of the `G`-space `X` is
`K`-admissible. We describe the irreducible morphisms for it: a morphism from the object induced by
`α : H/K → X` to `β : G/L → X` is irreducible if and only if the restriction `H/K → G/L` of its map
of orbits is injective (`DiscreteFundamental.arrow_mem_irreducibleArrows_iff`). No condition on the
fixed point sets is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

universe u

namespace TopComb.DiscreteFundamental

open DiscreteSubgroup

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {H : Subgroup G} [IsClosed (H : Set G)] [CompactSpace H] [Finite (G ⧸ H)]
  {x : DiscreteFundamental H X} {y : DiscreteFundamental G X}

omit [IsTopologicalGroup G] [CompactSpace G] [Finite (G ⧸ H)] [CompactSpace H]
  [ContinuousSMul G X] [IsClosed (H : Set G)] in
/-- The isotropy group in `H` as a subgroup of `G`. -/
theorem map_stabilizer_eq_isotropy (t : y.Orb) :
    (stabilizer H t).map H.subtype = isotropy H t := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h.property, hh⟩
  · intro hg
    exact ⟨⟨g, hg.1⟩, hg.2, rfl⟩

/-- The restriction `H/K → G/L` of the orbit map of a morphism is injective if and only if the image
of `eK` has the isotropy group `K` in `H`. -/
theorem restrictBase_injective_iff (f : Arrow ((changeGroup X H).obj x) y) :
    Function.Injective (restrictBase f) ↔
      isotropy H (f.base ((changeGroup X H).obj x).basePt) = x.sub.map H.subtype := by
  rw [injective_iff_stabilizer_eq, ← map_stabilizer_eq_isotropy,
    (Subgroup.map_injective H.subtype_injective).eq_iff]
  have h : restrictBase f ((1 : H) : H ⧸ x.sub) = f.base ((changeGroup X H).obj x).basePt :=
    expand_symm_apply_one x.sub y f.base
  rw [h]

/-- **Irreducible morphisms for the change of groups** (tom Dieck, *Transformation Groups*, (11.40)
and (11.44), Exercise 4): a morphism from the object induced by `α : H/K → X` to `β : G/L → X` is
irreducible if and only if the restriction `H/K → G/L` of its map of orbits is injective. -/
theorem arrow_mem_irreducibleArrows_iff (f : Arrow ((changeGroup X H).obj x) y) :
    arrow f ∈ irreducibleArrows (changeGroup X H) x y ↔ Function.Injective (restrictBase f) := by
  constructor
  · intro hf
    -- factor `f` over the chart of the orbit of the image of `eK`
    let t : y.Orb := f.base ((changeGroup X H).obj x).basePt
    obtain ⟨u, hu⟩ : ∃ u : (induced X H).obj x ⟶ chart H t,
        u.val ≫ arrow (chartArrow H t) = arrow f :=
      chart_surjective (H := H) (y := y) t (indObj x) (arrow f) rfl
    let z := (induced X H).objPreimage (chart H t)
    let e : (induced X H).obj z ≅ chart H t := (induced X H).objObjPreimageIso (chart H t)
    obtain ⟨v, hv⟩ := (induced X H).map_surjective (X := x) (Y := z) (u ≫ e.inv)
    have h1 : (changeGroup X H).map v ≫ (inclusion X H).map e.hom ≫ arrow (chartArrow H t) =
        arrow f := by
      refine Eq.trans ?_ hu
      change (inclusion X H).map ((induced X H).map v) ≫ (inclusion X H).map e.hom ≫ _ = _
      rw [hv, ← Category.assoc, ← Functor.map_comp, Category.assoc, e.inv_hom_id, Category.comp_id]
      rfl
    have h2 : IsIso v := hf z v _ h1
    have h3 : IsIso u := by
      have h4 : u = (induced X H).map v ≫ e.hom := by
        rw [hv, Category.assoc, e.inv_hom_id, Category.comp_id]
      have h5 : IsIso ((induced X H).map v) := Functor.map_isIso _ v
      rw [h4]
      exact IsIso.comp_isIso
    obtain ⟨a, ha⟩ := arrow_surjective u.val
    obtain ⟨b, hb⟩ := arrow_surjective (inv u).val
    have hmem : a.base (indObj x).obj.basePt ∈ orbit H (chart H t).obj.basePt :=
      (piece_eq H).mp ((congrArg (component H) ha).trans u.property)
    -- the composite of `a` with the chart has an injective restriction
    have hinj : Function.Injective (restrictBase (x := x) (a.comp (chartArrow H t))) :=
      (restrictBase_injective_iff _).2 (chart_isotropy (indObj x) a hmem b)
    have hcls : EquivariantHomotopyClasses.mk (restrictBase (x := x) (a.comp (chartArrow H t))) =
        EquivariantHomotopyClasses.mk (restrictBase f) := by
      change inducedClass x y (arrow (a.comp (chartArrow H t))) = inducedClass x y (arrow f)
      refine congrArg (inducedClass x y) (Eq.trans ?_ hu)
      exact congrArg (· ≫ arrow (chartArrow H t)) ha
    exact injective_of_homotopic hinj (EquivariantHomotopyClasses.mk_eq_mk_iff.1 hcls)
  · intro hf z v w hvw
    obtain ⟨p, rfl⟩ := arrow_surjective v
    obtain ⟨q, rfl⟩ := arrow_surjective w
    have h : EquivariantHomotopyClasses.mk (restrictBase f) =
        EquivariantHomotopyClasses.precomp p.base (inducedClass z y (arrow q)) := by
      rw [← inducedClass_map_comp, hvw]
      rfl
    have h1 := injective_of_homotopic hf (EquivariantHomotopyClasses.mk_eq_mk_iff.1 h)
    exact isIso_of_base_injective p (Function.Injective.of_comp h1)

/-- **Irreducible morphisms for an open subgroup** of a compact group. -/
theorem openChange_mem_irreducibleArrows_iff (h : IsOpen (H : Set G))
    (f : Arrow ((changeGroup X H).obj x) y) :
    arrow f ∈ irreducibleArrows (openChange X h) x y ↔ Function.Injective (restrictBase f) :=
  arrow_mem_irreducibleArrows_iff f

end TopComb.DiscreteFundamental
