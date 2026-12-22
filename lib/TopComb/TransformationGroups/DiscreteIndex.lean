module

public import TopComb.TransformationGroups.DiscreteAdmissible

/-!
# Counting the orbits contributing to the restriction index

T. tom Dieck, *Transformation Groups*, I.(11.40)(ii). A restricted orbit contributes
precisely when it has a representative whose stabilizer equals the given source subgroup
and whose image lies in the prescribed component of the fixed space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

universe u

namespace TopComb

section Counting

variable {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ] [IsEICategory Γ]
  {F : Γ ⥤ Λ} {y : Λ} {ι : Type u} {v : ι → Γ} {a : ∀ i, F.obj (v i) ⟶ y}

/-- In a restricted basis, the index counts exactly the generators whose source is
isomorphic to the prescribed object. -/
theorem irreducibleIndex_of_basis
    (h : ∀ z, Function.Bijective (restrictionBasisMap F y v a z)) (x : Γ) :
    irreducibleIndex F x y = Cardinal.mk {i // Nonempty (x ≅ v i)} := by
  classical
  let J := {i // Nonempty (x ≅ v i)}
  let b (i : J) : irreducibleArrows F x y :=
    irrTransport (F := F) (y := y) ⟨a i.val, restrictionBasis_irreducible h i.val⟩ i.property.some
  let q (i : J) := Quotient.mk (irreducibleOrbit F x y) (b i)
  have hi : Function.Injective q := by
    intro i j hij
    obtain ⟨e, he⟩ := (show (irreducibleOrbit F x y).r (b i) (b j) from Quotient.exact hij)
    have hh : (⟨i.val, e.hom ≫ i.property.some.hom⟩ : Σ i, x ⟶ v i) =
        ⟨j.val, j.property.some.hom⟩ := by
      apply (h x).1
      change F.map (e.hom ≫ i.property.some.hom) ≫ a i.val = (b j).val
      rw [F.map_comp, Category.assoc]
      exact he
    exact Subtype.ext (congrArg Sigma.fst hh)
  have hs : Function.Surjective q := by
    intro z
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨i, e, he⟩ := restrictionBasis_irr_cases h u
    let j : J := ⟨i, ⟨e⟩⟩
    refine ⟨j, Quotient.sound (s := irreducibleOrbit F x y) (a := b j) (b := u) ?_⟩
    refine ⟨e ≪≫ j.property.some.symm, ?_⟩
    change F.map (e.hom ≫ j.property.some.inv) ≫ F.map j.property.some.hom ≫ a i = u.val
    simp [he]
  exact Cardinal.mk_congr (Equiv.ofBijective q ⟨hi, hs⟩).symm

end Counting

namespace DiscreteSubgroup

open DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
  [Finite (G ⧸ H)] {y : DiscreteFundamental G X} (x : DiscreteSubgroup X H)

/-- The path condition for a point of the restricted target orbit. -/
def Fits [ContinuousSMul G X] (y : DiscreteFundamental G X) (i : Pieces H y) : Prop :=
  ∃ t : y.Orb, piece H t = i ∧ isotropy H t = x.obj.sub ∧
    ∃ p : {a : X // ∀ g ∈ x.obj.sub, g • a = a},
      p.val = y.map t ∧ Joined (fixedPointEquiv x.obj.sub x.obj.map) p

omit [Finite (G ⧸ H)] [IsTopologicalGroup G] [CompactSpace G] [IsClosed (H : Set G)] in
private theorem smul_base_iff (g : G) :
    g • x.obj.basePt = x.obj.basePt ↔ g ∈ x.obj.sub := by
  change g • ((1 : G) : G ⧸ x.obj.sub) = _ ↔ _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm]
  change ((1 : G) : G ⧸ x.obj.sub) = (g : G ⧸ x.obj.sub) ↔ _
  simp [QuotientGroup.eq]

/-- Changing the representative of the restricted orbit does not change the chart up
to isomorphism. -/
theorem chart_iso {a b : y.Orb} (h : piece H a = piece H b) :
    Nonempty (chart H a ≅ chart H b) := by
  obtain ⟨f, hf⟩ := chart_surjective b (chart H a) (arrow (chartArrow H a))
    ((component_chart a).trans h)
  obtain ⟨g, hg⟩ := chart_surjective a (chart H b) (arrow (chartArrow H b))
    ((component_chart b).trans h.symm)
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply chart_injective a (chart H a)
    change (f.val ≫ g.val) ≫ arrow (chartArrow H a) = 𝟙 _ ≫ _
    rw [Category.assoc, hg, hf, Category.id_comp]
  · apply chart_injective b (chart H b)
    change (g.val ≫ f.val) ≫ arrow (chartArrow H b) = 𝟙 _ ≫ _
    rw [Category.assoc, hf, hg, Category.id_comp]

omit [Finite (G ⧸ H)] in
/-- The stabilizer of the selected image point is exactly the source subgroup for an
isomorphism onto a chart. -/
theorem chart_isotropy {t : y.Orb}
    (a : Arrow x.obj (chart H t).obj) (ha : a.base x.obj.basePt ∈ orbit H (chart H t).obj.basePt)
    (b : Arrow (chart H t).obj x.obj) :
    isotropy H (project H t (a.base x.obj.basePt)) = x.obj.sub := by
  obtain ⟨⟨e, he⟩, _⟩ := equivariantHomeomorph_of_equivariantMap_of_equivariantMap
    x.obj.closed a.base b.base
  apply le_antisymm
  · intro g hg
    apply (smul_base_iff x g).mp
    have hinj : Function.Injective a.base := by
      rw [← he]
      exact e.toHomeomorph.injective
    apply hinj
    rw [a.base.map_smul]
    apply project_injective H t _ ha
    · erw [(project H t).map_smul]
      exact hg.2
    · obtain ⟨k, hk⟩ := ha
      exact ⟨(⟨g, hg.1⟩ : H) * k, (mul_smul _ _ _).trans
        (congrArg ((⟨g, hg.1⟩ : H) • ·) hk)⟩
  · intro g hg
    refine ⟨x.le hg, ?_⟩
    change g • project H t (a.base x.obj.basePt) = _
    erw [← (project H t).map_smul, ← a.base.map_smul, (smul_base_iff x g).2 hg]

variable [ContinuousSMul G X]

theorem fits_of_chart_iso (i : Pieces H y) (e : x ≅ basisObject H y i) : Fits x y i := by
  let t := i.out
  obtain ⟨a, ha⟩ := arrow_surjective e.hom.val
  obtain ⟨b, _⟩ := arrow_surjective e.inv.val
  have hm : a.base x.obj.basePt ∈ orbit H (chart H t).obj.basePt :=
    (piece_eq H).mp ((congrArg (component H) ha).trans e.hom.property)
  have hp : project H t (a.base x.obj.basePt) ∈ orbit H t := project_mem t hm
  refine ⟨_, ((piece_eq H).mpr hp).trans i.out_eq, chart_isotropy x a hm b,
    fixedPointEquiv x.obj.sub ((chart H t).obj.map.comp a.base), rfl, ?_⟩
  obtain ⟨p, _⟩ := Path.Homotopic.Quotient.mk_surjective a.path
  exact (show Joined x.obj.map ((chart H t).obj.map.comp a.base) from ⟨p⟩).map
    (fixedPointHomeomorph _).continuous

/-- An orbit with the correct stabilizer and path gives an isomorphism of subgroup points. -/
theorem chart_iso_of_fits (i : Pieces H y) (h : Fits x y i) : Nonempty (x ≅ basisObject H y i) := by
  obtain ⟨t, hi, ht, p, hp, hpath⟩ := h
  have hsub : (chart H t).obj.sub = x.obj.sub := ht
  let f : EquivariantMap G x.obj.Orb y.Orb :=
    (fixedPointEquiv x.obj.sub).symm ⟨t, fun g hg =>
      (show g ∈ isotropy H t from ht.symm ▸ hg).2⟩
  have hf : f x.obj.basePt = t := congrArg Subtype.val
    ((fixedPointEquiv x.obj.sub).apply_symm_apply
      (⟨t, fun g hg => (show g ∈ isotropy H t from ht.symm ▸ hg).2⟩ :
        {a : y.Orb // ∀ g ∈ x.obj.sub, g • a = a}))
  let s : Slice x t := ⟨f, hf.symm ▸ mem_orbit_self t⟩
  let a := liftBase x t s
  have he : (chart H t).obj.map.comp a = y.map.comp f :=
    congrArg y.map.comp (project_liftBase t x s)
  let e := fixedPointHomeomorph (X := X) x.obj.sub
  have eq : e ((chart H t).obj.map.comp a) = p := by
    apply Subtype.ext
    rw [he]
    change y.map (f x.obj.basePt) = p.val
    rw [hf, hp]
  have hj : Joined x.obj.map ((chart H t).obj.map.comp a) := by
    change Joined (e x.obj.map) p at hpath
    rw [← eq] at hpath
    simpa only [Homeomorph.symm_apply_apply] using hpath.map e.symm.continuous
  obtain ⟨r⟩ := hj
  let A : Arrow x.obj (chart H t).obj := ⟨a, Path.Homotopic.Quotient.mk r⟩
  let u : x ⟶ chart H t := ⟨arrow A, (piece_eq H).mpr (liftBase_mem t x s)⟩
  let b : EquivariantMap G (chart H t).obj.Orb x.obj.Orb :=
    (fixedPointEquiv (chart H t).obj.sub).symm
      ⟨x.obj.basePt, fun g hg => (smul_base_iff x g).2 (hsub ▸ hg)⟩
  obtain ⟨⟨d, hd⟩, _⟩ := equivariantHomeomorph_of_equivariantMap_of_equivariantMap
    x.obj.closed a b
  have : IsIso u := by
    apply isIso_of_underlying
    apply isIso_of_base_inverse A d.symm.toEquivariantMap
    · exact EquivariantMap.ext fun z => by
        change d.symm (a z) = z
        rw [← congrFun hd z]
        exact d.symm_apply_apply _
    · exact EquivariantMap.ext fun z => by
        change a (d.symm z) = z
        rw [← congrFun hd _]
        exact d.apply_symm_apply _
  obtain ⟨c⟩ := chart_iso (H := H) (y := y) (a := t) (b := i.out) (hi.trans i.out_eq.symm)
  exact ⟨asIso u ≪≫ c⟩

/-- **(11.40)(ii)** The index counts restricted orbits of the given stabilizer type
whose images can be joined to the given equivariant point in the fixed space. -/
theorem inclusion_index (y : DiscreteFundamental G X) :
    irreducibleIndex (inclusion X H) x y = Cardinal.mk {i : Pieces H y // Fits x y i} := by
  rw [irreducibleIndex_of_basis (F := inclusion X H) (y := y)
    (v := basisObject H y) (a := basisArrow H y) (fun z => basis_bijective y z)]
  exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun e => fits_of_chart_iso x i e.some, chart_iso_of_fits x i⟩)

end DiscreteSubgroup

end TopComb
