module

public import TopComb.AcyclicCat.QuotientConditions

/-!
# Conditions on group actions: subcategories, slices and subgroups

Conditions (C1) and (St) for the action of a group `G` on a category `C`, see
`TopComb.AcyclicCat.QuotientConditions`, are inherited by other actions.

* For a subcategory `D` of `C` that is mapped into itself by all elements of `G`, given as a functor
  `F : D ⥤ C` that is injective on arrows and commutes with the actions: `ConditionC1.of_injective`,
  `ConditionC2.of_injective`, `ConditionSt.of_injective`, and for full subcategories
  `conditionC1_restrictAction` and `conditionSt_restrictAction`.
* For the category `Under x` of the arrows with source `x` and a subgroup `H` of the stabilizer of
  `x`, which acts on `Under x` by `TopComb.AcyclicCat.underAction`: if `S` is a family of sets with
  the properties in Condition (St) and `S x ⊆ H`, then the action of `H` satisfies Condition (St)
  (`conditionSt_underAction`).
* The strong Condition (St) is inherited by subgroups (`StrongConditionSt.subgroup`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Proposition 14.18.
-/

@[expose] public section

open CategoryTheory

universe w v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {G : Type w} [Group G]
  {ρ : G →* End (Cat.of C)}

/-! ### Subcategories -/

section Subcategory

variable {σ : G →* End (Cat.of D)} {F : D ⥤ C}

/-- An equivariant functor commutes with the actions on arrows. -/
theorem mapArrow_actArrow (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g) (g : G) (a : Arrow D) :
    F.mapArrow.obj (actArrow σ g a) = actArrow ρ g (F.mapArrow.obj a) :=
  congrArg (fun H : D ⥤ C => H.mapArrow.obj a) (h g)

/-- For an equivariant functor that is injective on arrows, a group element maps `a` to `b` if and
only if it maps the image of `a` to the image of `b`. -/
theorem actArrow_eq_iff_of_injective (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g)
    (hF : Function.Injective F.mapArrow.obj) {g : G} {a b : Arrow D} :
    actArrow σ g a = b ↔ actArrow ρ g (F.mapArrow.obj a) = F.mapArrow.obj b := by
  rw [← mapArrow_actArrow h, hF.eq_iff]

/-- Condition (C1) for chains of a given length is inherited by subcategories. -/
theorem ConditionC1At.of_injective {k : ℕ} (hρ : ConditionC1At ρ k)
    (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g) (hF : Function.Injective F.mapArrow.obj) :
    ConditionC1At σ k := by
  intro s s' hs ⟨g, hg⟩
  obtain ⟨g', h₁, h₂⟩ := hρ (s ⋙ F) (s' ⋙ F) (fun i => congrArg F.mapArrow.obj (hs i))
    ⟨g, (actArrow_eq_iff_of_injective h hF).1 hg⟩
  exact ⟨g', fun i => (actArrow_eq_iff_of_injective h hF).2 (h₁ i),
    (actArrow_eq_iff_of_injective h hF).2 h₂⟩

/-- **Condition (C1) is inherited by subcategories** that are mapped into themselves by the
group. -/
theorem ConditionC1.of_injective (hρ : ConditionC1 ρ) (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g)
    (hF : Function.Injective F.mapArrow.obj) : ConditionC1 σ :=
  fun k hk => (hρ k hk).of_injective h hF

/-- Condition (C2) is inherited by subcategories that are mapped into themselves by the group. -/
theorem ConditionC2.of_injective (hρ : ConditionC2 ρ) (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g)
    (hF : Function.Injective F.mapArrow.obj) : ConditionC2 σ :=
  (conditionC1_iff_conditionC2 σ).1 (((conditionC1_iff_conditionC2 ρ).2 hρ).of_injective h hF)

/-- A family of sets with the properties in Condition (St) can be restricted to a subcategory that
is mapped into itself by the group. -/
theorem IsStFamily.of_injective {S : Arrow C → Set G} (hS : IsStFamily ρ S)
    (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g) (hF : Function.Injective F.mapArrow.obj) :
    IsStFamily σ fun m => S (F.mapArrow.obj m) := by
  have hid (x : D) : F.mapArrow.obj (Arrow.mk (𝟙 x)) = Arrow.mk (𝟙 (F.obj x)) :=
    congrArg Arrow.mk (F.map_id x)
  refine ⟨fun m g hg => ?_, fun m => ?_, fun m m' hm => ?_, fun m g hg => ?_⟩
  · exact (actArrow_eq_iff_of_injective h hF).2 (hS.subset_stabilizer _ hg)
  · rw [hid]
    exact hS.subset_left (F.mapArrow.obj m)
  · rw [hid]
    exact hS.left_subset (F.mapArrow.obj m) (F.mapArrow.obj m') (congrArg F.obj hm)
  · rw [hid]
    obtain ⟨s, hs, h'⟩ := hS.exists_eq (F.mapArrow.obj m) g
      ((CategoryTheory.Functor.congr_obj (h g) m.left).symm.trans (congrArg F.obj hg))
    refine ⟨s, hs, (actArrow_eq_iff_of_injective h hF).2 (h'.trans ?_)⟩
    exact (mapArrow_actArrow h g m).symm

/-- **Condition (St) is inherited by subcategories** that are mapped into themselves by the
group. -/
theorem ConditionSt.of_injective (hρ : ConditionSt ρ) (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g)
    (hF : Function.Injective F.mapArrow.obj) : ConditionSt σ :=
  let ⟨_, hS⟩ := hρ
  ⟨_, hS.of_injective h hF⟩

/-- A faithful functor that is injective on objects is injective on arrows. -/
theorem mapArrow_obj_injective (F : D ⥤ C) [F.Faithful] (hF : Function.Injective F.obj) :
    Function.Injective F.mapArrow.obj := by
  rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ h
  obtain rfl : a = a' := hF (congrArg (fun x : Arrow C => x.left) h)
  obtain rfl : b = b' := hF (congrArg (fun x : Arrow C => x.right) h)
  exact congrArg Arrow.mk (F.map_injective ((Arrow.mk_inj _ _).1 h))

variable (ρ) in
/-- The action on a full subcategory whose set of objects is mapped into itself by the group. -/
def restrictAction (P : ObjectProperty C) (hP : ∀ (g : G) (x : C), P x → P ((act ρ g).obj x)) :
    G →* End (Cat.of P.FullSubcategory) where
  toFun g := .of (P.lift (P.ι ⋙ act ρ g) fun x => hP g x.obj x.property).toCatHom
  map_one' := by
    refine End.ext (Cat.Hom.ext (Arrow.functor_ext fun x y f => ?_))
    refine mapArrow_obj_injective P.ι (fun x y h => ObjectProperty.FullSubcategory.ext h) ?_
    exact actArrow_one ρ (Arrow.mk f.hom)
  map_mul' g h := by
    refine End.ext (Cat.Hom.ext (Arrow.functor_ext fun x y f => ?_))
    refine mapArrow_obj_injective P.ι (fun x y h => ObjectProperty.FullSubcategory.ext h) ?_
    exact actArrow_mul ρ g h (Arrow.mk f.hom)

/-- The inclusion of a full subcategory commutes with the actions. -/
theorem act_restrictAction_comp_ι (P : ObjectProperty C)
    (hP : ∀ (g : G) (x : C), P x → P ((act ρ g).obj x)) (g : G) :
    act (restrictAction ρ P hP) g ⋙ P.ι = P.ι ⋙ act ρ g := rfl

/-- Condition (C1) is inherited by full subcategories. -/
theorem conditionC1_restrictAction (h : ConditionC1 ρ) (P : ObjectProperty C)
    (hP : ∀ (g : G) (x : C), P x → P ((act ρ g).obj x)) : ConditionC1 (restrictAction ρ P hP) :=
  h.of_injective (act_restrictAction_comp_ι P hP)
    (mapArrow_obj_injective P.ι fun _ _ h => ObjectProperty.FullSubcategory.ext h)

/-- Condition (St) is inherited by full subcategories. -/
theorem conditionSt_restrictAction (h : ConditionSt ρ) (P : ObjectProperty C)
    (hP : ∀ (g : G) (x : C), P x → P ((act ρ g).obj x)) : ConditionSt (restrictAction ρ P hP) :=
  h.of_injective (act_restrictAction_comp_ι P hP)
    (mapArrow_obj_injective P.ι fun _ _ h => ObjectProperty.FullSubcategory.ext h)

end Subcategory

/-! ### Subgroups -/

section Subgroup

/-- **The strong Condition (St) is inherited by subgroups.** -/
theorem StrongConditionSt.subgroup (h : StrongConditionSt ρ) (H : Subgroup G) :
    StrongConditionSt (ρ.comp H.subtype) := by
  rw [strongConditionSt_iff] at h ⊢
  exact fun m g hg => h m (show (g : G) ∈ _ from hg)

end Subgroup

/-! ### Slices -/

section Under

variable (x : C)

/-- Objects of `Under x` with the same arrow are equal. -/
theorem under_ext {x : C} {a b : Under x} (h : Arrow.mk a.hom = Arrow.mk b.hom) : a = b := by
  obtain ⟨⟨⟨⟩⟩, a, p⟩ := a
  obtain ⟨⟨⟨⟩⟩, b, q⟩ := b
  obtain rfl : a = b := congrArg (fun f : Arrow C => f.right) h
  obtain rfl : p = q := (Arrow.mk_inj _ _).1 h
  rfl

/-- An arrow `m : (a, mₐ) ⟶ (b, m_b)` of `Under x` is determined by the arrows `mₐ` and `m`
of `C`. -/
theorem under_arrow_ext {x : C} {a b : Arrow (Under x)}
    (h : Arrow.mk a.left.hom = Arrow.mk b.left.hom)
    (h' : Arrow.mk a.hom.right = Arrow.mk b.hom.right) : a = b := by
  obtain ⟨a, a', m⟩ := a
  obtain ⟨b, b', n⟩ := b
  obtain rfl := under_ext h
  change Arrow.mk m.right = Arrow.mk n.right at h'
  obtain ⟨_, hr, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 h'
  have hm : a.hom ≫ m.right = a'.hom := Under.w m
  have hn : a.hom ≫ n.right = b'.hom := Under.w n
  obtain rfl : a' = b' := by
    refine under_ext ?_
    rw [← hm, ← hn, h']
    refine congrArg Arrow.mk ?_ |>.trans (Arrow.arrow_mk_comp_eqToHom _ hr.symm)
    simp
  refine congrArg Arrow.mk (Under.UnderMorphism.ext ?_)
  simpa using h'

/-- The functor `Under x ⥤ Under x` given by a functor `F : C ⥤ C` with `F x = x`. -/
def underFunctor {x : C} (F : C ⥤ C) (h : F.obj x = x) : Under x ⥤ Under x where
  obj a := Under.mk (eqToHom h.symm ≫ F.map a.hom)
  map f := Under.homMk (F.map f.right) (by
    change (eqToHom h.symm ≫ F.map _) ≫ F.map f.right = eqToHom h.symm ≫ F.map _
    rw [Category.assoc, ← F.map_comp, Under.w f])
  map_id a := Under.UnderMorphism.ext (F.map_id a.right)
  map_comp f g := Under.UnderMorphism.ext (F.map_comp f.right g.right)

/-- The arrow from `x` to the source of the image of an arrow of `Under x`. -/
theorem underFunctor_arrow_left {x : C} (F : C ⥤ C) (h : F.obj x = x) (a : Arrow (Under x)) :
    Arrow.mk ((underFunctor F h).mapArrow.obj a).left.hom =
      F.mapArrow.obj (Arrow.mk a.left.hom) :=
  Arrow.arrow_mk_eqToHom_comp (F.map a.left.hom) h.symm

/-- The arrow of `C` that underlies the image of an arrow of `Under x`. -/
theorem underFunctor_arrow_right {x : C} (F : C ⥤ C) (h : F.obj x = x) (a : Arrow (Under x)) :
    Arrow.mk ((underFunctor F h).mapArrow.obj a).hom.right =
      F.mapArrow.obj (Arrow.mk a.hom.right) := rfl

variable (ρ) in
/-- **The action of a subgroup `H` of the stabilizer of `x` on the category `Under x`** of the
arrows with source `x`. -/
def underAction (H : Subgroup G) (hH : ∀ g ∈ H, (act ρ g).obj x = x) :
    H →* End (Cat.of (Under x)) where
  toFun g := .of (underFunctor (act ρ g) (hH g g.2)).toCatHom
  map_one' := by
    refine End.ext (Cat.Hom.ext (Arrow.functor_ext fun a b f => under_arrow_ext ?_ ?_))
    · exact (underFunctor_arrow_left _ (hH 1 H.one_mem) (Arrow.mk f)).trans (actArrow_one ρ _)
    · exact actArrow_one ρ (Arrow.mk f.right)
  map_mul' g h := by
    refine End.ext (Cat.Hom.ext (Arrow.functor_ext fun a b f => under_arrow_ext ?_ ?_))
    · refine (underFunctor_arrow_left _ (hH _ (g * h).2) (Arrow.mk f)).trans
        ((actArrow_mul ρ g h _).trans ?_)
      refine Eq.trans ?_ (underFunctor_arrow_left (act ρ g) (hH g g.2)
        ((underFunctor (act ρ h) (hH h h.2)).mapArrow.obj (Arrow.mk f))).symm
      exact congrArg (actArrow ρ g) (underFunctor_arrow_left _ (hH h h.2) (Arrow.mk f)).symm
    · exact actArrow_mul ρ g h (Arrow.mk f.right)

variable {x} {H : Subgroup G} {hH : ∀ g ∈ H, (act ρ g).obj x = x}

/-- The action of `H` on the arrow from `x` to the source of an arrow of `Under x`. -/
theorem actArrow_underAction_left (g : H) (a : Arrow (Under x)) :
    Arrow.mk (actArrow (underAction ρ x H hH) g a).left.hom = actArrow ρ g (Arrow.mk a.left.hom) :=
  underFunctor_arrow_left _ (hH g g.2) _

/-- The action of `H` on the arrow of `C` that underlies an arrow of `Under x`. -/
theorem actArrow_underAction_right (g : H) (a : Arrow (Under x)) :
    Arrow.mk (actArrow (underAction ρ x H hH) g a).hom.right =
      actArrow ρ g (Arrow.mk a.hom.right) := rfl

variable (H) in
/-- The family of sets for the action of `H` on `Under x` that is given by a family `S` for the
action of `G` on `C`: the set of an arrow `m : (a, mₐ) ⟶ (b, m_b)` is `S m`. -/
def underFamily (S : Arrow C → Set G) (x : C) (m : Arrow (Under x)) : Set H :=
  {g | (g : G) ∈ S (Arrow.mk m.hom.right)}

/-- **Condition (St) is inherited by slices**: if `S` has the properties in Condition (St), and `H`
is a subgroup with `S x ⊆ H` that fixes `x`, then the action of `H` on `Under x` satisfies Condition
(St), with the sets given by `S`. -/
theorem IsStFamily.under {S : Arrow C → Set G} (hS : IsStFamily ρ S)
    (hx : S (Arrow.mk (𝟙 x)) ⊆ H) : IsStFamily (underAction ρ x H hH) (underFamily H S x) := by
  -- An element of the set of the source of `m` fixes the arrow from `x` to this source.
  have key (m : Arrow (Under x)) {g : G} (hg : g ∈ S (Arrow.mk (𝟙 m.left.right))) :
      g ∈ S (Arrow.mk m.left.hom) :=
    hS.left_subset (Arrow.mk (𝟙 m.left.right)) (Arrow.mk m.left.hom) rfl hg
  refine ⟨fun m g hg => ?_, fun m g hg => ?_, fun m m' hm g hg => ?_, fun m g hg => ?_⟩
  · refine under_arrow_ext ?_ ?_
    · exact (actArrow_underAction_left (hH := hH) g m).trans
        (hS.subset_stabilizer _ (key m (hS.subset_left _ hg)))
    · exact hS.subset_stabilizer _ hg
  · exact hS.subset_left _ hg
  · exact hS.left_subset (Arrow.mk (𝟙 m.left.right)) (Arrow.mk m'.hom.right)
      (congrArg (fun a : Under x => a.right) hm) hg
  · have h₁ : actArrow ρ g (Arrow.mk m.left.hom) = Arrow.mk m.left.hom :=
      (actArrow_underAction_left (hH := hH) g m).symm.trans
        (congrArg (fun a : Under x => Arrow.mk a.hom) hg)
    obtain ⟨s, hs, h₂⟩ := hS.exists_eq (Arrow.mk m.hom.right) g
      (congrArg (fun a : Under x => a.right) hg)
    have hs' := key m hs
    refine ⟨⟨s, hx (hS.subset_left _ hs')⟩, hs, under_arrow_ext ?_ ?_⟩
    · rw [actArrow_underAction_left, actArrow_underAction_left, h₁]
      exact hS.subset_stabilizer _ hs'
    · rw [actArrow_underAction_right, actArrow_underAction_right]
      exact h₂

/-- Condition (St) for the action on `Under x`. -/
theorem conditionSt_underAction {S : Arrow C → Set G} (hS : IsStFamily ρ S)
    (hx : S (Arrow.mk (𝟙 x)) ⊆ H) : ConditionSt (underAction ρ x H hH) := ⟨_, hS.under hx⟩

end Under

end TopComb.AcyclicCat
