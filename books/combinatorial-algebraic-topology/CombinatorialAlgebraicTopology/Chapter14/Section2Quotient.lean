module

public import TopComb.AcyclicCat.QuotientSmallPosets

/-!
# Chapter 14, Section 2: Group actions on acyclic categories, the quotient

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 14.2, pp. 248–250, and Proposition 14.20,
p. 256.

An action of a group `G` on a category `C` is a homomorphism `ρ : G →* End (Cat.of C)`, which is the
same as a homomorphism to the automorphism group (`definition_14_8_action`). The group element `g`
acts by the functor `act ρ g`, and it maps the arrow `m` to `actArrow ρ g m`. The quotient `C/G` is
the category `QuotientCat ρ` with the projection `quotientπ ρ`; its morphisms are the classes `[m]`
of the morphisms of `C` for the relation `OrbitHomRel ρ`. The relation `x ↔ y` of the book is
`HaveOrbitDecomp ρ x y`.

`AC` is the category of acyclic categories. A colimit of the action is a colimit of the functor from
the one-object category of `G`, `SingleObj.functor ρ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopComb TopComb.AcyclicCat

universe w v u v' u'

namespace CombinatorialAlgebraicTopology

variable {G : Type w} [Group G]

/-- **Definition 14.8** (p. 248), the actions. Actions of a group on an acyclic category by
endomorphisms are the same as homomorphisms to the automorphism group. -/
theorem definition_14_8_action (C : AC.{v, u}) :
    ∃ e : (G →* End C) ≃ (G →* Aut C), ∀ ρ g, (e ρ g).asIso.hom = (ρ g).asHom :=
  ⟨actionEquivAut C, fun _ _ => rfl⟩

/-- **Definition 14.8** (p. 248). The quotient `C/G` is the colimit of the action in the category of
acyclic categories. The group or the set of the objects is finite. -/
theorem definition_14_8 {C : Type u} [Category.{max u v} C] [IsAcyclicCat C]
    (ρ : G →* End (AC.of C)) (h : Finite G ∨ Finite C) :
    ∃ c : Cocone (SingleObj.functor ρ), Nonempty (IsColimit c) ∧
      c.pt.obj = Cat.of (QuotientCat (catAction ρ)) := by
  have : IsAcyclicCat (QuotientCat (catAction ρ)) := by
    obtain _ | _ := h <;> infer_instance
  exact ⟨quotientCoconeAC ρ, ⟨isColimitQuotientCoconeAC ρ⟩, rfl⟩

variable {C : Type u} [Category.{v} C] (ρ : G →* End (Cat.of C))

/-- **Definition 14.8** (p. 248), the universal property. A functor on `C` that is invariant under
`G` factors uniquely through the projection `C ⥤ C/G`. The target can be any category. -/
theorem definition_14_8_universal {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    (hF : ∀ g, act ρ g ⋙ F = F) : ∃! F' : QuotientCat ρ ⥤ D, quotientπ ρ ⋙ F' = F :=
  existsUnique_quotientDesc ρ F hF

/-- **Section 14.2.2** (p. 249). The colimit of a group action exists in the category of all
categories; it is the category `C/G`. -/
theorem section_14_2_2 {C : Type u} [Category.{max u v} C] (ρ : G →* End (Cat.of C)) :
    ∃ c : Cocone (SingleObj.functor ρ), Nonempty (IsColimit c) ∧ c.pt = Cat.of (QuotientCat ρ) :=
  ⟨quotientCocone ρ, ⟨isColimitQuotientCocone ρ⟩, rfl⟩

/-- **Section 14.2.2** (p. 249), the objects. The objects of `C/G` are the orbits `G(a)` of the
objects of `C`. -/
theorem section_14_2_2_objects : Function.Surjective (quotientπ ρ).obj ∧
    ∀ a b : C, (quotientπ ρ).obj a = (quotientπ ρ).obj b ↔ ∃ g, (act ρ g).obj a = b :=
  ⟨quotientπ_obj_surjective, fun _ _ => quotientπ_obj_eq_iff⟩

/-- **Section 14.2.2** (p. 249), the morphisms. Every morphism of `C/G` is the class `[x]` of a
morphism of `C`. Two morphisms have the same class if and only if they are related by the transitive
closure of `↔`, where `x ↔ y` if `x = x₁ ∘ ⋯ ∘ xₜ` and `y = y₁ ∘ ⋯ ∘ yₜ` with `G(xᵢ) = G(yᵢ)` for
all `i`. -/
theorem section_14_2_2_morphisms :
    (∀ q : Arrow (QuotientCat ρ), ∃ x : Arrow C, q = Arrow.mk ((quotientπ ρ).map x.hom)) ∧
      ∀ x y : Arrow C,
        Arrow.mk ((quotientπ ρ).map x.hom) = Arrow.mk ((quotientπ ρ).map y.hom) ↔
          Relation.TransGen (fun x y : Arrow C => HaveOrbitDecomp ρ x.hom y.hom) x y := by
  refine ⟨fun q => ?_, fun x y => quotientπ_map_eq_iff.trans orbitHomRel_iff_transGen⟩
  obtain ⟨a, b, f, hf⟩ := exists_quotientπ_map q
  exact ⟨Arrow.mk f, hf⟩

/-- **Section 14.2.2** (p. 249). The relation `↔` is reflexive and symmetric. -/
theorem section_14_2_2_reflexive_symmetric :
    (∀ x : Arrow C, HaveOrbitDecomp ρ x.hom x.hom) ∧
      ∀ x y : Arrow C, HaveOrbitDecomp ρ x.hom y.hom → HaveOrbitDecomp ρ y.hom x.hom :=
  ⟨fun x => .single (.refl x), fun _ _ h => h.symm⟩

/-- **Section 14.2.2** (p. 249). The relation `x ∼ y`, that is, `[x] = [y]`, is the least
equivalence relation on the morphisms of `C` such that `a ∼ g(a)` for all `g` in `G`, and such that
`x ∼ x'` and `y ∼ y'` imply `x ∘ y ∼ x' ∘ y'` if these compositions are defined. -/
theorem section_14_2_2_least :
    IsLeast {r : Arrow C → Arrow C → Prop | Equivalence r ∧
        (∀ (g : G) (a : Arrow C), r a (actArrow ρ g a)) ∧
        ∀ {a b c a' b' c' : C} (y : a ⟶ b) (x : b ⟶ c) (y' : a' ⟶ b') (x' : b' ⟶ c'),
          r (Arrow.mk x) (Arrow.mk x') → r (Arrow.mk y) (Arrow.mk y') →
            r (Arrow.mk (y ≫ x)) (Arrow.mk (y' ≫ x'))}
      fun x y => Arrow.mk ((quotientπ ρ).map x.hom) = Arrow.mk ((quotientπ ρ).map y.hom) := by
  refine ⟨⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, fun g a => ?_, ?_⟩, ?_⟩
  · exact quotientπ_map_eq_iff.2 (.smul g a.hom)
  · intro a b c a' b' c' y x y' x' hx hy
    exact quotientπ_map_eq_iff.2 ((quotientπ_map_eq_iff.1 hy).comp (quotientπ_map_eq_iff.1 hx))
  · rintro r ⟨hr, hG, hcomp⟩ x y hxy
    exact (quotientπ_map_eq_iff.1 hxy).le hr hG fun f k f' k' h h' => hcomp f k f' k' h' h

/-- **Section 14.2.2** (p. 249), the structure of `C/G`. The source and the target of `[x]` are the
classes of the source and of the target of `x`, the classes of identities are identities, and
`[x] ∘ [y] = [x ∘ y]`. -/
theorem section_14_2_2_category :
    (∀ x : Arrow C, (Arrow.mk ((quotientπ ρ).map x.hom)).left = QuotientCat.mk ρ x.left ∧
        (Arrow.mk ((quotientπ ρ).map x.hom)).right = QuotientCat.mk ρ x.right) ∧
      (∀ a : C, (quotientπ ρ).map (𝟙 a) = 𝟙 ((quotientπ ρ).obj a)) ∧
        ∀ {a b c : C} (y : a ⟶ b) (x : b ⟶ c),
          (quotientπ ρ).map y ≫ (quotientπ ρ).map x = (quotientπ ρ).map (y ≫ x) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun a => (quotientπ ρ).map_id a,
    fun y x => ((quotientπ ρ).map_comp y x).symm⟩

/-- **Proposition 14.20** (p. 256). The quotient of a finite acyclic category by a group action is a
finite acyclic category. The group can be infinite. -/
theorem proposition_14_20 [IsAcyclicCat C] [Finite C] [Finite (Arrow C)] :
    IsAcyclicCat (QuotientCat ρ) ∧ Finite (QuotientCat ρ) ∧ Finite (Arrow (QuotientCat ρ)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Proposition 14.20** (p. 256), the special case. The quotient of a finite poset by a group
action is a finite acyclic category. -/
theorem proposition_14_20_poset {P : Type u} [PartialOrder P] [Finite P] (φ : G →* (P ≃o P)) :
    IsAcyclicCat (QuotientCat (orderAction φ)) ∧ Finite (QuotientCat (orderAction φ)) ∧
      Finite (Arrow (QuotientCat (orderAction φ))) := by
  have : Finite (Arrow P) :=
    Finite.of_injective (fun f : Arrow P => (f.left, f.right)) fun f f' h =>
      poset_arrow_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact proposition_14_20 _

/-- **Proposition 14.20** (p. 256), without finiteness. The quotient of an acyclic category by a
group action is acyclic if and only if there is no arrow between two different objects of the same
orbit. This is the case for all actions of finite groups. -/
theorem proposition_14_20_iff [IsAcyclicCat C] :
    (IsAcyclicCat (QuotientCat ρ) ↔
      ∀ (g : G) (x : C), Nonempty (x ⟶ (act ρ g).obj x) → (act ρ g).obj x = x) ∧
    (Finite G → IsAcyclicCat (QuotientCat ρ)) :=
  ⟨isAcyclicCat_quotientCat_iff.trans ⟨fun h _ _ ⟨f⟩ => h f, fun h g x f => h g x ⟨f⟩⟩,
    fun _ => inferInstance⟩

/-- **Proposition 14.20** (p. 256), an example for the finiteness. The quotient of the integers, as
a poset, by the group of the translations is not acyclic. -/
theorem proposition_14_20_integers :
    ∃ ρ : Multiplicative ℤ →* End (Cat.of ℤ), ¬ IsAcyclicCat (QuotientCat ρ) :=
  ⟨translationAction, not_isAcyclicCat_quotientCat_translationAction⟩

end CombinatorialAlgebraicTopology
