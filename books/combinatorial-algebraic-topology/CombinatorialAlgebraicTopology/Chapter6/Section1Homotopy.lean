module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.CategoryTheory.Quotient
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Homotopy.AddCircle

/-!
# Chapter 6, Sections 1 and 2: homotopy of maps and homotopy type

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 6.1 and 6.2, pp. 89–91: homotopies,
homotopy equivalences, the homotopy invariance of homology and the homotopy category.

Homotopies are given by `ContinuousMap.Homotopy`, with the time as first coordinate, and homotopy
equivalences by `ContinuousMap.HomotopyEquiv`, written `X ≃ₕ Y`. The homology of a space is singular
homology; for CW complexes it is also stated for cellular homology.
-/

@[expose] public section

open CategoryTheory Metric Set Topology TauCeti
open scoped unitInterval ContinuousMap

universe u v w

namespace CombinatorialAlgebraicTopology

section Homotopy

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Definition 6.1** (p. 89): two continuous maps `f, g : X → Y` are homotopic if and only if
there is a continuous map `F : X × [0, 1] → Y` with `F(-, 0) = f` and `F(-, 1) = g`. -/
theorem definition_6_1 (f g : C(X, Y)) :
    f.Homotopic g ↔ ∃ F : C(X × I, Y), (∀ x, F (x, 0) = f x) ∧ ∀ x, F (x, 1) = g x :=
  ⟨fun ⟨F⟩ => ⟨F.toContinuousMap.comp ContinuousMap.prodSwap, F.apply_zero, F.apply_one⟩,
    fun ⟨F, h₀, h₁⟩ => ⟨⟨F.comp ContinuousMap.prodSwap, h₀, h₁⟩⟩⟩

/-- **Homotopy is an equivalence relation** (p. 89), with the constant homotopy, the reverse
homotopy `G(x, t) = F(x, 1 - t)` and the concatenation `H` of two homotopies, which is `F(x, 2t)`
for `t ≤ 1/2` and `G(x, 2t - 1)` otherwise. The equivalence classes are the homotopy classes of
maps. -/
theorem section_6_1_equivalence :
    Equivalence (ContinuousMap.Homotopic (X := X) (Y := Y)) ∧
    (∀ (f : C(X, Y)) t x, ContinuousMap.Homotopy.refl f (t, x) = f x) ∧
    (∀ {f g : C(X, Y)} (F : f.Homotopy g) t x, F.symm (t, x) = F (unitInterval.symm t, x)) ∧
    ∀ {f g h : C(X, Y)} (F : f.Homotopy g) (G : g.Homotopy h) (t : I) x,
      (F.trans G) (t, x) = if (t : ℝ) ≤ 1 / 2 then F (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)), x)
        else G (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), x) := by
  refine ⟨ContinuousMap.Homotopic.equivalence, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro f g h F G t x
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with ht
  · exact congrArg (fun s => F (s, x)) (Set.projIcc_of_mem _ _).symm
  · exact congrArg (fun s => G (s, x)) (Set.projIcc_of_mem _ _).symm

/-- **Proposition 6.3** (p. 90) with (6.1): the composite of homotopy classes of maps is well
defined: if `f` and `f'` are homotopic and `g` and `g'` are homotopic, then `g ∘ f` and `g' ∘ f'`
are homotopic. -/
theorem proposition_6_3 {Z : Type w} [TopologicalSpace Z] {f f' : C(X, Y)} {g g' : C(Y, Z)}
    (hf : f.Homotopic f') (hg : g.Homotopic g') : (g.comp f).Homotopic (g'.comp f') :=
  hg.comp hf

/-- **Definition 6.5** (p. 90): two spaces `X` and `Y` are homotopy equivalent if and only if there
are continuous maps `φ : X → Y` and `ψ : Y → X` such that `φ ∘ ψ` is homotopic to the identity of
`Y` and `ψ ∘ φ` is homotopic to the identity of `X`. -/
theorem definition_6_5 :
    Nonempty (X ≃ₕ Y) ↔ ∃ (φ : C(X, Y)) (ψ : C(Y, X)),
      (φ.comp ψ).Homotopic (ContinuousMap.id Y) ∧ (ψ.comp φ).Homotopic (ContinuousMap.id X) :=
  ⟨fun ⟨e⟩ => ⟨e.toFun, e.invFun, e.right_inv, e.left_inv⟩,
    fun ⟨φ, ψ, h, h'⟩ => ⟨⟨φ, ψ, h', h⟩⟩⟩

end Homotopy

/-! ### Examples of homotopic maps -/

/-- **Example 6.2 (1)** (p. 89): every continuous map `f : S¹ → S²` is homotopic to every constant
map from `S¹` to `S²`. -/
theorem example_6_2_1 (f : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    f.Homotopic (ContinuousMap.const Circle y) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨y', hy'⟩ := ContinuousMap.nullhomotopic_addCircle_of_simplyConnectedSpace
    (f.comp (AddCircle.homeomorphCircle' : C(AddCircle (2 * Real.pi), Circle)))
  have h := hy'.comp (ContinuousMap.Homotopic.refl
    (AddCircle.homeomorphCircle'.symm : C(Circle, AddCircle (2 * Real.pi))))
  have h₁ : (f.comp (AddCircle.homeomorphCircle' : C(AddCircle (2 * Real.pi), Circle))).comp
      (AddCircle.homeomorphCircle'.symm : C(Circle, AddCircle (2 * Real.pi))) = f :=
    ContinuousMap.ext fun x => congrArg f (AddCircle.homeomorphCircle'.apply_symm_apply x)
  rw [h₁] at h
  have h₂ : (ContinuousMap.const Circle y').Homotopic (ContinuousMap.const Circle y) :=
    ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y' y)
  exact h.trans h₂

/-- The parametrization of the circle by the angles in `[0, 2π]` is a quotient map, also after
taking the product with `[0, 1]`. -/
private theorem isQuotientMap_exp :
    IsQuotientMap (⟨fun p => (p.1, Circle.exp p.2), by fun_prop⟩ :
      C(I × Icc 0 (2 * Real.pi), I × Circle)) := by
  have hc : Continuous fun p : I × Icc 0 (2 * Real.pi) => (p.1, Circle.exp p.2) := by fun_prop
  refine hc.isClosedMap.isQuotientMap hc fun ⟨t, z⟩ => ?_
  have hz := (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) ≃ₜ Circle).surjective z
  obtain ⟨a, rfl⟩ := hz
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) (0 + 2 * Real.pi), (x : AddCircle (2 * Real.pi)) = a := by
    exact (Set.ext_iff.1 (AddCircle.coe_image_Ico_eq (2 * Real.pi) 0) a).2 (mem_univ a)
  exact ⟨(t, ⟨x, hx.1, by linarith [hx.2]⟩), rfl⟩

/-- Two angles in `[0, 2π]` of the same point of the circle are equal or the two ends. -/
private theorem exp_eq_exp_cases {φ ψ : ℝ} (hφ : φ ∈ Icc 0 (2 * Real.pi))
    (hψ : ψ ∈ Icc 0 (2 * Real.pi)) (h : Circle.exp φ = Circle.exp ψ) :
    φ = ψ ∨ (φ = 0 ∧ ψ = 2 * Real.pi) ∨ (φ = 2 * Real.pi ∧ ψ = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.two_pi_pos
  have h₁ : (m : ℝ) < 2 := by
    by_contra hc
    nlinarith [hφ.1, hφ.2, hψ.1, hψ.2]
  have h₂ : (-2 : ℝ) < m := by
    by_contra hc
    nlinarith [hφ.1, hφ.2, hψ.1, hψ.2]
  have h₁' : m < 2 := by exact_mod_cast h₁
  have h₂' : -2 < m := by exact_mod_cast h₂
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · right; left
    push_cast at hm
    constructor <;> linarith [hφ.1, hφ.2, hψ.1, hψ.2]
  · left
    push_cast at hm
    linarith
  · right; right
    push_cast at hm
    constructor <;> linarith [hφ.1, hφ.2, hψ.1, hψ.2]

/-- A family of maps on `[0, 2π]` with equal values at the ends is a family of maps on the circle.
-/
private theorem exists_circle_lift {Z : Type u} [TopologicalSpace Z]
    (F : C(I × Icc 0 (2 * Real.pi), Z))
    (h : ∀ (t : I) (h₀ h₁), F (t, ⟨0, h₀⟩) = F (t, ⟨2 * Real.pi, h₁⟩)) :
    ∃ G : C(I × Circle, Z), ∀ (t : I) (φ : ℝ) (hφ : φ ∈ Icc 0 (2 * Real.pi)),
      G (t, Circle.exp φ) = F (t, ⟨φ, hφ⟩) := by
  have key : Function.FactorsThrough F (⟨fun p => (p.1, Circle.exp p.2), by fun_prop⟩ :
      C(I × Icc 0 (2 * Real.pi), I × Circle)) := by
    rintro ⟨t, φ, hφ⟩ ⟨t', ψ, hψ⟩ h'
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    change t = t' at h₁
    change Circle.exp φ = Circle.exp ψ at h₂
    subst h₁
    obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := exp_eq_exp_cases hφ hψ h₂
    · rfl
    · exact h t _ _
    · exact (h t _ _).symm
  exact ⟨isQuotientMap_exp.lift F key, fun t φ hφ =>
    DFunLike.congr_fun (isQuotientMap_exp.lift_comp F key) (t, (⟨φ, hφ⟩ : Icc 0 (2 * Real.pi)))⟩

/-- The family of maps from `[0, 2π]` to the torus that connects the diagonal to the map that
traverses the two factors one after the other. -/
private noncomputable def torusFamily : C(I × Icc 0 (2 * Real.pi), Circle × Circle) where
  toFun p := (Circle.exp ((1 - p.1) * p.2 + p.1 * min (2 * (p.2 : ℝ)) (2 * Real.pi)),
    Circle.exp ((1 - p.1) * p.2 + p.1 * max 0 (2 * (p.2 : ℝ) - 2 * Real.pi)))
  continuous_toFun := by fun_prop

private theorem torusFamily_apply (t : I) (φ : ℝ) (hφ : φ ∈ Icc 0 (2 * Real.pi)) :
    torusFamily (t, ⟨φ, hφ⟩) =
      (Circle.exp ((1 - t) * φ + t * min (2 * φ) (2 * Real.pi)),
        Circle.exp ((1 - t) * φ + t * max 0 (2 * φ - 2 * Real.pi))) := rfl

private theorem torusFamily_ends (t : I) (h₀ h₁) :
    torusFamily (t, ⟨0, h₀⟩) = torusFamily (t, ⟨2 * Real.pi, h₁⟩) := by
  have hπ := Real.pi_pos
  rw [torusFamily_apply, torusFamily_apply, min_eq_left (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith), max_eq_right (by linarith),
    show (1 - (t : ℝ)) * 0 + t * (2 * 0) = 0 by ring, show (1 - (t : ℝ)) * 0 + t * 0 = 0 by ring,
    show (1 - (t : ℝ)) * (2 * Real.pi) + t * (2 * Real.pi) = 2 * Real.pi by ring,
    show (1 - (t : ℝ)) * (2 * Real.pi) + t * (2 * (2 * Real.pi) - 2 * Real.pi) = 2 * Real.pi by
      ring,
    Circle.exp_zero, Circle.exp_two_pi]

/-- **Example 6.2 (2)** (pp. 89–90): the diagonal map `x ↦ (x, x)` from `S¹` to the torus `S¹ × S¹`
is homotopic to the map `g` that traverses the factor circles one after the other: `g(e^{iφ})` is
`(e^{2iφ}, 1)` for `0 ≤ φ ≤ π` and `(1, e^{(2φ - 2π)i})` for `π ≤ φ ≤ 2π`. -/
theorem example_6_2_2 :
    ∃ g : C(Circle, Circle × Circle),
      (∀ φ ∈ Icc 0 Real.pi, g (Circle.exp φ) = (Circle.exp (2 * φ), 1)) ∧
      (∀ φ ∈ Icc Real.pi (2 * Real.pi),
        g (Circle.exp φ) = (1, Circle.exp (2 * φ - 2 * Real.pi))) ∧
      ((ContinuousMap.id Circle).prodMk (ContinuousMap.id Circle)).Homotopic g := by
  have hπ := Real.pi_pos
  obtain ⟨G, hG⟩ := exists_circle_lift torusFamily torusFamily_ends
  refine ⟨G.comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)),
    fun φ hφ => ?_, fun φ hφ => ?_, ⟨⟨G, fun z => ?_, fun _ => rfl⟩⟩⟩
  · refine (hG 1 φ ⟨hφ.1, by linarith [hφ.2]⟩).trans ?_
    rw [torusFamily_apply, min_eq_left (by linarith [hφ.2]), max_eq_left (by linarith [hφ.2]),
      Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_mul, zero_add, Circle.exp_zero]
  · refine (hG 1 φ ⟨by linarith [hφ.1], hφ.2⟩).trans ?_
    rw [torusFamily_apply, min_eq_right (by linarith [hφ.1]), max_eq_right (by linarith [hφ.1]),
      Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_mul, zero_add,
      Circle.exp_two_pi]
  · obtain ⟨⟨t, φ, hφ⟩, h⟩ := isQuotientMap_exp.surjective (0, z)
    obtain ⟨_, h₂⟩ := Prod.ext_iff.1 h
    change Circle.exp φ = z at h₂
    subst h₂
    refine (hG 0 φ hφ).trans ?_
    rw [torusFamily_apply, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, zero_mul, add_zero]
    rfl

/-! ### Homotopy invariance of homology -/

section Homology

/-- **Theorem 6.4** (p. 90): homotopic maps induce the same map on homology. The statement holds for
all spaces and continuous maps and for singular homology with coefficients in a ring. -/
theorem theorem_6_4 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (R : Type u) [Ring R]
    (n : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    ContinuousMap.singularHomologyMap R n f = ContinuousMap.singularHomologyMap R n g :=
  ContinuousMap.singularHomologyMap_eq_of_homotopic R n h

open HomologicalComplex in
/-- **Theorem 6.4** (p. 90) for CW complexes `X` and `Y`, homotopic cellular maps and cellular
homology: the maps that the two maps induce on the cellular chain complexes agree on homology. -/
theorem theorem_6_4_cellular {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [T2Space Y] (C : Set X) [Topology.CWComplex C] (D : Set Y) [Topology.CWComplex D]
    (R : Type u) [Ring R] {f g : TopCat.of C ⟶ TopCat.of D} (hf : IsCellular C D f)
    (hg : IsCellular C D g) (h : f.hom.Homotopic g.hom) (n : ℕ) :
    homologyMap (cellularChainComplexMap C D hf (ModuleCat.of R R)) n =
      homologyMap (cellularChainComplexMap C D hg (ModuleCat.of R R)) n := by
  rw [← cancel_mono (cellularSingularHomologyIsoOfCWComplex D (ModuleCat.of R R) n).hom,
    cellularSingularHomologyIsoOfCWComplex_hom_naturality,
    cellularSingularHomologyIsoOfCWComplex_hom_naturality]
  refine congrArg ((cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) n).hom ≫ ·) ?_
  exact ModuleCat.hom_ext (ContinuousMap.singularHomologyMap_eq_of_homotopic R n h)

/-- **Theorem 6.6** (p. 90): homology groups are homotopy invariants: if `φ : X → Y` and `ψ : Y → X`
are maps as in Definition 6.5, then the maps `φ_*` and `ψ_*` on homology are inverse to each
other. -/
theorem theorem_6_6 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y)
    (R : Type u) [Ring R] (n : ℕ) :
    ∃ e' : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of X) ≃ₗ[R]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of Y),
      (∀ x, e' x = ContinuousMap.singularHomologyMap R n e.toFun x) ∧
        ∀ y, e'.symm y = ContinuousMap.singularHomologyMap R n e.invFun y :=
  ⟨(e.singularHomologyIso (ModuleCat.of R R) n).toLinearEquiv,
    fun x => congrArg (fun f => f.hom x) (e.singularHomologyIso_hom (ModuleCat.of R R) n),
    fun y => congrArg (fun f => f.hom y) (e.singularHomologyIso_inv (ModuleCat.of R R) n)⟩

end Homology

/-! ### The homotopy category -/

/-- The relation of homotopy on the morphisms of the category **Top**. -/
def homotopyRel : HomRel TopCat.{u} := fun _ _ f g => f.hom.Homotopic g.hom

/-- The homotopy category **HTop**: its objects are the topological spaces and its morphisms are the
homotopy classes of continuous maps. -/
abbrev HTop : Type (u + 1) := CategoryTheory.Quotient homotopyRel.{u}

/-- **Homotopy equivalence is an equivalence relation, and the category HTop** (p. 91). The passage
to homotopy classes is a functor from **Top** to **HTop** that is bijective on objects and
surjective on morphisms, two maps have the same class if and only if they are homotopic, and two
spaces are isomorphic in **HTop** if and only if they are homotopy equivalent. The equivalence
classes are the homotopy types. -/
theorem section_6_2_homotopy_category :
    Equivalence (fun X Y : TopCat.{u} => Nonempty (X ≃ₕ Y)) ∧
    Function.Bijective (Quotient.functor homotopyRel.{u}).obj ∧
    (Quotient.functor homotopyRel.{u}).Full ∧
    (∀ {X Y : TopCat.{u}} (f g : X ⟶ Y), (Quotient.functor homotopyRel).map f =
      (Quotient.functor homotopyRel).map g ↔ f.hom.Homotopic g.hom) ∧
    ∀ X Y : TopCat.{u}, Nonempty ((Quotient.functor homotopyRel).obj X ≅
      (Quotient.functor homotopyRel).obj Y) ↔ Nonempty (X ≃ₕ Y) := by
  have : Congruence homotopyRel.{u} :=
    { equivalence := fun {_ _} => ⟨fun f => .refl f.hom, fun h => .symm h, fun h h' => .trans h h'⟩
      comp_left := fun f _ _ h => h.comp (ContinuousMap.Homotopic.refl f.hom)
      comp_right := fun g h => (ContinuousMap.Homotopic.refl g.hom).comp h }
  have hmap : ∀ {X Y : TopCat.{u}} (f g : X ⟶ Y), (Quotient.functor homotopyRel).map f =
      (Quotient.functor homotopyRel).map g ↔ f.hom.Homotopic g.hom := fun f g =>
    Quotient.functor_map_eq_iff homotopyRel f g
  refine ⟨⟨fun X => ⟨.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩,
    ⟨fun X Y h => congrArg Quotient.as h, fun X => ⟨X.as, rfl⟩⟩, inferInstance, hmap,
    fun X Y => ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ⟨?_⟩⟩⟩
  · obtain ⟨f, hf⟩ := (Quotient.functor homotopyRel).map_surjective e.hom
    obtain ⟨g, hg⟩ := (Quotient.functor homotopyRel).map_surjective e.inv
    refine ⟨⟨f.hom, g.hom, (hmap (f ≫ g) (𝟙 X)).1 ?_, (hmap (g ≫ f) (𝟙 Y)).1 ?_⟩⟩
    · rw [Functor.map_comp, hf, hg, e.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [Functor.map_comp, hf, hg, e.inv_hom_id, CategoryTheory.Functor.map_id]
  · exact ⟨(Quotient.functor homotopyRel).map (TopCat.ofHom e.toFun),
      (Quotient.functor homotopyRel).map (TopCat.ofHom e.invFun),
      ((Functor.map_comp ..).symm.trans ((hmap (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
        (𝟙 X)).2 e.left_inv)).trans (CategoryTheory.Functor.map_id ..),
      ((Functor.map_comp ..).symm.trans ((hmap (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
        (𝟙 Y)).2 e.right_inv)).trans (CategoryTheory.Functor.map_id ..)⟩

end CombinatorialAlgebraicTopology
