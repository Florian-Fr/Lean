module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import TopComb.Algebra.AdditiveFunctorAbelian
public import TopComb.EquivariantHomotopy.InductionCategoryLie.UniversalGreenFunctor

/-!
# Mackey functors with values in an abelian category

Let `G` be a compact Lie group with the induction category `Ω(G)` (`TopComb.RetractSpans G`), and
let `𝒜` be a preadditive category, for example an abelian category.

* `TopComb.OrbitMackeyFunctorIn G 𝒜`: the category of Mackey functors for `G` with values in `𝒜`,
  the contravariant additive functors from `Ω(G)` to `𝒜`. For the category `𝒜` of modules over a
  commutative ring `R` it is `TopComb.OrbitMackeyFunctor G R`.
* `OrbitMackeyFunctorIn.pull`, `OrbitMackeyFunctorIn.push`: the morphisms `f^*` and `f_*` of a
  `G`-map `f`; `OrbitMackeyFunctorIn.contravariant` and `OrbitMackeyFunctorIn.covariant` are the
  functors `M^*` and `M_*` on the homotopy category of the orbit category. The value of the morphism
  of a diagram `G/H ← G/L → G/K` with the maps `α` and `β` is `α_* β^*`
  (`OrbitMackeyFunctorIn.act_span`). A family of morphisms which commutes with all `f^*` and `f_*`
  is a morphism of Mackey functors (`OrbitMackeyFunctorIn.homOfPullPush`).
* `OrbitMackeyFunctorIn.classAct`: the homomorphism of rings `U(G; G/H) → End(M(G/H))`,
  `x ↦ M(δ(x))`, with the relations IV.(8.9) for `f^*` and `f_*`.
* `OrbitMackeyFunctorIn.mapTarget`: the change of the target category along an additive functor.
  `OrbitMackeyFunctorIn.homFrom R A M`, for an `R`-linear category `𝒜` and an object `A`, is the
  Mackey functor of `R`-modules with the values `Hom(A, M(G/H))`.
* `OrbitMackeyFunctorIn.oppositeEquivalence`: by the duality of `Ω(G)`, the Mackey functors with
  values in `𝒜ᵒᵖ` are the opposite category of the Mackey functors with values in `𝒜`; the duality
  interchanges `f^*` and `f_*`.
* For an abelian category `𝒜` the category of Mackey functors is abelian, and a sequence of Mackey
  functors is exact if and only if its values at all orbits `G/H` are exact
  (`OrbitMackeyFunctorIn.exact_iff`).

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV §8, pp. 274–277.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe v u v' u' w

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
variable (𝒜 : Type u) [Category.{v} 𝒜] [Preadditive 𝒜]

/-- **Mackey functors with values in the category** `𝒜` for the compact Lie group `G`: contravariant
additive functors from the induction category `Ω(G)` to `𝒜` (tom Dieck, *Transformation Groups*, IV,
p. 274, for an abelian category `𝒜`). The morphisms are the natural transformations. -/
abbrev OrbitMackeyFunctorIn := (RetractSpans G)ᵒᵖ ⥤+ 𝒜

variable {G 𝒜}

namespace OrbitMackeyFunctorIn

open RetractSpans

variable (M : OrbitMackeyFunctorIn G 𝒜)

/-- The value `M(G/H)`, an object of `𝒜`. -/
abbrev value (H : RetractSpans G) : 𝒜 := M.obj.obj (op H)

/-- The morphism `M(f) : M(G/K) ⟶ M(G/H)` of a morphism `f : G/H → G/K` of `Ω(G)`. -/
def act {H K : RetractSpans G} (f : H ⟶ K) : M.value K ⟶ M.value H := M.obj.map f.op

/-- `M(id) = id`. -/
@[simp]
theorem act_id (H : RetractSpans G) : M.act (𝟙 H) = 𝟙 (M.value H) := M.obj.map_id (op H)

/-- `M` reverses the composition: `M(f ≫ g)` is `M(g)` followed by `M(f)`. -/
theorem act_comp {H K J : RetractSpans G} (f : H ⟶ K) (g : K ⟶ J) :
    M.act (f ≫ g) = M.act g ≫ M.act f := M.obj.map_comp g.op f.op

/-- **`M` is additive on morphisms**: the homomorphism of groups
`Hom(G/H, G/K) → Hom(M(G/K), M(G/H))`. -/
def actHom (H K : RetractSpans G) : (H ⟶ K) →+ (M.value K ⟶ M.value H) :=
  AddMonoidHom.mk' M.act fun f f' ↦ by
    have : M.obj.Additive := M.property
    exact M.obj.map_add (f := f.op) (g := f'.op)

/-- The homomorphism of groups is given by the action on morphisms. -/
theorem actHom_apply {H K : RetractSpans G} (f : H ⟶ K) : M.actHom H K f = M.act f := rfl

/-- `M(f + f') = M(f) + M(f')`. -/
theorem act_add {H K : RetractSpans G} (f f' : H ⟶ K) : M.act (f + f') = M.act f + M.act f' :=
  map_add (M.actHom H K) f f'

/-- `M(0) = 0`. -/
@[simp]
theorem act_zero (H K : RetractSpans G) : M.act (0 : H ⟶ K) = 0 := map_zero (M.actHom H K)

/-- `M(-f) = -M(f)`. -/
theorem act_neg {H K : RetractSpans G} (f : H ⟶ K) : M.act (-f) = -M.act f :=
  map_neg (M.actHom H K) f

/-- The morphism `t : M(G/H) ⟶ N(G/H)` of a natural transformation of Mackey functors. -/
abbrev app {M N : OrbitMackeyFunctorIn G 𝒜} (t : M ⟶ N) (H : RetractSpans G) :
    M.value H ⟶ N.value H := t.hom.app (op H)

/-- Natural transformations of Mackey functors commute with the morphisms `M(f)`. -/
@[reassoc]
theorem act_app {M N : OrbitMackeyFunctorIn G 𝒜} (t : M ⟶ N) {H K : RetractSpans G} (f : H ⟶ K) :
    M.act f ≫ app t H = app t K ≫ N.act f := t.hom.naturality f.op

/-! ### The two functors on the homotopy category of the orbit category -/

/-- **The morphism** `f^* = M^*(f) : M(G/K) ⟶ M(G/H)` of a `G`-map `f : G/H → G/K`, given by the
ordinary morphism of `f`. -/
def pull {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) : M.value K ⟶ M.value H :=
  M.act (ordinary f)

/-- **The morphism** `f_* = M_*(f) : M(G/H) ⟶ M(G/K)` of a `G`-map `f : G/H → G/K`, given by the
transfer morphism `f^!`. -/
def push {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) : M.value H ⟶ M.value K :=
  M.act (transfer f)

/-- **The contravariant functor** `M^*` on the homotopy category of the orbit category, the
composition of `M` with the functor of the ordinary morphisms (tom Dieck, *Transformation Groups*,
IV, p. 274). -/
def contravariant : (HomotopyOrbitCat G)ᵒᵖ ⥤ 𝒜 :=
  (HomotopyOrbitCat.ordinaryFunctor G).op ⋙ M.obj

/-- **The covariant functor** `M_*` on the homotopy category of the orbit category, the composition
of `M` with the functor of the transfer morphisms (tom Dieck, *Transformation Groups*, IV,
p. 275). -/
def covariant : HomotopyOrbitCat G ⥤ 𝒜 :=
  (HomotopyOrbitCat.transferFunctor G).rightOp ⋙ M.obj

/-- The functor `M^*` maps the homotopy class of `f` to `f^*`. -/
theorem contravariant_map {H K : OrbitCat G} (f : H ⟶ K) :
    M.contravariant.map (HomotopyOrbitCat.homMk f).op = M.pull (OrbitCat.toGMap f) :=
  congrArg M.act (HomotopyOrbitCat.ordinaryFunctor_map f)

/-- The functor `M_*` maps the homotopy class of `f` to `f_*`. -/
theorem covariant_map {H K : OrbitCat G} (f : H ⟶ K) :
    M.covariant.map (HomotopyOrbitCat.homMk f) = M.push (OrbitCat.toGMap f) :=
  congrArg M.act (HomotopyOrbitCat.transferFunctor_map f)

/-- `id^* = id`. -/
@[simp]
theorem pull_id (H : RetractSpans G) : M.pull (𝟙 H.orbit) = 𝟙 (M.value H) := by
  rw [pull, ordinary_id, act_id]

/-- `id_* = id`. -/
@[simp]
theorem push_id (H : RetractSpans G) : M.push (𝟙 H.orbit) = 𝟙 (M.value H) := by
  rw [push, transfer_id, act_id]

/-- `(g f)^* = f^* g^*`: first `g^*`, then `f^*`. -/
theorem pull_comp {H K J : RetractSpans G} (f : H.orbit ⟶ K.orbit) (g : K.orbit ⟶ J.orbit) :
    M.pull (f ≫ g) = M.pull g ≫ M.pull f := by
  rw [pull, ordinary_comp, act_comp]; rfl

/-- `(g f)_* = g_* f_*`: first `f_*`, then `g_*`. -/
theorem push_comp {H K J : RetractSpans G} (f : H.orbit ⟶ K.orbit) (g : K.orbit ⟶ J.orbit) :
    M.push (f ≫ g) = M.push f ≫ M.push g := by
  rw [push, transfer_comp, act_comp]; rfl

/-- `G`-homotopic maps have the same morphism `f^*`. -/
theorem pull_congr {H K : RetractSpans G} {f f' : H.orbit ⟶ K.orbit}
    (h : GSpaceCat.GHomotopic f f') : M.pull f = M.pull f' :=
  congrArg M.act (ordinary_congr h.symm)

/-- `G`-homotopic maps have the same morphism `f_*`. -/
theorem push_congr {H K : RetractSpans G} {f f' : H.orbit ⟶ K.orbit}
    (h : GSpaceCat.GHomotopic f f') : M.push f = M.push f' :=
  congrArg M.act (transfer_congr h.symm)

/-- **The values of `M` on the basic morphisms**: the diagram `G/H ← G/L → G/K` with the maps `α`
and `β` has the value `α_* β^*`, first `β^*` and then `α_*`. -/
theorem act_span {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit) :
    M.act (span α β) = M.pull β ≫ M.push α := by
  rw [span_eq_transfer_comp_ordinary, act_comp]
  rfl

/-- Natural transformations of Mackey functors commute with the morphisms `f^*`. -/
theorem pull_app {M N : OrbitMackeyFunctorIn G 𝒜} (t : M ⟶ N) {H K : RetractSpans G}
    (f : H.orbit ⟶ K.orbit) : M.pull f ≫ app t H = app t K ≫ N.pull f := act_app t _

/-- Natural transformations of Mackey functors commute with the morphisms `f_*`. -/
theorem push_app {M N : OrbitMackeyFunctorIn G 𝒜} (t : M ⟶ N) {H K : RetractSpans G}
    (f : H.orbit ⟶ K.orbit) : M.push f ≫ app t K = app t H ≫ N.push f := act_app t _

/-- A family of morphisms `M(G/H) ⟶ N(G/H)` which commutes with the morphisms `f^*` and `f_*` of all
`G`-maps `f` commutes with the morphisms of `Ω(G)`. -/
theorem act_comp_of_pull_push {M N : OrbitMackeyFunctorIn G 𝒜}
    (t : ∀ H : RetractSpans G, M.value H ⟶ N.value H)
    (pull : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit), M.pull f ≫ t H = t K ≫ N.pull f)
    (push : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit), M.push f ≫ t K = t H ≫ N.push f)
    {H K : RetractSpans G} (a : H ⟶ K) : M.act a ≫ t H = t K ≫ N.act a := by
  refine hom_induction (P := fun a ↦ M.act a ≫ t H = t K ≫ N.act a) a (fun L α β ↦ ?_) ?_
    (fun a b ha hb ↦ ?_) fun a ha ↦ ?_
  · rw [act_span, act_span, Category.assoc, push, ← Category.assoc, pull, Category.assoc]
  · rw [act_zero, act_zero, Limits.zero_comp, Limits.comp_zero]
  · rw [act_add, act_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  · rw [act_neg, act_neg, Preadditive.neg_comp, Preadditive.comp_neg, ha]

/-- **The morphisms of Mackey functors** are the families of morphisms `M(G/H) ⟶ N(G/H)` which
commute with the morphisms `f^*` and `f_*` of all `G`-maps `f`. -/
def homOfPullPush {M N : OrbitMackeyFunctorIn G 𝒜}
    (t : ∀ H : RetractSpans G, M.value H ⟶ N.value H)
    (pull : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit), M.pull f ≫ t H = t K ≫ N.pull f)
    (push : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit), M.push f ≫ t K = t H ≫ N.push f) :
    M ⟶ N :=
  ObjectProperty.homMk { app := fun H ↦ t H.unop
                         naturality := fun _ _ a ↦ act_comp_of_pull_push t pull push a.unop }

/-- The components of the morphism of a family of morphisms are the given morphisms. -/
@[simp]
theorem app_homOfPullPush {M N : OrbitMackeyFunctorIn G 𝒜}
    (t : ∀ H : RetractSpans G, M.value H ⟶ N.value H)
    (pull : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit), M.pull f ≫ t H = t K ≫ N.pull f)
    (push : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit), M.push f ≫ t K = t H ≫ N.push f)
    (H : RetractSpans G) : app (homOfPullPush t pull push) H = t H := rfl

/-! ### The action of the rings `U(G; G/H)` -/

/-- **The action** of the ring `U(G; G/H)` on `M(G/H)`: the homomorphism of rings
`U(G; G/H) → End(M(G/H))`, `x ↦ M(δ(x))` (tom Dieck, *Transformation Groups*,
Proposition IV.(8.12), p. 277). In the ring `End(A)` the product `u * v` is first `v` and then `u`.
-/
def classAct (H : RetractSpans G) : OrbitClasses H →+* End (M.value H) where
  toFun x := .of (M.act (delta H x))
  map_one' := by rw [delta_one, act_id]; rfl
  map_mul' x y := by rw [delta_mul, act_comp]; rfl
  map_zero' := by rw [map_zero, act_zero]; rfl
  map_add' x y := by rw [map_add, act_add]; rfl

/-- The element `x` acts by `M(δ(x))`. -/
theorem classAct_asHom {H : RetractSpans G} (x : OrbitClasses H) :
    (M.classAct H x).asHom = M.act (delta H x) := rfl

/-- On the generators, `α_*(1)` acts by `α_* α^*`. -/
theorem classAct_transfer_one {L H : RetractSpans G} (α : L.orbit ⟶ H.orbit) :
    (M.classAct H (orbitAct (transfer α) 1)).asHom = M.pull α ≫ M.push α := by
  rw [classAct_asHom, delta_transfer_one, act_span]

/-- `f^*(x · m) = f^*(x) · f^*(m)`, as an equality of morphisms `M(G/K) ⟶ M(G/H)`. -/
theorem classAct_comp_pull {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : OrbitClasses K) :
    (M.classAct K x).asHom ≫ M.pull f =
      M.pull f ≫ (M.classAct H (orbitAct (ordinary f) x)).asHom := by
  simp only [classAct_asHom, pull, ← act_comp, ordinary_comp_delta]

/-- `x · f_*(m) = f_*(f^*(x) · m)`, as an equality of morphisms `M(G/H) ⟶ M(G/K)`. -/
theorem push_comp_classAct {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : OrbitClasses K) :
    M.push f ≫ (M.classAct K x).asHom =
      (M.classAct H (orbitAct (ordinary f) x)).asHom ≫ M.push f := by
  simp only [classAct_asHom, push, ← act_comp, delta_comp_transfer]

/-- `f_*(x) · m = f_*(x · f^*(m))`, as an equality of endomorphisms of `M(G/K)`. -/
theorem classAct_transfer {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : OrbitClasses H) :
    (M.classAct K (orbitAct (transfer f) x)).asHom =
      M.pull f ≫ (M.classAct H x).asHom ≫ M.push f := by
  simp only [classAct_asHom, push, pull, ← act_comp, delta_map, Category.assoc]

/-- Natural transformations of Mackey functors commute with the action of the rings `U(G; G/H)`. -/
theorem classAct_app {M N : OrbitMackeyFunctorIn G 𝒜} (t : M ⟶ N) {H : RetractSpans G}
    (x : OrbitClasses H) :
    (M.classAct H x).asHom ≫ app t H = app t H ≫ (N.classAct H x).asHom := act_app t _

/-! ### The change of the target category -/

section Target

variable {ℬ : Type u'} [Category.{v'} ℬ] [Preadditive ℬ]

/-- **The change of the target category** along an additive functor `F : 𝒜 ⥤ ℬ`: the functor
`M ↦ F ∘ M` from the Mackey functors with values in `𝒜` to those with values in `ℬ`. -/
def mapTarget (F : 𝒜 ⥤ ℬ) [F.Additive] : OrbitMackeyFunctorIn G 𝒜 ⥤ OrbitMackeyFunctorIn G ℬ :=
  ObjectProperty.lift _ (AdditiveFunctor.forget _ _ ⋙ (Functor.whiskeringRight _ _ _).obj F)
    fun M ↦ (inferInstance : (M.obj ⋙ F).Additive)

/-- The morphisms of `F ∘ M` are the morphisms `F(M(f))`. -/
theorem mapTarget_act (F : 𝒜 ⥤ ℬ) [F.Additive] {H K : RetractSpans G} (f : H ⟶ K) :
    ((mapTarget F).obj M).act f = F.map (M.act f) := rfl

/-- The action of `U(G; G/H)` on `F(M(G/H))` is the image of the action on `M(G/H)`. -/
theorem mapTarget_classAct (F : 𝒜 ⥤ ℬ) [F.Additive] {H : RetractSpans G} (x : OrbitClasses H) :
    ((mapTarget F).obj M).classAct H x = F.mapEnd (M.value H) (M.classAct H x) := rfl

variable (R : Type w) [CommRing R] [Linear R 𝒜]

/-- **The Mackey functor of `R`-modules** with the values `Hom(A, M(G/H))`, for an object `A` of an
`R`-linear category `𝒜` and a Mackey functor `M` with values in `𝒜`. -/
def homFrom (A : 𝒜) : OrbitMackeyFunctor.{v} G R :=
  (mapTarget ((linearCoyoneda R 𝒜).obj (op A))).obj M

/-- The homomorphisms of `Hom(A, M(-))` are the compositions with the morphisms of `M`. -/
theorem homFrom_act (A : 𝒜) {H K : RetractSpans G} (f : H ⟶ K) (m : A ⟶ M.value K) :
    (M.homFrom R A).act f m = m ≫ M.act f := rfl

/-- The ring `U(G; G/H)` acts on `Hom(A, M(G/H))` by the composition with its action on
`M(G/H)`. -/
theorem homFrom_classAct (A : 𝒜) {H : RetractSpans G} (x : OrbitClasses H) (m : A ⟶ M.value H) :
    (M.homFrom R A).classAct H x m = m ≫ (M.classAct H x).asHom := rfl

end Target

/-! ### Duality -/

section Duality

/-- **The dual Mackey functor**: by the duality of `Ω(G)`, which interchanges the ordinary morphism
and the transfer morphism of a `G`-map, a Mackey functor `M` with values in `𝒜` is a Mackey functor
with values in the opposite category `𝒜ᵒᵖ`, with the same objects `M(G/H)`. -/
def opposite : OrbitMackeyFunctorIn G 𝒜ᵒᵖ :=
  let F : (RetractSpans G)ᵒᵖ ⥤ 𝒜ᵒᵖ :=
    { obj := fun H ↦ op (M.value H.unop)
      map := fun f ↦ (M.act (dual f.unop)).op
      map_id := fun H ↦ congrArg Quiver.Hom.op (by
        rw [unop_id, dual_id, act_id])
      map_comp := fun f g ↦ congrArg Quiver.Hom.op (by
        rw [unop_comp, dual_comp, act_comp]; rfl) }
  have : F.Additive := ⟨fun {_ _ f g} ↦ congrArg Quiver.Hom.op (by
    rw [unop_add, dual_add, act_add]; rfl)⟩
  AdditiveFunctor.of F

/-- The values of the dual Mackey functor on morphisms. -/
theorem opposite_act {H K : RetractSpans G} (f : H ⟶ K) :
    M.opposite.act f = (M.act (dual f)).op := rfl

/-- The morphism `f^*` of the dual Mackey functor is the morphism `f_*` of `M`. -/
theorem opposite_pull {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) :
    M.opposite.pull f = (M.push f).op :=
  congrArg (fun a ↦ (M.act a).op) (dual_ordinary f)

/-- The morphism `f_*` of the dual Mackey functor is the morphism `f^*` of `M`. -/
theorem opposite_push {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) :
    M.opposite.push f = (M.pull f).op :=
  congrArg (fun a ↦ (M.act a).op) (dual_transfer f)

/-- The ring `U(G; G/H)` acts on the values of the dual Mackey functor by the same morphisms. -/
theorem opposite_classAct {H : RetractSpans G} (x : OrbitClasses H) :
    (M.opposite.classAct H x).asHom = (M.classAct H x).asHom.op :=
  congrArg (fun a ↦ (M.act a).op) (dual_delta x)

/-- The Mackey functor with values in `𝒜` of a Mackey functor with values in `𝒜ᵒᵖ`. -/
def ofOpposite (N : OrbitMackeyFunctorIn G 𝒜ᵒᵖ) : OrbitMackeyFunctorIn G 𝒜 :=
  let F : (RetractSpans G)ᵒᵖ ⥤ 𝒜 :=
    { obj := fun H ↦ (N.value H.unop).unop
      map := fun f ↦ (N.act (dual f.unop)).unop
      map_id := fun H ↦ congrArg Quiver.Hom.unop (by
        rw [unop_id, dual_id, act_id]; rfl)
      map_comp := fun f g ↦ congrArg Quiver.Hom.unop (by
        rw [unop_comp, dual_comp, act_comp]; rfl) }
  have : F.Additive := ⟨fun {_ _ f g} ↦ congrArg Quiver.Hom.unop (by
    rw [unop_add, dual_add, act_add]; rfl)⟩
  AdditiveFunctor.of F

/-- The dual of the dual Mackey functor of `M` is `M`. -/
def ofOppositeOpposite : ofOpposite M.opposite ≅ M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun H ↦ Iso.refl (M.value H.unop)) fun f ↦
    (Category.comp_id _).trans ((congrArg M.act (dual_dual f.unop)).trans
      (Category.id_comp _).symm))

/-- The dual of the dual Mackey functor of `N` is `N`. -/
def oppositeOfOpposite (N : OrbitMackeyFunctorIn G 𝒜ᵒᵖ) : (ofOpposite N).opposite ≅ N :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun H ↦ Iso.refl (N.value H.unop)) fun f ↦
    (Category.comp_id _).trans ((congrArg N.act (dual_dual f.unop)).trans
      (Category.id_comp _).symm))

variable (G 𝒜) in
/-- **The duality of Mackey functors**: the Mackey functors with values in the opposite category
`𝒜ᵒᵖ` are the opposite category of the Mackey functors with values in `𝒜`. -/
def oppositeEquivalence : (OrbitMackeyFunctorIn G 𝒜)ᵒᵖ ≌ OrbitMackeyFunctorIn G 𝒜ᵒᵖ where
  functor :=
    { obj := fun M ↦ M.unop.opposite
      map := fun {M N} t ↦ ObjectProperty.homMk
        { app := fun H ↦ (app t.unop H.unop).op
          naturality := fun _ _ f ↦ congrArg Quiver.Hom.op
            (act_app t.unop (dual f.unop)).symm } }
  inverse :=
    { obj := fun N ↦ op (ofOpposite N)
      map := fun {M N} t ↦ Quiver.Hom.op (ObjectProperty.homMk
        { app := fun H ↦ (app t H.unop).unop
          naturality := fun _ _ f ↦ congrArg Quiver.Hom.unop
            (act_app t (dual f.unop)).symm }) }
  unitIso := NatIso.ofComponents (fun M ↦ (ofOppositeOpposite M.unop).op) fun {M N} t ↦
    Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun H ↦
      (Category.id_comp (app t.unop H.unop)).trans (Category.comp_id (app t.unop H.unop)).symm)))
  counitIso := NatIso.ofComponents oppositeOfOpposite fun {M N} t ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun H ↦
      (Category.comp_id ((app t H.unop).unop.op)).trans (Category.id_comp (app t H.unop)).symm))
  functor_unitIso_comp M := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun H ↦ ?_))
    change (𝟙 (M.unop.value H.unop)).op ≫ 𝟙 (op (M.unop.value H.unop)) =
      𝟙 (op (M.unop.value H.unop))
    exact Category.comp_id _

end Duality

/-! ### Modules over a ring -/

section Modules

variable {R : Type w} [CommRing R]

/-- For the category of `R`-modules, the Mackey functors with values in `𝒜` are the Mackey functors
over `R`. -/
theorem moduleCat_eq : OrbitMackeyFunctorIn G (ModuleCat.{v} R) = OrbitMackeyFunctor.{v} G R := rfl

variable (N : OrbitMackeyFunctor.{v} G R)

/-- For the category of `R`-modules, `M(f)` is the homomorphism `OrbitMackeyFunctor.act`. -/
theorem act_moduleCat {H K : RetractSpans G} (f : H ⟶ K) :
    (act N f).hom = OrbitMackeyFunctor.act N f := rfl

/-- For the category of `R`-modules, `f^*` is the homomorphism `OrbitMackeyFunctor.pull`. -/
theorem pull_moduleCat {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) :
    (pull N f).hom = OrbitMackeyFunctor.pull N f := rfl

/-- For the category of `R`-modules, `f_*` is the homomorphism `OrbitMackeyFunctor.push`. -/
theorem push_moduleCat {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) :
    (push N f).hom = OrbitMackeyFunctor.push N f := rfl

/-- For the category of `R`-modules, `M^*` is the functor `OrbitMackeyFunctor.contravariant`. -/
theorem contravariant_moduleCat : contravariant N = OrbitMackeyFunctor.contravariant N := rfl

/-- For the category of `R`-modules, `M_*` is the functor `OrbitMackeyFunctor.covariant`. -/
theorem covariant_moduleCat : covariant N = OrbitMackeyFunctor.covariant N := rfl

/-- For the category of `R`-modules, the action of the ring `U(G; G/H)` is the action
`OrbitMackeyFunctor.classAct`. -/
theorem classAct_moduleCat {H : RetractSpans G} (x : OrbitClasses H) :
    ModuleCat.endRingEquiv (value N H) (classAct N H x) = OrbitMackeyFunctor.classAct N H x := rfl

end Modules

/-! ### Exact sequences -/

section Abelian

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

variable (G 𝒞) in
/-- **The Mackey functors with values in an abelian category form an abelian category.** -/
abbrev abelian : Abelian (OrbitMackeyFunctorIn G 𝒞) := additiveFunctorAbelian

/-- **Exactness of Mackey functors**: a sequence of Mackey functors with values in an abelian
category is exact if and only if its values at the orbits `G/H` are exact. -/
theorem exact_iff (S : ShortComplex (OrbitMackeyFunctorIn G 𝒞)) :
    S.Exact ↔ ∀ H : RetractSpans G, (S.map (additiveEvaluation _ 𝒞 (op H))).Exact :=
  (additiveFunctor_exact_iff S).trans ⟨fun h H ↦ h (op H), fun h H ↦ h H.unop⟩

/-- A sequence of Mackey functors with values in an abelian category is a short exact sequence if
and only if its values at the orbits `G/H` are short exact sequences. -/
theorem shortExact_iff (S : ShortComplex (OrbitMackeyFunctorIn G 𝒞)) :
    S.ShortExact ↔ ∀ H : RetractSpans G, (S.map (additiveEvaluation _ 𝒞 (op H))).ShortExact :=
  (additiveFunctor_shortExact_iff S).trans ⟨fun h H ↦ h (op H), fun h H ↦ h H.unop⟩

end Abelian

end OrbitMackeyFunctorIn

end TopComb
