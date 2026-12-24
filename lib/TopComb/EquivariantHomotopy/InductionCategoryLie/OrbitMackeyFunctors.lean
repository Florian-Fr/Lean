module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TopComb.EquivariantHomotopy.InductionCategoryLie.OrbitClassRing

/-!
# Mackey functors and Green functors for a compact Lie group

Let `G` be a compact Lie group with the induction category `Ω(G)` (`TopComb.RetractSpans G`) and let
`R` be a commutative ring.

* `TopComb.OrbitMackeyFunctor G R`: the category of Mackey functors for `G` over `R`, the
  contravariant additive functors from `Ω(G)` to the category of `R`-modules. For a Mackey functor
  `M` the functors `M^*` and `M_*` on the homotopy category of the orbit category are
  `OrbitMackeyFunctor.contravariant M` and `OrbitMackeyFunctor.covariant M`; on morphisms they are
  `OrbitMackeyFunctor.pull` and `OrbitMackeyFunctor.push`.
* `TopComb.OrbitMackeyPairing M N L`: pairings `M × N → L` of Mackey functors.
* `TopComb.OrbitGreenFunctor G R`: Green functors. The values are `R`-algebras
  (`OrbitGreenFunctor.Value`), the `f^*` are homomorphisms of algebras
  (`OrbitGreenFunctor.pullAlgHom`).
* `TopComb.OrbitGreenModule U M`: left modules over a Green functor.
* `TopComb.OrbitGreenHom U V`: natural transformations of Green functors.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV §8, (8.9), pp. 274–275.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe v v₁ v₂ v₃ w

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
variable (R : Type w) [CommRing R]

/-- **Mackey functors** for the compact Lie group `G` over the commutative ring `R`: contravariant
additive functors from the induction category `Ω(G)` to the category of `R`-modules (tom Dieck,
*Transformation Groups*, IV, p. 274). The morphisms are the natural transformations. -/
abbrev OrbitMackeyFunctor := (RetractSpans G)ᵒᵖ ⥤+ ModuleCat.{v} R

variable {G R}

namespace OrbitMackeyFunctor

open RetractSpans

variable (M : OrbitMackeyFunctor.{v} G R)

/-- The value `M(G/H)`. -/
abbrev value (H : RetractSpans G) : ModuleCat.{v} R := M.obj.obj (op H)

/-- The homomorphism `M(f) : M(G/K) → M(G/H)` of a morphism `f : G/H → G/K` of `Ω(G)`. -/
def act {H K : RetractSpans G} (f : H ⟶ K) : M.value K →ₗ[R] M.value H := (M.obj.map f.op).hom

/-- `M(id) = id`. -/
theorem act_id (H : RetractSpans G) (m : M.value H) : M.act (𝟙 H) m = m :=
  congrArg (fun a : M.value H ⟶ M.value H ↦ a.hom m) (M.obj.map_id (op H))

/-- `M` reverses the composition: `M(f ≫ g) = M(f) M(g)`. -/
theorem act_comp {H K J : RetractSpans G} (f : H ⟶ K) (g : K ⟶ J) (m : M.value J) :
    M.act (f ≫ g) m = M.act f (M.act g m) :=
  congrArg (fun a : M.value J ⟶ M.value H ↦ a.hom m) (M.obj.map_comp g.op f.op)

/-- `M` is additive on morphisms. -/
theorem act_add {H K : RetractSpans G} (f f' : H ⟶ K) : M.act (f + f') = M.act f + M.act f' := by
  have := M.property
  exact congrArg ModuleCat.Hom.hom (M.obj.map_add (f := f.op) (g := f'.op))

/-- `M(0) = 0`. -/
theorem act_zero (H K : RetractSpans G) : M.act (0 : H ⟶ K) = 0 := by
  have := M.property
  exact congrArg ModuleCat.Hom.hom (M.obj.map_zero (op K) (op H))

/-- `M(-f) = -M(f)`. -/
theorem act_neg {H K : RetractSpans G} (f : H ⟶ K) : M.act (-f) = -M.act f :=
  eq_neg_of_add_eq_zero_left (by rw [← act_add, neg_add_cancel, act_zero])

/-- Natural transformations of Mackey functors commute with the homomorphisms `M(f)`. -/
theorem app_act {M N : OrbitMackeyFunctor.{v} G R} (t : M ⟶ N) {H K : RetractSpans G} (f : H ⟶ K)
    (m : M.value K) : (t.hom.app (op H)).hom (M.act f m) = N.act f ((t.hom.app (op K)).hom m) :=
  congrArg (fun a : M.value K ⟶ N.value H ↦ a.hom m) (t.hom.naturality f.op)

/-- **The homomorphism** `f^* = M^*(f) : M(G/K) → M(G/H)` of a `G`-map `f : G/H → G/K`, given by the
ordinary morphism of `f`. -/
def pull {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) : M.value K →ₗ[R] M.value H :=
  M.act (ordinary f)

/-- **The homomorphism** `f_* = M_*(f) : M(G/H) → M(G/K)` of a `G`-map `f : G/H → G/K`, given by the
transfer morphism `f^!`. -/
def push {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) : M.value H →ₗ[R] M.value K :=
  M.act (transfer f)

/-- **The contravariant functor** `M^*` on the homotopy category of the orbit category, the
composition of `M` with the functor of the ordinary morphisms (tom Dieck, *Transformation Groups*,
IV, p. 274). -/
def contravariant : (HomotopyOrbitCat G)ᵒᵖ ⥤ ModuleCat.{v} R :=
  (HomotopyOrbitCat.ordinaryFunctor G).op ⋙ M.obj

/-- **The covariant functor** `M_*` on the homotopy category of the orbit category, the composition
of `M` with the functor of the transfer morphisms (tom Dieck, *Transformation Groups*, IV,
p. 274). -/
def covariant : HomotopyOrbitCat G ⥤ ModuleCat.{v} R :=
  (HomotopyOrbitCat.transferFunctor G).rightOp ⋙ M.obj

/-- `id^* = id`. -/
theorem pull_id (H : RetractSpans G) (m : M.value H) : M.pull (𝟙 H.orbit) m = m := by
  rw [pull, ordinary_id, act_id]

/-- `id_* = id`. -/
theorem push_id (H : RetractSpans G) (m : M.value H) : M.push (𝟙 H.orbit) m = m := by
  rw [push, transfer_id, act_id]

/-- `(g f)^* = f^* g^*`. -/
theorem pull_comp {H K J : RetractSpans G} (f : H.orbit ⟶ K.orbit) (g : K.orbit ⟶ J.orbit)
    (m : M.value J) : M.pull (f ≫ g) m = M.pull f (M.pull g m) := by
  simp only [pull, ← act_comp, ordinary_comp]

/-- `(g f)_* = g_* f_*`. -/
theorem push_comp {H K J : RetractSpans G} (f : H.orbit ⟶ K.orbit) (g : K.orbit ⟶ J.orbit)
    (m : M.value H) : M.push (f ≫ g) m = M.push g (M.push f m) := by
  simp only [push, ← act_comp, transfer_comp]

/-- The values of `M` on the basic morphisms: `M(α^! β) = α_* β^*`. -/
theorem act_span {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit)
    (m : M.value K) : M.act (span α β) m = M.push α (M.pull β m) := by
  rw [span_eq_transfer_comp_ordinary, act_comp]
  rfl

/-- **Change of rings**: a Mackey functor over `R` as a Mackey functor over `S`, for a homomorphism
of rings `φ : S → R`. -/
def restrictScalars {S : Type*} [CommRing S] (φ : S →+* R) : OrbitMackeyFunctor.{v} G S :=
  have := M.property
  AdditiveFunctor.of (M.obj ⋙ ModuleCat.restrictScalars φ)

end OrbitMackeyFunctor

open OrbitMackeyFunctor

/-- **Pairings** `M × N → L` of Mackey functors (tom Dieck, *Transformation Groups*, IV.(8.9),
p. 274): bilinear maps `M(G/H) × N(G/H) → L(G/H)`, `(x, y) ↦ x · y`, such that for every `G`-map
`f : G/H → G/K`

* `f^*(x · y) = f^*(x) · f^*(y)`,
* `x · f_*(y) = f_*(f^*(x) · y)`,
* `f_*(x) · y = f_*(x · f^*(y))`. -/
structure OrbitMackeyPairing (M : OrbitMackeyFunctor.{v₁} G R) (N : OrbitMackeyFunctor.{v₂} G R)
    (L : OrbitMackeyFunctor.{v₃} G R) where
  /-- The bilinear map `M(G/H) × N(G/H) → L(G/H)`. -/
  mul (H : RetractSpans G) : M.value H →ₗ[R] N.value H →ₗ[R] L.value H
  pull_mul {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : M.value K) (y : N.value K) :
    L.pull f (mul K x y) = mul H (M.pull f x) (N.pull f y)
  mul_push {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : M.value K) (y : N.value H) :
    mul K x (N.push f y) = L.push f (mul H (M.pull f x) y)
  push_mul {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : M.value H) (y : N.value K) :
    mul K (M.push f x) y = L.push f (mul H x (N.pull f y))

/-- A pairing of Mackey functors from a family of maps with the properties of bilinear maps and the
relations IV.(8.9). -/
def OrbitMackeyPairing.ofMaps {M : OrbitMackeyFunctor.{v₁} G R} {N : OrbitMackeyFunctor.{v₂} G R}
    {L : OrbitMackeyFunctor.{v₃} G R}
    (φ : ∀ H : RetractSpans G, M.value H → N.value H → L.value H)
    (add_left : ∀ H x x' y, φ H (x + x') y = φ H x y + φ H x' y)
    (smul_left : ∀ H (r : R) x y, φ H (r • x) y = r • φ H x y)
    (add_right : ∀ H x y y', φ H x (y + y') = φ H x y + φ H x y')
    (smul_right : ∀ H (r : R) x y, φ H x (r • y) = r • φ H x y)
    (pull_mul : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : M.value K) (y : N.value K),
      L.pull f (φ K x y) = φ H (M.pull f x) (N.pull f y))
    (mul_push : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : M.value K) (y : N.value H),
      φ K x (N.push f y) = L.push f (φ H (M.pull f x) y))
    (push_mul : ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) (x : M.value H) (y : N.value K),
      φ K (M.push f x) y = L.push f (φ H x (N.pull f y))) : OrbitMackeyPairing M N L where
  mul H := LinearMap.mk₂ R (φ H) (add_left H) (smul_left H) (add_right H) (smul_right H)
  pull_mul := pull_mul
  mul_push := mul_push
  push_mul := push_mul

variable (G R) in
/-- **Green functors** (tom Dieck, *Transformation Groups*, IV, p. 275): a Mackey functor `U` with a
pairing `U × U → U` which makes each `U(G/H)` an associative algebra with unit, such that the
homomorphisms `f^*` preserve the units. -/
structure OrbitGreenFunctor where
  /-- The Mackey functor. -/
  functor : OrbitMackeyFunctor.{v} G R
  /-- The multiplication `U × U → U`. -/
  pairing : OrbitMackeyPairing functor functor functor
  /-- The unit of `U(G/H)`. -/
  one (H : RetractSpans G) : functor.value H
  mul_assoc (H : RetractSpans G) (x y z : functor.value H) :
    pairing.mul H (pairing.mul H x y) z = pairing.mul H x (pairing.mul H y z)
  one_mul (H : RetractSpans G) (x : functor.value H) : pairing.mul H (one H) x = x
  mul_one (H : RetractSpans G) (x : functor.value H) : pairing.mul H x (one H) = x
  pull_one {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) : functor.pull f (one K) = one H

namespace OrbitGreenFunctor

variable (U : OrbitGreenFunctor.{v} G R)

/-- The value `U(G/H)` of a Green functor, as an algebra. -/
def Value (H : RetractSpans G) : Type v := U.functor.value H

instance (H : RetractSpans G) : AddCommGroup (U.Value H) :=
  inferInstanceAs (AddCommGroup (U.functor.value H))

instance (H : RetractSpans G) : Module R (U.Value H) :=
  inferInstanceAs (Module R (U.functor.value H))

instance (H : RetractSpans G) : Ring (U.Value H) :=
  { (inferInstance : AddCommGroup (U.Value H)) with
    mul := fun x y ↦ U.pairing.mul H x y
    one := U.one H
    mul_assoc := U.mul_assoc H
    one_mul := U.one_mul H
    mul_one := U.mul_one H
    left_distrib := fun x y z ↦ map_add (U.pairing.mul H x) y z
    right_distrib := fun x y z ↦ LinearMap.map_add₂ (U.pairing.mul H) x y z
    zero_mul := fun x ↦ LinearMap.map_zero₂ (U.pairing.mul H) x
    mul_zero := fun x ↦ map_zero (U.pairing.mul H x) }

/-- The product of the algebra `U(G/H)` is the pairing of the Green functor. -/
theorem mul_def {H : RetractSpans G} (x y : U.Value H) : x * y = U.pairing.mul H x y := rfl

/-- The unit of the algebra `U(G/H)` is the unit of the Green functor. -/
theorem one_def (H : RetractSpans G) : (1 : U.Value H) = U.one H := rfl

/-- The algebra `U(G/H)` over `R`. -/
instance (H : RetractSpans G) : Algebra R (U.Value H) :=
  Algebra.ofModule (fun r x y ↦ LinearMap.map_smul₂ (U.pairing.mul H) r x y)
    fun r x y ↦ map_smul (U.pairing.mul H x) r y

/-- The homomorphisms `f^*` are homomorphisms of algebras. -/
def pullAlgHom {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) : U.Value K →ₐ[R] U.Value H :=
  AlgHom.ofLinearMap (U.functor.pull f) (U.pull_one f) (U.pairing.pull_mul f)

end OrbitGreenFunctor

/-- **Left modules** `M` over a Green functor `U` (tom Dieck, *Transformation Groups*, IV, p. 275):
a Mackey functor `M` with a pairing `U × M → M` which makes each `M(G/H)` a unital left module over
`U(G/H)`. -/
structure OrbitGreenModule (U : OrbitGreenFunctor.{v₁} G R) (M : OrbitMackeyFunctor.{v₂} G R) where
  /-- The action `U × M → M`. -/
  pairing : OrbitMackeyPairing U.functor M M
  one_act (H : RetractSpans G) (m : M.value H) : pairing.mul H (U.one H) m = m
  mul_act (H : RetractSpans G) (x y : U.functor.value H) (m : M.value H) :
    pairing.mul H (U.pairing.mul H x y) m = pairing.mul H x (pairing.mul H y m)

namespace OrbitGreenModule

/-- Every Green functor is a left module over itself. -/
def regular (U : OrbitGreenFunctor.{v} G R) : OrbitGreenModule U U.functor :=
  ⟨U.pairing, U.one_mul, U.mul_assoc⟩

/-- The structure of a left module over the ring `U(G/H)` on `M(G/H)`. -/
abbrev module {U : OrbitGreenFunctor.{v₁} G R} {M : OrbitMackeyFunctor.{v₂} G R}
    (A : OrbitGreenModule U M) (H : RetractSpans G) : Module (U.Value H) (M.value H) where
  smul x m := A.pairing.mul H x m
  one_smul := A.one_act H
  mul_smul := A.mul_act H
  smul_zero x := map_zero (A.pairing.mul H x)
  smul_add x := map_add (A.pairing.mul H x)
  add_smul x y m := LinearMap.map_add₂ (A.pairing.mul H) x y m
  zero_smul m := LinearMap.map_zero₂ (A.pairing.mul H) m

end OrbitGreenModule

/-- **Natural transformations of Green functors**: families of homomorphisms of algebras
`U(G/H) → V(G/H)` which commute with the homomorphisms of all morphisms of `Ω(G)`. -/
@[ext]
structure OrbitGreenHom (U : OrbitGreenFunctor.{v₁} G R) (V : OrbitGreenFunctor.{v₂} G R) where
  /-- The homomorphism `U(G/H) → V(G/H)`. -/
  app (H : RetractSpans G) : U.Value H →ₐ[R] V.Value H
  naturality {H K : RetractSpans G} (f : H ⟶ K) (x : U.Value K) :
    app H (U.functor.act f x) = V.functor.act f (app K x)

end TopComb
