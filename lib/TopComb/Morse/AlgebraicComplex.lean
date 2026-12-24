module

public import TopComb.Morse.Algebraic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

/-!
# Algebraic Morse theory for complexes of free modules

This module transfers `TopComb.Morse.Algebraic`, the theory for an endomorphism `d` with `d ∘ d = 0`
of the free module `P →₀ R` on a poset `P`, to complexes of `R`-modules of any shape `c`. The
commutative ring `R` is arbitrary. The poset `P` has a degree function `deg : P → I`, and the module
in degree `i` is free on the elements of degree `i`. There is no condition that the complex is
bounded; it is enough that each degree has only finitely many lower elements of matched pairs.

## Main definitions

* `AlgebraicMorse.IsDifferential c deg d`: `d` is a differential of shape `c` for the degrees `deg`.
* `AlgebraicMorse.freeComplex`: the complex of a differential.
* `AlgebraicMorse.totalDifferential`: the differential of a complex `K` with a basis of each module;
  `AlgebraicMorse.isoFreeComplex` is the isomorphism of `K` with the complex of this differential.
* `PosetMatching.IsMorse.morseComplex`: the Morse complex. In degree `i` it is the free module on
  the critical elements of degree `i`.

## Main results

* `PosetMatching.IsMorse.of_isAcyclic`: an acyclic matching with units as weights of the matched
  pairs satisfies the conditions `PosetMatching.IsMorse` of the theory.
* `PosetMatching.IsMorse.morseComplex_d_apply`: the coefficients of the differential of the Morse
  complex are the sums of the weights of the alternating paths.
* `PosetMatching.IsMorse.homotopyEquiv`, `PosetMatching.IsMorse.homotopyEquivOfBasis`: a complex is
  homotopy equivalent to its Morse complex; `PosetMatching.IsMorse.homologyIso` and
  `PosetMatching.IsMorse.homologyIsoOfBasis` are the isomorphisms in homology.
* `PosetMatching.IsMorse.isZero_homology`: the homology vanishes in the degrees without critical
  elements.
* `PosetMatching.IsMorse.homologyIsoFree`: the homology is free on the critical elements of the
  degree if the Morse differentials from and to this degree vanish.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 11.3.
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module

universe u v

namespace TopComb

namespace AlgebraicMorse

variable {R : Type v} [CommRing R] {I : Type*} {P Q S : Type u}

/-! ### Homogeneous components -/

/-- The component of a linear map between free modules on graded sets from degree `i` to degree
`j`. -/
noncomputable def component (deg : P → I) (deg' : Q → I) (f : (P →₀ R) →ₗ[R] (Q →₀ R)) (i j : I) :
    ({x // deg x = i} →₀ R) →ₗ[R] ({y // deg' y = j} →₀ R) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ f ∘ₗ
    Finsupp.lmapDomain R R Subtype.val

variable {deg : P → I} {deg' : Q → I} {deg'' : S → I}

@[simp] theorem component_single (f : (P →₀ R) →ₗ[R] (Q →₀ R)) {i j : I} (x : {x // deg x = i})
    (r : R) (y : {y // deg' y = j}) :
    component deg deg' f i j (single x r) y = f (single (x : P) r) y := by
  rw [component, LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  rfl

@[simp] theorem weight_component (f : (P →₀ R) →ₗ[R] (Q →₀ R)) {i j : I} (x : {x // deg x = i})
    (y : {y // deg' y = j}) :
    weight (component deg deg' f i j) x y = weight f (x : P) y :=
  component_single f x 1 y

theorem component_single_of_eq {f : (P →₀ R) →ₗ[R] (Q →₀ R)} {i j : I} (x : {x // deg x = i})
    {r r' : R} {y : Q} (h : f (single (x : P) r) = single y r') (hy : deg' y = j) :
    component deg deg' f i j (single x r) = single ⟨y, hy⟩ r' := by
  classical
  ext z
  rw [component_single, h, single_apply, single_apply]
  simp only [Subtype.ext_iff]

/-- Restricting to the elements of degree `k` loses nothing if only these occur. -/
theorem mapDomain_comapDomain_of_forall {k : I} {v : Q →₀ R} (hv : ∀ y, v y ≠ 0 → deg' y = k) :
    Finsupp.lmapDomain R R (Subtype.val : {y // deg' y = k} → Q)
      (Finsupp.lcomapDomain (R := R) (M := R) Subtype.val Subtype.val_injective v) = v := by
  refine Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun y hy => ?_
  exact ⟨⟨y, hv y (Finsupp.mem_support_iff.mp hy)⟩, rfl⟩

theorem component_comp {f : (P →₀ R) →ₗ[R] (Q →₀ R)} (g : (Q →₀ R) →ₗ[R] (S →₀ R)) {i j k : I}
    (hf : ∀ x y, deg x = i → weight f x y ≠ 0 → deg' y = k) :
    component deg' deg'' g k j ∘ₗ component deg deg' f i k = component deg deg'' (g ∘ₗ f) i j := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [component, LinearMap.comp_apply, lsingle_apply]
  refine congrArg (fun w => Finsupp.lcomapDomain Subtype.val Subtype.val_injective (g w))
    (mapDomain_comapDomain_of_forall fun y hy => ?_)
  rw [lmapDomain_apply, mapDomain_single] at hy
  exact hf x y x.2 hy

theorem component_id (i : I) :
    component deg deg (LinearMap.id : (P →₀ R) →ₗ[R] (P →₀ R)) i i = LinearMap.id := by
  classical
  refine ext_weight fun x y => ?_
  rw [weight_component, weight_id, weight_id]
  simp only [Subtype.ext_iff]

theorem component_add (f g : (P →₀ R) →ₗ[R] (Q →₀ R)) (i j : I) :
    component deg deg' (f + g) i j = component deg deg' f i j + component deg deg' g i j :=
  ext_weight fun x y => by simp only [weight_component, weight_add]

theorem component_eq_zero {f : (P →₀ R) →ₗ[R] (Q →₀ R)} {i j : I}
    (h : ∀ x y, deg x = i → deg' y = j → weight f x y = 0) : component deg deg' f i j = 0 :=
  ext_weight fun x y => by rw [weight_component, h x y x.2 y.2, weight_zero]

/-! ### The complex of a homogeneous differential -/

variable {c : ComplexShape I}

/-- An endomorphism `d` of the free module on the graded set `P` is a differential of shape `c` if
`d ∘ d = 0` and the degrees of `x` and `y` are related by `c` whenever `y` occurs in `d x`. -/
structure IsDifferential (c : ComplexShape I) (deg : P → I) (d : Module.End R (P →₀ R)) : Prop where
  comp_self : d ∘ₗ d = 0
  rel : ∀ x y, weight d x y ≠ 0 → c.Rel (deg x) (deg y)

theorem IsDifferential.deg_eq {d : Module.End R (P →₀ R)} (hd : IsDifferential c deg d) {i j : I}
    (hij : c.Rel i j) (x y : P) (hx : deg x = i) (h : weight d x y ≠ 0) : deg y = j :=
  c.next_eq (hd.rel x y h) (hx ▸ hij)

/-- The complex of a differential `d` on the free module on the graded set `P`: in degree `i` it is
the free module on the elements of degree `i`. -/
noncomputable def freeComplex (c : ComplexShape I) (deg : P → I) (d : Module.End R (P →₀ R))
    (hd : IsDifferential c deg d) : HomologicalComplex (ModuleCat.{max u v} R) c where
  X i := ModuleCat.of R ({x // deg x = i} →₀ R)
  d i j := ModuleCat.ofHom (component deg deg d i j)
  shape i j hij := by
    refine congrArg ModuleCat.ofHom (component_eq_zero ?_)
    rintro x y rfl rfl
    by_contra h
    exact hij (hd.rel x y h)
  d_comp_d' i j k hij _ := by
    rw [← ModuleCat.ofHom_comp, component_comp d (hd.deg_eq hij), hd.comp_self]
    exact ModuleCat.hom_ext (component_eq_zero fun _ _ _ _ => weight_zero _ _)

variable {d : Module.End R (P →₀ R)} {d' : Module.End R (Q →₀ R)} {d'' : Module.End R (S →₀ R)}
  (hd : IsDifferential c deg d) (hd' : IsDifferential c deg' d') (hd'' : IsDifferential c deg'' d'')

theorem freeComplex_d_hom (i j : I) :
    ((freeComplex c deg d hd).d i j).hom = component deg deg d i j := rfl

/-- The chain map given by a linear map that preserves degrees and commutes with the differentials.
-/
noncomputable def freeComplexMap (f : (P →₀ R) →ₗ[R] (Q →₀ R))
    (hf : ∀ x y, weight f x y ≠ 0 → deg' y = deg x) (hcomm : d' ∘ₗ f = f ∘ₗ d) :
    freeComplex c deg d hd ⟶ freeComplex c deg' d' hd' where
  f i := ModuleCat.ofHom (component deg deg' f i i)
  comm' i j hij := by
    change ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ = ModuleCat.ofHom _ ≫ ModuleCat.ofHom _
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      component_comp d' fun x y hx h => (hf x y h).trans hx, component_comp f (hd.deg_eq hij),
      hcomm]

theorem freeComplexMap_f (f : (P →₀ R) →ₗ[R] (Q →₀ R))
    (hf : ∀ x y, weight f x y ≠ 0 → deg' y = deg x) (hcomm : d' ∘ₗ f = f ∘ₗ d) (i : I) :
    (freeComplexMap hd hd' f hf hcomm).f i = ModuleCat.ofHom (component deg deg' f i i) := rfl

theorem freeComplexMap_comp {f : (P →₀ R) →ₗ[R] (Q →₀ R)} {g : (Q →₀ R) →ₗ[R] (S →₀ R)}
    (hf : ∀ x y, weight f x y ≠ 0 → deg' y = deg x) (hfd : d' ∘ₗ f = f ∘ₗ d)
    (hg : ∀ x y, weight g x y ≠ 0 → deg'' y = deg' x) (hgd : d'' ∘ₗ g = g ∘ₗ d')
    {k : (P →₀ R) →ₗ[R] (S →₀ R)} (hk : ∀ x y, weight k x y ≠ 0 → deg'' y = deg x)
    (hkd : d'' ∘ₗ k = k ∘ₗ d) (e : g ∘ₗ f = k) :
    freeComplexMap hd hd' f hf hfd ≫ freeComplexMap hd' hd'' g hg hgd =
      freeComplexMap hd hd'' k hk hkd := by
  ext1 i
  rw [HomologicalComplex.comp_f, freeComplexMap_f, freeComplexMap_f, freeComplexMap_f]
  subst e
  change ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ = ModuleCat.ofHom _
  rw [← ModuleCat.ofHom_comp, component_comp g fun x y hx h => (hf x y h).trans hx]

theorem freeComplexMap_id (h : ∀ x y, weight (LinearMap.id : Module.End R (P →₀ R)) x y ≠ 0 →
    deg y = deg x) :
    freeComplexMap hd hd LinearMap.id h (by rw [LinearMap.comp_id, LinearMap.id_comp]) = 𝟙 _ := by
  ext1 i
  rw [freeComplexMap_f, component_id]
  rfl

theorem deg_eq_of_weight_id (x y : P)
    (h : weight (LinearMap.id : Module.End R (P →₀ R)) x y ≠ 0) : deg y = deg x := by
  classical
  rw [weight_id] at h
  rw [(ite_ne_right_iff.mp h).1]

theorem freeComplexMap_zero (h : ∀ x y, weight (0 : (P →₀ R) →ₗ[R] (Q →₀ R)) x y ≠ 0 →
    deg' y = deg x := fun _ _ h => (h rfl).elim)
    (h' : d' ∘ₗ (0 : (P →₀ R) →ₗ[R] (Q →₀ R)) = 0 ∘ₗ d := by
      rw [LinearMap.comp_zero, LinearMap.zero_comp]) :
    freeComplexMap hd hd' 0 h h' = 0 := by
  ext1 i
  exact congrArg ModuleCat.ofHom (component_eq_zero fun _ _ _ _ => weight_zero _ _)

theorem freeComplexMap_add {f g k : (P →₀ R) →ₗ[R] (Q →₀ R)}
    (hf : ∀ x y, weight f x y ≠ 0 → deg' y = deg x) (hfd : d' ∘ₗ f = f ∘ₗ d)
    (hg : ∀ x y, weight g x y ≠ 0 → deg' y = deg x) (hgd : d' ∘ₗ g = g ∘ₗ d)
    (hk : ∀ x y, weight k x y ≠ 0 → deg' y = deg x) (hkd : d' ∘ₗ k = k ∘ₗ d) (e : f + g = k) :
    freeComplexMap hd hd' f hf hfd + freeComplexMap hd hd' g hg hgd =
      freeComplexMap hd hd' k hk hkd := by
  subst e
  ext1 i
  exact congrArg ModuleCat.ofHom (component_add f g i i).symm

/-- A linear map `s` of the opposite degree with `f = d' s + s d + g` is a homotopy from `f` to `g`.
-/
noncomputable def freeComplexHomotopy {f g : (P →₀ R) →ₗ[R] (Q →₀ R)}
    (hf : ∀ x y, weight f x y ≠ 0 → deg' y = deg x) (hfd : d' ∘ₗ f = f ∘ₗ d)
    (hg : ∀ x y, weight g x y ≠ 0 → deg' y = deg x) (hgd : d' ∘ₗ g = g ∘ₗ d)
    (s : (P →₀ R) →ₗ[R] (Q →₀ R)) (hs : ∀ x y, weight s x y ≠ 0 → c.Rel (deg' y) (deg x))
    (e : f = d' ∘ₗ s + s ∘ₗ d + g) :
    Homotopy (freeComplexMap hd hd' f hf hfd) (freeComplexMap hd hd' g hg hgd) where
  hom i j := ModuleCat.ofHom (component deg deg' s i j)
  zero i j hij := by
    refine congrArg ModuleCat.ofHom (component_eq_zero ?_)
    rintro x y rfl rfl
    by_contra h
    exact hij (hs x y h)
  comm i := by
    have h1 : ModuleCat.ofHom (component deg deg d i (c.next i)) ≫
        ModuleCat.ofHom (component deg deg' s (c.next i) i) =
          ModuleCat.ofHom (component deg deg' (s ∘ₗ d) i i) := by
      rw [← ModuleCat.ofHom_comp, component_comp s]
      rintro x y rfl h
      exact (c.next_eq' (hd.rel x y h)).symm
    have h2 : ModuleCat.ofHom (component deg deg' s i (c.prev i)) ≫
        ModuleCat.ofHom (component deg' deg' d' (c.prev i) i) =
          ModuleCat.ofHom (component deg deg' (d' ∘ₗ s) i i) := by
      rw [← ModuleCat.ofHom_comp, component_comp d']
      rintro x y rfl h
      exact (c.prev_eq' (hs x y h)).symm
    change ModuleCat.ofHom (component deg deg' f i i) =
      ModuleCat.ofHom (component deg deg d i (c.next i)) ≫
        ModuleCat.ofHom (component deg deg' s (c.next i) i) +
      ModuleCat.ofHom (component deg deg' s i (c.prev i)) ≫
        ModuleCat.ofHom (component deg' deg' d' (c.prev i) i) +
      ModuleCat.ofHom (component deg deg' g i i)
    rw [h1, h2, ← ModuleCat.ofHom_add, ← ModuleCat.ofHom_add, ← component_add, ← component_add, e,
      add_comm (d' ∘ₗ s)]

/-! ### Complexes with bases -/

section Basis

variable (K : HomologicalComplex (ModuleCat.{max u v} R) c)
  (b : ∀ i, Basis {x // deg x = i} R (K.X i))

/-- The differential on the free module on all basis elements of a complex of free modules, with
a basis `b i` of `K.X i` that is indexed by the elements of degree `i` of the graded set `P`. -/
noncomputable def totalDifferential : Module.End R (P →₀ R) :=
  Finsupp.linearCombination R fun x =>
    Finsupp.lmapDomain R R Subtype.val ((b (c.next (deg x))).repr
      ((K.d (deg x) (c.next (deg x))).hom (b (deg x) ⟨x, rfl⟩)))

theorem totalDifferential_lmapDomain {i j : I} (hj : c.next i = j) (v : {x // deg x = i} →₀ R) :
    totalDifferential K b (Finsupp.lmapDomain R R Subtype.val v) =
      Finsupp.lmapDomain R R Subtype.val ((b j).repr ((K.d i j).hom ((b i).repr.symm v))) := by
  subst hj
  suffices h : totalDifferential K b ∘ₗ Finsupp.lmapDomain R R Subtype.val =
      Finsupp.lmapDomain R R Subtype.val ∘ₗ (b (c.next i)).repr.toLinearMap ∘ₗ
        (K.d i (c.next i)).hom ∘ₗ (b i).repr.symm.toLinearMap from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨x, rfl⟩ := x
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single,
    LinearEquiv.coe_coe, Basis.repr_symm_single_one]
  rw [totalDifferential, linearCombination_single, one_smul]
  rfl

/-- The weight of the pair `(x, y)` is the coefficient of `y` in the boundary of `x`. -/
theorem weight_totalDifferential {i j : I} (x : {x // deg x = i}) (y : {x // deg x = j}) :
    weight (totalDifferential K b) (x : P) y = (b j).repr ((K.d i j).hom (b i x)) y := by
  obtain ⟨x, rfl⟩ := x
  obtain ⟨y, rfl⟩ := y
  have h := totalDifferential_lmapDomain K b (i := deg x) rfl (single ⟨x, rfl⟩ 1)
  rw [lmapDomain_apply, mapDomain_single, Basis.repr_symm_single_one] at h
  rw [weight, h]
  by_cases hy : c.next (deg x) = deg y
  · have key : ∀ j (hj : j = deg y), Finsupp.lmapDomain R R Subtype.val
        ((b j).repr ((K.d (deg x) j).hom (b (deg x) ⟨x, rfl⟩))) y =
          (b (deg y)).repr ((K.d (deg x) (deg y)).hom (b (deg x) ⟨x, rfl⟩)) ⟨y, rfl⟩ := by
      rintro j rfl
      exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _
        (⟨y, rfl⟩ : {z // deg z = deg y})
    exact key _ hy
  · have h1 : K.d (deg x) (deg y) = 0 := K.shape _ _ fun hr => hy (c.next_eq' hr)
    rw [h1, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, Finsupp.zero_apply,
      lmapDomain_apply]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨z, hz⟩
    exact hy (z.2.symm.trans (congrArg deg hz))

theorem isDifferential_totalDifferential : IsDifferential c deg (totalDifferential K b) where
  comp_self := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    have h : single x (1 : R) =
        Finsupp.lmapDomain R R Subtype.val (single (⟨x, rfl⟩ : {y // deg y = deg x}) 1) := by
      rw [lmapDomain_apply, mapDomain_single]
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply]
    rw [h, totalDifferential_lmapDomain K b rfl, totalDifferential_lmapDomain K b rfl,
      LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply (K.d _ _).hom, ← ModuleCat.hom_comp,
      K.d_comp_d, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, map_zero]
  rel x y h := by
    by_contra hr
    have := weight_totalDifferential K b ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [K.shape _ _ hr, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
      at this
    exact h this

/-- An endomorphism with the right coefficients is the total differential. -/
theorem totalDifferential_eq {d : Module.End R (P →₀ R)} (h : ∀ x y, weight d x y =
    (b (deg y)).repr ((K.d (deg x) (deg y)).hom (b (deg x) ⟨x, rfl⟩)) ⟨y, rfl⟩) :
    totalDifferential K b = d :=
  ext_weight fun x y => by
    rw [h, ← weight_totalDifferential K b (⟨x, rfl⟩ : {z // deg z = deg x})
      (⟨y, rfl⟩ : {z // deg z = deg y})]

/-- A complex with bases is isomorphic to the complex of its total differential. -/
noncomputable def isoFreeComplex : K ≅
    freeComplex c deg (totalDifferential K b) (isDifferential_totalDifferential K b) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => LinearEquiv.toModuleIso (b i).repr) (by
    intro i j _
    ext1
    refine (b i).ext fun x => ?_
    change component deg deg (totalDifferential K b) i j ((b i).repr (b i x)) =
      (b j).repr ((K.d i j).hom (b i x))
    rw [Basis.repr_self]
    ext y
    rw [← weight_def, weight_component, weight_totalDifferential])

theorem isoFreeComplex_hom_f (i : I) :
    ((isoFreeComplex K b).hom.f i).hom = (b i).repr.toLinearMap := rfl

end Basis

end AlgebraicMorse

open AlgebraicMorse

namespace PosetMatching

variable {P : Type u} [PartialOrder P] {M : PosetMatching P} {R : Type v} [CommRing R] {I : Type*}
  {c : ComplexShape I} {deg : P → I} {d : Module.End R (P →₀ R)}

/-! ### Acyclic matchings are Morse -/

/-- **Acyclic matchings.** Let `d` be a differential on the free module on the graded poset `P` that
lowers the order, and let `M` be an acyclic matching on `P` such that the weights of the pairs are
units. If there are only finitely many lower elements in each degree, then `M` is Morse for `d`. -/
theorem IsMorse.of_isAcyclic (hd : IsDifferential c deg d) (hM : M.IsAcyclic)
    (hlt : ∀ x y, weight d x y ≠ 0 → y < x) (hu : ∀ a ∈ M.lower, IsUnit (weight d (M.up a) a))
    (hfin : ∀ i, {a ∈ M.lower | deg a = i}.Finite) : M.IsMorse d := by
  refine ⟨hu, WellFounded.wellFounded_iff_has_min.mpr fun S ⟨a, haS⟩ => ?_⟩
  by_cases ha : a ∈ M.lower
  · obtain ⟨m, hm, hmin⟩ := hM.exists_minimal (S := {x ∈ M.lower | deg x = deg a} ∩ S)
      ((hfin (deg a)).subset Set.inter_subset_left) ⟨a, ⟨ha, rfl⟩, haS⟩
    refine ⟨m, hm.2, fun x hx h => ?_⟩
    have : Nontrivial R := nontrivial_of_ne _ _ h.2.2.2
    have e : deg x = deg m :=
      c.next_eq (hd.rel _ _ h.2.2.2) (hd.rel _ _ (hu m h.2.1).ne_zero)
    exact hmin x ⟨⟨h.1, e.trans hm.1.2⟩, hx⟩ (h.step hlt)
  · exact ⟨a, haS, fun x _ h => ha h.2.1⟩

/-! ### Degrees of the maps of the contraction -/

theorem weight_criticalIncl {s : M.critical} {y : P} (h : weight (M.criticalIncl R) s y ≠ 0) :
    y = s := by
  classical
  rw [weight, criticalIncl_single, single_apply] at h
  exact (ite_ne_right_iff.mp h).1.symm

theorem weight_criticalProj {x : P} {t : M.critical} (h : weight (M.criticalProj R) x t ≠ 0) :
    x = t := by
  classical
  rw [weight, criticalProj_apply, single_apply] at h
  exact (ite_ne_right_iff.mp h).1

theorem weight_matchedHomotopy {x y : P} (h : weight (M.matchedHomotopy d) x y ≠ 0) :
    x ∈ M.lower ∧ y = M.up x := by
  classical
  by_cases hx : x ∈ M.lower
  · rw [weight, matchedHomotopy_of_mem M d hx, single_apply] at h
    exact ⟨hx, (ite_ne_right_iff.mp h).1.symm⟩
  · rw [weight, matchedHomotopy_of_notMem M d hx] at h
    exact (h rfl).elim

theorem weight_of_unmatched {x y : P} (h : weight (d - M.matchedPart d) x y ≠ 0) :
    weight d x y ≠ 0 := by
  by_cases hx : x ∈ M.upper
  · obtain ⟨a, ha, rfl⟩ := hx
    exact ((weight_unmatched_up_ne_zero_iff ha).mp h).2
  · rwa [weight_unmatched_of_notMem hx] at h

namespace IsMorse

variable (hM : M.IsMorse d) (hd : IsDifferential c deg d)
include hM hd

theorem rel_up [Nontrivial R] {a : P} (ha : a ∈ M.lower) : c.Rel (deg (M.up a)) (deg a) :=
  hd.rel _ _ (hM.isUnit a ha).ne_zero

theorem rel_matchedHomotopy {x y : P} (h : weight (M.matchedHomotopy d) x y ≠ 0) :
    c.Rel (deg y) (deg x) := by
  have : Nontrivial R := nontrivial_of_ne _ _ h
  obtain ⟨hx, rfl⟩ := weight_matchedHomotopy h
  exact hM.rel_up hd hx

theorem rel_morseSeries {x y : P} (h : weight (M.morseSeries d) x y ≠ 0) :
    c.Rel (deg x) (deg y) := by
  have step : ∀ x y, (∀ a ∈ M.lower, weight (d - M.matchedPart d) x a ≠ 0 →
      weight (M.morseSeries d) (M.up a) y ≠ 0 → c.Rel (deg (M.up a)) (deg y)) →
        weight (M.morseSeries d) x y ≠ 0 → c.Rel (deg x) (deg y) := by
    intro x y ih h
    rw [weight, hM.morseSeries_apply, Finsupp.sub_apply] at h
    by_cases h1 : weight (d - M.matchedPart d) x y = 0
    · rw [← weight_def, h1, zero_sub, neg_ne_zero] at h
      obtain ⟨z, hz, hzy⟩ := exists_weight_ne_zero h
      obtain ⟨a, ha, haz⟩ := exists_weight_ne_zero hz
      have hr := hM.rel_matchedHomotopy hd haz
      obtain ⟨hal, rfl⟩ := weight_matchedHomotopy haz
      have e : deg x = deg (M.up a) := c.prev_eq (hd.rel _ _ (weight_of_unmatched ha)) hr
      rw [e]
      exact ih a hal ha hzy
    · exact hd.rel _ _ (weight_of_unmatched h1)
  have key : ∀ a, a ∈ M.lower → weight (M.morseSeries d) (M.up a) y ≠ 0 →
      c.Rel (deg (M.up a)) (deg y) := by
    intro a
    induction a using hM.wellFounded.induction with
    | _ a ih =>
      exact fun ha => step _ _ fun a' ha' h' =>
        ih a' ⟨ha', ha, (weight_unmatched_up_ne_zero_iff ha).mp h'⟩ ha'
  exact step x y (fun a ha _ => key a ha) h

/-- The Morse differential is a differential of the same shape as `d`. -/
theorem isDifferential_morseDifferential :
    IsDifferential c (fun s : M.critical => deg s) (M.morseDifferential d) where
  comp_self := hM.morseDifferential_comp_self hd.comp_self
  rel s t h := by
    obtain ⟨y, h1, hy⟩ := exists_of_weight_comp_ne_zero h
    obtain ⟨x, hx, hxy⟩ := exists_of_weight_comp_ne_zero h1
    obtain rfl := weight_criticalIncl hx
    obtain rfl := weight_criticalProj hy
    exact hM.rel_morseSeries hd hxy

theorem deg_contraction_incl (s : M.critical) (y : P)
    (h : weight (hM.contraction hd.comp_self).incl s y ≠ 0) : deg y = deg s := by
  rw [contraction_incl, weight_sub] at h
  by_cases h1 : weight (M.criticalIncl R) s y = 0
  · rw [h1, zero_sub, neg_ne_zero] at h
    obtain ⟨z, hz, hzy⟩ := exists_of_weight_comp_ne_zero h
    obtain ⟨x, hx, hxz⟩ := exists_of_weight_comp_ne_zero hz
    obtain rfl := weight_criticalIncl hx
    exact c.prev_eq (hM.rel_matchedHomotopy hd hzy) (hM.rel_morseSeries hd hxz)
  · rw [weight_criticalIncl h1]

theorem deg_contraction_proj (x : P) (t : M.critical)
    (h : weight (hM.contraction hd.comp_self).proj x t ≠ 0) : deg t = deg x := by
  rw [contraction_proj, weight_sub] at h
  by_cases h1 : weight (M.criticalProj R) x t = 0
  · rw [h1, zero_sub, neg_ne_zero] at h
    obtain ⟨z, hz, hzt⟩ := exists_of_weight_comp_ne_zero h
    obtain ⟨y, hy, hyz⟩ := exists_of_weight_comp_ne_zero hz
    obtain rfl := weight_criticalProj hzt
    exact c.next_eq (hM.rel_morseSeries hd hyz) (hM.rel_matchedHomotopy hd hy)
  · rw [weight_criticalProj h1]

theorem rel_contraction_homotopy (x y : P)
    (h : weight (hM.contraction hd.comp_self).homotopy x y ≠ 0) : c.Rel (deg y) (deg x) := by
  rw [contraction_homotopy, weight_sub] at h
  by_cases h1 : weight (M.matchedHomotopy d) x y = 0
  · rw [h1, zero_sub, neg_ne_zero] at h
    obtain ⟨z, hz, hzy⟩ := exists_of_weight_comp_ne_zero h
    obtain ⟨w, hw, hwz⟩ := exists_of_weight_comp_ne_zero hz
    have e : deg y = deg w :=
      c.prev_eq (hM.rel_matchedHomotopy hd hzy) (hM.rel_morseSeries hd hwz)
    rw [e]
    exact hM.rel_matchedHomotopy hd hw
  · exact hM.rel_matchedHomotopy hd h1

/-! ### The Morse complex -/

/-- **The Morse complex.** In degree `i` it is the free module on the critical elements of degree
`i`; the coefficients of its differential are the sums of the weights of alternating paths
(`IsMorse.morseComplex_d_apply`). -/
noncomputable def morseComplex : HomologicalComplex (ModuleCat.{max u v} R) c :=
  freeComplex c (fun s : M.critical => deg s) (M.morseDifferential d)
    (hM.isDifferential_morseDifferential hd)

theorem morseComplex_X (i : I) :
    (hM.morseComplex hd).X i = ModuleCat.of R ({s : M.critical // deg s = i} →₀ R) := rfl

theorem morseComplex_d_hom (i j : I) : ((hM.morseComplex hd).d i j).hom =
    component (fun s : M.critical => deg s) (fun s : M.critical => deg s)
      (M.morseDifferential d) i j := rfl

/-- **The differential of the Morse complex**: the coefficient of `t` in the boundary of `s` is the
sum of the weights of all alternating paths from `s` to `t`. -/
theorem morseComplex_d_apply {i j : I} (s : {s : M.critical // deg s = i})
    (t : {t : M.critical // deg t = j}) :
    (show {t : M.critical // deg t = j} →₀ R from
      ((hM.morseComplex hd).d i j).hom (single s (1 : R))) t =
        ∑ᶠ l ∈ {l | M.IsAlternatingPath (weight d) (s : P) l t}, M.pathWeight (weight d) s l t := by
  rw [← hM.morseDifferential_apply]
  exact weight_component _ s t

/-- **The main theorem of algebraic Morse theory, as a homotopy equivalence.** The complex of `d` is
homotopy equivalent to the Morse complex. -/
noncomputable def homotopyEquiv :
    HomotopyEquiv (freeComplex c deg d hd) (hM.morseComplex hd) :=
  let k := hM.contraction hd.comp_self
  have hd' := hM.isDifferential_morseDifferential hd
  have hdeg : ∀ x y, weight (k.incl ∘ₗ k.proj) x y ≠ 0 → deg y = deg x := fun x y h => by
    obtain ⟨z, hz, hzy⟩ := exists_of_weight_comp_ne_zero h
    exact (hM.deg_contraction_incl hd z y hzy).trans (hM.deg_contraction_proj hd x z hz)
  have hcomm : d ∘ₗ k.incl ∘ₗ k.proj = (k.incl ∘ₗ k.proj) ∘ₗ d := by
    rw [k.dM_comp_incl_assoc, LinearMap.comp_assoc, k.proj_comp_dM]
  { hom := freeComplexMap hd hd' k.proj (hM.deg_contraction_proj hd) k.proj_comp_dM.symm
    inv := freeComplexMap hd' hd k.incl (hM.deg_contraction_incl hd) k.dM_comp_incl
    homotopyHomInvId := by
      refine (Homotopy.ofEq (freeComplexMap_comp hd hd' hd (hM.deg_contraction_proj hd)
        k.proj_comp_dM.symm (hM.deg_contraction_incl hd) k.dM_comp_incl hdeg hcomm rfl)).trans
        (Homotopy.trans (Homotopy.symm ?_) (Homotopy.ofEq
          (freeComplexMap_id hd deg_eq_of_weight_id)))
      refine freeComplexHomotopy hd hd deg_eq_of_weight_id _ hdeg hcomm k.homotopy
        (hM.rel_contraction_homotopy hd) ?_
      rw [k.dM_comp_homotopy_add_homotopy_comp_dM]
      exact LinearMap.ext fun v => (sub_add_cancel v _).symm
    homotopyInvHomId := Homotopy.ofEq
      ((freeComplexMap_comp hd' hd hd' (hM.deg_contraction_incl hd) k.dM_comp_incl
        (hM.deg_contraction_proj hd) k.proj_comp_dM.symm deg_eq_of_weight_id
        (by rw [LinearMap.comp_id, LinearMap.id_comp]) k.proj_comp_incl).trans
        (freeComplexMap_id hd' deg_eq_of_weight_id)) }

/-- The homology of the complex of `d` is that of the Morse complex. -/
noncomputable def homologyIso (i : I) :
    (freeComplex c deg d hd).homology i ≅ (hM.morseComplex hd).homology i :=
  (hM.homotopyEquiv hd).toHomologyIso i

/-- If there are no critical elements of degree `i`, then the homology in degree `i` is zero. -/
theorem isZero_homology {i : I} (h : ∀ s ∈ M.critical, deg s ≠ i) :
    IsZero ((freeComplex c deg d hd).homology i) := by
  refine IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ?_) (hM.homologyIso hd i)
  have : Subsingleton ({s : M.critical // deg s = i} →₀ R) := by
    have : IsEmpty {s : M.critical // deg s = i} := ⟨fun s => h _ s.1.2 s.2⟩
    infer_instance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R ({s : M.critical // deg s = i} →₀ R))

/-- If the Morse differential vanishes on the critical elements of degree `i`, and no critical
element of degree `i` occurs in the Morse differential of another one, then the homology in degree
`i` is free with the critical elements of degree `i` as basis. -/
noncomputable def homologyIsoFree {i : I}
    (h₁ : ∀ s t : M.critical, deg t = i → weight (M.morseDifferential d) s t = 0)
    (h₂ : ∀ s t : M.critical, deg s = i → weight (M.morseDifferential d) s t = 0) :
    (freeComplex c deg d hd).homology i ≅
      ModuleCat.of R ({s : M.critical // deg s = i} →₀ R) :=
  have e₁ : ∀ j, (hM.morseComplex hd).d j i = 0 := fun _ =>
    ModuleCat.hom_ext (component_eq_zero fun s t _ ht => h₁ s t ht)
  have e₂ : ∀ j, (hM.morseComplex hd).d i j = 0 := fun _ =>
    ModuleCat.hom_ext (component_eq_zero fun s t hs _ => h₂ s t hs)
  hM.homologyIso hd i ≪≫
    ((hM.morseComplex hd).isoHomologyπ _ i rfl (e₁ _)).symm ≪≫
      (hM.morseComplex hd).iCyclesIso i _ rfl (e₂ _)

section Basis

omit hM hd

variable (K : HomologicalComplex (ModuleCat.{max u v} R) c)
  (b : ∀ i, Basis {x // deg x = i} R (K.X i))

/-- **The main theorem of algebraic Morse theory for complexes with bases.** A complex of free
modules with bases that are indexed by the elements of the graded poset `P` is homotopy equivalent
to the Morse complex of each Morse matching on `P`. -/
noncomputable def homotopyEquivOfBasis (hM : M.IsMorse (totalDifferential K b)) :
    HomotopyEquiv K (hM.morseComplex (isDifferential_totalDifferential K b)) :=
  (HomotopyEquiv.ofIso (isoFreeComplex K b)).trans (hM.homotopyEquiv _)

/-- The homology of a complex with bases is that of the Morse complex. -/
noncomputable def homologyIsoOfBasis (hM : M.IsMorse (totalDifferential K b)) (i : I) :
    K.homology i ≅ (hM.morseComplex (isDifferential_totalDifferential K b)).homology i :=
  (hM.homotopyEquivOfBasis K b).toHomologyIso i

end Basis

end IsMorse

end PosetMatching

end TopComb
