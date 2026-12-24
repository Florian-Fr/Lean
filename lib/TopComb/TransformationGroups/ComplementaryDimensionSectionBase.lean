module

public import TopComb.Cohomology.LerayHirschProduct
public import TopComb.TransformationGroups.ComplementaryDimensionSectionAcyclic
public import TopComb.TransformationGroups.ComplementaryDimensionSectionBundle

/-!
# The base of a bundle whose fibre carries the homology is acyclic

Let `q : E → X` be locally trivial with fibre `F` over a path connected, locally path connected
space `X`, and suppose that for one point `x₀` the inclusion `q⁻¹(x₀) → E` is an isomorphism in
integral singular homology. If `F` has finite-dimensional
cohomology over every field in every degree, then `X` is acyclic over the integers.

Over a field `k`, a basis of `H^*(E; k)` restricts to a basis of the cohomology of every fibre, and
the Leray–Hirsch theorem applies. For `y ∈ H^a(X; k)`, `a > 0`, the class `q^* y` restricts to zero
on a fibre, hence is zero; so `y ⊗ c ↦ q^* y ⌣ c = 0` for a basis element `c` of degree zero, and
`y = 0`.

This is the argument for the acyclicity of the orbit space of the nonfixed points in
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.2.1(c) (p. 230).

## Main results

* `TopComb.subsingleton_fieldCohomology_base`: the vanishing of `H^a(X; k)`, `a > 0`, for a field
  `k`.
* `TopComb.isSingularAcyclic_base`: the base is acyclic over `ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti Set Topology

namespace TopComb

section Field

variable (k : Type) [Field k]

/-- **Cohomology with coefficients in a field**, `H^p(Y; k)`. -/
abbrev fieldCohomology (Y : Type) [TopologicalSpace Y] (p : ℕ) :=
  (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p

variable {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- **The pull-back** `f^* : H^p(Z; k) → H^p(Y; k)` in cohomology with coefficients in a field. -/
def fieldPull (f : C(Y, Z)) (p : ℕ) : fieldCohomology k Z p →ₗ[k] fieldCohomology k Y p :=
  (TopCat.singularCohomologyMap (TopCat.ofHom f) p).hom

theorem fieldPull_comp (g : C(Z, W)) (f : C(Y, Z)) (p : ℕ) (a : fieldCohomology k W p) :
    fieldPull k (g.comp f) p a = fieldPull k f p (fieldPull k g p a) := by
  have h := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) (TopCat.ofHom f) (TopCat.ofHom g) p) a
  exact h

/-- **A map bijective in homology is bijective in cohomology**, over a field. -/
theorem bijective_fieldPull (f : C(Y, Z)) (p : ℕ)
    (h : Function.Bijective (ContinuousMap.singularHomologyMap k p f)) :
    Function.Bijective (fieldPull k f p) := by
  let e := LinearEquiv.ofBijective (ContinuousMap.singularHomologyMap k p f) h
  have hc : ⇑((TopCat.of Y).singularCohomologyDualEquiv (k := k) p) ∘ fieldPull k f p =
      ⇑e.dualMap ∘ ⇑((TopCat.of Z).singularCohomologyDualEquiv (k := k) p) :=
    funext fun α => TopCat.singularCohomologyDualEquiv_singularCohomologyMap (TopCat.ofHom f) p α
  refine (Function.Bijective.of_comp_iff'
    ((TopCat.of Y).singularCohomologyDualEquiv (k := k) p).bijective _).1 ?_
  rw [hc]
  exact e.dualMap.bijective.comp (LinearEquiv.bijective _)

/-- **A map through a point is zero in positive degrees.** -/
theorem fieldPull_const (z : Z) {p : ℕ} (hp : p ≠ 0) (a : fieldCohomology k Z p) :
    fieldPull k (ContinuousMap.const Y z) p a = 0 := by
  have h := TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (f := TopCat.ofHom (ContinuousMap.const Y z))
    ⟨z, ContinuousMap.Homotopic.refl _⟩ hp
  exact ConcreteCategory.congr_hom h a

variable {E X F : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace F]
  {q : C(E, X)}

/-- **A chart restricts to a subset of its domain**, with the factors exchanged. -/
theorem exists_restrict_chart_swap {V S : Set X} (hSV : S ⊆ V) (φ : F × V ≃ₜ q ⁻¹' V)
    (hφ : ∀ p, q (φ p) = p.2) : ∃ a : S × F ≃ₜ ↥(q ⁻¹' S),
      ∀ (x : S) (y : F), (a (x, y) : E) = φ (y, ⟨x, hSV x.2⟩) := by
  refine ⟨
    { toFun := fun z => ⟨φ (z.2, ⟨z.1, hSV z.1.2⟩), by
        rw [mem_preimage, hφ]; exact z.1.2⟩
      invFun := fun e => (⟨q e, e.2⟩, (φ.symm ⟨e, hSV e.2⟩).1)
      left_inv := fun z => Prod.ext (Subtype.ext (hφ _)) (by simp)
      right_inv := ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ _ => rfl⟩
  rintro ⟨e, he⟩
  have h₁ : φ.symm ⟨e, hSV he⟩ = ((φ.symm ⟨e, hSV he⟩).1, ⟨q e, hSV he⟩) :=
    Prod.ext rfl (Subtype.ext (by rw [← hφ, φ.apply_symm_apply]))
  exact Subtype.ext (by simp only [← h₁, φ.apply_symm_apply])

variable (hloc : ∀ x : X, ∃ (V : Set X) (φ : F × V ≃ₜ q ⁻¹' V), IsOpen V ∧ x ∈ V ∧
    ∀ p, q (φ p) = p.2)
  (hfib : ∀ (x : X) (n : ℕ),
    Function.Bijective (ContinuousMap.singularHomologyMap k n (fiberInclusion q x)))
include hloc hfib

/-- **The Leray–Hirsch isomorphism of a basis of the cohomology of the total space**, for a locally
trivial map the inclusions of whose fibres are homology isomorphisms. -/
theorem bijective_absLerayHirsch_of_fiber {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (b : ∀ p, Module.Basis (ι p) k (fieldCohomology k E p))
    (hF : ∀ p, Module.Finite k (fieldCohomology k F p)) (m : ℕ) :
    Function.Bijective (absLerayHirsch (ModuleCat.of k k) (TopCat.of E) (TopCat.ofHom q)
      (fun p i => b p i) m) := by
  choose V φ hV hx hφ using hloc
  refine bijective_absLerayHirsch_of_localProduct (TopCat.ofHom q) (TopCat.of F) _ hF hV
    (iUnion_eq_univ_iff.2 fun x => ⟨x, hx x⟩) ?_ m
  rintro S - ⟨x₀, hS⟩
  obtain ⟨a, ha⟩ := exists_restrict_chart_swap hS (φ x₀) (hφ x₀)
  refine ⟨TopCat.of S, (TopCat.isoOfHomeo a).hom, 𝟙 _, inferInstance, inferInstance,
    TopCat.ext fun z => Subtype.ext ?_, fun x p => ?_⟩
  · exact (congrArg q (ha z.1 z.2)).trans (hφ x₀ _)
  have hg : TopCat.prodFiberInclusion (TopCat.of S) (TopCat.of F) x ≫
      (TopCat.isoOfHomeo a).hom ≫ TopCat.ofHom (ContinuousMap.subtypeVal _) =
        TopCat.ofHom (chartFiberMap (φ x₀) ⟨x, hS x.2⟩) :=
    TopCat.ext fun y => by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        TopCat.prodFiberInclusion_apply]
      exact ha x y
  rw [hg]
  have hb := bijective_fieldPull k (chartFiberMap (φ x₀) ⟨x, hS x.2⟩) p
    ((bijective_fiber_iff_chart k p (φ x₀) (hφ x₀) _).1 (hfib _ p))
  let e := LinearEquiv.ofBijective (fieldPull k (chartFiberMap (φ x₀) ⟨x, hS x.2⟩) p) hb
  exact ⟨((b p).map e).linearIndependent, ((b p).map e).span_eq.ge⟩

/-- **The cohomology of the base over a field vanishes in positive degrees**, for a locally trivial
map with nonempty total space the inclusions of whose fibres are homology isomorphisms and whose
fibre has finite-dimensional cohomology in every degree. -/
theorem subsingleton_fieldCohomology_base [Nonempty E]
    (hF : ∀ p, Module.Finite k (fieldCohomology k F p)) {m : ℕ} (hm : m ≠ 0) :
    Subsingleton (fieldCohomology k X m) := by
  classical
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  have hE : ∀ p, Module.Finite k (fieldCohomology k E p) := fun p => by
    obtain ⟨V, φ, -, hx, hφ⟩ := hloc (q e₀)
    have := hF p
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_fieldPull k
      (chartFiberMap φ ⟨q e₀, hx⟩) p
        ((bijective_fiber_iff_chart k p φ hφ _).1 (hfib _ p)))).symm
  have hLH := bijective_absLerayHirsch_of_fiber k hloc hfib
    (fun p => Module.finBasis k (fieldCohomology k E p)) hF m
  -- the pull-back of a class of positive degree vanishes
  have hq : ∀ y : fieldCohomology k X m, fieldPull k q m y = 0 := fun y => by
    apply (bijective_fieldPull k _ m (hfib (q e₀) m)).1
    rw [← fieldPull_comp, map_zero]
    have hc : q.comp (fiberInclusion q (q e₀)) = ContinuousMap.const _ (q e₀) :=
      ContinuousMap.ext fun e => e.2
    rw [hc, fieldPull_const k _ hm]
  -- an element of the basis in degree zero
  have h0 : 0 < Module.finrank k (fieldCohomology k E 0) := by
    rw [Module.finrank_pos_iff]
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have h1 := (Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k
      (TopCat.of PUnit.{1})).1 (inferInstanceAs (PathConnectedSpace PUnit.{1}))
    have hs : Subsingleton (fieldCohomology k PUnit.{1} 0) := ⟨fun a b => by
      have hc : (ContinuousMap.const E PUnit.unit).comp (ContinuousMap.const PUnit.{1} e₀) =
          ContinuousMap.id PUnit.{1} := rfl
      have hid : ∀ a : fieldCohomology k PUnit.{1} 0,
          fieldPull k (ContinuousMap.id PUnit.{1}) 0 a = a := fun a =>
        ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := ModuleCat.of k k)
          (k := k) (M := ModuleCat.of k k) (TopCat.of PUnit.{1}) 0) a
      rw [← hid a, ← hid b, ← hc, fieldPull_comp, fieldPull_comp]
      exact congrArg _ (Subsingleton.elim _ _)⟩
    exact absurd ((Module.finrank_zero_of_subsingleton (R := k)
      (M := fieldCohomology k PUnit.{1} 0)).symm.trans h1) zero_ne_one
  refine subsingleton_of_forall_eq 0 fun y => ?_
  let j : LHIndex (fun p => Fin (Module.finrank k (fieldCohomology k E p))) m :=
    ⟨⟨(0, m), zero_add m⟩, ⟨0, h0⟩⟩
  have hj := absLerayHirsch_single (ModuleCat.of k k) (TopCat.of E) (TopCat.ofHom q)
    (fun p i => Module.finBasis k (fieldCohomology k E p) i) j y
  have hz : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
    (TopCat.ofHom q) j.1.1.2 y = 0 := hq y
  have hj0 : absLerayHirsch (ModuleCat.of k k) (TopCat.of E) (TopCat.ofHom q)
      (fun p i => Module.finBasis k (fieldCohomology k E p) i) m (Pi.single j y) = 0 := by
    refine hj.trans ((LinearMap.congr_fun (LinearMap.congr_arg hz) _).trans ?_)
    exact LinearMap.congr_fun (map_zero _) _
  have := hLH.1 (hj0.trans (map_zero _).symm)
  have h' := congrFun this j
  rw [Pi.single_eq_same] at h'
  exact h'

end Field

/-- **The base of a bundle whose fibre carries the homology is acyclic.** Let `q : E → X` be locally
trivial with fibre `F`, `X` path connected and locally path connected, and suppose that the
inclusion of the fibre over `x₀` is an isomorphism in integral singular homology. If the cohomology
of `F` over every field is finite-dimensional in every degree, then `X` is acyclic over the
integers, in singular cohomology and in singular homology. -/
theorem isSingularAcyclic_base {E X F : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace F] {q : C(E, X)} [Nonempty E] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ (V : Set X) (φ : F × V ≃ₜ q ⁻¹' V), IsOpen V ∧ x ∈ V ∧
      ∀ p, q (φ p) = p.2)
    (hF : ∀ (k : Type) [Field k] (p : ℕ), Module.Finite k (fieldCohomology k F p)) (x₀ : X)
    (h₀ : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (fiberInclusion q x₀)))) :
    Cech.IsSingularAcyclic X ∧ ∀ n : ℕ, 0 < n → IsZero (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  have hk : ∀ (k : Type) [Field k] (m : ℕ), 0 < m →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) := fun k _ m hm => ?_
  · exact ⟨isSingularAcyclic_of_fields X hk,
      fun n hn => isZero_singularHomology_int_of_fields (TopCat.of X) hk hn⟩
  exact Volovikov.isZero_singularHomology_of_subsingleton_singularCohomology k (TopCat.of X) m
    (subsingleton_fieldCohomology_base k hloc
      (fun x n => bijective_singularHomologyMap_fiber k n hloc
        (bijective_singularHomologyMap_of_restrictScalars k n _
          (isIso_singularHomology_of_int _ h₀ _ n)) x) (hF k) hm.ne')

end TopComb
