module

public import TopComb.CliffordClasses.SphereBundles
public import TopComb.Volovikov.FieldAcyclic
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.PowerRings

/-!
# Fibre classes of a sphere bundle with a section

Let `ν` be a real vector bundle of rank `r > 0` over `B`, `π : W = S(ν ⊕ ℝ) → B` and `K` a field. A
*fibre class* is an element `u ∈ H^r(W; K)` that vanishes on the section `s = -1` and is nonzero on
every fibre. No orientation of `ν` is needed for the following consequences of the Leray–Hirsch
theorem for local products.

* `ProjectionBundle.HasRank.bijective_classSum_sph`: for a sphere bundle with fibre `S^r` and a
  class that is nonzero on the fibres, `(a, b) ↦ π^*a + π^*b · u` is an isomorphism;
* `IsFibreClass.existsUnique`: every element of the even cohomology of `W` that vanishes on the
  section is `u π^*(a)` for a unique `a` in the even cohomology of `B`;
* `IsFibreClass.pullback`: fibre classes are stable under pullbacks.
-/

@[expose] public section

noncomputable section

open Topology Module CategoryTheory TauCeti
open TopComb.FramedManifolds

namespace TopComb

namespace ProjectionBundle

section Sphere

variable {K : Type} [Field K] {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r : ℕ}

/-- The degrees `0` and `r` of the classes `1` and `u`. -/
abbrev capDegree (r : ℕ) : Fin 2 → ℕ := ![0, r]

/-- The sphere `S^r` as an object of the category of topological spaces. -/
abbrev sphTop (r : ℕ) : TopCat.{0} := TopCat.of (FramedManifolds.Sph r)

/-- The classes `1` and `u`. -/
def capClasses {W : TopCat.{0}} (u : CohomologyGroup K W r) :
    ∀ i, CohomologyGroup K W (capDegree r i) :=
  Fin.cons (α := fun i ↦ CohomologyGroup K W (capDegree r i)) cohomologyOne
    (Fin.cons (α := fun i ↦ CohomologyGroup K W (capDegree r i.succ)) u finZeroElim)

theorem cohomologyMap_capClasses {W W' : TopCat.{0}} (f : W' ⟶ W) (u : CohomologyGroup K W r) :
    ∀ i, cohomologyMap f (capDegree r i) (capClasses u i) = capClasses (cohomologyMap f r u) i
  | 0 => cohomologyMap_one f
  | 1 => rfl

/-- The classes `1` and `a ≠ 0` are a basis of the cohomology of the sphere `S^r`, `r > 0`. -/
theorem basis_sph (hr : 0 < r) {a : CohomologyGroup K (sphTop r) r} (ha : a ≠ 0) (p : ℕ) :
    LinearIndependent K (degreeFamily (H := CohomologyGroup K (sphTop r))
      (capClasses a) p) ∧ ⊤ ≤ Submodule.span K (Set.range
        (degreeFamily (H := CohomologyGroup K (sphTop r)) (capClasses a) p)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hS := hasSphereCohomology_sph (k := K) (n + 1) hr
  have key {H : Type} [AddCommGroup H] [Module K H] {J : Type} [Unique J] (f : J → H)
      (h₁ : finrank K H = 1) (h₂ : f default ≠ 0) :
      LinearIndependent K f ∧ ⊤ ≤ Submodule.span K (Set.range f) := by
    refine ⟨LinearIndependent.of_subsingleton default h₂, ?_⟩
    rw [Set.range_unique, (finrank_eq_one_iff_of_ne_zero _ h₂).1 h₁]
  by_cases h0 : p = 0
  · subst h0
    let _ : Unique (DegreeIndex (capDegree (n + 1)) 0) :=
      ⟨⟨⟨0, rfl⟩⟩, by
        rintro ⟨i, hi⟩
        refine Subtype.ext ?_
        fin_cases i
        · rfl
        · exact absurd hi (by simp)⟩
    exact key _ ((Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one
      (k := K) (sphTop (n + 1))).1 (pathConnectedSpace_sph n))
        (cohomologyOne_ne_zero_of_ne_zero ha)
  · by_cases h1 : p = n + 1
    · subst h1
      let _ : Unique (DegreeIndex (capDegree (n + 1)) (n + 1)) :=
        ⟨⟨⟨1, rfl⟩⟩, by
          rintro ⟨i, hi⟩
          refine Subtype.ext ?_
          fin_cases i
          · exact absurd hi (by simp)
          · rfl⟩
      exact key _ hS.finrank_eq ha
    · have : IsEmpty (DegreeIndex (capDegree (n + 1)) p) := ⟨by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact h0 hi.symm
        · exact h1 hi.symm⟩
      have := hS.subsingleton p h0 h1
      exact ⟨linearIndependent_empty_type, fun x _ ↦ by
        rw [Subsingleton.elim (α := AbsH K (FramedManifolds.Sph (n + 1)) p) x 0]
        exact Submodule.zero_mem _⟩

/-- **The Leray–Hirsch theorem for sphere bundles.** Let `E` have rank `r + 1`, `r > 0`, and let the
class `u ∈ H^r(S(E); K)` be nonzero over every point. Then every element of `H*(S(E); K)` is
uniquely of the form `π^*a + π^*b · u`. -/
theorem HasRank.bijective_classSum_sph (hE : E.HasRank (r + 1)) (hr : 0 < r)
    (u : CohomologyGroup K (TopCat.of E.Sph) r)
    (hu : ∀ x, ∃ (Z : Type) (_ : TopologicalSpace Z) (j : C(Z, E.Sph)), (∀ z, (j z).pt = x) ∧
      absPull (k := K) j r u ≠ 0) :
    Function.Bijective (classSum (TopCat.ofHom E.sphBase) (capClasses u)) := by
  choose U hUo hxU hU using hE.exists_pairChart
  let c' : ∀ i, PairCohomology.Group K (emptyPair (TopCat.of E.Sph)) (capDegree r i) :=
    fun i ↦ (emptyPairEquiv K _ (capDegree r i)).symm (capClasses u i)
  have h₀ : ⇑(classSum (TopCat.ofHom E.sphBase) (capClasses u)) =
      PairCohomology.forget K (emptyPair (TopCat.of E.Sph)) ∘
        pairClassSum (P := emptyPair (TopCat.of E.Sph)) (TopCat.ofHom E.sphBase) c' :=
    funext fun a ↦ (forget_pairClassSum _ _ a).symm
  rw [h₀]
  refine (bijective_forget_emptyPair _).comp (bijective_pairClassSum _ _ fun m ↦
    bijective_pairLerayHirsch_of_localProduct (A := ∅) (F := sphTop r)
      (TopCat.ofHom E.sphBase) ∅ _ (V := U) hUo
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩) (fun T _ hT ↦ ?_) m)
  obtain ⟨i, hi⟩ := hT
  obtain ⟨C⟩ := hU i T hi
  refine ⟨C, fun x p ↦ ?_⟩
  let F : C(FramedManifolds.Sph r, E.Sph) := ⟨fun y ↦ (C.total (x, y)).val, by fun_prop⟩
  have hF : absPull (k := K) F r u ≠ 0 := by
    obtain ⟨Z, _, j, hj, hj'⟩ := hu (C.baseHomeo x).val
    have hjT : ∀ z, j z ∈ (TopCat.ofHom E.sphBase : TopCat.of E.Sph ⟶ TopCat.of X) ⁻¹' T :=
      fun z ↦ by
        change (j z).pt ∈ T
        rw [hj]
        exact (C.baseHomeo x).2
    let g : C(Z, FramedManifolds.Sph r) := ⟨fun z ↦ (C.total.symm ⟨j z, hjT z⟩).2, by fun_prop⟩
    have hg : F.comp g = j := ContinuousMap.ext fun z ↦ by
      have h₁ : (C.total.symm ⟨j z, hjT z⟩).1 = x := C.baseHomeo.injective (Subtype.ext (by
        rw [← C.proj, C.total.apply_symm_apply]
        exact hj z))
      have h₂ : (x, (C.total.symm ⟨j z, hjT z⟩).2) = C.total.symm ⟨j z, hjT z⟩ :=
        Prod.ext h₁.symm rfl
      change (C.total (x, (C.total.symm ⟨j z, hjT z⟩).2)).val = j z
      rw [h₂, C.total.apply_symm_apply]
    intro h
    refine hj' ?_
    rw [← hg, ← absPull_absPull, h, map_zero]
  let f := degreeFamily (H := PairCohomology.Group K (emptyPair (sphTop r)))
    (fun i ↦ TopPair.singularCohomologyMap (C.fiber x) (capDegree r i) (c' i)) p
  have h₁ : (fun i ↦ TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (C.fiber x) p
        (degreeFamily (H := PairCohomology.Group K (emptyPair (TopCat.of E.Sph))) c' p i)) = f :=
    funext fun i ↦ map_degreeFamily (H := PairCohomology.Group K (emptyPair (TopCat.of E.Sph)))
      (H' := PairCohomology.Group K (emptyPair (sphTop r)))
      (fun p ↦ TopPair.singularCohomologyMap (C.fiber x) p) c' p i
  have h₂ : emptyPairEquiv K (sphTop r) p ∘ f =
      degreeFamily (H := CohomologyGroup K (sphTop r)) (capClasses (absPull F r u)) p := by
    refine funext fun i ↦ (map_degreeFamily
      (H := PairCohomology.Group K (emptyPair (sphTop r)))
      (H' := CohomologyGroup K (sphTop r))
      (fun p ↦ emptyPairEquiv K (sphTop r) p) _ p i).trans ?_
    refine congrArg (fun c' : ∀ i, CohomologyGroup K (sphTop r) (capDegree r i) ↦
      degreeFamily c' p i) (funext fun i ↦ ?_)
    refine (emptyPairEquiv_map (C.fiber x) (capDegree r i) _).trans
      ((congrArg _ (LinearEquiv.apply_symm_apply _ (capClasses u i))).trans ?_)
    have hFx : TopPair.Hom.fst (C.fiber x) = TopCat.ofHom F :=
      TopCat.ext fun y ↦ TopPair.ofSubsetMap_fst_apply _ _ y
    rw [hFx]
    exact cohomologyMap_capClasses _ u i
  have h₃ := basis_sph hr hF p
  rw [← h₂] at h₃
  rw [h₁]
  refine ⟨(LinearMap.linearIndependent_iff (emptyPairEquiv K (sphTop r) p).toLinearMap
    (LinearEquiv.ker _)).1 h₃.1, fun y _ ↦ ?_⟩
  have h₄ := h₃.2 (Submodule.mem_top (x := emptyPairEquiv K (sphTop r) p y))
  rw [Set.range_comp] at h₄
  obtain ⟨z, hz, hyz⟩ :=
    (Submodule.span_image (emptyPairEquiv K (sphTop r) p).toLinearMap).le h₄
  exact (emptyPairEquiv K (sphTop r) p).injective hyz ▸ hz

end Sphere

/-! ### Fibre classes -/

section Cap

/-- The homomorphism of the even cohomology rings of a continuous map. -/
abbrev evenPull {K : Type} [CommRing K] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    EvenCohomology K (TopCat.of Y) →ₐ[K] EvenCohomology K (TopCat.of X) :=
  evenMap (TopCat.ofHom f)

theorem evenPull_evenPull {K : Type} [CommRing K] {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (a : EvenCohomology K (TopCat.of Z)) :
    evenPull f (evenPull g a) = evenPull (g.comp f) a :=
  (evenMap_comp (TopCat.ofHom f) (TopCat.ofHom g) a).symm

variable {K : Type} [Field K] {B B' V : Type} [TopologicalSpace B] [TopologicalSpace B']
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ν : ProjectionBundle B V} {m : ℕ}

/-- **Fibre classes.** A class `u` of degree `2m` on `S(ν ⊕ ℝ)` that vanishes on the section
`s = -1` and is nonzero on every fibre. -/
structure IsFibreClass (ν : ProjectionBundle B V) (m : ℕ)
    (u : EvenCohomology K (TopCat.of ν.Cap)) : Prop where
  homogeneous : ∃ a, evenClass (even_two_mul m) a = u
  south : evenPull (Cap.south ν) u = 0
  fibre : ∀ b, evenPull (Cap.pullMap (.const PUnit b)) u ≠ 0

variable {u : EvenCohomology K (TopCat.of ν.Cap)}

/-- The pullback of a fibre class is a fibre class. -/
theorem IsFibreClass.pullback (h : IsFibreClass ν m u) (g : C(B', B)) :
    IsFibreClass (ν.pullback g) m (evenPull (Cap.pullMap g) u) where
  homogeneous := by
    obtain ⟨a, rfl⟩ := h.homogeneous
    exact ⟨_, (evenMap_evenClass _ _ a).symm⟩
  south := by
    rw [evenPull_evenPull, Cap.pullMap_comp_south, ← evenPull_evenPull, h.south, map_zero]
  fibre b := by
    rw [evenPull_evenPull]
    exact h.fibre (g b)

variable [FiniteDimensional ℝ V]

/-- **Leray–Hirsch for fibre classes.** Every element of the even cohomology of `S(ν ⊕ ℝ)` that
vanishes on the section `s = -1` is `u π^*(a)` for a unique element `a` of the even cohomology of
the base. -/
theorem IsFibreClass.existsUnique (h : IsFibreClass ν m u) (hν : ν.HasRank (2 * m)) (hm : 0 < m)
    {y : EvenCohomology K (TopCat.of ν.Cap)} (hy : evenPull (Cap.south ν) y = 0) :
    ∃! a : EvenCohomology K (TopCat.of B), y = u * evenPull (Cap.toBase ν) a := by
  obtain ⟨u', rfl⟩ := h.homogeneous
  have hb : Function.Bijective (classSum (TopCat.ofHom (Cap.toBase ν)) (capClasses u')) := by
    refine hν.sum_line.bijective_classSum_sph (by omega) u' fun b ↦
      ⟨_, _, Cap.pullMap (.const PUnit b), fun _ ↦ rfl, fun h' ↦ h.fibre b ?_⟩
    rw [evenPull, evenMap_evenClass]
    exact (congrArg _ h').trans (map_zero _)
  have key (a) : classSum (TopCat.ofHom (Cap.toBase ν)) (capClasses u') a =
      cohomologyRingMap (TopCat.ofHom (Cap.toBase ν)) (a 0) +
        cohomologyRingMap (TopCat.ofHom (Cap.toBase ν)) (a 1) * cohomologyOf (2 * m) u' := by
    rw [classSum_apply, Fin.sum_univ_two]
    exact congrArg (· + _) (mul_one _)
  have hs (a : CohomologyRing K (TopCat.of B)) : cohomologyRingMap (TopCat.ofHom (Cap.south ν))
      (cohomologyRingMap (TopCat.ofHom (Cap.toBase ν)) a) = a := by
    rw [← cohomologyRingMap_comp]
    exact cohomologyRingMap_id a
  have hu' : cohomologyRingMap (TopCat.ofHom (Cap.south ν)) (cohomologyOf (2 * m) u') = 0 :=
    congrArg EvenCohomology.val h.south
  obtain ⟨a, ha⟩ := hb.2 y.val
  rw [key] at ha
  have h0 : a 0 = 0 := by
    have h₁ := congrArg (cohomologyRingMap (TopCat.ofHom (Cap.south ν))) ha
    rw [map_add, map_mul, hs, hu', mul_zero, add_zero] at h₁
    exact h₁.trans (congrArg EvenCohomology.val hy)
  rw [h0, map_zero, zero_add] at ha
  have huniq (b b' : CohomologyRing K (TopCat.of B))
      (hb' : cohomologyRingMap (TopCat.ofHom (Cap.toBase ν)) b * cohomologyOf (2 * m) u' =
        cohomologyRingMap (TopCat.ofHom (Cap.toBase ν)) b' * cohomologyOf (2 * m) u') : b = b' := by
    have h₁ := @hb.1 ![0, b] ![0, b'] (by
      rw [key, key]
      exact congrArg _ hb')
    exact congrFun h₁ 1
  have heven : ∀ n, Odd n → a 1 n = 0 := fun n hn ↦ by
    have h₁ : cohomologyRingMap (TopCat.ofHom (Cap.toBase ν)) (cohomologyOf n (a 1 n)) *
        cohomologyOf (2 * m) u' = 0 := by
      rw [cohomologyRingMap_of]
      refine cohomologyRing_ext fun q ↦ ?_
      rw [cohomologyOf_mul rfl]
      by_cases hq : q = n + 2 * m
      · subst hq
        rw [cohomologyOf_apply_same]
        have h₂ := congrArg (fun z : CohomologyRing K _ ↦ z (n + 2 * m)) ha
        simp only at h₂
        rw [mul_homogeneous_apply rfl, cohomologyRingMap_apply,
          y.val_apply_of_odd (hn.add_even (even_two_mul m))] at h₂
        exact h₂
      · rw [cohomologyOf_apply_of_ne hq]
        rfl
    have h₂ := huniq _ 0 (h₁.trans (by rw [map_zero, zero_mul]))
    exact (cohomologyOf_apply_same n _).symm.trans (congrArg (fun z : CohomologyRing K _ ↦ z n) h₂)
  refine ⟨⟨a 1, heven⟩, EvenCohomology.val_injective ?_, fun b hb' ↦
    EvenCohomology.val_injective (huniq _ _ ?_)⟩
  · rw [mul_comm]
    exact ha.symm
  · exact (congrArg EvenCohomology.val (hb'.trans (mul_comm _ _))).symm.trans ha.symm

/-- The product with a fibre class is injective on the classes of the base. -/
theorem IsFibreClass.mul_injective (h : IsFibreClass ν m u) (hν : ν.HasRank (2 * m)) (hm : 0 < m)
    {a b : EvenCohomology K (TopCat.of B)}
    (hab : u * evenPull (Cap.toBase ν) a = u * evenPull (Cap.toBase ν) b) : a = b :=
  (h.existsUnique hν hm (y := u * evenPull (Cap.toBase ν) b) (by
    rw [map_mul, h.south, zero_mul])).unique hab.symm rfl

end Cap

end ProjectionBundle

end TopComb
