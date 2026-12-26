module

public import TopComb.Index.Products.HeightGE
public import TopComb.Index.Relations
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

/-!
# Cohomology classes and heights on path components

* `TopComb.Height.eq_zero_of_forall_pathComponent`: a singular cohomology class (with coefficients
  in `𝔽₂`) that restricts to zero on every path component is zero.
* `TopComb.Z2.pull_mono_eq_zero`: let `Z → D` be a principal `ℤˣ`-cover over `X → X/±`. If the
  height of `Z` is less than `m`, then `w₁(X)^m` pulls back to zero on `D`.
* `TopComb.Z2.isQuotientCoveringMap_of_isOpenMap`: an open surjective map whose fibers are the
  orbits of a free involution is a principal cover.
* `TopComb.Z2.HeightGE.exists_orbitComponent`: a free `ℤ/2`-space `X` of height at least `m`
  contains an invariant set of height at least `m` that is the preimage of a path component of
  `X/±`. Any two points of such a set are joined, up to sign, by a path in `X`
  (`TopComb.Z2.exists_path_of_mem_orbitComponent`).
-/

noncomputable section

open Set Topology CategoryTheory
open scoped Simplicial unitInterval

namespace TopComb.Height

open TauCeti
open TopComb.Postnikov (pull)

variable {X : Type} [TopologicalSpace X]

/-- The singular simplices of `X` as continuous maps. -/
private abbrev toMap {n : ℕ} (s : (Sing X) _⦋n⦌) := (TopCat.of X).toSSetObjEquiv _ s

/-- A vertex of a singular simplex. -/
private def basePt {n : ℕ} (s : (Sing X) _⦋n⦌) : X := toMap s (Classical.arbitrary _)

private theorem toMap_push (U : Set X) {n : ℕ} (s : (Sing U) _⦋n⦌) (i) :
    toMap ((incl U).app _ s) i = (toMap s i).val :=
  DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app (inc U) s) i

private theorem push_injective (U : Set X) (n : ℕ) :
    Function.Injective ((incl U).app (Opposite.op ⦋n⦌)) := by
  intro s t h
  refine ((TopCat.of U).toSSetObjEquiv _).injective (ContinuousMap.ext fun i => Subtype.ext ?_)
  have h1 := toMap_push U s i
  have h2 := toMap_push U t i
  rw [h] at h1
  exact h1.symm.trans h2

private theorem exists_push (U : Set X) {n : ℕ} (s : (Sing X) _⦋n⦌) (hs : ∀ i, toMap s i ∈ U) :
    ∃ t : (Sing U) _⦋n⦌, (incl U).app _ t = s := by
  refine ⟨((TopCat.of U).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm
    ⟨fun i => ⟨toMap s i, hs i⟩, (toMap s).continuous.subtype_mk _⟩, ?_⟩
  refine ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun i => ?_)
  change toMap _ i = toMap s i
  rw [toMap_push]
  exact congrArg Subtype.val
    (DFunLike.congr_fun (Equiv.apply_symm_apply ((TopCat.of U).toSSetObjEquiv _) _) i)

/-- **A class that vanishes on every path component is zero.** -/
theorem eq_zero_of_forall_pathComponent {n : ℕ} (c : H X n)
    (h : ∀ x : X, pull (ContinuousMap.subtypeVal (pathComponent x)) R n c = 0) : c = 0 := by
  classical
  obtain ⟨z, rfl⟩ := (Cx (Sing X)).moduleCat_homologyπ_surjective n c
  set m := (ComplexShape.up ℕ).prev n with hm
  -- A representative of each path component.
  let r (x : X) : X := (Quotient.mk (pathSetoid X) x).out
  have hr (x : X) : Joined (r x) x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (pathSetoid X) x))
  have hr' {x y : X} (hxy : Joined x y) : r x = r y := congrArg Quotient.out (Quotient.sound hxy)
  have hp (x : X) : ∃ p : (Cx (Sing (pathComponent x))).X m,
      (Cx (Sing (pathComponent x))).toCycles m n p =
        HomologicalComplex.cyclesMap (mapC (incl (pathComponent x))) n z := by
    have h1 : (Cx (Sing (pathComponent x))).homologyπ n
        (HomologicalComplex.cyclesMap (mapC (incl (pathComponent x))) n z) = 0 :=
      (ConcreteCategory.congr_hom
        (HomologicalComplex.homologyπ_naturality (mapC (incl (pathComponent x))) n) z).symm.trans
        (h x)
    exact ((Cx (Sing (pathComponent x))).moduleCat_homologyπ_eq_zero_iff hm.symm _).1 h1
  choose p hp using hp
  let b (s : (Sing X) _⦋m⦌) : F :=
    if hs : ∀ i, toMap s i ∈ pathComponent (r (basePt s)) then
      valC _ m (p (r (basePt s))) (exists_push _ s hs).choose else 0
  have hsimplex {k : ℕ} (s : (Sing X) _⦋k⦌) (i) : toMap s i ∈ pathComponent (r (basePt s)) := by
    refine (hr _).trans ?_
    exact (PathConnectedSpace.joined (Classical.arbitrary _) i).map (toMap s).continuous
  have hb (x : X) (hx : r x = x) (t : (Sing (pathComponent x)) _⦋m⦌) :
      b ((incl (pathComponent x)).app _ t) = valC _ m (p x) t := by
    have hbase : r (basePt ((incl (pathComponent x)).app _ t)) = x := by
      rw [basePt, toMap_push]
      exact (hr' (toMap t _).2).symm.trans hx
    have key : ∀ (y : X) (_ : y = x)
        (hs : ∀ i, toMap ((incl (pathComponent x)).app _ t) i ∈ pathComponent y),
        valC _ m (p y) (exists_push _ _ hs).choose = valC _ m (p x) t := by
      rintro y rfl hs
      exact congrArg _ (push_injective _ _ (exists_push _ _ hs).choose_spec)
    exact (dite_eq_left (hsimplex _)).trans (key _ hbase (hsimplex _))
  obtain ⟨a, ha⟩ : ∃ a : (Cx (Sing X)).X m, valC (Sing X) m a = b := (valC (Sing X) m).surjective b
  refine ((Cx (Sing X)).moduleCat_homologyπ_eq_zero_iff hm.symm z).2 ⟨a, ?_⟩
  apply (Cx (Sing X)).moduleCat_iCycles_injective n
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  apply (valC (Sing X) n).injective
  funext s
  let x := r (basePt s)
  have hx : r x = x := hr' (hr _)
  obtain ⟨t, ht⟩ := exists_push (pathComponent x) s (hsimplex s)
  rw [← ht]
  let f := mapC (incl (pathComponent x))
  have hval (k : ℕ) (a : (Cx (Sing X)).X k) (t : (Sing (pathComponent x)) _⦋k⦌) :
      valC (Sing X) k a ((incl (pathComponent x)).app _ t) = valC _ k (f.f k a) t := by
    rw [SSet.cochainComplexMap_f_apply]
    exact (cochainValuesEquiv_chainComplexMap F R _ (incl (pathComponent x)) k _ t).symm
  have hfb : f.f m a = p x := by
    apply (valC _ m).injective
    funext t
    rw [← hval, ha]
    exact hb x hx t
  rw [hval, hval, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hfb]
  have h1 := congrArg ((Cx (Sing (pathComponent x))).iCycles n) (hp x)
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at h1
  rw [h1, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]

end TopComb.Height

namespace TopComb.Z2

open Height Height.DoubleCover
open TopComb.Postnikov (pull)

/-- An open surjective map whose fibers are the orbits of a free continuous action of `ℤˣ` on a
Hausdorff space is a principal cover. -/
theorem isQuotientCoveringMap_of_isOpenMap {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D]
    [MulAction ℤˣ Z] [T2Space Z] [ContinuousConstSMul ℤˣ Z] [IsCancelSMul ℤˣ Z] {q : Z → D}
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hq : ∀ x y, q x = q y ↔ x = y ∨ x = (-1 : ℤˣ) • y) : IsQuotientCoveringMap q ℤˣ where
  toIsQuotientMap := ho.isQuotientMap hc hs
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit {x y} := by
    rw [hq]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨1, one_smul _ _⟩, ⟨-1, rfl⟩]
    · rintro ⟨g, hg⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact Or.inl ((one_smul _ _).symm.trans hg).symm
      · exact Or.inr hg.symm
  disjoint := (isQuotientCoveringMap_orbitMap (X := Z)).disjoint

/-- `ht X ≥ m` through the class `w₁^m` of any principal cover, including `m = 0`. -/
theorem heightGE_of_mono_ne_zero {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction ℤˣ X] {q : C(X, B)} (hq : IsQuotientCoveringMap q ℤˣ) {m : ℕ}
    (h : mono (w₁ hq) m ≠ 0) : HeightGE X m := by
  refine (heightGE_iff_of_cover hq).2 ⟨?_, fun j hj hz => ?_⟩
  · by_contra hX
    rw [not_nonempty_iff] at hX
    have : IsEmpty B := ⟨fun b => hX.elim (hq.surjective b).choose⟩
    exact h (eq_zero_of_forall_pathComponent _ fun x => (IsEmpty.false x).elim)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact h (persist _ hz (by omega))

/-- **Pulling back powers of `w₁`.** Let `f : Z → X` be equivariant over `g : D → X/±`, where
`q : Z → D` is a principal cover. If the height of `Z` is less than `m`, then `w₁(X)^m` pulls back
to zero on `D`. -/
theorem pull_mono_eq_zero {X Z D : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace D] [MulAction ℤˣ X] [MulAction ℤˣ Z]
    (hX : IsQuotientCoveringMap (orbitMap X) ℤˣ) {q : C(Z, D)} (hq : IsQuotientCoveringMap q ℤˣ)
    (f : C(Z, X)) (g : C(D, Orbits X)) (hfg : ∀ z, orbitMap X (f z) = g (q z))
    (hf : ∀ z, f ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • f z) {m : ℕ} (hZ : ¬ HeightGE Z m) :
    pull g R m (mono (w₁ hX) m) = 0 := by
  rw [pull_mono]
  have h : pull g R 1 (w₁ hX) = w₁ hq := w₁_natural hq hX f g hfg hf
  rw [h]
  exact not_not.1 fun h0 => hZ (heightGE_of_mono_ne_zero hq h0)

/-- The preimage of a set of orbits, as an invariant set. -/
def orbitPreimage {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X] (C : Set (Orbits X)) :
    SubMulAction ℤˣ X :=
  ⟨orbitMap X ⁻¹' C, fun g x hx => by rwa [mem_preimage, orbitMap_smul]⟩

theorem mem_orbitPreimage {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X] {C : Set (Orbits X)}
    {x : X} : x ∈ orbitPreimage C ↔ orbitMap X x ∈ C := Iff.rfl

section Components

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X]

instance (A : SubMulAction ℤˣ X) : ContinuousConstSMul ℤˣ A :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

instance (A : SubMulAction ℤˣ X) : IsCancelSMul ℤˣ A where
  right_cancel' _ _ x h := IsCancelSMul.right_cancel _ _ x.1 (congrArg Subtype.val h)

theorem orbitMap_eq_iff {x y : X} : orbitMap X x = orbitMap X y ↔ x = y ∨ x = (-1 : ℤˣ) • y := by
  rw [(isQuotientCoveringMap_orbitMap (X := X)).apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g, hg⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl ((one_smul _ _).symm.trans hg).symm
    · exact Or.inr hg.symm
  · rintro (rfl | rfl)
    exacts [⟨1, one_smul _ _⟩, ⟨-1, rfl⟩]

/-- The orbit map restricted to the preimage of a set of orbits is a principal cover. -/
theorem isQuotientCoveringMap_restrictPreimage (C : Set (Orbits X)) :
    IsQuotientCoveringMap (fun x : orbitPreimage C => (⟨orbitMap X x, x.2⟩ : C)) ℤˣ := by
  have ho : IsOpenMap (orbitMap X) :=
    (isQuotientCoveringMap_orbitMap (X := X)).isCoveringMap.isOpenMap
  refine isQuotientCoveringMap_of_isOpenMap
    (((orbitMap X).continuous.comp continuous_subtype_val).subtype_mk _)
    (IsOpenMap.restrictPreimage ho C) ?_ fun x y => ?_
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := (isQuotientCoveringMap_orbitMap (X := X)).surjective c
    exact ⟨⟨x, hc⟩, rfl⟩
  · refine Subtype.ext_iff.trans ((orbitMap_eq_iff (X := X)).trans ?_)
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rfl

/-- If the invariant set over `C ⊆ X/±` has height less than `m`, then `w₁^m` restricts to zero
on `C`. -/
theorem pull_subtypeVal_mono_eq_zero {C : Set (Orbits X)} {m : ℕ}
    (h : ¬ HeightGE (orbitPreimage C) m) :
    pull (ContinuousMap.subtypeVal C) R m
      (mono (w₁ (isQuotientCoveringMap_orbitMap (X := X))) m) = 0 :=
  pull_mono_eq_zero isQuotientCoveringMap_orbitMap
    (q := ⟨_, (isQuotientCoveringMap_restrictPreimage C).continuous⟩)
    (isQuotientCoveringMap_restrictPreimage C) (ContinuousMap.subtypeVal _)
    (ContinuousMap.subtypeVal C) (fun _ => rfl) (fun _ => rfl) h

/-- **Heights and path components.** A free `ℤ/2`-space of height at least `m` contains the
preimage of a path component of the orbit space with height at least `m`. -/
theorem HeightGE.exists_orbitComponent {m : ℕ} (h : HeightGE X m) :
    ∃ b : Orbits X, HeightGE (orbitPreimage (pathComponent b)) m := by
  by_contra! hb
  exact h.mono_ne_zero (eq_zero_of_forall_pathComponent _ fun b =>
    pull_subtypeVal_mono_eq_zero (hb b))

/-- Two points over one path component of the orbit space are joined by a path, up to sign. -/
theorem exists_path_of_mem_orbitComponent {b : Orbits X} {x y : X}
    (hx : x ∈ orbitPreimage (pathComponent b)) (hy : y ∈ orbitPreimage (pathComponent b)) :
    ∃ γ : C(I, X), γ 0 = x ∧ (γ 1 = y ∨ γ 1 = (-1 : ℤˣ) • y) := by
  obtain ⟨p⟩ : Joined (orbitMap X x) (orbitMap X y) :=
    (show Joined b (orbitMap X x) from hx).symm.trans hy
  have cov := (isQuotientCoveringMap_orbitMap (X := X)).isCoveringMap
  let Γ := cov.liftPath p.toContinuousMap x p.source
  refine ⟨Γ, cov.liftPath_zero _ _ _, orbitMap_eq_iff.1 ?_⟩
  exact (congrFun (cov.liftPath_lifts p.toContinuousMap x p.source) 1).trans p.target

end Components

end TopComb.Z2
