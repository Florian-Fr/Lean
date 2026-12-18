module

public import TopComb.Cech.OrientationSubspace
public import TopComb.Cech.ClosedSubspace
public import TopComb.Cech.DiskRotation

@[expose] public section

/-!
# Reflections act by `−1` on the top group

Bredon, *Introduction to Compact Transformation Groups*, Section IV.3 (p. 186, the proof of
Proposition 3.11) uses that a reflection reverses orientations. Let `X` be a connected Hausdorff,
second countable space that is locally Euclidean of dimension `n`.

* `Cech.cohomologyMap_onePointCongr_eq_neg`: a homeomorphism `ρ` of `X` that exchanges two
  disjoint nonempty open sets `P`, `N` and fixes every point outside `P ∪ N` acts by `−1` on
  `Ȟⁿ(X⁺, ∞; M)`. A class `y` is the extension of a class `b` of `N` and `-y` that of a class `a`
  of `P` (`Cech.surjective_toInftyMap_of_isOpen`); the class `x` of `P ∪ N` with components
  `a`, `b` vanishes on `∞`, hence on `∅`, so it comes from `Ȟⁿ⁻¹(X⁺ − P ∪ N)` and is fixed by
  `ρ` (`Cech.cohomologyMap_eq_self_of_restrictMap_eq_zero`); `ρ` exchanges the components
  (`Cech.eq_zero_of_extendMap_add_extendMap_eq_zero`), so `ρ^* b = a` and `ρ^* y = -y`.
* `Cech.cohomologyMap_coordReflection_eq_neg`: the reflection `(x₀, x₁, …) ↦ (−x₀, x₁, …)` of
  `ℝⁿ⁺¹` acts by `−1` on `Ȟⁿ⁺¹((ℝⁿ⁺¹)⁺, ∞; M)`.
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

section Fixed

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Maps fixing `A` pointwise fix the classes of `Ȟⁱ(Y, A)` that vanish on `Y`**: for a closed
set `A` of a Hausdorff space `Y` and a map `g : Y → Y` with `g = id` on `A`, a class
`x ∈ Ȟⁱ(Y, A; M)` with image `0` in `Ȟⁱ(Y; M)` satisfies `g^* x = x`. Such a class is `δ w` for
`w ∈ Ȟⁱ⁻¹_Y(A) ≅ Ȟⁱ⁻¹(A)`, on which `g` acts trivially. -/
theorem cohomologyMap_eq_self_of_restrictMap_eq_zero {A : Set Y} (hA : IsClosed A) {g : Y → Y}
    (hg : Continuous g) (hgA : ∀ y ∈ A, g y = y) (hAg : A ⊆ g ⁻¹' A) {i : ℕ}
    (x : cohomology PUnit.{1} Y A M i) (hx : (restrictMap M i (empty_subset A)).hom x = 0) :
    (cohomologyMap .rel M i hg (punit_equivariant g) hAg).hom x = x := by
  cases i with
  | zero =>
    obtain rfl : x = 0 := injective_restrictMap_zero M (empty_subset A)
      (hx.trans (map_zero _).symm)
    exact map_zero _
  | succ m =>
    obtain ⟨w, rfl⟩ :=
      (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel (empty_subset A) M m x).1 hx
    have hB : (∅ : Set Y) ⊆ g ⁻¹' ∅ := empty_subset _
    have hδ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel) (M := M) (n := m)
        (f := g) hg (punit_equivariant _) (hBA := empty_subset A) (hBA' := empty_subset A) hAg
        hB)) w
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hδ
    rw [← hδ]
    congr 1
    have hiso := isIso_cohomologyInMap_subtypeVal A M m hA
    refine ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1 ?_
    exact cohomologyInMap_cohomologyInMap_apply M m continuous_subtype_val hg
      continuous_subtype_val (fun a => hgA a a.2) (empty_subset _) (empty_subset _)
      (empty_subset _) (fun a _ => a.2) (empty_subset _) hAg hB (fun a _ => a.2)
      (empty_subset _) w

end Fixed

section Exchange

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

omit [TopologicalSpace X] in
/-- A homeomorphism `ρ` with `ρ⁻¹(T) ⊆ S` maps `X⁺ − S` into `Y⁺ − T`. -/
theorem onePointCompl_subset_preimage_onePointCongr {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (ρ : X ≃ₜ Y) {S : Set X} {T : Set Y} (h : ρ ⁻¹' T ⊆ S) :
    onePointCompl S ⊆ ρ.onePointCongr ⁻¹' onePointCompl T := by
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact infty_mem_onePointCompl T
  | coe x =>
    change ((ρ x : Y) : OnePoint Y) ∈ onePointCompl T
    exact coe_mem_onePointCompl.2 fun hT => coe_mem_onePointCompl.1 hz (h hT)

omit [TopologicalSpace X] in
/-- The extension of a homeomorphism to `X⁺ ≅ Y⁺` fixes `∞`. -/
theorem singleton_infty_subset_preimage_onePointCongr {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (ρ : X ≃ₜ Y) :
    ({∞} : Set (OnePoint X)) ⊆ ρ.onePointCongr ⁻¹' {∞} := by
  rintro _ rfl
  rfl

variable [T2Space X] [LocallyCompactSpace X]

/-- **Disjoint open sets give a direct sum**: for disjoint open sets `P`, `N` of a locally compact
Hausdorff space, `Ȟⁱ(X⁺, X⁺ − P) ⊕ Ȟⁱ(X⁺, X⁺ − N) → Ȟⁱ(X⁺, X⁺ − P ∪ N)` is injective (the relative
Mayer–Vietoris sequence, with `(X⁺ − P) ∪ (X⁺ − N) = X⁺`). -/
theorem eq_zero_of_extendMap_add_extendMap_eq_zero {P N : Set X} (hP : IsOpen P) (hN : IsOpen N)
    (hPN : Disjoint P N) {i : ℕ} (a : compactCohomology X P M i) (b : compactCohomology X N M i)
    (h : (extendMap M i (subset_union_left : P ⊆ P ∪ N)).hom a +
      (extendMap M i (subset_union_right : N ⊆ P ∪ N)).hom b = 0) : a = 0 ∧ b = 0 := by
  have hF₁ := isClosed_onePointCompl hP
  have hF₂ := isClosed_onePointCompl hN
  have hJ : onePointCompl P ∩ onePointCompl N ⊆ onePointCompl (P ∪ N) :=
    (onePointCompl_union P N).ge
  have hab : (restrictMap M i (inter_subset_left :
      onePointCompl P ∩ onePointCompl N ⊆ onePointCompl P)).hom a +
      (restrictMap M i (inter_subset_right :
        onePointCompl P ∩ onePointCompl N ⊆ onePointCompl N)).hom b = 0 := by
    have e := congrArg (restrictMap M i hJ).hom h
    rwa [map_add, map_zero, extendMap, extendMap,
      restrictMap_restrictMap_apply M i hJ _ inter_subset_left,
      restrictMap_restrictMap_apply M i hJ _ inter_subset_right] at e
  obtain ⟨c, hca, hcb⟩ := exists_restrictMap_eq_of_add_eq_zero M hF₁ hF₂ i a b hab
  have huniv : onePointCompl P ∪ onePointCompl N = univ := by
    rw [← onePointCompl_inter, hPN.inter_eq, onePointCompl_empty]
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) huniv .rel M i
  rw [Subsingleton.elim c 0, map_zero] at hca hcb
  exact ⟨hca.symm, neg_eq_zero.1 hcb.symm⟩

variable [SecondCountableTopology X] {n : ℕ}

omit [LocallyCompactSpace X] in
/-- **Every nonempty open set carries `Ȟⁿ(X⁺, ∞)`**: for a nonempty open set `O` of a connected
Hausdorff, second countable space `X` that is locally Euclidean of dimension `n`, the extension
`Ȟⁿ(X⁺, X⁺ − O; M) → Ȟⁿ(X⁺, ∞; M)` is onto (`O` contains a cell). -/
theorem surjective_toInftyMap_of_isOpen [PreconnectedSpace X] (hX : IsLocallyEuclidean n X)
    {O : Set X} (hO : IsOpen O) (hne : O.Nonempty) :
    Function.Surjective (toInftyMap M n O).hom := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, _, hC, -, -, hCL, hLO⟩ := hX.exists_isOpenCell_subset (hO.mem_nhds hx)
  intro y
  obtain ⟨z, rfl⟩ := surjective_toInftyMap M hX hC y
  exact ⟨(extendMap M n (hCL.trans hLO)).hom z, toInftyMap_extendMap_apply M n _ z⟩

omit [LocallyCompactSpace X] in
/-- **Exchanging two open sets acts by `−1`** (Bredon, p. 186): let `X` be a connected Hausdorff,
second countable space that is locally Euclidean of dimension `n`, `P`, `N` disjoint nonempty open
sets and `ρ` a homeomorphism of `X` with `ρ⁻¹(P) ⊆ N`, `ρ⁻¹(N) ⊆ P` that fixes every point outside
`P ∪ N`. Then `ρ` acts by `−1` on `Ȟⁿ(X⁺, ∞; M)`. -/
theorem cohomologyMap_onePointCongr_eq_neg [PreconnectedSpace X] (hX : IsLocallyEuclidean n X)
    (ρ : X ≃ₜ X) {P N : Set X} (hP : IsOpen P) (hN : IsOpen N) (hPN : Disjoint P N)
    (hPne : P.Nonempty) (hNne : N.Nonempty) (hρP : ρ ⁻¹' P ⊆ N) (hρN : ρ ⁻¹' N ⊆ P)
    (hfix : ∀ x, x ∉ P → x ∉ N → ρ x = x)
    (y : cohomology PUnit.{1} (OnePoint X) {∞} M n) :
    (cohomologyMap .rel M n ρ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr ρ)).hom y = -y := by
  have := hX.locallyCompactSpace
  set f := ρ.onePointCongr
  have hW : IsOpen (P ∪ N) := hP.union hN
  have cNP : onePointCompl N ⊆ f ⁻¹' onePointCompl P :=
    onePointCompl_subset_preimage_onePointCongr ρ hρP
  have cPN : onePointCompl P ⊆ f ⁻¹' onePointCompl N :=
    onePointCompl_subset_preimage_onePointCongr ρ hρN
  have cW : onePointCompl (P ∪ N) ⊆ f ⁻¹' onePointCompl (P ∪ N) :=
    onePointCompl_subset_preimage_onePointCongr ρ (fun x hx => hx.elim
      (fun h => Or.inr (hρP h)) (fun h => Or.inl (hρN h)))
  -- the classes `b` of `N` and `a` of `P`
  obtain ⟨b, hb⟩ := surjective_toInftyMap_of_isOpen M hX hN hNne y
  obtain ⟨a, ha⟩ := surjective_toInftyMap_of_isOpen M hX hP hPne (-y)
  set x := (extendMap M n (subset_union_left : P ⊆ P ∪ N)).hom a +
    (extendMap M n (subset_union_right : N ⊆ P ∪ N)).hom b with hx
  have hxinf : (toInftyMap M n (P ∪ N)).hom x = 0 := by
    rw [hx, map_add, toInftyMap_extendMap_apply, toInftyMap_extendMap_apply, ha, hb,
      neg_add_cancel]
  have hxemp : (restrictMap M n (empty_subset (onePointCompl (P ∪ N)))).hom x = 0 := by
    rw [← restrictMap_restrictMap_apply M n (empty_subset {∞})
      (singleton_infty_subset_onePointCompl (P ∪ N)), hxinf, map_zero]
  -- `x` is fixed by `ρ`
  have hfixx := cohomologyMap_eq_self_of_restrictMap_eq_zero M (isClosed_onePointCompl hW)
    f.continuous (fun z hz => by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe x =>
        have hx' : x ∉ P ∪ N := coe_mem_onePointCompl.1 hz
        change ((ρ x : X) : OnePoint X) = x
        rw [hfix x (fun h => hx' (Or.inl h)) (fun h => hx' (Or.inr h))]) cW x hxemp
  -- `ρ` exchanges the components
  have hcomp : ∀ {S T : Set X} (hST : S ⊆ P ∪ N) (hTW : T ⊆ P ∪ N)
      (c : onePointCompl S ⊆ f ⁻¹' onePointCompl T) (z : compactCohomology X T M n),
      (cohomologyMap .rel M n f.continuous (punit_equivariant _) cW).hom
          ((extendMap M n hTW).hom z) =
        (extendMap M n hST).hom ((cohomologyMap .rel M n f.continuous (punit_equivariant _)
          c).hom z) := fun {S T} hST hTW c z => by
    have hAC : onePointCompl (P ∪ N) ⊆ f ⁻¹' onePointCompl T :=
      (onePointCompl_mono hST).trans c
    rw [extendMap, extendMap, cohomologyMap_restrictMap_apply M n _ _ _ hAC,
      restrictMap_cohomologyMap_apply M n _ _ _ hAC]
  rw [hx, map_add, hcomp subset_union_right subset_union_left cNP,
    hcomp subset_union_left subset_union_right cPN] at hfixx
  have hdiff := eq_zero_of_extendMap_add_extendMap_eq_zero M hP hN hPN
    ((cohomologyMap .rel M n f.continuous (punit_equivariant _) cPN).hom b - a)
    ((cohomologyMap .rel M n f.continuous (punit_equivariant _) cNP).hom a - b) (by
      rw [map_sub, map_sub, sub_add_sub_comm, add_comm ((extendMap M n _).hom
        ((cohomologyMap .rel M n f.continuous (punit_equivariant _) cPN).hom b)), hfixx,
        sub_self])
  have hba : (cohomologyMap .rel M n f.continuous (punit_equivariant _) cPN).hom b = a :=
    sub_eq_zero.1 hdiff.1
  -- `ρ^* y = ρ^* (b|∞) = (ρ^* b)|∞ = a|∞ = -y`
  have hyinf : ({∞} : Set (OnePoint X)) ⊆ f ⁻¹' onePointCompl N :=
    (singleton_infty_subset_preimage_onePointCongr ρ).trans
      (preimage_mono (singleton_infty_subset_onePointCompl N))
  rw [← ha, ← hba, toInftyMap, restrictMap_cohomologyMap_apply M n _ _ _ hyinf, ← hb, toInftyMap,
    cohomologyMap_restrictMap_apply M n _ _ _ hyinf]

end Exchange

section Euclidean

variable {n : ℕ}

/-- **The reflection in the first coordinate** `(x₀, x₁, …) ↦ (−x₀, x₁, …)` of `ℝⁿ⁺¹`. -/
def coordReflection (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin (n + 1) =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ).toHomeomorph

theorem coordReflection_apply_zero (x : EuclideanSpace ℝ (Fin (n + 1))) :
    coordReflection n x 0 = -x 0 := by
  simp [coordReflection]

theorem coordReflection_apply_of_ne (x : EuclideanSpace ℝ (Fin (n + 1))) {i : Fin (n + 1)}
    (hi : i ≠ 0) : coordReflection n x i = x i := by
  simp [coordReflection, hi]

/-- **Reflections act by `−1` on the top group of the sphere** (Bredon, p. 186): the reflection
`(x₀, x₁, …) ↦ (−x₀, x₁, …)` of `ℝⁿ⁺¹` acts by `−1` on `Ȟⁿ⁺¹((ℝⁿ⁺¹)⁺, ∞; M)` for every
coefficient module `M`: it exchanges the open half-spaces `{x₀ > 0}` and `{x₀ < 0}` and fixes
the hyperplane `{x₀ = 0}` (`Cech.cohomologyMap_onePointCongr_eq_neg`). -/
theorem cohomologyMap_coordReflection_eq_neg {R : Type v} [CommRing R]
    (M : ModuleCat.{v} R)
    (y : cohomology PUnit.{1} (OnePoint (EuclideanSpace ℝ (Fin (n + 1)))) {∞} M (n + 1)) :
    (cohomologyMap .rel M (n + 1) (coordReflection n).onePointCongr.continuous
      (punit_equivariant _) (singleton_infty_subset_preimage_onePointCongr _)).hom y = -y := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0 := by fun_prop
  refine cohomologyMap_onePointCongr_eq_neg M isLocallyEuclidean_euclideanSpace
    (coordReflection n) (P := {x | 0 < x 0}) (N := {x | x 0 < 0}) (isOpen_lt continuous_const hc)
    (isOpen_lt hc continuous_const) ?_ ⟨EuclideanSpace.single 0 1, by simp⟩
    ⟨EuclideanSpace.single 0 (-1), by simp⟩ ?_ ?_ ?_ y
  · exact Set.disjoint_left.2 fun x (h₁ : 0 < x 0) (h₂ : x 0 < 0) => lt_asymm h₁ h₂
  · intro x hx
    simp only [mem_preimage, mem_ofPred_eq, coordReflection_apply_zero] at hx ⊢
    linarith
  · intro x hx
    simp only [mem_preimage, mem_ofPred_eq, coordReflection_apply_zero] at hx ⊢
    linarith
  · intro x h₁ h₂
    simp only [mem_ofPred_eq, not_lt] at h₁ h₂
    have h0 : x 0 = 0 := le_antisymm h₁ h₂
    ext i
    by_cases hi : i = 0
    · subst hi
      rw [coordReflection_apply_zero, h0, neg_zero]
    · exact coordReflection_apply_of_ne x hi

end Euclidean

end TopComb.Cech
