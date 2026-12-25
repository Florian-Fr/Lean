module

public import TopComb.Cech.ClosedUnionPair
public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.EuclideanDisks
public import TopComb.Cech.InfiniteSphere
public import TopComb.Cech.QuaternionThomFibre
public import TopComb.Cech.SemifreeThom
public import TopComb.TransformationGroups.PlumbingTree.Basic

/-!
# Integral Čech cohomology of pairs: maps, generators, products of two disks

Tools for the cohomology of plumbings (G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), Section V.8).

* `TopComb.Coh X A i`: the group `Ȟⁱ(X, A; ℤ)`, and `TopComb.pull`: the maps of these groups.
* `TopComb.bijective_pull_of_union`, `TopComb.exact_pull`, `TopComb.exists_connecting`: excision and
  the sequence `Ȟⁱ(X, A ∪ Z) → Ȟⁱ(X, A) → Ȟⁱ(Z, A ∩ Z) → Ȟⁱ⁺¹(X, A ∪ Z)` for closed subsets.
* `TopComb.IsGen x`: `x` is a generator of an infinite cyclic group.
* `TopComb.exists_isGen_disk`, `TopComb.bijective_pull_snd`, `TopComb.exists_isGen_square`: the
  groups of `(Dⁿ, S^{n-1})`, of `Dⁿ × (Dⁿ, S^{n-1})` and of `(Dⁿ, S^{n-1}) × (Dⁿ, S^{n-1})`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology CategoryTheory

open scoped unitInterval

namespace TopComb

open Cech (punit_equivariant)

/-! ### Integral Čech cohomology of pairs -/

/-- **The group** `Ȟⁱ(X, A; ℤ)`. -/
abbrev Coh (X : Type) [TopologicalSpace X] (A : Set X) (i : ℕ) : Type :=
  Cech.cohomology PUnit.{1} X A Cech.intCoeff.{0} i

section Pull

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {i : ℕ}

/-- **The map** `f^* : Ȟⁱ(Y, B; ℤ) → Ȟⁱ(X, A; ℤ)` of a map of pairs `f : (X, A) → (Y, B)`. -/
def pull {f : X → Y} (hf : Continuous f) (h : A ⊆ f ⁻¹' B) (i : ℕ) : Coh Y B i →ₗ[ℤ] Coh X A i :=
  (Cech.cohomologyMap .rel Cech.intCoeff.{0} i hf (punit_equivariant f) h).hom

theorem pull_pull {f : X → Y} {g : Y → Z} {h : X → Z} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hgf : ∀ x, g (f x) = h x) (hAB : A ⊆ f ⁻¹' B) (hBC : B ⊆ g ⁻¹' C)
    (hAC : A ⊆ h ⁻¹' C) (x : Coh Z C i) : pull hf hAB i (pull hg hBC i x) = pull hh hAC i x :=
  Cech.cohomologyMap_apply_comp hf hg hh hgf hBC hAB hAC x

theorem pull_congr {f g : X → Y} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x = g x)
    (hA : A ⊆ f ⁻¹' B) (hA' : A ⊆ g ⁻¹' B) (x : Coh Y B i) : pull hf hA i x = pull hg hA' i x := by
  obtain rfl : f = g := funext h
  rfl

theorem pull_id (h : A ⊆ id ⁻¹' A) (x : Coh X A i) : pull continuous_id h i x = x := by
  have e := Cech.cohomologyMap_eq_id .rel Cech.intCoeff.{0} i
    (continuous_id (X := X)) (punit_equivariant id) rfl h
  exact congrArg (fun φ => φ.hom x) e

/-- **Homotopy invariance** for maps of pairs. -/
theorem pull_eq_of_homotopy [T2Space X] [ParacompactSpace X] {f g : X → Y} (hf : Continuous f)
    (hg : Continuous g) {F : I × X → Y} (hF : Continuous F) (h₀ : ∀ x, F (0, x) = f x)
    (h₁ : ∀ x, F (1, x) = g x) (hFA : ∀ t, ∀ x ∈ A, F (t, x) ∈ B) (hA : A ⊆ f ⁻¹' B)
    (hA' : A ⊆ g ⁻¹' B) (x : Coh Y B i) : pull hf hA i x = pull hg hA' i x := by
  have h := Cech.cohomologyMap_eq_of_homotopy .rel Cech.intCoeff.{0} i
    (f₀ := ⟨f, hf⟩) (f₁ := ⟨g, hg⟩) ⟨⟨F, hF⟩, h₀, h₁⟩ hFA hA hA'
  exact congrArg (fun φ => φ.hom x) h

theorem bijective_pull_homeomorph (e : X ≃ₜ Y) (h : e ⁻¹' B = A) :
    Function.Bijective (pull e.continuous h.ge i) :=
  Cech.bijective_cohomologyMap_homeomorph Cech.intCoeff.{0} i e h

theorem subsingleton_coh_univ : Subsingleton (Coh X univ i) :=
  Cech.subsingleton_cohomology_of_eq_univ rfl .rel _ i

/-- The map of a map of pairs into `(Y, Y)` is zero. -/
theorem pull_eq_zero {f : X → Y} (hf : Continuous f) {A' : Set X} (hA' : A ⊆ A')
    (h : A' = univ) (hB : A' ⊆ f ⁻¹' B) (x : Coh Y B i) :
    pull hf (hA'.trans hB) i x = 0 := by
  subst h
  have := subsingleton_coh_univ (X := X) (i := i)
  rw [← pull_pull continuous_id hf hf (fun _ => rfl) hA' hB, Subsingleton.elim (pull hf hB i x) 0,
    map_zero]

theorem subsingleton_coh_point {i : ℕ} (hi : i ≠ 0) : Subsingleton (Coh PUnit.{1} ∅ i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact ModuleCat.subsingleton_of_isZero (Cech.isZero_cohomology_point _ j)

/-- A constant map is zero in positive degrees. -/
theorem pull_const (hi : i ≠ 0) (y : Y) (x : Coh Y ∅ i) :
    pull (X := X) (A := ∅) (continuous_const (y := y)) (empty_subset _) i x = 0 := by
  have := subsingleton_coh_point hi
  rw [← pull_pull (f := fun _ : X => PUnit.unit) (g := fun _ => y) (B := ∅) continuous_const
    continuous_const continuous_const (fun _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _), Subsingleton.elim (pull _ _ i x) 0, map_zero]

end Pull

/-! ### Closed subsets -/

section Closed

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [ParacompactSpace X] [T2Space X]
  {j : Z → X} (hj : IsClosedEmbedding j) {A B : Set X} {D : Set Z} (hA : IsClosed A)
  (hB : A ∪ range j = B) (hD : j ⁻¹' A = D) (i : ℕ)

include hj hA hB in
/-- **Exactness** of `Ȟⁱ(X, A ∪ Z) → Ȟⁱ(X, A) → Ȟⁱ(Z, A ∩ Z)`. -/
theorem exact_pull : Function.Exact
    (pull continuous_id (Cech.subset_of_union_eq hB : A ⊆ id ⁻¹' B) i)
    (pull hj.continuous hD.ge i) := by
  have h := Cech.exact_closedUnion₁ hj hA hB hD Cech.intCoeff.{0} i
  rw [← Cech.cohomologyMap_id_eq_cohomologyMapOfSubset Cech.intCoeff.{0} i] at h
  exact h

include hj hA hB in
/-- **The connecting map** `Ȟⁱ(Z, A ∩ Z) → Ȟⁱ⁺¹(X, A ∪ Z)` and exactness at its source and its
target. -/
theorem exists_connecting : ∃ δ : Coh Z D i →ₗ[ℤ] Coh X B (i + 1),
    Function.Exact (pull hj.continuous hD.ge i) δ ∧
      Function.Exact δ
        (pull continuous_id (Cech.subset_of_union_eq hB : A ⊆ id ⁻¹' B) (i + 1)) := by
  refine ⟨Cech.closedUnionConnecting hj hA hB hD Cech.intCoeff.{0} i,
    Cech.exact_closedUnion₂ hj hA hB hD Cech.intCoeff.{0} i, ?_⟩
  have h := Cech.exact_closedUnion₃ hj hA hB hD Cech.intCoeff.{0} i
  rw [← Cech.cohomologyMap_id_eq_cohomologyMapOfSubset Cech.intCoeff.{0} (i + 1)] at h
  exact h

include hj hA in
/-- **Excision**: `Ȟⁱ(X, A) ≅ Ȟⁱ(Z, A ∩ Z)` if `X = A ∪ Z`. -/
theorem bijective_pull_of_union (hB : A ∪ range j = univ) :
    Function.Bijective (pull hj.continuous hD.ge i) := by
  have h₀ := subsingleton_coh_univ (X := X) (i := i)
  have h₁ := subsingleton_coh_univ (X := X) (i := i + 1)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_pull hj hA hB hD i x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · obtain ⟨δ, hδ, -⟩ := exists_connecting hj hA hB hD i
    exact (hδ y).1 (Subsingleton.elim _ _)

end Closed

/-! ### Generators of infinite cyclic groups -/

section Generators

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- **`x` is a generator of an infinite cyclic group.** -/
def IsGen (x : M) : Prop := Function.Bijective fun c : ℤ => c • x

theorem isGen_one : IsGen (1 : ℤ) :=
  ⟨fun a b h => by simpa using h, fun a => ⟨a, by simp⟩⟩

theorem IsGen.map [Module ℤ M] [Module ℤ N] {x : M} (h : IsGen x) {φ : M →ₗ[ℤ] N}
    (hφ : Function.Bijective φ) :
    IsGen (φ x) := by
  have h' := hφ.comp h
  refine (congrArg Function.Bijective (funext fun c => ?_)).mp h'
  exact map_zsmul φ c x

theorem IsGen.of_map [Module ℤ M] [Module ℤ N] {x : M} {φ : M →ₗ[ℤ] N} (hφ : Function.Bijective φ)
    (h : IsGen (φ x)) :
    IsGen x := by
  have h' := h.map (φ := (LinearEquiv.ofBijective φ hφ).symm.toLinearMap)
    (LinearEquiv.bijective _)
  rwa [show (LinearEquiv.ofBijective φ hφ).symm.toLinearMap (φ x) = x from
    (LinearEquiv.ofBijective φ hφ).symm_apply_apply x] at h'

/-- The isomorphism `ℤ ≅ M`, `c ↦ c x`. -/
def IsGen.equiv {x : M} (h : IsGen x) : ℤ ≃+ M :=
  AddEquiv.ofBijective (zmultiplesHom M x) h

theorem IsGen.neg {x : M} (h : IsGen x) : IsGen (-x) :=
  h.map (φ := -LinearMap.id) (Function.Involutive.bijective neg_neg)

theorem IsGen.smul_eq_zero {x : M} (h : IsGen x) {c : ℤ} (hc : c • x = 0) : c = 0 :=
  h.1 (hc.trans (zero_smul ℤ x).symm)

/-- **Two generators differ by a sign.** -/
theorem IsGen.exists_eq_smul {x y : M} (hx : IsGen x) (hy : IsGen y) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ y = c • x := by
  obtain ⟨a, ha⟩ := hx.2 y
  obtain ⟨b, hb⟩ := hy.2 x
  refine ⟨a, Int.isUnit_iff.1 (IsUnit.of_mul_eq_one b ?_), ha.symm⟩
  refine hx.1 ?_
  change (a * b) • x = (1 : ℤ) • x
  rw [mul_comm, mul_smul, one_smul]
  exact (congrArg (b • ·) ha).trans hb



theorem isGen_intCoeff : IsGen (ULift.up 1 : Cech.intCoeff.{0}) :=
  isGen_one.map (φ := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toLinearMap)
    (LinearEquiv.bijective _)

end Generators

/-! ### Degree zero -/

section Zero

variable {X : Type} [TopologicalSpace X]

/-- **`Ȟ⁰` of a path connected space**: the map to a point induces an isomorphism. -/
theorem bijective_pull_zero [PathConnectedSpace X] : Function.Bijective
    (pull (X := X) (Y := PUnit.{1}) (A := ∅) (B := ∅) (continuous_const (y := PUnit.unit))
      (empty_subset _) 0) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hc {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z} :
      (∅ : Set Y) ⊆ f ⁻¹' ∅ := empty_subset _
  constructor
  · refine Function.LeftInverse.injective (g := pull (continuous_const (y := x₀)) hc 0) fun a => ?_
    rw [pull_pull continuous_const continuous_const continuous_id (fun _ => rfl) hc hc hc, pull_id]
  · refine fun a => ⟨pull (continuous_const (y := x₀)) hc 0 a, ?_⟩
    rw [← sub_eq_zero]
    refine Cech.eq_zero_of_points _ _ fun x => ?_
    change pull (continuous_const (y := x)) hc 0 (_ - a) = 0
    rw [map_sub, pull_pull continuous_const continuous_const (continuous_const (y := PUnit.unit))
      (fun _ => rfl) hc hc hc, pull_pull continuous_const (continuous_const (y := x₀))
        (continuous_const (y := x₀)) (fun _ => rfl) hc hc hc, sub_eq_zero]
    let γ := PathConnectedSpace.somePath x₀ x
    exact pull_eq_of_homotopy continuous_const continuous_const
      (F := fun p : I × PUnit.{1} => γ p.1) (γ.continuous.comp continuous_fst) (fun _ => γ.source)
        (fun _ => γ.target) (fun _ _ (h : _ ∈ (∅ : Set _)) => h.elim) hc hc a

theorem exists_isGen_point : ∃ x : Coh PUnit.{1} ∅ 0, IsGen x :=
  ⟨_, isGen_intCoeff.map (Cech.pointEquiv Cech.intCoeff.{0}).symm.bijective⟩

/-- **`Ȟ⁰(X; ℤ) = ℤ`** for a path connected space. -/
theorem exists_isGen_zero [PathConnectedSpace X] : ∃ x : Coh X ∅ 0, IsGen x :=
  have ⟨_, hx⟩ := exists_isGen_point
  ⟨_, hx.map bijective_pull_zero⟩

/-- **Maps of path connected spaces are isomorphisms in degree `0`.** -/
theorem bijective_pull_zero_of_pathConnected {Y : Type} [TopologicalSpace Y] [PathConnectedSpace X]
    [PathConnectedSpace Y] {f : X → Y} (hf : Continuous f) (h : ∅ ⊆ f ⁻¹' ∅) :
    Function.Bijective (pull hf h 0) := by
  refine (Function.Bijective.of_comp_iff _ (bijective_pull_zero (X := Y))).1 ?_
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp (bijective_pull_zero (X := X))
  exact (pull_pull hf continuous_const continuous_const (fun _ => rfl) _ _ _ a).symm

theorem subsingleton_coh_contractible [ContractibleSpace X] [T2Space X] [ParacompactSpace X]
    {i : ℕ} (hi : i ≠ 0) : Subsingleton (Coh X ∅ i) := by
  have h := (Cech.isAcyclic_of_contractibleSpace (X := X)).2 i
  have := subsingleton_coh_point hi
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h).2.subsingleton

end Zero

/-! ### The disk and the product of two disks -/

section Disk

variable (m : ℕ)

/-- The sphere `S^{n-1}` in the disk `Dⁿ`, `n = m + 1`. -/
def diskSphere : Set (PlumbingDisk m) := {y | ‖y.1‖ = 1}

/-- The part `Dⁿ × S^{n-1}` of the boundary of `Dⁿ × Dⁿ`. -/
def squareSide : Set (PlumbingDisk m × PlumbingDisk m) := {p | ‖p.2.1‖ = 1}

/-- The boundary `S^{n-1} × Dⁿ ∪ Dⁿ × S^{n-1}` of `Dⁿ × Dⁿ`. -/
def squareBoundary : Set (PlumbingDisk m × PlumbingDisk m) := {p | ‖p.1.1‖ = 1 ∨ ‖p.2.1‖ = 1}

variable {m}

theorem finrank_euclidean_succ (m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp

/-- **`Ȟⁱ(Dⁿ, S^{n-1}) = 0`** for `i ≠ n`. -/
theorem subsingleton_coh_disk {i : ℕ} (hi : i ≠ m + 1) :
    Subsingleton (Coh (PlumbingDisk m) (diskSphere m) i) :=
  Cech.subsingleton_cohomology_unitDisk Cech.intCoeff.{0} (EuclideanSpace ℝ (Fin (m + 1)))
    (finrank_euclidean_succ m) hi

/-- **`Ȟⁿ(Dⁿ, S^{n-1}) = ℤ`**. -/
theorem exists_isGen_disk (m : ℕ) :
    ∃ x : Coh (PlumbingDisk m) (diskSphere m) (m + 1), IsGen x :=
  ⟨_, isGen_intCoeff.map (Cech.unitDiskTopEquiv Cech.intCoeff.{0} (m + 1)
    (EuclideanSpace ℝ (Fin (m + 1))) (finrank_euclidean_succ m)).symm.bijective⟩

/-- The centre of the disk. -/
def diskCentre (m : ℕ) : PlumbingDisk m := ⟨0, mem_closedBall_self zero_le_one⟩

/-- The disk `x Dⁿ` in `Dⁿ × Dⁿ`. -/
theorem continuous_sideIncl (x : PlumbingDisk m) :
    Continuous fun y : PlumbingDisk m => (x, y) := continuous_const.prodMk continuous_id

theorem sideIncl_subset (x : PlumbingDisk m) :
    diskSphere m ⊆ (fun y : PlumbingDisk m => (x, y)) ⁻¹' squareSide m := fun _ h => h

/-- The scaling of the disk by `t ∈ [0, 1]`. -/
def diskScale (p : I × PlumbingDisk m) : PlumbingDisk m :=
  ⟨p.1.1 • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans p.2.norm_le⟩

theorem continuous_diskScale : Continuous (diskScale (m := m)) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem diskScale_zero (x : PlumbingDisk m) : diskScale (0, x) = diskCentre m :=
  Subtype.ext (zero_smul ℝ x.1)

theorem diskScale_one (x : PlumbingDisk m) : diskScale (1, x) = x := Subtype.ext (one_smul ℝ x.1)

theorem squareSide_subset : squareSide m ⊆ Prod.snd ⁻¹' diskSphere m := fun _ h => h

theorem centre_subset : squareSide m ⊆
    (fun p : PlumbingDisk m × PlumbingDisk m => (diskCentre m, p.2)) ⁻¹' squareSide m :=
  fun _ h => h

theorem continuous_centre :
    Continuous fun p : PlumbingDisk m × PlumbingDisk m => (diskCentre m, p.2) :=
  continuous_const.prodMk continuous_snd

/-- The contraction of the first factor of `Dⁿ × Dⁿ`. -/
def squareSlide (q : I × (PlumbingDisk m × PlumbingDisk m)) : PlumbingDisk m × PlumbingDisk m :=
  (diskScale (q.1, q.2.1), q.2.2)

theorem continuous_squareSlide : Continuous (squareSlide (m := m)) :=
  (continuous_diskScale.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

theorem pull_centre {i : ℕ} (a : Coh (PlumbingDisk m × PlumbingDisk m) (squareSide m) i) :
    pull continuous_centre centre_subset i a = a := by
  have h := pull_eq_of_homotopy (A := squareSide m) (B := squareSide m) (i := i) continuous_centre
    continuous_id continuous_squareSlide (fun p => Prod.ext (diskScale_zero p.1) rfl)
    (fun p => Prod.ext (diskScale_one p.1) rfl) (fun _ _ h => h) centre_subset (fun _ h => h) a
  exact h.trans (pull_id _ a)

theorem bijective_pull_sideIncl_centre (i : ℕ) : Function.Bijective
    (pull (continuous_sideIncl (diskCentre m)) (sideIncl_subset (diskCentre m)) i) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨pull continuous_snd squareSide_subset i, fun a => ?_, fun a => ?_⟩
  · exact (pull_pull continuous_snd (continuous_sideIncl (diskCentre m)) continuous_centre
      (fun _ => rfl) squareSide_subset (sideIncl_subset _) centre_subset a).trans (pull_centre a)
  · exact (pull_pull (continuous_sideIncl (diskCentre m)) continuous_snd continuous_id
      (fun _ => rfl) (sideIncl_subset _) squareSide_subset (fun _ h => h) a).trans (pull_id _ a)

theorem pull_sideIncl_eq (x : PlumbingDisk m) (i : ℕ)
    (a : Coh (PlumbingDisk m × PlumbingDisk m) (squareSide m) i) :
    pull (continuous_sideIncl (diskCentre m)) (sideIncl_subset _) i a =
      pull (continuous_sideIncl x) (sideIncl_subset x) i a := by
  have hF : Continuous fun q : I × PlumbingDisk m => (diskScale (q.1, x), q.2) :=
    (continuous_diskScale.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd
  exact pull_eq_of_homotopy (continuous_sideIncl _) (continuous_sideIncl _) hF
    (fun p => Prod.ext (diskScale_zero x) rfl) (fun p => Prod.ext (diskScale_one x) rfl)
    (fun _ _ h => h) _ _ a

/-- **The inclusion of a disk** `(Dⁿ, S^{n-1}) → Dⁿ × (Dⁿ, S^{n-1})`, `y ↦ (x, y)`, induces an
isomorphism. -/
theorem bijective_pull_sideIncl (x : PlumbingDisk m) (i : ℕ) :
    Function.Bijective (pull (continuous_sideIncl x) (sideIncl_subset x) i) :=
  (congrArg Function.Bijective (funext (pull_sideIncl_eq x i))).mp
    (bijective_pull_sideIncl_centre i)

/-- **`Ȟⁱ(Dⁿ × (Dⁿ, S^{n-1})) = 0`** for `i ≠ n`. -/
theorem subsingleton_coh_squareSide {i : ℕ} (hi : i ≠ m + 1) :
    Subsingleton (Coh (PlumbingDisk m × PlumbingDisk m) (squareSide m) i) :=
  have := subsingleton_coh_disk hi
  (bijective_pull_sideIncl (diskCentre m) i).1.subsingleton

/-- **`(Dⁿ, S^{n-1}) × (Dⁿ, S^{n-1}) ≅ (D^{2n}, S^{2n-1})`.** -/
theorem exists_homeomorph_square (m : ℕ) : ∃ e : closedBall (0 : EuclideanSpace ℝ
    (Fin (m + 1 + (m + 1)))) 1 ≃ₜ PlumbingDisk m × PlumbingDisk m,
      e ⁻¹' squareBoundary m = {x | ‖x.1‖ = 1} := by
  let F := EuclideanSpace ℝ (Fin (m + 1 + (m + 1)))
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let L : F ≃L[ℝ] E × E := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclidean_succ]; simp [F])
  set s : Set F := L ⁻¹' closedBall 0 1 with hs
  have hsc : IsClosed s := isClosed_closedBall.preimage L.continuous
  have hconv : Convex ℝ s := (convex_closedBall (0 : E × E) 1).linear_preimage L.toLinearMap
  have hint : interior s = L ⁻¹' ball 0 1 := by
    rw [hs, ← interior_closedBall _ one_ne_zero]
    exact (L.toHomeomorph.preimage_interior _).symm
  have hfr : frontier s = L ⁻¹' sphere 0 1 := by
    rw [hs, ← frontier_closedBall _ one_ne_zero]
    exact (L.toHomeomorph.preimage_frontier _).symm
  have hne : (interior s).Nonempty := ⟨0, by rw [hint]; simp⟩
  have hb : Bornology.IsBounded s := by
    have : s = L.symm '' closedBall 0 1 := by
      rw [hs]
      exact (L.toEquiv.symm.image_eq_preimage_symm _).symm
    rw [this]
    exact ((isCompact_closedBall _ _).image L.symm.continuous).isBounded
  obtain ⟨h, -, hcl, hfr'⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  rw [hsc.closure_eq] at hcl
  have hmem : ∀ x : F, h x ∈ closedBall (0 : F) 1 ↔ ‖(L x).1‖ ≤ 1 ∧ ‖(L x).2‖ ≤ 1 := by
    intro x
    rw [← hcl, h.injective.mem_set_image, hs, mem_preimage, mem_closedBall_zero_iff, Prod.norm_def,
      max_le_iff]
  have hsph : ∀ x : F, h x ∈ sphere (0 : F) 1 ↔ max ‖(L x).1‖ ‖(L x).2‖ = 1 := by
    intro x
    rw [← hfr', h.injective.mem_set_image, hfr, mem_preimage, mem_sphere_zero_iff_norm,
      Prod.norm_def]
  let e : closedBall (0 : F) 1 ≃ₜ PlumbingDisk m × PlumbingDisk m :=
    { toFun := fun x => (⟨(L (h.symm x)).1, mem_closedBall_zero_iff.2 ((hmem (h.symm x)).1
          (by rw [h.apply_symm_apply]; exact x.2)).1⟩,
        ⟨(L (h.symm x)).2, mem_closedBall_zero_iff.2 ((hmem (h.symm x)).1
          (by rw [h.apply_symm_apply]; exact x.2)).2⟩)
      invFun := fun y => ⟨h (L.symm (y.1, y.2)), (hmem _).2 (by
        rw [L.apply_symm_apply]
        exact ⟨mem_closedBall_zero_iff.1 y.1.2, mem_closedBall_zero_iff.1 y.2.2⟩)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e, ?_⟩
  ext x
  have h₁ := (hmem (h.symm x)).1 (by rw [h.apply_symm_apply]; exact x.2)
  have h₂ := hsph (h.symm x)
  rw [h.apply_symm_apply, mem_sphere_zero_iff_norm] at h₂
  change (‖(L (h.symm x)).1‖ = 1 ∨ ‖(L (h.symm x)).2‖ = 1) ↔ ‖(x : F)‖ = 1
  rw [h₂]
  constructor
  · rintro (h' | h')
    · rw [h', max_eq_left h₁.2]
    · rw [h', max_eq_right h₁.1]
  · intro h'
    rcases max_choice ‖(L (h.symm x)).1‖ ‖(L (h.symm x)).2‖ with h₃ | h₃
    exacts [.inl (h₃.symm.trans h'), .inr (h₃.symm.trans h')]

/-- **`Ȟⁱ((Dⁿ, S^{n-1}) × (Dⁿ, S^{n-1})) = 0`** for `i ≠ 2n`. -/
theorem subsingleton_coh_squareBoundary {i : ℕ} (hi : i ≠ m + 1 + (m + 1)) :
    Subsingleton (Coh (PlumbingDisk m × PlumbingDisk m) (squareBoundary m) i) := by
  obtain ⟨e, he⟩ := exists_homeomorph_square m
  have : Subsingleton (Coh (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + (m + 1)))) 1)
      {x | ‖x.1‖ = 1} i) := Cech.subsingleton_cohomology_unitDisk Cech.intCoeff.{0}
    (EuclideanSpace ℝ (Fin (m + 1 + (m + 1)))) (by simp) hi
  exact (bijective_pull_homeomorph (i := i) e he).1.subsingleton

/-- **`Ȟ²ⁿ((Dⁿ, S^{n-1}) × (Dⁿ, S^{n-1})) = ℤ`**. -/
theorem exists_isGen_square (m : ℕ) : ∃ x : Coh (PlumbingDisk m × PlumbingDisk m)
    (squareBoundary m) (m + 1 + (m + 1)), IsGen x := by
  obtain ⟨e, he⟩ := exists_homeomorph_square m
  exact ⟨_, IsGen.map (isGen_intCoeff.map (Cech.unitDiskTopEquiv Cech.intCoeff.{0}
    (m + 1 + (m + 1)) (EuclideanSpace ℝ (Fin (m + 1 + (m + 1)))) (by simp)).symm.bijective)
      (φ := (LinearEquiv.ofBijective _ (bijective_pull_homeomorph e he)).symm.toLinearMap)
      (LinearEquiv.bijective _)⟩

end Disk

end TopComb
