module

public import TopComb.BorelCech.GysinProducts
public import TopComb.TransformationGroups.InvolutionOrder.OddMayerVietoris
public import TopComb.TransformationGroups.InvolutionOrder.SumsCohomology

/-!
# The pairing of two closed sets that cover a compact space

For closed sets `A`, `B` with `A ∪ B = X` and a field `k`, the pairing
`Ȟᵐ(A; k) × Ȟᵐ(B; k) → Ȟ²ᵐ⁺¹(X; k)`, `(x, y) ↦ δ(x ∪ y)`, with the Mayer–Vietoris connecting
homomorphism `δ` is `TopComb.closedPairing`. The pairing of two sectors of a phased space is a case.

* `TopComb.closedPairing_naturality`: `f^*⟨x, y⟩ = ⟨f^* x, f^* y⟩` for a map of triads;
* `TopComb.closedPairing_naturality_swap`: `f^*⟨x, y⟩ = -(-1)ᵐ ⟨f^* y, f^* x⟩` for a map `f` that
  exchanges the two closed sets;
* `TopComb.closedPairing_eq_zero`: classes that vanish on complementary closed pieces have the
  product zero.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

namespace TopComb

open Cech

/-- The map `A → B` of subsets that is given by a map `f` with `f(A) ⊆ B`. -/
abbrev mapsToMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {A : Set X}
    {B : Set Y} (h : MapsTo f A B) : C(A, B) :=
  ⟨_, f.continuous.restrict h⟩

variable {X X' : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace X']
  [T2Space X'] [CompactSpace X'] {k : Type} [Field k] {m : ℕ} {A B : Set X} {A' B' : Set X'}

variable (k m) in
/-- **The pairing of two closed sets** `Ȟᵐ(A; k) × Ȟᵐ(B; k) → Ȟ²ᵐ⁺¹(X; k)`, `A ∪ B = X`:
`(x, y) ↦ δ(x ∪ y)`, with the cup product on `A ∩ B` and the Mayer–Vietoris connecting homomorphism
`δ`. -/
def closedPairing (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) :
    FieldCohomology k m A →ₗ[k] FieldCohomology k m B →ₗ[k] FieldCohomology k (m + m + 1) X :=
  ((cup (G := PUnit.{1}) (X := ↥(A ∩ B)) (M₁ := ModuleCat.of k k)
    (M₂ := ModuleCat.of k k) (M₃ := ModuleCat.of k k) (LinearMap.mul k k)
    (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)).compl₁₂
      (fieldRestrict k m inter_subset_left) (fieldRestrict k m inter_subset_right)).compr₂
    (mvConnecting isClosed_empty hA hB hAB (ModuleCat.of k k) (m + m)).hom

theorem closedPairing_apply (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (x : FieldCohomology k m A) (y : FieldCohomology k m B) :
    closedPairing k m hA hB hAB x y =
      (mvConnecting isClosed_empty hA hB hAB (ModuleCat.of k k) (m + m)).hom
        (cup (G := PUnit.{1}) (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)
          (fieldRestrict k m inter_subset_left x) (fieldRestrict k m inter_subset_right y)) :=
  rfl

/-- The pairing of two sectors is the pairing of closed sets. -/
theorem PhasedSpace.pairing_eq_closedPairing (P : PhasedSpace X) {I J : Set Circle}
    (hI : IsClosed I) (hJ : IsClosed J) (hIJ : I ∪ J = univ) :
    P.pairing k m hI hJ hIJ = closedPairing k m (isClosed_sector hI) (isClosed_sector hJ)
      (sector_union_eq_univ hIJ) :=
  rfl

variable (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (hA' : IsClosed A')
  (hB' : IsClosed B') (hAB' : A' ∪ B' = univ)

/-- **Naturality of the pairing** for maps of triads. -/
theorem closedPairing_naturality (f : C(X', X)) (h₁ : MapsTo f A' A) (h₂ : MapsTo f B' B)
    (x : FieldCohomology k m A) (y : FieldCohomology k m B) :
    pullClass k (m + m + 1) f (closedPairing k m hA hB hAB x y) =
      closedPairing k m hA' hB' hAB' (pullClass k m (mapsToMap f h₁) x)
        (pullClass k m (mapsToMap f h₂) y) := by
  let g : C(↥(A' ∩ B'), ↥(A ∩ B)) := mapsToMap f (h₁.inter_inter h₂)
  let g₁ : C(↥(A' ∩ B'), A) := mapsToMap f fun _ h => h₁ h.1
  let g₂ : C(↥(A' ∩ B'), B) := mapsToMap f fun _ h => h₂ h.2
  have e₁ : pullClass k m g (fieldRestrict k m inter_subset_left x) =
      fieldRestrict k m inter_subset_left (pullClass k m (mapsToMap f h₁) x) :=
    (pullClass_pullClass (h := g₁) (fun _ => rfl) x).trans
      (pullClass_pullClass (h := g₁) (fun _ => rfl) x).symm
  have e₂ : pullClass k m g (fieldRestrict k m inter_subset_right y) =
      fieldRestrict k m inter_subset_right (pullClass k m (mapsToMap f h₂) y) :=
    (pullClass_pullClass (h := g₂) (fun _ => rfl) y).trans
      (pullClass_pullClass (h := g₂) (fun _ => rfl) y).symm
  have key := mvConnecting_naturality (A := (∅ : Set X)) (A' := (∅ : Set X')) isClosed_empty
    hA hB isClosed_empty hA' hB' (ModuleCat.of k k) (m + m) (f := f) f.continuous
    (empty_subset _) hAB hAB' h₁ h₂
  have hc := cohomologyMap_cup (G := PUnit.{1}) g.continuous (fun _ _ => rfl)
    (M₁ := ModuleCat.of k k) (M₂ := ModuleCat.of k k) (M₃ := ModuleCat.of k k)
    (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (empty_subset (∅ ∪ ∅)) (empty_subset _)
    (empty_subset _) (empty_subset _) (rfl : m + m = m + m)
    (fieldRestrict k m inter_subset_left x) (fieldRestrict k m inter_subset_right y)
  rw [closedPairing_apply, closedPairing_apply, ← e₁, ← e₂]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) _).trans ?_
  exact congrArg (mvConnecting isClosed_empty hA' hB' hAB' (ModuleCat.of k k) (m + m)).hom hc

/-- **The pairing and maps that exchange the closed sets**: `f^*⟨x, y⟩ = -(-1)ᵐ ⟨f^* y, f^* x⟩` for
a map `f : X' → X` with `f(A') ⊆ B`, `f(B') ⊆ A`, `m = m²` modulo two. -/
theorem closedPairing_naturality_swap (f : C(X', X)) (h₁ : MapsTo f A' B) (h₂ : MapsTo f B' A)
    (x : FieldCohomology k m A) (y : FieldCohomology k m B) :
    pullClass k (m + m + 1) f (closedPairing k m hA hB hAB x y) =
      -((-1 : k) ^ (m * m) • closedPairing k m hA' hB' hAB' (pullClass k m (mapsToMap f h₁) y)
        (pullClass k m (mapsToMap f h₂) x)) := by
  have h₃ : MapsTo f (A' ∩ B') (A ∩ B) := fun _ h => ⟨h₂ h.2, h₁ h.1⟩
  let g : C(↥(A' ∩ B'), ↥(A ∩ B)) := mapsToMap f h₃
  let g₁ : C(↥(A' ∩ B'), A) := mapsToMap f fun _ h => h₂ h.2
  let g₂ : C(↥(A' ∩ B'), B) := mapsToMap f fun _ h => h₁ h.1
  have e₁ : pullClass k m g (fieldRestrict k m inter_subset_left x) =
      fieldRestrict k m inter_subset_right (pullClass k m (mapsToMap f h₂) x) :=
    (pullClass_pullClass (h := g₁) (fun _ => rfl) x).trans
      (pullClass_pullClass (h := g₁) (fun _ => rfl) x).symm
  have e₂ : pullClass k m g (fieldRestrict k m inter_subset_right y) =
      fieldRestrict k m inter_subset_left (pullClass k m (mapsToMap f h₁) y) :=
    (pullClass_pullClass (h := g₂) (fun _ => rfl) y).trans
      (pullClass_pullClass (h := g₂) (fun _ => rfl) y).symm
  have key := mvConnecting_naturality_swap (A := (∅ : Set X)) (A' := (∅ : Set X')) isClosed_empty
    hA hB isClosed_empty hA' hB' (ModuleCat.of k k) (m + m) (f := f) f.continuous
    (empty_subset _) hAB hAB' h₁ h₂ h₃
  have hc := cohomologyMap_cup (G := PUnit.{1}) g.continuous (fun _ _ => rfl)
    (M₁ := ModuleCat.of k k) (M₂ := ModuleCat.of k k) (M₃ := ModuleCat.of k k)
    (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (empty_subset (∅ ∪ ∅)) (empty_subset _)
    (empty_subset _) (empty_subset _) (rfl : m + m = m + m)
    (fieldRestrict k m inter_subset_left x) (fieldRestrict k m inter_subset_right y)
  have hs := BorelCech.cechCup_comm (X := ↥(A' ∩ B')) (M₁ := ModuleCat.of k k)
    (M₂ := ModuleCat.of k k) (M₃ := ModuleCat.of k k) (LinearMap.mul k k) (LinearMap.mul k k)
    (fun a b => mul_comm b a) (empty_subset (∅ ∪ ∅)) (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)
    (rfl : m + m = m + m) (pullClass k m g (fieldRestrict k m inter_subset_left x))
    (pullClass k m g (fieldRestrict k m inter_subset_right y))
  rw [closedPairing_apply, closedPairing_apply, ← e₁, ← e₂]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) _).trans (congrArg Neg.neg ?_)
  exact (congrArg (mvConnecting isClosed_empty hA' hB' hAB' (ModuleCat.of k k) (m + m)).hom
    (hc.trans hs)).trans (map_smul _ _ _)

/-- **The pairing of classes that vanish on complementary pieces** is zero: let `X = C ∪ D`, let
`x ∈ Ȟᵐ(A)` vanish on `A ∩ C` and `y ∈ Ȟᵐ(B)` on `B ∩ D`. Then `δ(x ∪ y) = 0`. -/
theorem closedPairing_eq_zero {C D : Set X} (hC : IsClosed C) (hD : IsClosed D)
    (hCD : C ∪ D = univ) (x : FieldCohomology k m A) (y : FieldCohomology k m B)
    (hx : fieldRestrict k m (inter_subset_left : A ∩ C ⊆ A) x = 0)
    (hy : fieldRestrict k m (inter_subset_left : B ∩ D ⊆ B) y = 0) :
    closedPairing k m hA hB hAB x y = 0 := by
  rw [closedPairing_apply]
  refine (congrArg (mvConnecting isClosed_empty hA hB hAB (ModuleCat.of k k) (m + m)).hom
    ?_).trans (map_zero _)
  let i : C(↥(A ∩ B), X) := inclMap _
  refine cup_eq_zero_of_restrict_eq_zero (hC.preimage i.continuous) (hD.preimage i.continuous)
    (by rw [← preimage_union, hCD, preimage_univ]) rfl _ _ ?_ ?_
  · let g : C(↥(i ⁻¹' C), ↥(A ∩ C)) := ⟨fun z => ⟨z.1.1, z.1.2.1, z.2⟩, by fun_prop⟩
    let f : C(↥(i ⁻¹' C), A) := ⟨fun z => ⟨z.1.1, z.1.2.1⟩, by fun_prop⟩
    refine (pullClass_pullClass (h := f) (fun _ => rfl) x).trans ?_
    refine (pullClass_pullClass (f := g) (g := ⟨inclusion inter_subset_left,
      continuous_inclusion _⟩) (h := f) (fun _ => rfl) x).symm.trans ?_
    rw [hx, map_zero]
  · let g : C(↥(i ⁻¹' D), ↥(B ∩ D)) := ⟨fun z => ⟨z.1.1, z.1.2.2, z.2⟩, by fun_prop⟩
    let f : C(↥(i ⁻¹' D), B) := ⟨fun z => ⟨z.1.1, z.1.2.2⟩, by fun_prop⟩
    refine (pullClass_pullClass (h := f) (fun _ => rfl) y).trans ?_
    refine (pullClass_pullClass (f := g) (g := ⟨inclusion inter_subset_left,
      continuous_inclusion _⟩) (h := f) (fun _ => rfl) y).symm.trans ?_
    rw [hy, map_zero]

end TopComb
