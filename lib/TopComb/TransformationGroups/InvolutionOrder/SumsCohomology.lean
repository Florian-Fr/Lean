module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsSectors

@[expose] public section

/-!
# The cohomology of a sum along an acyclic intersection

Let `X = A ∪ B` be a compact space, `A`, `B` closed, such that `A ∩ B` has no cohomology in the
degrees `m` and `m + 1`. Then `Ȟᵐ⁺¹(X; k) ≅ Ȟᵐ⁺¹(A; k) × Ȟᵐ⁺¹(B; k)`
(`TopComb.bijective_restrict_pair`). If `p : X → X₁` induces an isomorphism on `A` and zero on `B`,
and `q : X → X₂` zero on `A` and an isomorphism on `B`, then `(p^*, q^*)` is an isomorphism
(`TopComb.bijective_pull_add_pull`). The product of a class that vanishes on `A` and a class that
vanishes on `B` is zero (`TopComb.cup_eq_zero_of_restrict_eq_zero`), and so is the pairing of two
sectors on such classes (`TopComb.PhasedSpace.pairing_eq_zero`).
-/

noncomputable section

open Set CategoryTheory Topology

namespace TopComb

open Cech

/-- The inclusion of a subset as a map. -/
abbrev inclMap {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

section Pair

variable {k : Type} [Field k] {m : ℕ} {X X₁ X₂ : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂] {A B : Set X}
  (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)

include hA hB hAB

/-- **Mayer–Vietoris with an acyclic intersection.** -/
theorem bijective_restrict_pair (h₀ : Subsingleton (FieldCohomology k m ↥(A ∩ B)))
    (h₁ : Subsingleton (FieldCohomology k (m + 1) ↥(A ∩ B))) :
    Function.Bijective fun x : FieldCohomology k (m + 1) X =>
      (pullClass k (m + 1) (inclMap A) x, pullClass k (m + 1) (inclMap B) x) := by
  have e₁ := exact_mvConnecting_mvToProd (A := (∅ : Set X)) isClosed_empty hA hB hAB
    (ModuleCat.of k k) m
  have e₂ := exact_mvToProd_mvFromProd (A := (∅ : Set X)) isClosed_empty hA hB hAB
    (ModuleCat.of k k) (m + 1)
  have hh₀ : Subsingleton (cohomology PUnit.{1} ↥(A ∩ B) (Subtype.val ⁻¹' (∅ : Set X))
    (ModuleCat.of k k) m) := h₀
  have hh₁ : Subsingleton (cohomology PUnit.{1} ↥(A ∩ B) (Subtype.val ⁻¹' (∅ : Set X))
    (ModuleCat.of k k) (m + 1)) := h₁
  change Function.Bijective (mvToProd (∅ : Set X) A B (ModuleCat.of k k) (m + 1))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (e₁ x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (e₂ y).1 (Subsingleton.elim _ _)

/-- **Restriction to a piece** is an isomorphism if the other piece and the intersection are
acyclic. -/
theorem bijective_restrict_of_subsingleton (h₀ : Subsingleton (FieldCohomology k m ↥(A ∩ B)))
    (h₁ : Subsingleton (FieldCohomology k (m + 1) ↥(A ∩ B)))
    (hB₁ : Subsingleton (FieldCohomology k (m + 1) ↥B)) :
    Function.Bijective (pullClass k (m + 1) (inclMap A)) := by
  have h := bijective_restrict_pair hA hB hAB h₀ h₁
  refine ⟨fun x y hxy => h.1 (Prod.ext hxy (Subsingleton.elim _ _)), fun z => ?_⟩
  obtain ⟨x, hx⟩ := h.2 (z, 0)
  exact ⟨x, congrArg Prod.fst hx⟩

/-- **The cohomology of a sum.** -/
theorem bijective_pull_add_pull (h₀ : Subsingleton (FieldCohomology k m ↥(A ∩ B)))
    (h₁ : Subsingleton (FieldCohomology k (m + 1) ↥(A ∩ B))) (p : C(X, X₁)) (q : C(X, X₂))
    (hpA : Function.Bijective (pullClass k (m + 1) (p.comp (inclMap A))))
    (hpB : ∀ x, pullClass k (m + 1) (p.comp (inclMap B)) x = 0)
    (hqA : ∀ x, pullClass k (m + 1) (q.comp (inclMap A)) x = 0)
    (hqB : Function.Bijective (pullClass k (m + 1) (q.comp (inclMap B)))) :
    Function.Bijective fun x : FieldCohomology k (m + 1) X₁ × FieldCohomology k (m + 1) X₂ =>
      pullClass k (m + 1) p x.1 + pullClass k (m + 1) q x.2 := by
  have h := bijective_restrict_pair hA hB hAB h₀ h₁
  refine h.of_comp_iff' _ |>.1 ?_
  have e : ((fun x : FieldCohomology k (m + 1) X =>
      (pullClass k (m + 1) (inclMap A) x, pullClass k (m + 1) (inclMap B) x)) ∘
      fun x : FieldCohomology k (m + 1) X₁ × FieldCohomology k (m + 1) X₂ =>
        pullClass k (m + 1) p x.1 + pullClass k (m + 1) q x.2) =
      Prod.map (pullClass k (m + 1) (p.comp (inclMap A)))
        (pullClass k (m + 1) (q.comp (inclMap B))) := by
    funext x
    refine Prod.ext ?_ ?_
    · change pullClass k (m + 1) (inclMap A) (_ + _) = _
      rw [map_add, pullClass_pullClass (h := p.comp (inclMap A)) (fun _ => rfl),
        pullClass_pullClass (h := q.comp (inclMap A)) (fun _ => rfl), hqA, add_zero]
      rfl
    · change pullClass k (m + 1) (inclMap B) (_ + _) = _
      rw [map_add, pullClass_pullClass (h := p.comp (inclMap B)) (fun _ => rfl),
        pullClass_pullClass (h := q.comp (inclMap B)) (fun _ => rfl), hpB, zero_add]
      rfl
  rw [e]
  exact hpA.prodMap hqB

omit [CompactSpace X] in
/-- **Products of classes that vanish on complementary pieces** are zero. -/
theorem cup_eq_zero_of_restrict_eq_zero {i j n : ℕ} (hn : i + j = n) (x : FieldCohomology k i X)
    (y : FieldCohomology k j X) (hx : pullClass k i (inclMap A) x = 0)
    (hy : pullClass k j (inclMap B) y = 0) :
    cup (G := PUnit.{1}) (M₁ := ModuleCat.of k k) (M₂ := ModuleCat.of k k)
      (M₃ := ModuleCat.of k k) (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) hn x y = 0 := by
  let M := ModuleCat.of k k
  obtain ⟨x', rfl⟩ := (exact_closedPair₁ A M i hA x).1 hx
  obtain ⟨y', rfl⟩ := (exact_closedPair₁ B M j hB y).1 hy
  have h := cohomologyMapOfSubset_cup (G := PUnit.{1}) (M₁ := M) (M₂ := M) (M₃ := M)
    (LinearMap.mul k k) hAB.ge (empty_subset (∅ ∪ ∅)) (empty_subset A) (empty_subset B)
    (empty_subset univ) hn x' y'
  refine h.symm.trans ?_
  have h2 : pullClass k n (inclMap (univ : Set X)) _ = 0 :=
    (exact_closedPair₁ univ M n isClosed_univ _).2 ⟨cup (LinearMap.mul k k) hAB.ge hn x' y', rfl⟩
  have h3 := congrArg
    (pullClass k n (⟨fun x => ⟨x, trivial⟩, by fun_prop⟩ : C(X, (univ : Set X)))) h2
  rwa [map_zero, pullClass_pullClass (h := .id X) (fun _ => rfl),
    pullClass_eq_self fun _ => rfl] at h3

end Pair

/-- **The pairing of classes that vanish on complementary pieces** is zero: let `X = A ∪ B`, let
`x ∈ Ȟᵐ(X_I)` vanish on `X_I ∩ A` and `y ∈ Ȟᵐ(X_J)` on `X_J ∩ B`. Then `δ(x ∪ y) = 0`. -/
theorem PhasedSpace.pairing_eq_zero {k : Type} [Field k] {m : ℕ} {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] (P : PhasedSpace X) {I J : Set Circle} (hI : IsClosed I)
    (hJ : IsClosed J) (hIJ : I ∪ J = univ) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (x : FieldCohomology k m (P.sector I))
    (y : FieldCohomology k m (P.sector J))
    (hx : pullClass k m (inclMap (Subtype.val ⁻¹' A : Set (P.sector I))) x = 0)
    (hy : pullClass k m (inclMap (Subtype.val ⁻¹' B : Set (P.sector J))) y = 0) :
    P.pairing k m hI hJ hIJ x y = 0 := by
  rw [PhasedSpace.pairing_apply]
  refine (congrArg (mvConnecting isClosed_empty (PhasedSpace.isClosed_sector (P := P) hI)
    (PhasedSpace.isClosed_sector (P := P) hJ) (PhasedSpace.sector_union_eq_univ hIJ)
    (ModuleCat.of k k) (m + m)).hom ?_).trans (map_zero _)
  let i : C(↥(P.sector I ∩ P.sector J), X) := inclMap _
  refine cup_eq_zero_of_restrict_eq_zero (hA.preimage i.continuous) (hB.preimage i.continuous)
    (by rw [← preimage_union, hAB, preimage_univ]) rfl _ _ ?_ ?_
  · let g : C(↥(i ⁻¹' A), ↥(Subtype.val ⁻¹' A : Set (P.sector I))) :=
      ⟨fun z => ⟨⟨z.1.1, z.1.2.1⟩, z.2⟩, by fun_prop⟩
    let f : C(↥(i ⁻¹' A), P.sector I) := ⟨fun z => ⟨z.1.1, z.1.2.1⟩, by fun_prop⟩
    refine (pullClass_pullClass (h := f) (fun _ => rfl) x).trans ?_
    refine (pullClass_pullClass (f := g) (g := inclMap _) (h := f) (fun _ => rfl) x).symm.trans ?_
    rw [hx, map_zero]
  · let g : C(↥(i ⁻¹' B), ↥(Subtype.val ⁻¹' B : Set (P.sector J))) :=
      ⟨fun z => ⟨⟨z.1.1, z.1.2.2⟩, z.2⟩, by fun_prop⟩
    let f : C(↥(i ⁻¹' B), P.sector J) := ⟨fun z => ⟨z.1.1, z.1.2.2⟩, by fun_prop⟩
    refine (pullClass_pullClass (h := f) (fun _ => rfl) y).trans ?_
    refine (pullClass_pullClass (f := g) (g := inclMap _) (h := f) (fun _ => rfl) y).symm.trans ?_
    rw [hy, map_zero]

end TopComb
