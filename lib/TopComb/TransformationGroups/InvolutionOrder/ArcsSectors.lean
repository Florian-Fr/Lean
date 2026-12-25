module

public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.CupProduct
public import TopComb.Cech.Homotopy
public import TopComb.Cech.TripleExcision
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

/-!
# Spaces with a phase outside a closed set, and the pairing of two sectors

A *phased space* is a space `X` with a closed set `K` and a map `φ : X ∖ K → S¹`
(`TopComb.PhasedSpace`); an example is a manifold with a submanifold `K` of codimension two and the
angular coordinate around `K`. The *sector* of `I ⊆ S¹` is `X_I = K ∪ φ⁻¹(I)`
(`TopComb.PhasedSpace.sector`); it is closed for closed `I`. The sector of a point is a *page*.

For a field `k` and closed sets `I`, `J` with `I ∪ J = S¹`, the pairing

`Ȟᵐ(X_I; k) × Ȟᵐ(X_J; k) → Ȟ²ᵐ⁺¹(X; k)`, `(x, y) ↦ δ(x|_{X_I ∩ X_J} ∪ y|_{X_I ∩ X_J})`,

with the Mayer–Vietoris connecting homomorphism `δ` of `X = X_I ∪ X_J`, is
`TopComb.PhasedSpace.pairing`. It is natural for maps that preserve the closed sets and the phases
(`TopComb.IsPhasedMap.pairing_naturality`).
-/

noncomputable section

open Set CategoryTheory Topology

namespace TopComb

open Cech

section Pull

variable (k : Type) [Field k] (n : ℕ)

/-- The Čech cohomology group `Ȟⁿ(X; k)` with coefficients in a field `k`. -/
abbrev FieldCohomology (X : Type) [TopologicalSpace X] : ModuleCat.{0} k :=
  cohomology PUnit.{1} X ∅ (ModuleCat.of k k) n

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **The homomorphism** `f^* : Ȟⁿ(Y; k) → Ȟⁿ(X; k)` of a map `f : X → Y`. -/
def pullClass (f : C(X, Y)) : FieldCohomology k n Y →ₗ[k] FieldCohomology k n X :=
  (cohomologyMap .rel (ModuleCat.of k k) n f.continuous (punit_equivariant f)
    (empty_subset _)).hom

variable {k n}

/-- `f^* g^* = h^*` when `g ∘ f = h`. -/
theorem pullClass_pullClass {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (e : ∀ x, g (f x) = h x)
    (z : FieldCohomology k n Z) : pullClass k n f (pullClass k n g z) = pullClass k n h z :=
  cohomologyMap_apply_comp f.continuous g.continuous h.continuous e (empty_subset _)
    (empty_subset _) (empty_subset _) z

/-- `f^* = id` for the identity map. -/
theorem pullClass_eq_self {f : C(X, X)} (e : ∀ x, f x = x) (z : FieldCohomology k n X) :
    pullClass k n f z = z := by
  have h : cohomologyMap (G := PUnit.{1}) .rel (ModuleCat.of k k) n f.continuous
      (punit_equivariant f) (empty_subset (f ⁻¹' ∅)) = 𝟙 _ :=
    cohomologyMap_eq_id .rel _ n _ _ (funext e) _
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z

/-- Homotopic maps of a compact Hausdorff space induce the same homomorphism. -/
theorem pullClass_eq_of_homotopic [T2Space X] [CompactSpace X] {f g : C(X, Y)}
    (h : f.Homotopic g) (z : FieldCohomology k n Y) : pullClass k n f z = pullClass k n g z := by
  obtain ⟨H⟩ := h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_eq_of_homotopy
    (k := .rel) (M := ModuleCat.of k k) (n := n) H (A := ∅) (B := ∅) (fun _ _ h => h.elim)
    (empty_subset _) (empty_subset _))) z

/-- The restriction of classes along an inclusion of subsets. -/
abbrev fieldRestrict (k : Type) [Field k] (n : ℕ) {S T : Set X} (h : S ⊆ T) :
    FieldCohomology k n T →ₗ[k] FieldCohomology k n S :=
  pullClass k n ⟨Set.inclusion h, continuous_inclusion h⟩

end Pull

/-- **A phased space**: a closed set `binding` of a space `X` and a circle-valued function `phase`
that is continuous outside `binding`. -/
structure PhasedSpace (X : Type) [TopologicalSpace X] where
  /-- The closed set around which the phase turns. -/
  binding : Set X
  /-- The phase; its values on `binding` are irrelevant. -/
  phase : X → Circle
  isClosed_binding : IsClosed binding
  continuousOn_phase : ContinuousOn phase bindingᶜ

namespace PhasedSpace

variable {X : Type} [TopologicalSpace X] (P : PhasedSpace X)

/-- **The sector** `X_I = K ∪ φ⁻¹(I)` of a set `I` of the circle. -/
def sector (I : Set Circle) : Set X :=
  P.binding ∪ P.phase ⁻¹' I

variable {P} {I J : Set Circle}

theorem mem_sector {x : X} : x ∈ P.sector I ↔ x ∈ P.binding ∨ P.phase x ∈ I :=
  Iff.rfl

theorem binding_subset_sector : P.binding ⊆ P.sector I :=
  subset_union_left

theorem sector_mono (h : I ⊆ J) : P.sector I ⊆ P.sector J :=
  union_subset_union_right _ (preimage_mono h)

theorem isClosed_sector (hI : IsClosed I) : IsClosed (P.sector I) := by
  have h : (P.sector I)ᶜ = P.bindingᶜ ∩ P.phase ⁻¹' Iᶜ := by
    rw [sector, compl_union, preimage_compl]
  exact ⟨h ▸ P.continuousOn_phase.isOpen_inter_preimage P.isClosed_binding.isOpen_compl
    hI.isOpen_compl⟩

theorem sector_union_eq_univ (h : I ∪ J = univ) : P.sector I ∪ P.sector J = univ :=
  eq_univ_of_forall fun x => (h.ge (mem_univ (P.phase x))).imp Or.inr Or.inr

section Pairing

variable [T2Space X] [CompactSpace X] (k : Type) [Field k] (m : ℕ)

/-- **The pairing of two sectors** `Ȟᵐ(X_I; k) × Ȟᵐ(X_J; k) → Ȟ²ᵐ⁺¹(X; k)`, `I ∪ J = S¹`:
`(x, y) ↦ δ(x ∪ y)`, with the cup product on `X_I ∩ X_J` and the Mayer–Vietoris connecting
homomorphism `δ` of `X = X_I ∪ X_J`. -/
def pairing (P : PhasedSpace X) (hI : IsClosed I) (hJ : IsClosed J) (hIJ : I ∪ J = univ) :
    FieldCohomology k m (P.sector I) →ₗ[k] FieldCohomology k m (P.sector J) →ₗ[k]
      FieldCohomology k (m + m + 1) X :=
  ((cup (G := PUnit.{1}) (X := ↥(P.sector I ∩ P.sector J)) (M₁ := ModuleCat.of k k)
    (M₂ := ModuleCat.of k k) (M₃ := ModuleCat.of k k) (LinearMap.mul k k)
    (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)).compl₁₂
      (fieldRestrict k m inter_subset_left) (fieldRestrict k m inter_subset_right)).compr₂
    (mvConnecting isClosed_empty (isClosed_sector hI) (isClosed_sector hJ)
      (sector_union_eq_univ hIJ) (ModuleCat.of k k) (m + m)).hom

theorem pairing_apply (P : PhasedSpace X) (hI : IsClosed I) (hJ : IsClosed J)
    (hIJ : I ∪ J = univ) (x : FieldCohomology k m (P.sector I))
    (y : FieldCohomology k m (P.sector J)) :
    P.pairing k m hI hJ hIJ x y =
      (mvConnecting isClosed_empty (isClosed_sector hI) (isClosed_sector hJ)
        (sector_union_eq_univ hIJ) (ModuleCat.of k k) (m + m)).hom
        (cup (G := PUnit.{1}) (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)
          (fieldRestrict k m inter_subset_left x) (fieldRestrict k m inter_subset_right y)) :=
  rfl

end Pairing

end PhasedSpace

/-- **Maps of phased spaces**: `f(K) ⊆ K'`, `f(X ∖ K) ⊆ X' ∖ K'` and `φ' ∘ f = φ` outside `K`. -/
structure IsPhasedMap {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (P : PhasedSpace X) (P' : PhasedSpace X') (f : C(X, X')) : Prop where
  mem_binding_iff : ∀ x, f x ∈ P'.binding ↔ x ∈ P.binding
  phase_eq : ∀ x, x ∉ P.binding → P'.phase (f x) = P.phase x

namespace IsPhasedMap

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {P : PhasedSpace X}
  {P' : PhasedSpace X'} {f : C(X, X')} (hf : IsPhasedMap P P' f) {I J : Set Circle}

include hf in
theorem mem_sector_iff (x : X) : f x ∈ P'.sector I ↔ x ∈ P.sector I := by
  by_cases hx : x ∈ P.binding
  · exact ⟨fun _ => Or.inl hx, fun _ => Or.inl ((hf.mem_binding_iff x).2 hx)⟩
  · rw [PhasedSpace.mem_sector, PhasedSpace.mem_sector, hf.mem_binding_iff, hf.phase_eq x hx]

/-- The map `X_I → X'_I` of sectors. -/
def sectorMap (I : Set Circle) : C(P.sector I, P'.sector I) :=
  ⟨fun x => ⟨f x, (hf.mem_sector_iff x).2 x.2⟩, by fun_prop⟩

/-- The maps of sectors commute with the restrictions. -/
theorem fieldRestrict_sectorMap {k : Type} [Field k] {n : ℕ} (h : I ⊆ J)
    (x : FieldCohomology k n (P'.sector J)) :
    fieldRestrict k n (PhasedSpace.sector_mono h) (pullClass k n (hf.sectorMap J) x) =
      pullClass k n (hf.sectorMap I) (fieldRestrict k n (PhasedSpace.sector_mono h) x) :=
  (pullClass_pullClass (h := (⟨fun x => ⟨f x, (hf.mem_sector_iff x).2
    (PhasedSpace.sector_mono h x.2)⟩, by fun_prop⟩ : C(P.sector I, P'.sector J)))
    (fun _ => rfl) x).trans (pullClass_pullClass (fun _ => rfl) x).symm

variable [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] {k : Type} [Field k] {m : ℕ}

/-- **Naturality of the pairing of two sectors** in maps of phased spaces. -/
theorem pairing_naturality (hI : IsClosed I) (hJ : IsClosed J) (hIJ : I ∪ J = univ)
    (x : FieldCohomology k m (P'.sector I)) (y : FieldCohomology k m (P'.sector J)) :
    pullClass k (m + m + 1) f (P'.pairing k m hI hJ hIJ x y) =
      P.pairing k m hI hJ hIJ (pullClass k m (hf.sectorMap I) x)
        (pullClass k m (hf.sectorMap J) y) := by
  have hfI : MapsTo f (P.sector I) (P'.sector I) := fun x hx => (hf.mem_sector_iff x).2 hx
  have hfJ : MapsTo f (P.sector J) (P'.sector J) := fun x hx => (hf.mem_sector_iff x).2 hx
  let g : C(↥(P.sector I ∩ P.sector J), ↥(P'.sector I ∩ P'.sector J)) :=
    ⟨_, f.continuous.restrict (hfI.inter_inter hfJ)⟩
  let gI : C(↥(P.sector I ∩ P.sector J), ↥(P'.sector I)) :=
    ⟨fun x => ⟨f x, hfI x.2.1⟩, by fun_prop⟩
  let gJ : C(↥(P.sector I ∩ P.sector J), ↥(P'.sector J)) :=
    ⟨fun x => ⟨f x, hfJ x.2.2⟩, by fun_prop⟩
  have e₁ : pullClass k m g (fieldRestrict k m inter_subset_left x) =
      fieldRestrict k m inter_subset_left (pullClass k m (hf.sectorMap I) x) :=
    (pullClass_pullClass (h := gI) (fun _ => rfl) x).trans
      (pullClass_pullClass (h := gI) (fun _ => rfl) x).symm
  have e₂ : pullClass k m g (fieldRestrict k m inter_subset_right y) =
      fieldRestrict k m inter_subset_right (pullClass k m (hf.sectorMap J) y) :=
    (pullClass_pullClass (h := gJ) (fun _ => rfl) y).trans
      (pullClass_pullClass (h := gJ) (fun _ => rfl) y).symm
  have key := mvConnecting_naturality (A := (∅ : Set X')) (A' := (∅ : Set X)) isClosed_empty
    (PhasedSpace.isClosed_sector (P := P') hI) (PhasedSpace.isClosed_sector (P := P') hJ)
    isClosed_empty (PhasedSpace.isClosed_sector (P := P) hI)
    (PhasedSpace.isClosed_sector (P := P) hJ) (ModuleCat.of k k) (m + m) (f := f) f.continuous
    (empty_subset _) (PhasedSpace.sector_union_eq_univ hIJ) (PhasedSpace.sector_union_eq_univ hIJ)
    hfI hfJ
  have hc := cohomologyMap_cup (G := PUnit.{1}) g.continuous (fun _ _ => rfl)
    (M₁ := ModuleCat.of k k) (M₂ := ModuleCat.of k k) (M₃ := ModuleCat.of k k)
    (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (empty_subset (∅ ∪ ∅)) (empty_subset _)
    (empty_subset _) (empty_subset _) (rfl : m + m = m + m)
    (fieldRestrict k m inter_subset_left x) (fieldRestrict k m inter_subset_right y)
  rw [PhasedSpace.pairing_apply, PhasedSpace.pairing_apply, ← e₁, ← e₂]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) _).trans ?_
  exact congrArg (mvConnecting isClosed_empty (PhasedSpace.isClosed_sector (P := P) hI)
    (PhasedSpace.isClosed_sector (P := P) hJ) (PhasedSpace.sector_union_eq_univ hIJ)
    (ModuleCat.of k k) (m + m)).hom hc

end IsPhasedMap

end TopComb
