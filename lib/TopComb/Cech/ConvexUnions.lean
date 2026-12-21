module

public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.Homotopy
public import TopComb.Cech.CircleProduct
public import TopComb.Cech.TopDegreeBasic
public import TopComb.Cech.GradedFinite
public import Mathlib.Analysis.Convex.Contractible

/-!
# Finite unions of compact convex sets in Čech cohomology

Let `R` be a Noetherian ring and `M` a finitely generated `R`-module. The Čech cohomology
`Ȟⁱ(pt; M)` of a point is `M` in degree `0` and `0` above, so a paracompact Hausdorff contractible
space has finitely generated Čech cohomology in every degree (homotopy invariance,
`Cech.module_finite_cohomology_of_contractibleSpace`).

For a family `𝒞` of closed subsets of a paracompact Hausdorff space, closed under intersections of
two members, whose members have finitely generated Čech cohomology in every degree, every finite
union of members has finitely generated Čech cohomology in every degree
(`Cech.module_finite_cohomology_biUnion`): by induction on the number of members, with the
Mayer–Vietoris sequence of two closed subsets, since `P ∩ (Q₁ ∪ ⋯ ∪ Q_k)` is the union of the
`k` members `P ∩ Qⱼ`. This applies to the images of compact convex subsets of a real normed space
under an embedding (`Cech.module_finite_cohomology_biUnion_image_convex`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory

universe u v

namespace TopComb.Cech

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

section Point

/-- **The Čech cohomology of a point is finitely generated**: `Ȟ⁰(pt; M) ≅ M` and
`Ȟⁱ(pt; M) = 0` for `i > 0`. -/
theorem module_finite_cohomology_point [Module.Finite R M] (i : ℕ) :
    Module.Finite R (cohomology PUnit.{1} PUnit.{u + 1} ∅ M i) := by
  cases i with
  | zero => exact Module.Finite.equiv (pointEquiv M).symm
  | succ i =>
    have := subsingleton_cohomology_of_coveringDimLE (X := PUnit.{u + 1})
      coveringDimLE_zero_of_discreteTopology ∅ M (Nat.succ_pos i)
    infer_instance

/-- **Contractible spaces have finitely generated Čech cohomology**: for a contractible
paracompact Hausdorff space `Z`, `Ȟⁱ(Z; M) ≅ Ȟⁱ(pt; M)` is finitely generated. -/
theorem module_finite_cohomology_of_contractibleSpace {Z : Type u} [TopologicalSpace Z]
    [T2Space Z] [ParacompactSpace Z] [ContractibleSpace Z] [Module.Finite R M] (i : ℕ) :
    Module.Finite R (cohomology PUnit.{1} Z ∅ M i) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv Z PUnit.{u + 1}
  have := module_finite_cohomology_point M i
  exact Module.Finite.equiv (cohomologyIsoOfHomotopyEquiv .rel M i e).toLinearEquiv

/-- **Restriction to a set with the same trace**: if `S = T`, the restriction
`Ȟⁱ(X, T; M) → Ȟⁱ(X, S; M)` is bijective. -/
theorem bijective_restrictMap_of_eq {X : Type u} [TopologicalSpace X] {S T : Set X}
    (hST : S = T) (h : S ⊆ T) (i : ℕ) : Function.Bijective (restrictMap M i h).hom := by
  subst hST
  rw [restrictMap_id]
  exact Function.bijective_id

end Point

section Unions

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {A : Set Y}

omit [T2Space Y] [ParacompactSpace Y] in
/-- **Module finiteness along equal sets**: `Ȟⁱ(S, A ∩ S)` for `S = T`. -/
theorem module_finite_cohomology_of_eq {S T : Set Y} (hST : S = T) {i : ℕ}
    (h : Module.Finite R (cohomology PUnit.{1} ↥S (Subtype.val ⁻¹' A) M i)) :
    Module.Finite R (cohomology PUnit.{1} ↥T (Subtype.val ⁻¹' A) M i) := by
  subst hST
  exact h

variable [IsNoetherianRing R]

/-- **Finite unions of a family closed under intersections**: let `𝒞` be a family of closed
subsets of a paracompact Hausdorff space `Y`, with `P ∩ Q ∈ 𝒞` for `P, Q ∈ 𝒞`, such that
`Ȟⁱ(P, A ∩ P; M)` is finitely generated for every `P ∈ 𝒞` and every `i`, `A` closed and `R`
Noetherian. Then `Ȟⁱ(P₁ ∪ ⋯ ∪ P_k, A ∩ (P₁ ∪ ⋯ ∪ P_k); M)` is finitely generated for all
members `Pⱼ` and every `i` (the Mayer–Vietoris sequence, by induction on `k`). -/
theorem module_finite_cohomology_biUnion (hA : IsClosed A) {𝒞 : Set (Set Y)}
    (h𝒞 : ∀ P ∈ 𝒞, IsClosed P) (hinter : ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, P ∩ Q ∈ 𝒞)
    (hfin : ∀ P ∈ 𝒞, ∀ i, Module.Finite R (cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' A) M i))
    {ι : Type*} (s : Finset ι) :
    ∀ (F : ι → Set Y), (∀ j ∈ s, F j ∈ 𝒞) →
      ∀ i, Module.Finite R (cohomology PUnit.{1} ↥(⋃ j ∈ s, F j) (Subtype.val ⁻¹' A) M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro F _ i
    have : IsEmpty ↥(⋃ j ∈ (∅ : Finset ι), F j) := by
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      infer_instance
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1})
      (Subtype.val ⁻¹' A : Set ↥(⋃ j ∈ (∅ : Finset ι), F j)) .rel M i
    infer_instance
  | insert a s ha ih =>
    intro F hF i
    have hFa : F a ∈ 𝒞 := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ j ∈ s, F j ∈ 𝒞 := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hU : (⋃ j ∈ insert a s, F j) = F a ∪ ⋃ j ∈ s, F j := Finset.set_biUnion_insert a s F
    have hI : (⋃ j ∈ s, F a ∩ F j) = F a ∩ ⋃ j ∈ s, F j := (inter_iUnion₂ _ _).symm
    have hPc : IsClosed (F a) := h𝒞 _ hFa
    have hQc : IsClosed (⋃ j ∈ s, F j) := isClosed_biUnion_finset fun j hj => h𝒞 _ (hFs j hj)
    refine module_finite_cohomology_of_eq M hU.symm ?_
    have h₁ := hfin _ hFa i
    have h₂ := ih F hFs i
    cases i with
    | zero =>
      exact Module.Finite.of_injective _ (injective_unionToProd_zero hA hPc hQc M)
    | succ i =>
      have h₃ : Module.Finite R (cohomology PUnit.{1} ↥(F a ∩ ⋃ j ∈ s, F j)
          (Subtype.val ⁻¹' A) M i) :=
        module_finite_cohomology_of_eq M hI
          (ih (fun j => F a ∩ F j) (fun j hj => hinter _ hFa _ (hFs j hj)) i)
      exact module_finite_of_exact (exact_unionConnecting_unionToProd hA hPc hQc M i)

end Unions

section Convex

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {A : Set Y}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [ParacompactSpace Y] in
/-- **Images of compact convex sets**: for an embedding `φ : E → Y` of a real normed space whose
range misses `A`, and a compact convex `K ⊆ E`, `Ȟⁱ(φ(K), A ∩ φ(K); M)` is finitely generated
(it is `0` for empty `K`, and `φ(K)` is contractible otherwise). -/
theorem module_finite_cohomology_image_convex [Module.Finite R M] {φ : E → Y}
    (hφ : Topology.IsEmbedding φ) (hφA : Disjoint (range φ) A) {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (i : ℕ) :
    Module.Finite R (cohomology PUnit.{1} ↥(φ '' K) (Subtype.val ⁻¹' A) M i) := by
  have htr : (Subtype.val ⁻¹' A : Set ↥(φ '' K)) = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hφA.ne_of_mem (image_subset_range φ K x.2) hx rfl
  have hc : IsCompact (φ '' K) := hK.image hφ.continuous
  have : CompactSpace ↥(φ '' K) := isCompact_iff_compactSpace.1 hc
  suffices h : Module.Finite R (cohomology PUnit.{1} ↥(φ '' K) ∅ M i) from
    Module.Finite.equiv (LinearEquiv.ofBijective _
      (bijective_restrictMap_of_eq M htr.symm (empty_subset _) i)).symm
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty ↥(φ '' ∅) := by rw [image_empty]; infer_instance
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) (∅ : Set ↥(φ '' ∅)) .rel M i
    infer_instance
  · have : ContractibleSpace ↥K := hKc.contractibleSpace hne
    have : ContractibleSpace ↥(φ '' K) := (hφ.homeomorphImage K).symm.contractibleSpace
    exact module_finite_cohomology_of_contractibleSpace M i

variable [IsNoetherianRing R] [Module.Finite R M]

/-- **Finite unions of images of compact convex sets**: for an embedding `φ : E → Y` of a real
normed space whose range misses the closed set `A`, and compact convex sets `K j ⊆ E`, `j ∈ s`,
the Čech cohomology `Ȟⁱ(Q, A ∩ Q; M)` of `Q = ⋃_{j ∈ s} φ(K j)` is finitely generated in every
degree. -/
theorem module_finite_cohomology_biUnion_image_convex (hA : IsClosed A) {φ : E → Y}
    (hφ : Topology.IsEmbedding φ) (hφA : Disjoint (range φ) A) {ι : Type*} (s : Finset ι)
    (K : ι → Set E) (hK : ∀ j ∈ s, IsCompact (K j)) (hKc : ∀ j ∈ s, Convex ℝ (K j)) (i : ℕ) :
    Module.Finite R (cohomology PUnit.{1} ↥(⋃ j ∈ s, φ '' K j) (Subtype.val ⁻¹' A) M i) := by
  let 𝒞 : Set (Set Y) := {P | ∃ L : Set E, IsCompact L ∧ Convex ℝ L ∧ P = φ '' L}
  refine module_finite_cohomology_biUnion M hA (𝒞 := 𝒞) ?_ ?_ ?_ s (fun j => φ '' K j)
    (fun j hj => ⟨K j, hK j hj, hKc j hj, rfl⟩) i
  · rintro P ⟨L, hL, -, rfl⟩
    exact (hL.image hφ.continuous).isClosed
  · rintro P ⟨L, hL, hLc, rfl⟩ Q ⟨L', hL', hL'c, rfl⟩
    exact ⟨L ∩ L', hL.inter_right hL'.isClosed, hLc.inter hL'c,
      (image_inter hφ.injective).symm⟩
  · rintro P ⟨L, hL, hLc, rfl⟩ i
    exact module_finite_cohomology_image_convex M hφ hφA hL hLc i

end Convex

end TopComb.Cech
