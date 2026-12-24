module

public import KushkuleyBalanov.Chapter3.QuotientSphere
import KushkuleyBalanov.Chapter1.Sphere
import KushkuleyBalanov.Chapter3.StratumProduct
import TopComb.Dimension.ManifoldDimension

/-!
# Chapter 3. Compatible normal sphere maps for three stabilizers

At a zero fixed by the whole group, the normal sphere in the middle
stratum is the H-fixed part of the ambient normal sphere. Its complement
is free, so a prescribed direction map there extends by Corollary 1.4.
-/

@[expose] public section

noncomputable section

open Metric Set Module Submodule TopComb TopologicalSpace MulAction
open scoped RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E V : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)
  (H : Subgroup G) [H.Normal]

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "W" => sphereFixedSpace (ρ.comp H.subtype)
local notation "Z" => sphereFixedSpace (μ.comp H.subtype)
local notation "L" => sphereFixedSpace (fixedQuotient ρ H)
local notation "R" => sphereFixedSpace (fixedQuotient μ H)
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1
local notation "U" => sphere (0 : ↥Lᗮ) 1
local notation "Y" => sphere (0 : ↥Rᗮ) 1

/-- Orthogonality to all fixed vectors can be tested in the H-fixed space. -/
theorem mem_subgroupNormal_iff (x : W) : x ∈ Lᗮ ↔ x.val ∈ Pᗮ := by
  constructor
  · intro hx z hz
    exact hx ((fixedQuotientEquiv ρ H).symm ⟨z, hz⟩).val
      ((fixedQuotientEquiv ρ H).symm ⟨z, hz⟩).property
  · exact fun hx z hz => hx z.val ((mem_fixedQuotient_iff ρ H z).mp hz)

/-- Include the normal vectors along the fixed space in the H-stratum
into the ambient normal space. -/
def subgroupNormalIncl : ↥Lᗮ →ₗᵢ[ℝ] ↥Pᗮ where
  toFun x := ⟨x.val.val, (mem_subgroupNormal_iff ρ H x.val).mp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem subgroupNormalIncl_apply (x : ↥Lᗮ) :
    (subgroupNormalIncl ρ H x).val = x.val.val := rfl

/-- The inclusion restricted to the normal unit sphere. -/
def subgroupNormalSphereIncl : C(U, D) :=
  ⟨fun x => ⟨subgroupNormalIncl ρ H x.val, x.property⟩,
    ((subgroupNormalIncl ρ H).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem subgroupNormalSphereIncl_apply (x : U) :
    (subgroupNormalSphereIncl ρ H x).val = subgroupNormalIncl ρ H x.val := rfl

variable [Finite G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  (hs : letI := orthogonalSphereMulAction ρ
        ∀ x : sphere (0 : E) 1,
          stabilizer G x = ⊤ ∨ stabilizer G x = H ∨ stabilizer G x = ⊥)
  (hdim : finrank ℝ E ≤ finrank ℝ V)

include hs hdim in
/-- **Ingredient of Lemma 3.8, normal map at a fixed zero.** A direction map on the
H-fixed normal sphere extends to the ambient normal sphere when the fixed
ranks agree and the source rank does not exceed the target rank. -/
theorem extend_chainDirection (htop : finrank ℝ P = finrank ℝ Q)
    (u : C(U, Y)) (hu : ∀ (g : G ⧸ H) (x y : U),
      fixedQuotient ρ H g x.val.val = y.val.val →
        fixedQuotient μ H g (u x).val.val = (u y).val.val) :
    ∃ ψ : C(D, T), (∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (ψ x).val.val = (ψ y).val.val) ∧
      ∀ x, ψ (subgroupNormalSphereIncl ρ H x) = subgroupNormalSphereIncl μ H (u x) := by
  rcases isEmpty_or_nonempty D with h | h
  · exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun _ x => isEmptyElim x,
      fun x => isEmptyElim (subgroupNormalSphereIncl ρ H x)⟩
  let _ := orthogonalSphereMulAction (normalRepresentation ρ)
  have : ContinuousConstSMul G D := ⟨fun g =>
    ((normalRepresentation ρ g).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let n := finrank ℝ ↥Pᗮ - 1
  have hp : 0 < finrank ℝ ↥Pᗮ :=
    finrank_pos_iff.mpr ⟨⟨h.some.val, 0, ne_zero_of_mem_sphere one_ne_zero h.some⟩⟩
  have : Fact (finrank ℝ ↥Pᗮ = n + 1) := ⟨by unfold n; omega⟩
  have hc : HasCoveringDimLE D n := by
    apply coveringDim_le_iff.mp
    rw [coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)),
      finrank_euclideanSpace_fin]
  have hv : n < finrank ℝ ↥Qᗮ := by
    have := (P).finrank_add_finrank_orthogonal
    have := (Q).finrank_add_finrank_orthogonal
    unfold n
    omega
  let A := {x : D | x.val.val ∈ W}
  have ha : IsClosed A := (W).isClosed_of_finiteDimensional.preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have hi (g : G) (a : D) (ha : a ∈ A) : g • a ∈ A :=
    mem_subgroupFixed_translate ρ H g _ ha
  have hf (x : D) (hx : x ∉ A) (g : G) (hg : g • x = x) : g = 1 :=
    free_off_subgroupFixed ρ H hs ⟨x.val.val, x.property⟩ hx g
      (congrArg (fun z : D => z.val.val) hg)
  let j : C(A, U) :=
    ⟨fun x => ⟨⟨⟨x.val.val.val, x.property⟩,
      (mem_subgroupNormal_iff ρ H _).mpr x.val.val.property⟩, x.val.property⟩,
      (((continuous_subtype_val.subtype_val.subtype_val).subtype_mk _).subtype_mk _).subtype_mk _⟩
  let f := (subgroupNormalSphereIncl μ H).comp (u.comp j)
  let τ := orthogonalLinearRep (normalRepresentation μ)
  have he (g : G) (a : A) :
      (f ⟨g • (a : D), hi g a a.2⟩ : ↥Qᗮ) = τ g (f a) :=
    Subtype.ext (congrArg (Subtype.val : Z → V)
      (hu (QuotientGroup.mk g) (j a) (j ⟨g • a.val, hi g a a.2⟩) rfl).symm)
  obtain ⟨ψ, hψ, hψA⟩ := corollary_1_4 hc hv τ (fun g => (normalRepresentation μ g).norm_map)
    ha hi hf f he
  refine ⟨ψ, ?_, ?_⟩
  · intro g x y hy
    have hxy : g • x = y := Subtype.ext (Subtype.ext hy)
    rw [← hxy]
    exact congrArg (Subtype.val : ↥Qᗮ → V) (hψ g x).symm
  · intro x
    exact hψA ⟨subgroupNormalSphereIncl ρ H x, x.val.val.property⟩

include hs hdim in
/-- **Ingredient of Lemma 3.8 for three stabilizers.** The middle rank bound supplies
the direction map on the H-fixed normal sphere. -/
theorem exists_chainDirection (hmid : finrank ℝ W ≤ finrank ℝ Z)
    (htop : finrank ℝ P = finrank ℝ Q) :
    ∃ ψ : C(D, T), ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (ψ x).val.val = (ψ y).val.val := by
  have hd : finrank ℝ ↥Lᗮ ≤ finrank ℝ ↥Rᗮ := by
    have hp := (L).finrank_add_finrank_orthogonal
    have hq := (R).finrank_add_finrank_orthogonal
    rw [fixedQuotient_finrank] at hp hq
    omega
  obtain ⟨u, hu⟩ := exists_normalDirection (fixedQuotient ρ H) (fixedQuotient μ H)
    (fixedQuotient_semifree ρ H hs) hd
  obtain ⟨ψ, hψ, _⟩ := extend_chainDirection ρ μ H hs hdim htop u hu
  exact ⟨ψ, hψ⟩

end KushkuleyBalanov
