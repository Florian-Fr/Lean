module

public import FewVertices.BlockProjection
public import FewVertices.Defs
public import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Combination

/-! # Supporting hyperplanes for the centered block construction -/

@[expose] public section
noncomputable section
namespace FewVertices
open Set Function NormedSpace

namespace InscribedBlock
variable {n ν : ℕ} (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
  (hd : Pairwise (Disjoint on S))

/-- A vertex remains present when no forbidden block lies in its singleton. -/
def surviving : Set (Fin n) := {v | ∀ i, ¬S i ⊆ {v}}

/-- The centered image of a standard coordinate vertex. -/
def column (v : Fin n) : Point (n-ν) := blockCoordinates S hne hd (Pi.single v 1)

/-- The normalized label of a surviving vertex. -/
def vertex (v : Fin n) : Point (n-ν) := normalize (column S hne hd v)

theorem surviving_of_mem {s : Finset (Fin n)} (hs : ∀ i, ¬S i ⊆ s) {v : Fin n} (hv : v ∈ s) :
    v ∈ surviving S := fun i hi => hs i (hi.trans (Finset.singleton_subset_iff.mpr hv))

theorem column_ne_zero {v : Fin n} (hv : v ∈ surviving S) : column S hne hd v ≠ 0 := by
  have safe : blockSafe S (Pi.single v (1 : ℝ)) := by
    constructor
    · intro j
      by_cases hj : j = v
      · subst j; simp
      · rw [Pi.single_eq_of_ne hj]
    · intro i
      obtain ⟨j, hj, hjv⟩ := Finset.not_subset.mp (hv i)
      exact ⟨j, hj, Pi.single_eq_of_ne (by simpa using hjv) _⟩
  apply blockCoordinates_ne_zero S hne hd safe
  simp [Pi.single_apply]

theorem unit_vertex {v : Fin n} (hv : v ∈ surviving S) : ‖vertex S hne hd v‖ = 1 :=
  norm_normalize (column_ne_zero S hne hd hv)

theorem blockFill_nonneg (c : Fin ν → ℝ) (hc : ∀ i, 0 ≤ c i) (v : Fin n) : 0 ≤ blockFill S c v := by
  change 0 ≤ (∑ i ∈ Finset.univ.filter (fun i => v ∈ S i), LinearMap.proj (R := ℝ) i) c
  simp only [LinearMap.sum_apply, LinearMap.proj_apply]
  exact Finset.sum_nonneg fun i _ => hc i

/-- Lift centered coordinates by setting the chosen reference coordinate of each block to zero. -/
def sectionMap (r : Fin ν → Fin n) : Point (n-ν) →ₗ[ℝ] (Fin n → ℝ) :=
  (LinearMap.id - (blockFill S).comp (LinearMap.pi fun i => LinearMap.proj (r i))).comp
    ((blockProjection S).range.subtype.comp (blockRangeEquiv S hne hd).symm.toLinearMap)

theorem sectionMap_coordinates (r : Fin ν → Fin n) (hr : ∀ i, r i ∈ S i) (x : Fin n → ℝ) :
    sectionMap S hne hd r (blockCoordinates S hne hd x) = x - blockFill S (fun i => x (r i)) := by
  change (fun z : (blockProjection S).range => (z : Fin n → ℝ) - blockFill S (fun i => z.val (r i)))
      ((blockRangeEquiv S hne hd).symm ((blockRangeEquiv S hne hd) _)) = _
  rw [LinearEquiv.symm_apply_apply]
  change blockProjection S x - blockFill S (fun i => blockProjection S x (r i)) = _
  have h : (fun i => blockProjection S x (r i)) = (fun i => x (r i)) - blockAverage S x := by
    funext i
    exact blockProjection_of_mem S hd x (hr i)
  rw [h, map_sub, blockProjection_apply]
  abel

theorem sectionMap_column {s : Finset (Fin n)} (r : Fin ν → Fin n) (hr : ∀ i, r i ∈ S i)
    (hrs : ∀ i, r i ∉ s) {v : Fin n} (hv : v ∈ s) :
    sectionMap S hne hd r (column S hne hd v) = Pi.single v 1 := by
  rw [column, sectionMap_coordinates S hne hd r hr]
  have h : (fun i => (Pi.single v 1 : Fin n → ℝ) (r i)) = 0 := by
    funext i
    have hrv : r i ≠ v := fun he => hrs i (he.symm ▸ hv)
    exact Pi.single_eq_of_ne hrv _
  rw [h, map_zero, sub_zero]

theorem independent_face (s : Finset (Fin n)) (hs : ∀ i, ¬S i ⊆ s) :
    LinearIndependent ℝ (fun v : s => vertex S hne hd v) := by
  choose r hr hrs using fun i => Finset.not_subset.mp (hs i)
  let base (v : s) : Fin n → ℝ := Pi.single v.val 1
  have hbase : LinearIndependent ℝ base := by
    have hi := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp (fun v : s => v.val) Subtype.val_injective
    simpa only [Function.comp_def, Pi.basisFun_apply] using hi
  let w (v : s) : ℝˣ := Units.mk0 ‖column S hne hd v‖⁻¹
    (inv_ne_zero (norm_ne_zero_iff.mpr (column_ne_zero S hne hd (surviving_of_mem S hs v.property))))
  have heq : (sectionMap S hne hd r) ∘ (fun v : s => vertex S hne hd v.val) = w • base := by
    funext v
    change sectionMap S hne hd r (‖column S hne hd v.val‖⁻¹ • column S hne hd v.val) = _
    rw [map_smul, sectionMap_column S hne hd r hr hrs v.prop]
    rfl
  apply LinearIndependent.of_comp (sectionMap S hne hd r)
  rw [heq]
  exact hbase.units_smul w

/-- Sum the lifted coefficients on a face, weighting each by the length removed in its radial
normalization. -/
def supportMap (s : Finset (Fin n)) (r : Fin ν → Fin n) : Point (n-ν) →ₗ[ℝ] ℝ :=
  ∑ v ∈ s, ‖column S hne hd v‖ • ((LinearMap.proj v).comp (sectionMap S hne hd r))

theorem supportMap_apply (s : Finset (Fin n)) (r : Fin ν → Fin n) (z : Point (n-ν)) :
    supportMap S hne hd s r z = ∑ v ∈ s, ‖column S hne hd v‖ * sectionMap S hne hd r z v := by
  simp [supportMap, LinearMap.sum_apply]

theorem supportMap_column_on {s : Finset (Fin n)} (r : Fin ν → Fin n) (hr : ∀ i, r i ∈ S i)
    (hrs : ∀ i, r i ∉ s) {v : Fin n} (hv : v ∈ s) :
    supportMap S hne hd s r (column S hne hd v) = ‖column S hne hd v‖ := by
  rw [supportMap_apply, sectionMap_column S hne hd r hr hrs hv]
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · exact fun h => (h hv).elim

theorem supportMap_column_off {s : Finset (Fin n)} (r : Fin ν → Fin n) (hr : ∀ i, r i ∈ S i)
    {v : Fin n} (hv : v ∉ s) : supportMap S hne hd s r (column S hne hd v) ≤ 0 := by
  rw [supportMap_apply, column, sectionMap_coordinates S hne hd r hr]
  apply Finset.sum_nonpos
  intro j hj
  apply mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
  have hjv : j ≠ v := fun h => hv (h ▸ hj)
  rw [Pi.sub_apply, Pi.single_eq_of_ne hjv]
  exact sub_nonpos.mpr (blockFill_nonneg S _ (fun i => by
    by_cases h : r i = v
    · rw [h, Pi.single_eq_same]; exact zero_le_one
    · rw [Pi.single_eq_of_ne h]) _)

theorem face_support (s : Finset (Fin n)) (hs : ∀ i, ¬S i ⊆ s) :
    ∃ f : Point (n-ν) →ₗ[ℝ] ℝ, (∀ v ∈ s, f (vertex S hne hd v) = 1) ∧
      ∀ v ∉ s, f (vertex S hne hd v) ≤ 0 := by
  choose r hr hrs using fun i => Finset.not_subset.mp (hs i)
  refine ⟨supportMap S hne hd s r, ?_, ?_⟩
  · intro v hv
    rw [vertex, NormedSpace.normalize, map_smul, smul_eq_mul, supportMap_column_on S hne hd r hr hrs hv,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (column_ne_zero S hne hd (surviving_of_mem S hs hv)))]
  · intro v hv
    rw [vertex, NormedSpace.normalize, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (supportMap_column_off S hne hd r hr hv)

theorem vertex_injOn : InjOn (vertex S hne hd) (surviving S) := by
  classical
  intro u hu v _ h
  by_contra huv
  obtain ⟨f, hf, hn⟩ := face_support S hne hd {u} hu
  have h0 := hn v (by simpa using Ne.symm huv)
  rw [← h, hf u (Finset.mem_singleton_self _)] at h0
  norm_num at h0

end InscribedBlock
end FewVertices
