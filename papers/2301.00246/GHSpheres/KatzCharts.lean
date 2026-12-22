module

public import GHSpheres.KatzUnordered
public import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# The topology of the space of tetrahedra

For Remark 5.7 of arXiv:2301.00246, the diameter condition is open in the
closed set of ordered unit quadruples containing the origin in their convex hull.
The unordered quotient inherits local compactness, and its topology is metrizable.
-/

noncomputable section
namespace GHSpheres.Katz

open Topology TopologicalSpace Finset
open scoped RealInnerProductSpace unitInterval

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => Fin 4 → E
local notation "W" => Fin 4 → I

private theorem convex_zero_iff (v : V) :
    (0 : E) ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : W, (∑ i, (w i).val) = 1 ∧ ∑ i, (w i).val • v i = 0 := by
  classical
  constructor
  · intro h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s, w, h₀, h₁, hv⟩ := h
    rw [s.affineCombination_eq_linear_combination _ _ h₁] at hv
    let z (i : Fin 4) := if i ∈ s then w i else 0
    have hz (i : Fin 4) : z i ∈ I := by
      by_cases hi : i ∈ s
      · have hle := single_le_sum h₀ hi
        rw [h₁] at hle
        exact ⟨by simpa [z, hi] using h₀ i hi, by simpa [z, hi] using hle⟩
      simp [z, hi]
    refine ⟨fun i => ⟨z i, hz i⟩, ?_, ?_⟩
    · simpa only [z, ← sum_filter, filter_mem_eq_inter, univ_inter] using h₁
    · simpa only [z, ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter] using hv
  rintro ⟨w, h₁, hv⟩
  rw [← hv]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (w i).property.1)
    h₁ (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

private theorem closed_zero : IsClosed {v : V | (0 : E) ∈ convexHull ℝ (Set.range v)} := by
  have hw (i : Fin 4) : Continuous fun x : V × W => (x.2 i).val :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have h₁ : Continuous fun x : V × W => ∑ i, (x.2 i).val :=
    continuous_finsetSum _ fun i _ => hw i
  have hv : Continuous fun x : V × W => ∑ i, (x.2 i).val • x.1 i :=
    continuous_finsetSum _ fun i _ => (hw i).smul ((continuous_apply i).comp continuous_fst)
  have hc : IsClosed {x : V × W | (∑ i, (x.2 i).val) = 1 ∧
      ∑ i, (x.2 i).val • x.1 i = 0} :=
    (isClosed_eq h₁ continuous_const).inter (isClosed_eq hv continuous_const)
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext x
  simp [convex_zero_iff]

private theorem open_edges (q : ℝ) :
    IsOpen {p : V × V | ∀ i j, -q < ⟪p.1 i, p.2 j⟫} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (((continuous_apply i).comp continuous_fst).inner
      ((continuous_apply j).comp continuous_snd))

instance (q : ℝ) : LocallyCompactSpace (Ordered q) := by
  have hu : IsClosed {v : V | ∀ i, ‖v i‖ = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).norm continuous_const
  have he := (open_edges q).preimage (continuous_id.prodMk continuous_id)
  exact IsLocallyClosed.locallyCompactSpace
    (hu.isLocallyClosed.inter (he.isLocallyClosed.inter closed_zero.isLocallyClosed))

variable {q : ℝ}

theorem isOpenQuotientMap_forget : IsOpenQuotientMap (forget (q := q)) :=
  ⟨forget_surjective, continuous_forget, isOpenMap_forget⟩

instance (q : ℝ) : LocallyCompactSpace (Unordered q) :=
  isOpenQuotientMap_forget.locallyCompactSpace

instance (q : ℝ) : SecondCountableTopology (Unordered q) :=
  TopologicalSpace.Quotient.secondCountableTopology isOpenMap_forget

instance (q : ℝ) : T2Space (Unordered q) := by
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_forget (q := q))).mpr
  simp only [forget_eq, Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun e => isClosed_eq
    (continuous_subtype_val.comp continuous_snd) ?_
  apply continuous_pi
  exact fun i => (continuous_apply (e i)).comp (continuous_subtype_val.comp continuous_fst)

instance (q : ℝ) : MetrizableSpace (Unordered q) :=
  metrizableSpace_of_t3_secondCountable _

/-- Two tetrahedra fit in a common simplex of the strict Vietoris–Rips complex. -/
def Compatible (u v : Unordered q) : Prop :=
  ∀ a ∈ points u, ∀ b ∈ points v, -q < ⟪a, b⟫

theorem compatible_forget (u v : Ordered q) :
    Compatible (forget u) (forget v) ↔ ∀ i j, -q < ⟪u.val i, v.val j⟫ := by
  classical
  simp [Compatible, points_forget]

theorem compatible_self (u : Unordered q) : Compatible u u := by
  obtain ⟨v, rfl⟩ := forget_surjective u
  exact (compatible_forget v v).mpr v.property.2.1

theorem Compatible.symm {u v : Unordered q} (h : Compatible u v) : Compatible v u := by
  intro a ha b hb
  rw [real_inner_comm]
  exact h b hb a ha

/-- The compatibility relation on the orbit space is open. -/
theorem isOpen_compatible (q : ℝ) :
    IsOpen {p : Unordered q × Unordered q | Compatible p.1 p.2} := by
  have hf := isOpenQuotientMap_forget (q := q)
  apply (hf.prodMap hf).isQuotientMap.isOpen_preimage.mp
  simp only [Set.preimage_ofPred_eq, Prod.map_fst, Prod.map_snd, compatible_forget]
  exact (open_edges q).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

end GHSpheres.Katz
