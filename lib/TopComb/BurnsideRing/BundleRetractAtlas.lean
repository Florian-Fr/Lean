module

public import TopComb.BurnsideRing.CartanContinuousAverage
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local equivariant bundle charts and finite presentations

An atlas uses ordinary complex coordinates, with rank allowed to vary between charts.
The continuity condition tests the action in these coordinates. For the identity
element it includes the transition functions of the underlying vector bundle.

Over a compact Hausdorff space we take a finite subcover and square roots of a
subordinate partition of unity. Weighting both the coordinate maps and the local
frames by these functions gives a splitting into a finite product.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

open Averaging

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {B : DiscreteBundle ℂ G X} {ι : Type*}

/-- The fibre over a point of the base. -/
abbrev Fibre (B : DiscreteBundle ℂ G X) (x : X) := B.obj (ActionCategory.objEquiv G X x)

/-- The fibrewise linear action. -/
def actFibre (B : DiscreteBundle ℂ G X) (g : G) (x : X) :
    Fibre B x →ₗ[ℂ] Fibre B (g • x) :=
  (B.map (step g (ActionCategory.objEquiv G X x))).hom.hom

/-- Local trivializations of the bundle and continuity of its action in these charts.
Only the restrictions of the coordinate maps and frames to the chart domains matter. -/
structure BundleAtlas (B : DiscreteBundle ℂ G X) (ι : Type*) where
  rank : ι → ℕ
  domain : ι → Set X
  isOpen : ∀ i, IsOpen (domain i)
  cover : Set.univ ⊆ ⋃ i, domain i
  coord : ∀ i x, Fibre B x →ₗ[ℂ] (Fin (rank i) → ℂ)
  frame : ∀ i x, (Fin (rank i) → ℂ) →ₗ[ℂ] Fibre B x
  frame_coord : ∀ i x, x ∈ domain i → ∀ v, frame i x (coord i x v) = v
  coord_frame : ∀ i x, x ∈ domain i → ∀ u, coord i x (frame i x u) = u
  continuous_action : ∀ i j (g : G) u,
    ContinuousOn (fun x : X => coord j (g • x) (actFibre B g x (frame i x u)))
      (domain i ∩ (fun x => g • x) ⁻¹' domain j)

namespace BundleAtlas

variable (A : BundleAtlas B ι)

/-- Finite continuous weights whose squares sum to one, subordinate to an atlas. -/
structure Weights where
  count : ℕ
  chart : Fin count → ι
  w : Fin count → X → ℂ
  continuous : ∀ k, Continuous (w k)
  subordinate : ∀ k, tsupport (w k) ⊆ A.domain (chart k)
  sum : ∀ x, ∑ k, w k x * w k x = 1

/-- Square roots of a partition of unity on a finite subcover. -/
theorem exists_weights [CompactSpace X] [T2Space X] : Nonempty A.Weights := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover A.domain A.isOpen A.cover
  let j : Fin (Fintype.card s) → ι := fun k => ((Fintype.equivFin s).symm k).val
  have hj : Set.univ ⊆ ⋃ k, A.domain (j k) := by
    intro x hx
    obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hs hx)
    apply Set.mem_iUnion.mpr
    refine ⟨Fintype.equivFin s ⟨i, hi⟩, ?_⟩
    simpa only [j, Equiv.symm_apply_apply] using hi'
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun k => A.domain (j k)) (fun k => A.isOpen _) hj
  refine ⟨Fintype.card s, j, fun k x => (Real.sqrt (ρ k x) : ℂ), ?_, ?_, ?_⟩
  · intro k
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (ρ k).continuous)
  · intro k
    exact (tsupport_comp_subset (g := fun t : ℝ => (Real.sqrt t : ℂ)) (by simp) (ρ k)).trans (hρ k)
  · intro x
    have hs' := ρ.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_fintype] at hs'
    simp only [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (ρ.nonneg _ _),
      ← Complex.ofReal_sum, hs', Complex.ofReal_one]

def weights [CompactSpace X] [T2Space X] : A.Weights := Classical.choice A.exists_weights

namespace Weights

variable {A} (W : A.Weights)

/-- The finite sum of model fibres provided by the chosen subcover. -/
abbrev Space := ∀ k : Fin W.count, Fin (A.rank (W.chart k)) → ℂ

def incl (x : X) : Fibre B x →ₗ[ℂ] W.Space :=
  LinearMap.pi fun k => W.w k x • A.coord (W.chart k) x

def proj (x : X) : W.Space →ₗ[ℂ] Fibre B x :=
  ∑ k : Fin W.count, W.w k x • (A.frame (W.chart k) x).comp (LinearMap.proj k)

theorem incl_apply (x : X) (v : Fibre B x) (k : Fin W.count) :
    W.incl x v k = W.w k x • A.coord (W.chart k) x v := rfl

theorem proj_apply (x : X) (u : W.Space) :
    W.proj x u = ∑ k, W.w k x • A.frame (W.chart k) x (u k) := by
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem proj_incl (x : X) (v : Fibre B x) : W.proj x (W.incl x v) = v := by
  rw [W.proj_apply]
  calc
    _ = ∑ k, (W.w k x * W.w k x) • v := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [W.incl_apply, map_smul, smul_smul]
      by_cases h : W.w k x = 0
      · simp [h]
      rw [A.frame_coord _ _ (W.subordinate k (subset_tsupport _ h))]
    _ = v := by rw [← Finset.sum_smul, W.sum, one_smul]

/-- The nonequivariant retract defined by all weighted charts. -/
def presentation : Presentation B W.Space where
  i x := W.incl x.back
  p x := W.proj x.back
  ip x := W.proj_incl x.back

end Weights

end BundleAtlas

end TopComb.BurnsideRing
