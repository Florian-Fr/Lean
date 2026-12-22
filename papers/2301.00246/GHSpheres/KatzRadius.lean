module

public import GHSpheres.KatzSubdivision
public import GHSpheres.KatzNeighborhood
public import TopComb.Nerve.PartitionNerve
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Continuous approximation by probability vectors

For an open reflexive relation on a metric space, approximate a point by a
probability vector on a small clique. The approximation has locally finite
support even when the requested precision varies over a parameter space.
A continuous positive radius on a weak realization can be chosen by averaging
distances to the complements of open sets indexed by its vertices.
-/

@[expose] public section

noncomputable section
namespace GHSpheres.Katz

open AbstractSimplicialComplex TopComb TopComb.Nerve Metric
open scoped Topology Classical

namespace Approx

variable {X : Type*} [MetricSpace X]

def width (U : Set X) (x : X) : ℝ :=
  if Uᶜ.Nonempty then infDist x Uᶜ else 1

theorem continuous_width (U : Set X) : Continuous (width U) := by
  unfold width
  split_ifs
  · exact continuous_infDist_pt _
  · exact continuous_const

theorem width_nonneg (U : Set X) (x : X) : 0 ≤ width U x := by
  unfold width
  split
  · exact infDist_nonneg
  · exact zero_le_one

theorem width_pos {U : Set X} (ho : IsOpen U) {x : X} (hx : x ∈ U) :
    0 < width U x := by
  unfold width
  split
  · rename_i h
    exact (infDist_pos_iff_notMem_closure h).mp (by rwa [ho.isClosed_compl.closure_eq,
      Set.notMem_compl_iff])
  · exact zero_lt_one

theorem mem_of_dist_lt {U : Set X} {x y : X} (h : dist x y < width U x) : y ∈ U := by
  by_contra hy
  unfold width at h
  rw [ite_eq_left (show Uᶜ.Nonempty from ⟨y, hy⟩)] at h
  exact h.not_ge (infDist_le_dist_of_mem hy)

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (f : C(K.Realization, X))
  (U : ι → Set X)

/-- A positive weighted average is bounded above by an active summand's value. -/
theorem radius (ho : ∀ i, IsOpen (U i))
    (hm : ∀ x, ∃ i ∈ x.val.support, f x ∈ U i) :
    ∃ δ : C(K.Realization, ℝ), ∀ x, 0 < δ x ∧
      ∃ i ∈ x.val.support, δ x ≤ width (U i) (f x) := by
  let d (x : K.Realization) := ∑ i ∈ x.val.support, x.val i * width (U i) (f x)
  have hd : Continuous d := by
    apply continuous_iff_faceInclusion.mpr
    intro σ
    have he : d ∘ K.faceInclusion σ = fun y =>
        ∑ i ∈ σ.1, (K.faceInclusion σ y).val i * width (U i) (f (K.faceInclusion σ y)) := by
      funext y
      simp only [Function.comp_apply, d, faceInclusion_val]
      exact Finset.sum_subset (StandardSimplex.support_subset y)
        (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_mul])
    rw [he]
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp (continuous_realization_coe K)).comp
        (continuous_faceInclusion K σ)).mul
          ((continuous_width _).comp (f.continuous.comp (continuous_faceInclusion K σ)))
  refine ⟨⟨d, hd⟩, fun x => ?_⟩
  obtain ⟨i, hi, hxi⟩ := hm x
  have hx := Realization.nonneg K x
  refine ⟨Finset.sum_pos' (fun j _ => mul_nonneg (hx j) (width_nonneg _ _))
    ⟨i, hi, mul_pos ((hx i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm)
      (width_pos (ho i) hxi)⟩, ?_⟩
  obtain ⟨j, hj, hmax⟩ := x.val.support.exists_max_image
    (fun k => width (U k) (f x)) ⟨i, hi⟩
  refine ⟨j, hj, ?_⟩
  change d x ≤ _
  have hs : ∑ k ∈ x.val.support, x.val k = 1 := Realization.sum_eq_one K x
  calc
    _ ≤ ∑ k ∈ x.val.support, x.val k * width (U j) (f x) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmax k hk) (hx k)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

variable {G : FlagComplex.Data X} (g : FlagComplex.Refl G)
local notation "P" => FlagComplex.complex G g

/-- The maximum precision used near a point. -/
def size (G : FlagComplex.Data X) (x : X) : ℝ :=
  width {p : X × X | G.R p.1 p.2} (x, x) / 2

theorem size_continuous (G : FlagComplex.Data X) : Continuous (size G) :=
  ((continuous_width _).comp (continuous_id.prodMk continuous_id)).div_const _

include g in
theorem size_pos (ho : IsOpen {p : X × X | G.R p.1 p.2}) (x : X) : 0 < size G x :=
  half_pos (width_pos ho (show (x, x) ∈ {p : X × X | G.R p.1 p.2} from g x))

theorem relates {x u v : X} (hu : dist x u < size G x) (hv : dist x v ≤ size G x) :
    G.R u v := by
  have h : dist (x, x) (u, v) < width {p : X × X | G.R p.1 p.2} (x, x) := by
    rw [Prod.dist_eq]
    change max (dist x u) (dist x v) < _
    unfold size at hu hv
    apply max_lt <;> linarith [dist_nonneg (x := x) (y := u), dist_nonneg (x := x) (y := v)]
  exact mem_of_dist_lt h

abbrev Params (X : Type*) [MetricSpace X] := X × Set.Ioi (0:ℝ)

/-- A variable precision approximation of the identity by simplices. -/
theorem sample (ho : IsOpen {p : X × X | G.R p.1 p.2}) :
    ∃ a : C(Params X, (P).Realization),
      (∀ z u, u ∈ (a z).1.support → dist z.1 u < min (size G z.1) z.2.val) ∧
      ∀ z, ∃ T, ∀ᶠ y in 𝓝 z, (a y).1.support ⊆ T := by
  let V (u : X) := {z : Params X | dist z.1 u < min (size G z.1) z.2.val}
  have hv (u : X) : IsOpen (V u) :=
    isOpen_lt (continuous_fst.dist continuous_const) (((size_continuous G).comp
      continuous_fst).min (continuous_subtype_val.comp continuous_snd))
  have hc : Set.univ ⊆ ⋃ u, V u := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z.1, (dist_self _).trans_lt (lt_min (size_pos g ho _) z.2.2)⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hv hc
  have ha (z : Params X) (u : X) (hu : u ∈ ρ.finsupport z) :
      dist z.1 u < min (size G z.1) z.2.val :=
    mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport z).mp hu)
  have hle : partitionNerve ρ ≤ P := by
    intro s hs
    obtain ⟨hn, ⟨z, -, hz⟩ | ⟨u, rfl⟩⟩ := (mem_partitionNerveOn_iff ρ).mp hs
    · exact ⟨hn, fun i hi j hj => relates
        (lt_min_iff.mp (ha z i (hz hi))).1 (lt_min_iff.mp (ha z j (hz hj))).1.le⟩
    · refine ⟨hn, ?_⟩
      simpa using g u
  let a : C(Params X, (P).Realization) :=
    (⟨realizationMap hle, continuous_realizationMap hle⟩ :
      C((partitionNerve ρ).Realization, (P).Realization)).comp (partitionNerveMap ρ)
  have hs (z : Params X) : (a z).1.support = ρ.finsupport z := by
    change (realizationMap hle (partitionNerveMap ρ z)).1.support = _
    rw [realizationMap_val, support_partitionNerveMap]
  exact ⟨a, fun z u hu => ha z u ((hs z) ▸ hu),
    fun z => ⟨ρ.fintsupport z, (ρ.eventually_finsupport_subset z).mono fun y hy => by
      rwa [hs]⟩⟩

end Approx
end GHSpheres.Katz
