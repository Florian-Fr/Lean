module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

/-!
# The signed distance to a separating closed set

Let `A` be a closed set in a locally path connected metric space, and let `S` be any set. The
function `signedInfDist A S` is the distance to `A` with a negative sign at the points that are
joined to a point of `S` by a path outside of `A`. It is continuous (`continuous_signedInfDist`),
its zeros are the points of `A` (`signedInfDist_eq_zero_iff`), it is negative on `S \ A`
(`signedInfDist_neg`), and if every path from `S` to `T` meets `A`, then it is positive on `T \ A`
(`signedInfDist_pos`). So **a closed set that separates `S` from `T` is the set of zeros of a
continuous function with opposite signs on `S` and `T`.** The construction commutes with isometries
(`signedInfDist_isometryEquiv`).

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Adv. Math. (2026) (arXiv:1804.03057), Section 5.
-/

open Set Filter Metric
open scoped Topology

namespace TopComb.ConvexEquipartitions

variable {X : Type*} [PseudoMetricSpace X] {A S T : Set X} {x : X}

/-- The points that are joined to a point of `S` by a path outside of `A`. -/
def joinedOutside (A S : Set X) : Set X := {x | ∃ y ∈ S, JoinedIn Aᶜ y x}

open Classical in
/-- The distance to `A`, with a negative sign at the points that are joined to a point of `S` by a
path outside of `A`. -/
noncomputable def signedInfDist (A S : Set X) (x : X) : ℝ :=
  if x ∈ joinedOutside A S then -infDist x A else infDist x A

theorem abs_signedInfDist (A S : Set X) (x : X) : |signedInfDist A S x| = infDist x A := by
  unfold signedInfDist
  split_ifs <;> simp [abs_of_nonneg infDist_nonneg]

/-- The zeros of the signed distance are the points of `A`. -/
theorem signedInfDist_eq_zero_iff (hA : IsClosed A) (hne : A.Nonempty) :
    signedInfDist A S x = 0 ↔ x ∈ A := by
  rw [← abs_eq_zero, abs_signedInfDist, hA.mem_iff_infDist_zero hne]

theorem signedInfDist_neg (hA : IsClosed A) (hne : A.Nonempty) (hx : x ∈ S) (hxA : x ∉ A) :
    signedInfDist A S x < 0 := by
  rw [signedInfDist, ite_eq_left ⟨x, hx, JoinedIn.refl hxA⟩, neg_lt_zero]
  exact (hA.notMem_iff_infDist_pos hne).1 hxA

theorem signedInfDist_pos (hA : IsClosed A) (hne : A.Nonempty)
    (h : ∀ y ∈ S, ∀ z ∈ T, ¬JoinedIn Aᶜ y z) (hx : x ∈ T) (hxA : x ∉ A) :
    0 < signedInfDist A S x := by
  rw [signedInfDist, ite_eq_right fun ⟨y, hy, hyx⟩ => h y hy x hx hyx]
  exact (hA.notMem_iff_infDist_pos hne).1 hxA

/-- **The signed distance is continuous.** -/
theorem continuous_signedInfDist [LocallyPathConnectedSpace X] (hA : IsClosed A) :
    Continuous (signedInfDist A S) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ A
  · have h0 : infDist x A = 0 := infDist_zero_of_mem hx
    have h1 : signedInfDist A S x = 0 := by rw [← abs_eq_zero, abs_signedInfDist, h0]
    rw [ContinuousAt, h1, tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, abs_signedInfDist, h0] using
      (continuous_infDist_pt A).tendsto x
  · have hn : pathComponentIn Aᶜ x ∈ 𝓝 x :=
      (hA.isOpen_compl.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)
    by_cases hB : x ∈ joinedOutside A S
    · refine ((continuous_infDist_pt A).neg.continuousAt (x := x)).congr ?_
      filter_upwards [hn] with z hz
      obtain ⟨y, hy, hyx⟩ := hB
      rw [signedInfDist, ite_eq_left ⟨y, hy, hyx.trans hz⟩, Pi.neg_apply]
    · refine ((continuous_infDist_pt A).continuousAt (x := x)).congr ?_
      filter_upwards [hn] with z hz
      rw [signedInfDist, ite_eq_right]
      rintro ⟨y, hy, hyz⟩
      exact hB ⟨y, hy, hyz.trans (JoinedIn.symm hz)⟩

theorem mem_joinedOutside_of_continuous {Y : Type*} [PseudoMetricSpace Y] {A' S' : Set Y}
    {e : X → Y} (he : Continuous e) (hA : ∀ x, e x ∈ A' → x ∈ A) (hS : ∀ x ∈ S, e x ∈ S')
    (hx : x ∈ joinedOutside A S) : e x ∈ joinedOutside A' S' := by
  obtain ⟨y, hy, γ, hγ⟩ := hx
  exact ⟨e y, hS y hy, γ.map he, fun t h => hγ t (hA _ h)⟩

/-- **The signed distance commutes with isometries**: if `e` maps `A` to `A'` and `S` to `S'`, then
the signed distance of `e x` for `A'` and `S'` is that of `x` for `A` and `S`. -/
theorem signedInfDist_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] {A' S' : Set Y} (e : X ≃ᵢ Y)
    (hA : ∀ x, e x ∈ A' ↔ x ∈ A) (hS : ∀ x, e x ∈ S' ↔ x ∈ S) (x : X) :
    signedInfDist A' S' (e x) = signedInfDist A S x := by
  have h1 : infDist (e x) A' = infDist x A := by
    have h : A' = e '' A := by
      ext y
      refine ⟨fun hy => ⟨e.symm y, (hA _).1 (by simpa using hy), by simp⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact (hA z).2 hz
    rw [h, infDist_image e.isometry]
  have h2 : e x ∈ joinedOutside A' S' ↔ x ∈ joinedOutside A S := by
    refine ⟨fun h => ?_, mem_joinedOutside_of_continuous e.continuous (fun x => (hA x).1)
      fun x => (hS x).2⟩
    simpa using mem_joinedOutside_of_continuous e.symm.continuous (A' := A) (S' := S)
      (fun y hy => by simpa using (hA _).2 hy) (fun y hy => (hS _).1 (by simpa using hy)) h
  by_cases h : x ∈ joinedOutside A S
  · rw [signedInfDist, signedInfDist, ite_eq_left (h2.2 h), ite_eq_left h, h1]
  · rw [signedInfDist, signedInfDist, ite_eq_right (mt h2.1 h), ite_eq_right h, h1]

end TopComb.ConvexEquipartitions
