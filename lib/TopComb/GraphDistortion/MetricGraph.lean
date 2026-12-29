module

public import TopComb.GraphDistortion.Propagation

/-!
# From the ordinary edge presentation to the graph estimates

Use the closed arclength parametrizations of the core edges. An interior
parameter has a unique representation, and every short arc at a fixed
parameter realizes distance. Distinct edges may have the same two endpoints,
and both ends of an edge may be the same point. Hanging trees are ordered
from their roots outwards. The root of any attachment can be an interior
point of a core edge, so this ordering preserves the core edge lengths.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

/-- A metric graph given by core edges and finitely many interval attachments.
The ambient length metric and the arclength conditions allow shortcuts between
far points of the same edge. -/
structure FiniteGraph (X E : Type*) [MetricSpace X] where
  /-- Length of each core edge. -/
  len : E → ℝ
  pos : ∀ i, 0 < len i
  /-- Arclength parametrization on the closed interval of the specified length. -/
  run : E → ℝ → X
  edge : ∀ i, ∀ s ∈ Icc 0 (len i), ∀ t ∈ Icc 0 (len i), dist (run i s) (run i t) ≤ dist s t
  speed : ∀ i, ∀ s ∈ Icc 0 (len i), ∀ᶠ t in 𝓝 s,
    t ∈ Icc 0 (len i) → dist (run i s) (run i t) = dist s t
  interior : ∀ i j, ∀ s ∈ Ioo 0 (len i), ∀ t ∈ Icc 0 (len j),
    run i s = run j t → i = j ∧ s = t
  trees : Grown (⋃ i, run i '' Icc 0 (len i)) univ

namespace FiniteGraph

variable {X E : Type*} [MetricSpace X] (G : FiniteGraph X E)

/-- The core, including any bridges between cycles. -/
def core := ⋃ i, G.run i '' Icc 0 (G.len i)

/-- Shortest core edge length. -/
noncomputable def shortest : ℝ≥0∞ := ⨅ i, ENNReal.ofReal (G.len i)

/-- Parameter of an interior point of edge i, zero everywhere else. -/
noncomputable def coord (i : E) (x : X) : ℝ := by
  classical
  exact if h : ∃ s ∈ Ioo 0 (G.len i), G.run i s = x then h.choose else 0

theorem bounds (i : E) (x : X) : G.coord i x ∈ Ico 0 (G.len i) := by
  unfold coord
  split
  next h => exact ⟨h.choose_spec.1.1.le,h.choose_spec.1.2⟩
  exact ⟨le_rfl,G.pos i⟩

theorem own (i : E) (s : ℝ) (hs : s ∈ Icc 0 (G.len i)) :
    G.coord i (G.run i s) = if s = G.len i then 0 else s := by
  unfold coord
  split
  next h =>
    have eq := (G.interior i i _ h.choose_spec.1 s hs h.choose_spec.2).2
    rw [eq,ite_eq_right (show s ≠ G.len i by rw [← eq]; exact h.choose_spec.1.2.ne)]
  next h =>
    split
    · rfl
    next hn =>
      exact hs.1.eq_or_lt.resolve_right fun hh => h ⟨s,⟨hh,lt_of_le_of_ne hs.2 hn⟩,rfl⟩

theorem other (i j : E) (h : j ≠ i) (s : ℝ) (hs : s ∈ Icc 0 (G.len i)) :
    G.coord j (G.run i s) = 0 := by
  unfold coord
  split
  next he => exact (h (G.interior j i _ he.choose_spec.1 s hs he.choose_spec.2).1).elim
  rfl

variable [Fintype E]

include G in
theorem compact : CompactSpace X :=
  ⟨Grown.compact G.trees (isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (edge_continuous (G.edge i)))⟩

theorem parameter (i : E) : Parameter G.core (G.len i) (G.coord i) := by
  refine ⟨fun x _ => G.bounds i x,fun a ha hh x _ => ?_⟩
  let P := fun y => |a (G.coord i x) - a (G.coord i y)| ≤ dist x y
  have he : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ G.run j '' Icc 0 (G.len j) → P y := by
    refine eventually_all.mpr fun j =>
      along_edge (edge_continuous (G.edge j)) fun s hs hse => ?_
    filter_upwards [G.speed _ s hs] with t ht ht'
    unfold P
    rw [← hse,ht ht']
    by_cases h : i = j
    · subst j
      have eq (u) (hu : u ∈ Icc 0 (G.len i)) : a (G.coord i (G.run i u)) = a u := by
        rw [G.own i u hu]
        split
        · subst u; exact ha
        rfl
      rw [eq s hs,eq t ht']
      exact hh s hs t ht'
    rw [G.other j i h _ hs,G.other j i h _ ht',sub_self,abs_zero]
    exact dist_nonneg
  filter_upwards [he] with y hy hy'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy'
  exact hy j hj

/-- Derivation of wrapped nonexpanding coordinates from ordinary edge parameters. -/
theorem coordinates [IsGeodesicSpace X] :
    ∃ H : Core X E, H.Graph ∧ H.base = G.core ∧ H.shortest = G.shortest := by
  choose q hq he hf _ using fun i => Grown.parameter G.trees (G.parameter i)
  let w := fun i => Winding.mk (G.len i) (G.pos i) (q i)
    (fun x => (hq i).bounds x trivial) (hq i).wrapped
  have hm (i) (s) (hs : s ∈ Icc 0 (G.len i)) : G.run i s ∈ G.core :=
    mem_iUnion.mpr ⟨i,s,hs,rfl⟩
  let H : Core X E := ⟨w,G.run,G.edge,
    fun i s hs => (he i (hm _ _ hs)).trans (G.own i s hs),
    fun i j h s hs => (he j (hm _ _ hs)).trans (G.other i j h s hs)⟩
  refine ⟨H,⟨G.trees,?_⟩,rfl,rfl⟩
  intro i
  change (q i '' G.coreᶜ).Finite
  simpa [sdiff_eq,core] using hf i

variable [Nonempty X] [IsLengthSpace X]

/-- Theorem 6.11 for the intrinsic length metric. -/
theorem equality {S : Set X} (hl : (leaves X).Nonempty → boundaryGap (leaves X) S < gap S)
    (hd : correspondenceEGHDist X S < G.shortest / 24) :
    correspondenceEGHDist X S = gap S := by
  have := G.compact
  have : IsGeodesicSpace X := isGeodesicSpace_of_properSpace
  obtain ⟨H,hH,_,he⟩ := G.coordinates
  exact hH.equality hl (by rwa [he])

/-- Theorem 7.5 for the intrinsic length metric. -/
theorem fractional (S : Set X) :
    min (min (min (gap S / 2) (leafLength (leaves X) G.core / 4))
      (separation (leaves X) / 2)) (G.shortest / 24) ≤ correspondenceEGHDist X S := by
  have := G.compact
  have : IsGeodesicSpace X := isGeodesicSpace_of_properSpace
  obtain ⟨H,hH,hb,he⟩ := G.coordinates
  rw [← hb,← he]
  exact hH.fractional S

end FiniteGraph

end TopComb.GraphDistortion
