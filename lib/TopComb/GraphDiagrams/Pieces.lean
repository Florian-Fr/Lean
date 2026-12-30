module

public import TopComb.GraphDiagrams.Cut

/-!
# The vertices and edges of a subdivided sublevel set

A segment between two consecutive parameters is kept when its image
lies in the subspace. Isolated points and vertices are kept separately.
-/

@[expose] public section

noncomputable section

open Set TopComb.MetricGraphs TopComb.MetricGraphs.MetricGraph
open scoped NNReal

universe u

namespace TopComb.GraphDiagrams.Subdivision

variable {V E : Type u} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}
  {S : Set (MetricGraph Γ ℓ)} (D : Subdivision S)

/-- Vertices after restriction and subdivision. -/
def verts : Set (MetricGraph Γ ℓ) :=
  S ∩ (range (vertex Γ ℓ) ∪
    ⋃ e, point Γ ℓ e '' (Ioo 0 (ℓ e) ∩ (D.cuts : Set ℝ)))

theorem finite_verts [Finite V] [Finite E] : D.verts.Finite := by
  apply Set.Finite.inter_of_right
  refine (finite_range _).union (finite_iUnion fun e => ?_)
  exact (D.cuts.finite_toSet.inter_of_right _).image _

theorem cut_vertex {e : E} {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) (hc : t ∈ D.cuts)
    (hs : point Γ ℓ e t ∈ S) : point Γ ℓ e t ∈ D.verts := by
  refine ⟨hs,?_⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, point_zero]
    exact .inl (mem_range_self _)
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h', point_length]
    exact .inl (mem_range_self _)
  exact .inr (mem_iUnion.mpr ⟨e,t,⟨⟨h,h'⟩,hc⟩,rfl⟩)

/-- An entire subinterval of the initial edge, included in the subspace. -/
@[ext]
structure Piece where
  /-- Original edge. -/
  edge : E
  /-- First parameter. -/
  lo : ℝ
  /-- Last parameter. -/
  hi : ℝ
  next : Next D.cuts lo hi
  lower : 0 ≤ lo
  upper : hi ≤ ℓ edge
  kept : ∀ s ∈ Icc lo hi, point Γ ℓ edge s ∈ S

instance finite_piece [Finite E] : Finite D.Piece := by
  let f : D.Piece → E × ↥D.cuts × ↥D.cuts :=
    fun p => ⟨p.edge,⟨p.lo,p.next.left⟩,⟨p.hi,p.next.right⟩⟩
  apply Finite.of_injective f
  intro p q h
  simp [f] at h
  exact Piece.ext h.1 h.2.1 h.2.2

namespace Piece

variable {D} (p : D.Piece)

/-- Reparametrization by the unit interval. -/
def scale (t : ℝ) := p.lo + (p.hi - p.lo) * t

@[simp] theorem scale_zero : p.scale 0 = p.lo := by simp [scale]

@[simp] theorem scale_one : p.scale 1 = p.hi := by simp [scale]

theorem strict : StrictMono p.scale := by
  intro s t h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr p.next.lt)) _

theorem interior {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : p.scale t ∈ Ioo p.lo p.hi :=
  ⟨p.scale_zero.symm.trans_lt (p.strict ht.1), (p.strict ht.2).trans_eq p.scale_one⟩

theorem param {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : p.scale t ∈ Ioo (0 : ℝ) (ℓ p.edge) :=
  ⟨p.lower.trans_lt (p.interior ht).1, (p.interior ht).2.trans_le p.upper⟩

/-- The parametrization of a retained edge in the metric graph. -/
def atTime (t : ℝ) := point Γ ℓ p.edge (p.scale t)

theorem cont : Continuous p.atTime :=
  (continuous_point _).comp (show Continuous p.scale by unfold scale; fun_prop)

theorem left : p.atTime 0 ∈ D.verts := by
  rw [atTime,scale_zero]
  exact D.cut_vertex ⟨p.lower,p.next.lt.le.trans p.upper⟩ p.next.left
    (p.kept _ ⟨le_rfl,p.next.lt.le⟩)

theorem right : p.atTime 1 ∈ D.verts := by
  rw [atTime,scale_one]
  exact D.cut_vertex ⟨p.lower.trans p.next.lt.le,p.upper⟩ p.next.right
    (p.kept _ ⟨p.next.lt.le,le_rfl⟩)

theorem not_vertex {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : p.atTime t ∉ D.verts := by
  rintro ⟨_,h⟩
  rcases h with ⟨v,hv⟩ | h
  · exact point_ne_vertex (p.param ht) v hv.symm
  obtain ⟨e,t',⟨h',hc⟩,he⟩ := mem_iUnion.mp h
  obtain ⟨_,rfl⟩ := (point_eq_point_iff h' (p.param ht)).mp he
  exact p.next.gap _ (p.interior ht) hc

theorem eq_of_same (q : D.Piece) {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : p.atTime t = q.atTime s) : p = q ∧ t = s := by
  obtain ⟨he,ha⟩ := (point_eq_point_iff (p.param ht) (q.param hs)).mp h
  have hi : q.scale s ∈ Ioo p.lo p.hi := ha ▸ p.interior ht
  obtain ⟨h₁,h₂⟩ := p.next.unique q.next hi (q.interior hs)
  have hp := Piece.ext he h₁ h₂
  subst q
  exact ⟨rfl,p.strict.injective ha⟩

end Piece

theorem cover (x : MetricGraph Γ ℓ) (hx : x ∈ S) :
    x ∈ D.verts ∨ ∃ p : D.Piece, ∃ t ∈ Ioo (0 : ℝ) 1, p.atTime t = x := by
  induction x using MetricGraph.ind with
  | hV v => exact .inl ⟨hx,.inl (mem_range_self _)⟩
  | hE e x hx' =>
    by_cases hc : x ∈ D.cuts
    · exact .inl (D.cut_vertex hx' hc hx)
    obtain ⟨a,b,hab,ha,hb,ht⟩ := exists_next D.zero (D.last e) hx' hc
    let p : D.Piece := ⟨e,a,b,hab,ha,hb,D.fill e a b hab ha hb x ht hx⟩
    have hp := sub_pos.mpr hab.lt
    refine .inr ⟨p,(x-a)/(b-a),⟨div_pos (sub_pos.mpr ht.1) hp,
      (div_lt_one hp).mpr (sub_lt_sub_right ht.2 _)⟩,?_⟩
    change point Γ ℓ e (a + (b-a)*((x-a)/(b-a))) = _
    rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]

end TopComb.GraphDiagrams.Subdivision
