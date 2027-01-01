module

public import TopComb.GridWire.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Drawing the grid realization

The affine coordinate formula is continuous for the weak topology.
Every point is a vertex or belongs to a closed elementary edge.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.GridWire

open TopComb.SquareBraids Finset AbstractSimplicialComplex

variable {p q : ℕ}


/-- Coordinate drawing of barycentric data. -/
def draw (w : Site p q →₀ ℝ) : ℝ × ℝ := ∑ v, w v • xy v

/-- The barycentric parametrization of a grid edge. -/
def along (e : Move p q) (t : ℝ) : Site p q →₀ ℝ :=
  (1-t) • Finsupp.single (ends e).1 1 + t • Finsupp.single (ends e).2 1

theorem draw_vertex (v : Site p q) : draw (Finsupp.single v 1) = xy v := by
  rw [draw,sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  simp

theorem draw_add (x y : Site p q →₀ ℝ) :
    draw (x+y) = draw x + draw y := by
  simp only [draw,Finsupp.add_apply,add_smul,sum_add_distrib]

theorem draw_smul (t : ℝ) (x : Site p q →₀ ℝ) : draw (t • x) = t • draw x := by
  simp only [draw,Finsupp.smul_apply,smul_sum,smul_assoc]

theorem draw_along (e : Move p q) (t : ℝ) :
    draw (along e t) = (1-t) • xy (ends e).1 + t • xy (ends e).2 := by
  rw [along,draw_add,draw_smul,draw_smul,draw_vertex,draw_vertex]

theorem horizontal (i : Fin p) (j : Fin (q+1)) (t : ℝ) :
    draw (along (Sum.inl (i,j) : Move p q) t) = ((i.val : ℝ)+t,(j.val : ℝ)) := by
  rw [draw_along]
  ext <;> simp [ends,xy] <;> ring

theorem vertical (i : Fin (p+1)) (j : Fin q) (t : ℝ) :
    draw (along (Sum.inr (i,j) : Move p q) t) = ((i.val : ℝ),(j.val : ℝ)+t) := by
  rw [draw_along]
  ext <;> simp [ends,xy] <;> ring

theorem along_mem (e : Move p q) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    along e t ∈ (grid p q).standardGeometricComplex.space := by
  refine (mem_realization_iff (K := grid p q)).mpr ⟨{(ends e).1,(ends e).2},
    mem_graph.mpr (.inr ⟨.inl ⟨e,rfl⟩,card_pair (increasing e).ne⟩),
    ?_⟩
  let : DecidableEq (Site p q →₀ ℝ) := by
    letI : DecidableEq (Site p q) := Classical.decEq _
    infer_instance
  rw [image_insert,image_singleton,coe_insert,coe_singleton,convexHull_pair,
    segment_eq_image]
  exact ⟨t,ht,rfl⟩

theorem cases_real (x : (grid p q).Realization) :
    (∃ v : Site p q, x.val = Finsupp.single v 1) ∨
    ∃ e : Move p q, ∃ t ∈ Set.Icc (0:ℝ) 1, along e t = x.val := by
  obtain ⟨s,hs,hx⟩ := mem_realization_iff.mp x.property
  rcases mem_graph.mp hs with h|⟨he,h⟩
  · obtain ⟨v,rfl⟩ := card_eq_one.mp h
    left
    exact ⟨v,by simpa only [image_singleton,coe_singleton,convexHull_singleton,
      Set.mem_singleton_iff] using hx⟩
  rcases he with ⟨e,rfl⟩|⟨i,j,rfl⟩
  · let : DecidableEq (Site p q →₀ ℝ) := by
      letI : DecidableEq (Site p q) := Classical.decEq _
      infer_instance
    rw [image_insert,image_singleton,coe_insert,coe_singleton,convexHull_pair,
      segment_eq_image] at hx
    exact .inr ⟨e,hx⟩
  rw [box_card] at h
  omega

theorem continuous_draw : Continuous fun x : (grid p q).Realization => draw x.val := by
  apply continuous_finsetSum
  intro v _
  exact ((continuous_apply v).comp (continuous_realization_coe _)).smul continuous_const

end TopComb.GridWire
