module

public import TopologicalFLM.EquilateralCore
public import TopologicalFLM.Representatives

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Metric
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev ballVertices (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  vertices (closedBall (0 : X) 1)

theorem neg_vertex {x : X} (hx : x ∈ ballVertices X) : -x ∈ ballVertices X := by
  let e := LinearEquiv.neg ℝ (M := X)
  have he : e '' closedBall (0 : X) 1 = closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; simpa [e] using hz
    · intro h; exact ⟨-y,by simpa using h,neg_neg y⟩
  have hh := image_extremePoints (𝕜 := ℝ) e (closedBall (0 : X) 1)
  rw [he] at hh
  change e x ∈ extremePoints ℝ (closedBall 0 1)
  rw [← hh]; exact mem_image_of_mem e hx

theorem LOne.relabel {T U : Type*} [Fintype T] [Fintype U] {v : T → X} (hv : LOne v) (e : U ≃ T) :
    LOne (v ∘ e) := by
  intro a
  have h := hv (a ∘ e.symm)
  rw [← Equiv.sum_comp e (fun i => (a ∘ e.symm) i • v i),← Equiv.sum_comp e (fun i => |(a ∘ e.symm) i|)] at h
  simpa using h

/-- Theorem 36 for a polytopal ball with at most 2N extreme points, in dimension d+1.
The pairwise set has 2k points indexed by the two signed copies of Fin k.
The extra bound d/(1040 log²(2N)) on l follows from the prediction argument. -/
theorem equilateral_and_lone [FiniteDimensional ℝ X] {d N : ℕ} (hd : finrank ℝ X = d+1)
    (hf : (ballVertices X).Finite) (hN : (ballVertices X).ncard ≤ 2*N) :
    ∃ k l : ℕ, ∃ u : Fin k → X, ∃ w : Fin l → X,
      (d : ℝ)/(4*Real.log (2*(N : ℝ))^2) ≤ k ∧
      (∀ i, signed u i ∈ ballVertices X) ∧ (∀ i j, i ≠ j → PairOne (u i) (u j)) ∧
      (∀ a b, a ≠ b → dist (signed u a) (signed u b) = 2) ∧
      (∀ j, w j ∈ ballVertices X) ∧ LOne w ∧
      (d : ℝ)/(1040*Real.log (2*(N : ℝ))^2) ≤ l ∧
      (1/2080 : ℝ)*max (Real.sqrt d/Real.log (2*(N : ℝ))) (d/Real.log (2*(N : ℝ))^3) ≤ l := by
  classical
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (M := X) (by rw [hd]; omega)
  have unit (x : X) (hx : x ∈ ballVertices X) : ‖x‖ = 1 := by
    simpa using extremePoints_closedBall_subset_sphere hx
  have no (x : X) (hx : x ∈ ballVertices X) (he : -x = x) : False := by
    have hh : (2 : ℝ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he
    have hz : x = 0 := (smul_eq_zero.mp hh).resolve_left (by norm_num)
    simpa [hz] using unit _ hx
  obtain ⟨P,hP,he,_,hn⟩ := Signed.representatives hf (fun _ h => neg_vertex h) no
  let v : ↥P → X := Subtype.val
  have hb : PolyBall v := by
    change convexHull ℝ (range (Signed.join P)) = _
    rw [he]
    exact finite_hull _ (isCompact_closedBall _ _) (convex_closedBall _ _) hf
  have ne : Nonempty ↥P := by
    by_contra! hn
    have he : range (signed v) = ∅ := by ext; simp
    unfold PolyBall at hb
    rw [he,convexHull_empty] at hb
    have : (0 : X) ∈ closedBall 0 1 := by simp
    rw [← hb] at this
    exact this
  obtain ⟨C,D,hC,hp,hD,hstrong,hweak⟩ := two_families v hb (fun j => unit _ (hP j.property))
    hd (N := N) (by rw [Fintype.card_coe]; omega)
  let e := (Fintype.equivFin ↥C).symm
  let f := (Fintype.equivFin ↥D).symm
  let u := fun i => v (e i).val
  let w := fun i => v (f i).val
  have hv (i) : u i ∈ ballVertices X := hP (e i).val.property
  have pair (i j) (hn : i ≠ j) : PairOne (u i) (u j) :=
    hp _ (e i).property _ (e j).property (fun hh => hn (e.injective (Subtype.ext hh)))
  refine ⟨_,_,u,w,by simpa using hC,?_,pair,equidistant u (fun i => unit _ (hv i)) pair,
    (fun j => hP (f j).val.property),hD.relabel f,by simpa using hstrong,by simpa using hweak⟩
  rintro (i|i)
  · exact hv _
  · exact neg_vertex (hv _)
end Ball

end TopologicalFLM
