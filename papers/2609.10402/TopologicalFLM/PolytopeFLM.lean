module

public import TopologicalFLM.BallVertices
public import TopologicalFLM.RadialPolytope

/-! Remark 3 for a centrally symmetric polytope given by its vertices. The polytope becomes
the unit ball of its gauge norm, and the facets of the unit ball, counted by their vertex sets,
are the maximal faces of the polytope. -/

@[expose] public section
noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Metric Signed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact convex centrally symmetric body with the origin in its interior. -/
structure Body (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  carrier : Set E
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  symm : ∀ x ∈ carrier, -x ∈ carrier
  interior : 0 ∈ _root_.interior carrier

namespace Body
variable (B : Body E)

theorem nhds : B.carrier ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp B.interior
theorem absorbent : Absorbent ℝ B.carrier := absorbent_nhds_zero B.nhds
theorem balanced : Balanced ℝ B.carrier := (balanced_iff_neg_mem B.convex).mpr fun x hx => B.symm x hx

/-- The underlying vector space of `E`, normed by the gauge of the body. -/
def Space (_ : Body E) : Type _ := E

instance : AddCommGroup B.Space := inferInstanceAs (AddCommGroup E)
instance : Module ℝ B.Space := inferInstanceAs (Module ℝ E)
instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ B.Space := inferInstanceAs (FiniteDimensional ℝ E)

/-- The gauge of the body as a group norm. -/
def gaugeNorm : AddGroupNorm B.Space where
  toFun x := gauge B.carrier (x : E)
  map_zero' := gauge_zero
  add_le' x y := gauge_add_le B.convex B.absorbent (x : E) y
  neg' x := gauge_neg B.symm (x : E)
  eq_zero_of_map_eq_zero' _ h := (gauge_eq_zero B.absorbent (B.compact.isVonNBounded ℝ)).mp h

instance : NormedAddCommGroup B.Space := B.gaugeNorm.toNormedAddCommGroup

theorem norm_def (x : B.Space) : ‖x‖ = gauge B.carrier (x : E) := rfl

instance : NormedSpace ℝ B.Space where
  norm_smul_le r x := by
    rw [norm_def, norm_def]
    exact (gauge_smul B.balanced r (x : E)).le

/-- The body is the closed unit ball of its gauge norm. -/
theorem closedBall_eq : closedBall (0 : B.Space) 1 = (B.carrier : Set B.Space) := by
  ext x
  rw [mem_closedBall_zero_iff, norm_def]
  exact (gauge_le_one_iff_mem_closure B.convex B.nhds).trans (by rw [B.compact.isClosed.closure_eq]; exact Iff.rfl)

theorem ballVertices_eq : ballVertices B.Space = (vertices B.carrier : Set B.Space) := by
  rw [ballVertices, closedBall_eq]

end Body

/-- The faces of `P` exposed by linear functionals, as sets of vertices, form a finite family. -/
theorem face_finite {P : Set E} (hf : (vertices P).Finite) : {S | Radial.Face P S}.Finite :=
  hf.powerset.subset (by rintro T ⟨f, _, rfl⟩; exact fun x hx => hx.1)

/-- The supports of the facet functionals of a polytopal unit ball inject into the maximal
faces of the ball. -/
theorem supports_le_facets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hf : (ballVertices X).Finite) (Q : Finset X)
    (hQ : (↑Q : Set X) ⊆ ballVertices X) (hb : PolyBall (Subtype.val : ↥Q → X)) :
    (supports (Subtype.val : ↥Q → X)).ncard ≤
      {S | Maximal (Radial.Face (closedBall (0 : X) 1)) S}.ncard := by
  classical
  let u : ↥Q → X := Subtype.val
  have hvert : ballVertices X = range (signed u) := by
    apply subset_antisymm
    · intro x hx
      have : x ∈ extremePoints ℝ (convexHull ℝ (range (signed u))) := by
        change x ∈ extremePoints ℝ (closedBall (0 : X) 1) at hx
        rwa [← hb] at hx
      exact extremePoints_convexHull_subset this
    · rintro _ ⟨(i|i), rfl⟩
      · exact hQ i.property
      · exact neg_vertex (hQ i.property)
  have vert (x : X) (hx : x ∈ vertices (closedBall (0 : X) 1)) : ∃ i, signed u i = x := by
    have hx' : x ∈ ballVertices X := hx
    rw [hvert] at hx'
    exact hx'
  have isVert (i : Label ↥Q) : signed u i ∈ vertices (closedBall (0 : X) 1) := by
    change signed u i ∈ ballVertices X
    rw [hvert]
    exact mem_range_self i
  let φ : Finset (Label ↥Q) → Set X := fun a => signed u '' (a : Set (Label ↥Q))
  have key (g : Facet u) (i : Label ↥Q) :
      signed u i ∈ φ (active u g.val) ↔ i ∈ active u g.val := by
    constructor
    · rintro ⟨j, hj, he⟩
      have hj' := (mem_active u _ j).mp (Finset.mem_coe.mp hj)
      rw [mem_active, ← he]
      exact hj'
    · exact fun hi => ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  have face (g : Facet u) : φ (active u g.val) =
      {x ∈ vertices (closedBall (0 : X) 1) | g.val x = 1} := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨isVert i, (mem_active u _ i).mp (Finset.mem_coe.mp hi)⟩
    · rintro ⟨hx, h1⟩
      obtain ⟨i, rfl⟩ := vert x hx
      exact (key g i).mpr ((mem_active u _ i).mpr h1)
  have maximal (g : Facet u) :
      Maximal (Radial.Face (closedBall (0 : X) 1)) (φ (active u g.val)) := by
    refine ⟨⟨g.val, fun x hx => ?_, face g⟩, ?_⟩
    · obtain ⟨i, rfl⟩ := vert x hx
      exact g.property.1.signed_le u i
    · rintro T ⟨h, hh, rfl⟩ hsub
      have good : Good u h := fun j => abs_le.mpr ⟨by
          have := hh _ (isVert (.inr j))
          simp only [signed, Sum.elim_inr, map_neg] at this
          linarith,
        hh _ (isVert (.inl j))⟩
      have sub : active u g.val ⊆ active u h := by
        intro i hi
        rw [mem_active]
        exact (hsub ((key g i).mpr hi)).2
      have back := g.property.2 h good sub
      rintro x ⟨hx, h1⟩
      obtain ⟨i, rfl⟩ := vert x hx
      exact (key g i).mpr (back ((mem_active u h i).mpr h1))
  refine Set.ncard_le_ncard_of_injOn φ ?_ ?_ ((face_finite hf).subset fun S hS => hS.1)
  · rintro _ ⟨g, rfl⟩
    exact maximal g
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ he
    ext i
    rw [← key g i, ← key g' i]
    exact Iff.of_eq (congrArg (signed u i ∈ ·) he)

/-- Remark 3: a centrally symmetric polytope in a real space of dimension d+1, with the
origin in its interior, v vertices and f facets, satisfies d ≤ 4 log v log f. Facets are
counted as maximal faces exposed by linear functionals, each recorded by its vertex set. -/
theorem polytope_flm [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d+1) (P : Set E)
    (hc : IsCompact P) (hv : Convex ℝ P) (hs : ∀ x ∈ P, -x ∈ P) (ho : 0 ∈ interior P)
    (hf : (vertices P).Finite) :
    (d : ℝ) ≤ 4*Real.log (vertices P).ncard*Real.log {S | Maximal (Radial.Face P) S}.ncard := by
  let B : Body E := ⟨P, hc, hv, hs, ho⟩
  have hd' : finrank ℝ B.Space = d+1 := hd
  have hvB : (ballVertices B.Space).Finite := by
    rw [B.ballVertices_eq]; exact hf
  obtain ⟨Q, hQ, hb, h⟩ := classical_flm_vertices hd' hvB
  have hle := supports_le_facets hvB Q hQ hb
  have hcard : (ballVertices B.Space).ncard = (vertices P).ncard := by
    rw [B.ballVertices_eq]; exact rfl
  have hfac : {S | Maximal (Radial.Face (closedBall (0 : B.Space) 1)) S}.ncard =
      {S | Maximal (Radial.Face P) S}.ncard := by
    rw [B.closedBall_eq]; exact rfl
  rw [hcard] at h
  rw [hfac] at hle
  have hv0 : 0 ≤ Real.log (vertices P).ncard := Real.log_natCast_nonneg _
  rcases Nat.eq_zero_or_pos (supports (Subtype.val : ↥Q → B.Space)).ncard with h0|h0
  · rw [h0, Nat.cast_zero, Real.log_zero, mul_zero] at h
    have : (d : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg d)
    rw [this]
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  · exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h0)
      (by exact_mod_cast hle)) (by positivity))

end Ball

end TopologicalFLM
