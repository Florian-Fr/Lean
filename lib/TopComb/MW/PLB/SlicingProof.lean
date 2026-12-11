module

public import TopComb.MW.PLB.SlicingChart
public import TopComb.MW.PLB.Statements
public import TopComb.PLMfd.PLSimplicial
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic
public import TauCeti.Topology.PL.Product

@[expose] public section

/-!
# `SlicingStmt` is a theorem

A component of the PL-B proof (`MW/PLB/Statements.lean`):
`TopComb.MW.L4.Slicing.slicingStmt : TopComb.MW.L4.SlicingStmt`.

**Proof.**
1. Triangulate the cube `I^s × I^c` so that the projection to `I^c` is simplicial and every
   `σ j ∩ I^{s+c}` and the boundary part `∂I^s × I^c` are subcomplexes
   (`TopComb.IsCompactPolyhedron.exists_triangulation_simplicial_of_affine`).
2. Choose `b` with `‖b‖ < ε` in the interior of a simplex `Δ` of the base triangulation, by a
   finite closed cover argument (`exists_interior_inter_of_cover`). Take a box
   `closedBall b δ` inside that interior and inside `ball 0 1`, and triangulate it.
3. The slice chart (`exists_sliceChart`) gives a PL homeomorphism
   `H : slice_b × box → cube ∩ pr⁻¹ box` over the box, preserving every subcomplex.
4. Set `χ(x, u) := (H(H⁻¹(x, b).1, ρ u).1, u)` on the cube (the identity outside), where `ρ` is
   the PL coordinatewise clamp onto the box (`clampBox`). The inverse is
   `χ'(x, u) := (H(H⁻¹(x, ρ u).1, b).1, u)`.

Then:
* `χ` is a PL homeomorphism of the cube, fibre-preserving, and the identity over `b`;
* it preserves `∂` because `∂I^s × I^c` is a subcomplex;
* over the box, `χ(x, u) ∈ σ j ↔ (x, b) ∈ σ j` because `H` preserves subcomplexes.

The clamp replaces a radial interpolation, which is not PL in the sup norm. It is
enough here: `SlicingStmt` asks for the fibre maps over every `u` to be homeomorphisms, and the
clamp makes them those over `ρ u`.
-/

noncomputable section

open Set Metric Geometry

namespace TopComb.MW.L4.Slicing

/-- A finite family of closed sets covering a nonempty open set has a member whose interior meets
it. -/
theorem exists_interior_inter_of_cover {X : Type*} [TopologicalSpace X] {ι : Type*}
    (S : Finset ι) (C : ι → Set X) (hC : ∀ i ∈ S, IsClosed (C i)) {O : Set X} (hO : IsOpen O)
    (hne : O.Nonempty) (hcov : O ⊆ ⋃ i ∈ S, C i) : ∃ i ∈ S, (interior (C i) ∩ O).Nonempty := by
  classical
  induction S using Finset.induction_on generalizing O with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    simpa using hcov hx
  | insert a S haS ih =>
    by_cases h : (interior (C a) ∩ O).Nonempty
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · have hO' : (O \ C a).Nonempty := by
        by_contra h'
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h'
        exact h ⟨hne.some, interior_maximal h' hO hne.some_mem, hne.some_mem⟩
      obtain ⟨i, hi, hint⟩ := ih (fun i hi => hC i (Finset.mem_insert_of_mem hi))
        (hO.sdiff (hC a (Finset.mem_insert_self _ _))) hO' fun x hx => by
          have := hcov hx.1
          simp only [mem_iUnion, Finset.mem_insert, exists_prop] at this ⊢
          obtain ⟨j, hj | hj, hxj⟩ := this
          · subst hj; exact absurd hxj hx.2
          · exact ⟨j, hj, hxj⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hint.mono (inter_subset_inter_right _ sdiff_subset)⟩

/-! ### The clamp onto a box -/

section Clamp

variable {c : ℕ} (b : Fin c → ℝ) (δ : ℝ)

/-- The coordinatewise clamp of `u` into the box `closedBall b δ` (sup norm). -/
def clampBox (u : Fin c → ℝ) : Fin c → ℝ := fun i => max (b i - δ) (min (u i) (b i + δ))

variable {b δ}

theorem clampBox_mem (hδ : 0 ≤ δ) (u : Fin c → ℝ) : clampBox b δ u ∈ closedBall b δ := by
  rw [mem_closedBall, dist_pi_le_iff hδ]
  intro i
  rw [Real.dist_eq, abs_le]
  simp only [clampBox]
  constructor
  · have := le_max_left (b i - δ) (min (u i) (b i + δ)); linarith
  · have h1 : min (u i) (b i + δ) ≤ b i + δ := min_le_right _ _
    have := max_le (by linarith : b i - δ ≤ b i + δ) h1
    linarith

theorem clampBox_eq {u : Fin c → ℝ} (hu : u ∈ closedBall b δ) : clampBox b δ u = u := by
  funext i
  have h := (dist_pi_le_iff (dist_nonneg.trans hu)).1 hu i
  rw [Real.dist_eq, abs_le] at h
  simp only [clampBox]
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- An affine function `a * u i + κ`. -/
def coordFn (i : Fin c) (a κ : ℝ) : (Fin c → ℝ) →ᴬ[ℝ] ℝ :=
  a • (ContinuousLinearMap.proj i : (Fin c → ℝ) →L[ℝ] ℝ).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin c → ℝ) κ

theorem coordFn_apply (i : Fin c) (a κ : ℝ) (u : Fin c → ℝ) : coordFn i a κ u = a * u i + κ := by
  simp [coordFn]

theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp

/-- **The clamp is piecewise affine.** -/
theorem isPiecewiseAffineOn_clampBox (hδ : 0 ≤ δ) :
    TauCeti.IsPiecewiseAffineOn (clampBox b δ) univ := by
  classical
  -- the pieces: in each coordinate, below, inside, or above the box
  let g : (Fin c → Fin 3) → Fin c × Bool → (Fin c → ℝ) →ᴬ[ℝ] ℝ := fun τ p =>
    if p.2 then
      (if τ p.1 = 0 then coordFn p.1 1 (-(b p.1 - δ)) else
        if τ p.1 = 1 then coordFn p.1 1 (-(b p.1 + δ)) else coordFn p.1 0 (-1))
    else
      (if τ p.1 = 0 then coordFn p.1 0 (-1) else
        if τ p.1 = 1 then coordFn p.1 (-1) (b p.1 - δ) else coordFn p.1 (-1) (b p.1 + δ))
  let kτ : (Fin c → Fin 3) → Fin c → ℝ := fun τ i =>
    if τ i = 0 then b i - δ else if τ i = 2 then b i + δ else 0
  let L : (Fin c → Fin 3) → (Fin c → ℝ) →L[ℝ] (Fin c → ℝ) := fun τ =>
    ContinuousLinearMap.pi fun i => if τ i = 1 then ContinuousLinearMap.proj i else 0
  let A : (Fin c → Fin 3) → (Fin c → ℝ) →ᴬ[ℝ] (Fin c → ℝ) := fun τ =>
    (L τ).toContinuousAffineMap + ContinuousAffineMap.const ℝ (Fin c → ℝ) (kτ τ)
  have hA : ∀ τ u i, A τ u i = (if τ i = 1 then u i else 0) + kτ τ i := fun τ u i => by
    by_cases h : τ i = 1 <;> simp [A, L, h]
  refine TauCeti.isPiecewiseAffineOn_of_finite (C := fun τ => {u | ∀ p, g τ p u ≤ 0}) (A := A)
    (fun τ => TauCeti.isConvexPolyhedron_setOf_forall (g τ)) (fun u _ => ?_) fun τ u hu => ?_
  · -- every point lies in a piece
    refine mem_iUnion.2 ⟨fun i => if u i ≤ b i - δ then 0 else if u i ≤ b i + δ then 1 else 2,
      fun p => ?_⟩
    obtain ⟨i, bit⟩ := p
    by_cases h1 : u i ≤ b i - δ
    · cases bit <;> simp [g, h1, coordFn_apply]
      linarith
    · by_cases h2 : u i ≤ b i + δ
      · cases bit <;> simp [g, h1, h2, coordFn_apply]
        all_goals linarith
      · cases bit <;> simp [g, h1, h2, coordFn_apply]
        linarith
  · -- on a piece, the clamp is affine
    obtain ⟨-, hu⟩ := hu
    funext i
    have hlo := hu (i, false)
    have hhi := hu (i, true)
    rw [hA]
    simp only [clampBox]
    rcases fin3_cases (τ i) with h | h | h
    · simp [g, h, coordFn_apply] at hlo hhi
      have hr : (if τ i = 1 then u i else 0) + kτ τ i = b i - δ := by simp [kτ, h]
      rw [hr, min_eq_left (by linarith), max_eq_left (by linarith)]
    · simp [g, h, coordFn_apply] at hlo hhi
      have hr : (if τ i = 1 then u i else 0) + kτ τ i = u i := by simp [kτ, h]
      rw [hr, min_eq_left (by linarith), max_eq_right (by linarith)]
    · simp [g, h, coordFn_apply] at hlo hhi
      have hr : (if τ i = 1 then u i else 0) + kτ τ i = b i + δ := by simp [kτ, h]
      rw [hr, min_eq_right (by linarith), max_eq_right (by linarith)]

end Clamp

/-! ### The cube -/

section CubeFacts

variable {s c : ℕ}

theorem isCell_cubeProd : IsConvexCell (closedBall (0 : (Fin s → ℝ) × (Fin c → ℝ)) 1) := by
  refine ⟨?_, isCompact_closedBall _ _⟩
  have h : closedBall (0 : (Fin s → ℝ) × (Fin c → ℝ)) 1 =
      (ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin c → ℝ)).toContinuousAffineMap ⁻¹'
        closedBall 0 1 ∩
      (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin c → ℝ)).toContinuousAffineMap ⁻¹'
        closedBall 0 1 := by
    ext z
    simp [Prod.norm_def]
  rw [h]
  exact ((TauCeti.isConvexPolyhedron_closedBall_pi 0 zero_le_one).preimage _).inter
    ((TauCeti.isConvexPolyhedron_closedBall_pi 0 zero_le_one).preimage _)

/-- The facet `{x i = a}` of the cube. -/
theorem isCell_cubeFacet (i : Fin s) (a : ℝ) :
    IsConvexCell (closedBall (0 : (Fin s → ℝ) × (Fin c → ℝ)) 1 ∩ {z | z.1 i = a}) := by
  refine isCell_cubeProd.inter ?_
  let f : (Fin s → ℝ) × (Fin c → ℝ) →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun b : Bool =>
    if b then f - ContinuousAffineMap.const ℝ _ a else ContinuousAffineMap.const ℝ _ a - f)
    using 1
  ext z
  simp only [mem_ofPred_eq, Bool.forall_bool, ↓reduceIte]
  simp only [f, ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const, Pi.sub_apply,
    Function.const_apply, sub_nonpos, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩; simp at h1 h2; linarith

/-- On the cube, `‖x‖ = 1` iff some coordinate is `±1`. -/
theorem norm_eq_one_iff {x : Fin s → ℝ} (hx : ‖x‖ ≤ 1) :
    ‖x‖ = 1 ↔ ∃ i, x i = 1 ∨ x i = -1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : ‖x‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro i
      have := (norm_le_pi_norm x i).trans hx
      rw [Real.norm_eq_abs] at this ⊢
      rcases (abs_le.1 this) with ⟨h1, h2⟩
      rw [abs_lt]
      exact ⟨lt_of_le_of_ne h1 (Ne.symm (hc i).2), lt_of_le_of_ne h2 (hc i).1⟩
    linarith
  · rintro ⟨i, hi⟩
    refine le_antisymm hx ?_
    have := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at this
    rcases hi with hi | hi <;> rw [hi] at this <;> simpa using this

end CubeFacts

/-! ### The theorem -/

/-- **`SlicingStmt` holds.** -/
theorem slicingStmt : SlicingStmt := by
  classical
  intro s c q σ hσ ε hε
  -- the cube, its boundary in the `I^s` direction, and the given polyhedra in it
  set cube := closedBall (0 : (Fin s → ℝ) × (Fin c → ℝ)) 1 with hcube
  have hcubeP : IsCompactPolyhedron cube := isCell_cubeProd.isCompactPolyhedron
  let Bd : Set ((Fin s → ℝ) × (Fin c → ℝ)) :=
    ⋃ p : Fin s × Bool, cube ∩ {z | z.1 p.1 = if p.2 then 1 else -1}
  have hBd : IsCompactPolyhedron Bd :=
    IsCompactPolyhedron.iUnion fun p => (isCell_cubeFacet p.1 _).isCompactPolyhedron
  have hBdmem : ∀ z ∈ cube, z ∈ Bd ↔ ‖z.1‖ = 1 := by
    intro z hz
    have hz1 : ‖z.1‖ ≤ 1 := (norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz)
    rw [norm_eq_one_iff hz1]
    constructor
    · rintro hzB
      obtain ⟨⟨i, t⟩, -, hzi⟩ := mem_iUnion.1 hzB
      cases t
      · exact ⟨i, Or.inr (by simpa using hzi)⟩
      · exact ⟨i, Or.inl (by simpa using hzi)⟩
    · rintro ⟨i, hi | hi⟩
      · exact mem_iUnion.2 ⟨(i, true), hz, by simpa using hi⟩
      · exact mem_iUnion.2 ⟨(i, false), hz, by simpa using hi⟩
  let P : Fin q ⊕ Unit → Set ((Fin s → ℝ) × (Fin c → ℝ)) :=
    Sum.elim (fun j => σ j ∩ cube) fun _ => Bd
  have hP : ∀ k, IsCompactPolyhedron (P k) := by
    rintro (j | -)
    · exact (hσ j).inter hcubeP
    · exact hBd
  have hPX : ∀ k, P k ⊆ cube := by
    rintro (j | -)
    · exact inter_subset_right
    · exact iUnion_subset fun _ => inter_subset_left
  -- triangulate with the projection simplicial
  let pr : (Fin s → ℝ) × (Fin c → ℝ) →ᴬ[ℝ] (Fin c → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin c → ℝ)).toContinuousAffineMap
  obtain ⟨K, L, hK, hL, hKP, hKL⟩ :=
    hcubeP.exists_triangulation_simplicial_of_affine pr hP hPX
  have hprcube : pr '' cube = closedBall (0 : Fin c → ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 ((norm_snd_le z).trans (mem_closedBall_zero_iff.1 hz))
    · intro hu
      refine ⟨(0, u), mem_closedBall_zero_iff.2 ?_, rfl⟩
      simpa [Prod.norm_def] using mem_closedBall_zero_iff.1 hu
  -- a level `b` near `0` in the interior of a simplex `Δ` of `L`, and a box around it
  have hO : (ball (0 : Fin c → ℝ) (min ε 1)).Nonempty := nonempty_ball.2 (lt_min hε one_pos)
  obtain ⟨Δ, hΔ, hint⟩ := exists_interior_inter_of_cover hL.1.toFinset
    (fun t => convexHull ℝ ((t : Finset (Fin c → ℝ)) : Set (Fin c → ℝ)))
    (fun t _ => t.finite_toSet.isClosed_convexHull ℝ) isOpen_ball hO (by
      intro u hu
      have hu' : u ∈ L.space := by
        rw [hL.2, hprcube]
        exact ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _)) hu
      obtain ⟨t, ht, hut⟩ := SimplicialComplex.mem_space_iff.1 hu'
      exact mem_iUnion₂.2 ⟨t, hL.1.mem_toFinset.2 ht, hut⟩)
  rw [hL.1.mem_toFinset] at hΔ
  obtain ⟨b, hbint, hbO⟩ := hint
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_ball) b ⟨hbint, hbO⟩
  set δ := r / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hboxint : closedBall b δ ⊆ interior (convexHull ℝ ((Δ : Finset _) : Set (Fin c → ℝ))) :=
    fun u hu => (hrb (closedBall_subset_ball (by linarith) hu)).1
  have hboxball : closedBall b δ ⊆ ball 0 1 := fun u hu =>
    ball_subset_ball (min_le_right _ _) (hrb (closedBall_subset_ball (by linarith) hu)).2
  have hbnorm : ‖b‖ < ε := by
    have := mem_ball_zero_iff.1 hbO
    exact this.trans_le (min_le_left _ _)
  have hboxcell : IsConvexCell (closedBall b δ) :=
    ⟨TauCeti.isConvexPolyhedron_closedBall_pi b hδ.le, isCompact_closedBall _ _⟩
  obtain ⟨D, hD⟩ := hboxcell.isCompactPolyhedron
  have hri : ∀ u ∈ closedBall b δ,
      u ∈ intrinsicInterior ℝ (convexHull ℝ ((Δ : Finset _) : Set (Fin c → ℝ))) := fun u hu =>
    interior_subset_intrinsicInterior (hboxint hu)
  -- the slice chart over the box
  obtain ⟨H, H', hHpl, hH'pl, hHmap, hH'map, hH'H, hHH', hHfib, hHsub⟩ :=
    exists_sliceChart pr.toAffineMap hK.1 hKL hΔ hD.1 (hD.2 ▸ hri)
      (hri b (mem_closedBall_self hδ.le))
  rw [hK.2, hD.2] at hHpl hH'pl hHmap hH'map hH'H hHH' hHfib hHsub
  set Sl := cube ∩ pr.toAffineMap ⁻¹' {b} with hSl
  set Tot := cube ∩ pr.toAffineMap ⁻¹' closedBall b δ with hTot
  set ρ := clampBox b δ with hρ
  have hbball : b ∈ ball (0 : Fin c → ℝ) 1 := hboxball (mem_closedBall_self hδ.le)
  have hρmem : ∀ u, ρ u ∈ closedBall b δ := clampBox_mem hδ.le
  have hρb : ρ b = b := clampBox_eq (mem_closedBall_self hδ.le)
  have hcubeiff : ∀ z : (Fin s → ℝ) × (Fin c → ℝ), z ∈ cube ↔ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 := by
    intro z
    simp [cube, Prod.norm_def]
  have hpair : ∀ (x : Fin s → ℝ) (u : Fin c → ℝ), ‖x‖ ≤ 1 → u ∈ closedBall b δ → (x, u) ∈ Tot :=
    fun x u hx hu => ⟨(hcubeiff _).2 ⟨hx, (mem_ball_zero_iff.1 (hboxball hu)).le⟩, hu⟩
  have hfst : ∀ z ∈ cube, ‖z.1‖ ≤ 1 := fun z hz => ((hcubeiff z).1 hz).1
  have hfib : ∀ w ∈ Sl ×ˢ closedBall b δ, (H w).2 = w.2 := hHfib
  have hHeq : ∀ w ∈ Sl ×ˢ closedBall b δ, H w = ((H w).1, w.2) := fun w hw =>
    Prod.ext rfl (hfib w hw)
  have hH'eq : ∀ y ∈ Tot, H' y = ((H' y).1, y.2) := fun y hy => by
    refine Prod.ext rfl ?_
    have h1 := hfib _ (hH'map hy)
    rw [hHH' hy] at h1
    exact h1.symm
  have hslice : ∀ y ∈ Tot, ∀ u ∈ closedBall b δ, ((H' y).1, u) ∈ Sl ×ˢ closedBall b δ :=
    fun y hy u hu => ⟨(hH'map hy).1, hu⟩
  -- the transported fibre maps
  let χ : (Fin s → ℝ) × (Fin c → ℝ) → (Fin s → ℝ) × (Fin c → ℝ) := fun z =>
    if z ∈ cube then ((H ((H' (z.1, b)).1, ρ z.2)).1, z.2) else z
  let χ' : (Fin s → ℝ) × (Fin c → ℝ) → (Fin s → ℝ) × (Fin c → ℝ) := fun z =>
    if z ∈ cube then ((H ((H' (z.1, ρ z.2)).1, b)).1, z.2) else z
  have hχ : ∀ z ∈ cube, χ z = ((H ((H' (z.1, b)).1, ρ z.2)).1, z.2) := fun z hz => by
    simp only [χ, hz, ↓reduceIte]
  have hχ' : ∀ z ∈ cube, χ' z = ((H ((H' (z.1, ρ z.2)).1, b)).1, z.2) := fun z hz => by
    simp only [χ', hz, ↓reduceIte]
  have hTb : ∀ z ∈ cube, (z.1, b) ∈ Tot := fun z hz =>
    hpair _ _ (hfst z hz) (mem_closedBall_self hδ.le)
  have hTρ : ∀ z ∈ cube, (z.1, ρ z.2) ∈ Tot := fun z hz => hpair _ _ (hfst z hz) (hρmem _)
  have hHcube : ∀ w ∈ Sl ×ˢ closedBall b δ, ‖(H w).1‖ ≤ 1 := fun w hw =>
    hfst _ (hHmap hw).1
  have hmaps : MapsTo χ cube cube := fun z hz => by
    rw [hχ z hz, hcubeiff]
    exact ⟨hHcube _ (hslice _ (hTb z hz) _ (hρmem _)), ((hcubeiff z).1 hz).2⟩
  have hmaps' : MapsTo χ' cube cube := fun z hz => by
    rw [hχ' z hz, hcubeiff]
    exact ⟨hHcube _ (hslice _ (hTρ z hz) _ (mem_closedBall_self hδ.le)), ((hcubeiff z).1 hz).2⟩
  -- `H (y₁, b) = (z.1, b)` for the slice point `y₁` of `z`
  have hback : ∀ z ∈ cube, H ((H' (z.1, b)).1, b) = (z.1, b) := fun z hz => by
    have := hHH' (hTb z hz)
    rw [hH'eq _ (hTb z hz)] at this
    exact this
  have hback' : ∀ z ∈ cube, H ((H' (z.1, ρ z.2)).1, ρ z.2) = (z.1, ρ z.2) := fun z hz => by
    have := hHH' (hTρ z hz)
    rw [hH'eq _ (hTρ z hz)] at this
    exact this
  have hinv : LeftInvOn χ' χ cube := by
    intro z hz
    have hw := hslice _ (hTb z hz) _ (hρmem z.2)
    rw [hχ' _ (hmaps hz), hχ z hz]
    simp only
    have h1 : ((H ((H' (z.1, b)).1, ρ z.2)).1, ρ z.2) = H ((H' (z.1, b)).1, ρ z.2) :=
      (hHeq _ hw).symm
    rw [h1, hH'H hw, hback z hz]
  have hinv' : LeftInvOn χ χ' cube := by
    intro z hz
    have hw := hslice _ (hTρ z hz) _ (mem_closedBall_self hδ.le)
    rw [hχ _ (hmaps' hz), hχ' z hz]
    simp only
    have h1 : ((H ((H' (z.1, ρ z.2)).1, b)).1, b) = H ((H' (z.1, ρ z.2)).1, b) :=
      (hHeq _ hw).symm
    rw [h1, hH'H hw, hback' z hz]
  -- subcomplexes are carried along
  have hsubP : ∀ k (y : (Fin s → ℝ) × (Fin c → ℝ)), y ∈ Sl → ∀ u ∈ closedBall b δ,
      (H (y, u) ∈ P k ↔ y ∈ P k) := fun k y hy u hu => by
    have h := hHsub (subcomplexIn K (P k)) (subcomplexIn_le K (P k)) (y, u) ⟨hy, hu⟩
    rwa [(hKP k).2] at h
  -- the level `b` and its neighbours
  have hlevel : ∀ z ∈ cube, ∀ u ∈ closedBall b δ, ∀ k,
      (H ((H' (z.1, b)).1, u) ∈ P k ↔ (z.1, b) ∈ P k) := fun z hz u hu k => by
    have hy := (hH'map (hTb z hz)).1
    rw [hsubP k _ hy u hu, ← hsubP k _ hy b (mem_closedBall_self hδ.le), hback z hz]
  -- piecewise affineness, by composition
  let fstW : (Fin s → ℝ) × (Fin c → ℝ) →ᴬ[ℝ] (Fin s → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin c → ℝ)).toContinuousAffineMap
  let fstC : ((Fin s → ℝ) × (Fin c → ℝ)) × (Fin c → ℝ) →ᴬ[ℝ] (Fin s → ℝ) × (Fin c → ℝ) :=
    (ContinuousLinearMap.fst ℝ ((Fin s → ℝ) × (Fin c → ℝ)) (Fin c → ℝ)).toContinuousAffineMap
  let e1 : (Fin s → ℝ) × (Fin c → ℝ) →ᴬ[ℝ] (Fin s → ℝ) × (Fin c → ℝ) :=
    ((ContinuousLinearMap.inl ℝ (Fin s → ℝ) (Fin c → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin c → ℝ))).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ((Fin s → ℝ) × (Fin c → ℝ)) ((0 : Fin s → ℝ), b)
  have he1 : ∀ z, e1 z = (z.1, b) := fun z => by simp [e1]
  have hpa : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A : (Fin s → ℝ) × (Fin c → ℝ) →ᴬ[ℝ] F),
      TauCeti.IsPiecewiseAffineOn A cube := fun A =>
    TauCeti.isPiecewiseAffineOn_continuousAffineMap A cube
  have hB : TauCeti.IsPiecewiseAffineOn (ρ ∘ pr) cube :=
    (isPiecewiseAffineOn_clampBox hδ.le).comp (hpa pr) (mapsTo_univ _ _)
  refine ⟨b, hbnorm, δ, hδ, hboxball, χ, χ', ?_, ?_, hmaps, hmaps', hinv, hinv', ?_, ?_, ?_, ?_⟩
  · have hA : TauCeti.IsPiecewiseAffineOn (fstC ∘ (H' ∘ e1)) cube :=
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap fstC univ).comp
        (hH'pl.comp (hpa e1) fun z hz => by rw [he1]; exact hTb z hz) (mapsTo_univ _ _)
    have hHG := hHpl.comp (hA.prodMk hB) fun z hz => by
      show ((H' (e1 z)).1, ρ z.2) ∈ Sl ×ˢ closedBall b δ
      rw [he1]; exact hslice _ (hTb z hz) _ (hρmem _)
    refine (((TauCeti.isPiecewiseAffineOn_continuousAffineMap fstW univ).comp hHG
      (mapsTo_univ _ _)).prodMk (hpa pr)).congr fun z hz => ?_
    rw [hχ z hz]
    simp [fstW, fstC, he1, pr]
  · let e2 := fun z : (Fin s → ℝ) × (Fin c → ℝ) => (z.1, ρ z.2)
    have he2 : TauCeti.IsPiecewiseAffineOn e2 cube := (hpa fstW).prodMk hB
    have hA : TauCeti.IsPiecewiseAffineOn (fstC ∘ (H' ∘ e2)) cube :=
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap fstC univ).comp
        (hH'pl.comp he2 fun z hz => hTρ z hz) (mapsTo_univ _ _)
    have hHG := hHpl.comp (hA.prodMk (hpa (ContinuousAffineMap.const ℝ _ b))) fun z hz => by
      show ((H' (e2 z)).1, b) ∈ Sl ×ˢ closedBall b δ
      exact hslice _ (hTρ z hz) _ (mem_closedBall_self hδ.le)
    refine (((TauCeti.isPiecewiseAffineOn_continuousAffineMap fstW univ).comp hHG
      (mapsTo_univ _ _)).prodMk (hpa pr)).congr fun z hz => ?_
    rw [hχ' z hz]
    simp [fstW, fstC, e2, pr]
  · -- the boundary
    intro z hz
    have hz' := (hcubeiff z).1 hz
    rw [hχ z hz]
    have hw := hslice _ (hTb z hz) _ (hρmem z.2)
    have hHw := hHeq _ hw
    have hHc : H ((H' (z.1, b)).1, ρ z.2) ∈ cube := (hHmap hw).1
    simp only [mem_sphere_zero_iff_norm, Prod.norm_def]
    by_cases h2 : ‖z.2‖ = 1
    · rw [h2]
      constructor <;> intro _ <;> exact max_eq_right (by first | exact hHcube _ hw | exact hz'.1)
    · have hlt2 : ‖z.2‖ < 1 := lt_of_le_of_ne hz'.2 h2
      have key := hlevel z hz (ρ z.2) (hρmem _) (Sum.inr ())
      simp only [P, Sum.elim_inr] at key
      rw [hBdmem _ hHc, hBdmem _ (hTb z hz).1] at key
      rw [hHw] at key
      simp only at key
      constructor
      · intro h
        have : ‖(H ((H' (z.1, b)).1, ρ z.2)).1‖ = 1 := by
          rcases le_total ‖(H ((H' (z.1, b)).1, ρ z.2)).1‖ ‖z.2‖ with h' | h'
          · rw [max_eq_right h'] at h; exact absurd h h2
          · rw [max_eq_left h'] at h; exact h
        rw [key.1 this, max_eq_left hz'.2]
      · intro h
        have : ‖z.1‖ = 1 := by
          rcases le_total ‖z.1‖ ‖z.2‖ with h' | h'
          · rw [max_eq_right h'] at h; exact absurd h h2
          · rw [max_eq_left h'] at h; exact h
        rw [key.2 this, max_eq_left hlt2.le]
  · -- fibre-preserving
    intro x u
    by_cases h : (x, u) ∈ cube
    · rw [hχ _ h]
    · simp only [χ, h, ↓reduceIte]
  · -- the identity over `b`
    intro x
    by_cases h : (x, b) ∈ cube
    · rw [hχ _ h]
      simp only
      rw [hρb, hback _ h]
    · simp only [χ, h, ↓reduceIte]
  · -- exact products over the box
    intro j x hx u hu
    have hz : (x, u) ∈ cube :=
      (hcubeiff _).2 ⟨mem_closedBall_zero_iff.1 hx, (mem_ball_zero_iff.1 (hboxball hu)).le⟩
    have hw := hslice _ (hTb _ hz) _ hu
    have hχz : χ (x, u) = H ((H' (x, b)).1, u) := by
      rw [hχ _ hz]
      simp only
      have hρu : ρ u = u := clampBox_eq hu
      rw [hρu, ← hHeq _ hw]
    have hχc : χ (x, u) ∈ cube := hmaps hz
    have key := hlevel (x, u) hz u hu (Sum.inl j)
    simp only [P, Sum.elim_inl] at key
    rw [← hχz] at key
    have hxb : ((x, u).1, b) ∈ cube := (hTb _ hz).1
    constructor
    · intro h
      exact (key.1 ⟨h, hχc⟩).1
    · intro h
      exact (key.2 ⟨h, hxb⟩).1

end TopComb.MW.L4.Slicing
