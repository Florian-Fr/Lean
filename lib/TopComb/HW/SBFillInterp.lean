module

public import TopComb.PLMfd.Polyhedron
public import TopComb.PLMfd.BallAlexander
public import TopComb.HW.FKTGeneric
public import TauCeti.Topology.PL.Cone
public import TauCeti.Analysis.Normed.Affine.Interpolation
public import TopComb.Unknot.CubeChart
public import TopComb.Unknot.ExpansionTools
public import TopComb.Unknot.CrossShell

@[expose] public section

/-!
# Vertex interpolation, radial extension and clamping

Three elementary PL constructions for the filling map of the single-ball proof of Step B
(`TopComb.HW.joinFillStmt`, `HW/SBFill.lean`):

* `TopComb.HW.exists_interp`: on a finite geometric simplicial complex, prescribed values at the
  vertices extend to a map that is affine on every simplex (hence piecewise affine on `|K|`);
  `TopComb.HW.interp_apply` evaluates it at a convex combination of the vertices of a simplex.
* `TopComb.HW.radExt g u = ‖u‖ • g (‖u‖⁻¹ • u)`, the radial (homogeneous) extension of a map
  from the unit sphere of the sup norm; `TopComb.HW.isPLOn_radExt`: it is PL on the cone over
  any set on which `g` is piecewise affine (TauCeti's `IsPiecewiseAffineOn.coneMap`).
* `TopComb.HW.clampAt m t = max (-m) (min m t)`, the truncation to `[-m, m]`; it keeps the sign
  of `t` and vanishes only at `t = 0`.
-/

noncomputable section

open Set Metric Geometry

namespace TopComb.HW

/-! ### Vertex interpolation -/

section Interp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- An affine map on a convex combination, for any target. -/
theorem affine_sum_weights' (A : E →ᵃ[ℝ] F) {s : Finset E} {a : E → ℝ}
    (ha : ∑ e ∈ s, a e = 1) : A (∑ e ∈ s, a e • e) = ∑ e ∈ s, a e • A e := by
  classical
  have h1 := Finset.affineCombination_eq_linear_combination s (id : E → E) a ha
  have h2 := Finset.affineCombination_eq_linear_combination s (A ∘ (id : E → E)) a ha
  simp only [id_eq, Function.comp_apply] at h1 h2
  rw [← h1, ← h2, Finset.map_affineCombination _ _ _ ha]

/-- **Vertex interpolation.** On a finite geometric simplicial complex `K`, the values of `g`
at the vertices extend to a map `G` that agrees on every simplex with an affine map taking the
values of `g` at its vertices. `G` is piecewise affine on `|K|`. -/
theorem exists_interp (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → F) :
    ∃ G : E → F, TauCeti.IsPiecewiseAffineOn G K.space ∧
      ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] F, (∀ v ∈ s, A v = g v) ∧
        EqOn G A (convexHull ℝ (s : Set E)) := by
  classical
  have hA : ∀ s : K.faces, ∃ A : E →ᴬ[ℝ] F, EqOn A g (s.1 : Set E) := fun s =>
    (K.indep s.2).exists_continuousAffineMap_eqOn g
  choose A hA using hA
  let G : E → F := fun x =>
    if h : ∃ s : K.faces, x ∈ convexHull ℝ (s.1 : Set E) then A h.choose x else 0
  have key : ∀ s : K.faces, EqOn G (A s) (convexHull ℝ (s.1 : Set E)) := by
    intro s x hx
    simp only [G]
    split_ifs with h
    swap
    · exact absurd ⟨s, hx⟩ h
    have hxt : x ∈ convexHull ℝ (h.choose.1 : Set E) := h.choose_spec
    have hx' : x ∈ convexHull ℝ ((h.choose.1 ∩ s.1 : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull h.choose.2 s.2 ⟨hxt, hx⟩
    have heq : EqOn (A h.choose).toAffineMap (A s).toAffineMap
        ((h.choose.1 ∩ s.1 : Finset E) : Set E) := fun v hv => by
      rw [Finset.coe_inter] at hv
      exact (hA h.choose hv.1).trans (hA s hv.2).symm
    exact AffineMap.eqOn_affineSpan heq (convexHull_subset_affineSpan _ hx')
  refine ⟨G, ?_, fun s hs => ⟨A ⟨s, hs⟩, fun v hv => hA ⟨s, hs⟩ hv, key ⟨s, hs⟩⟩⟩
  have : Finite K.faces := hK.to_subtype
  refine TauCeti.isPiecewiseAffineOn_of_finite
    (C := fun s : K.faces => convexHull ℝ (s.1 : Set E)) (A := A)
    (fun s => (isCell_convexHull (K.indep s.2)).1) ?_ fun s x hx => key s hx.2
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩

omit [FiniteDimensional ℝ E] in
/-- The interpolating map at a convex combination of the vertices of a simplex. -/
theorem interp_apply {G g : E → F} {s : Finset E} {A : E →ᴬ[ℝ] F}
    (hAg : ∀ v ∈ s, A v = g v) (hGA : EqOn G A (convexHull ℝ (s : Set E))) {a : E → ℝ}
    (ha0 : ∀ e, 0 ≤ a e) (ha1 : ∑ e ∈ s, a e = 1) :
    G (∑ e ∈ s, a e • e) = ∑ e ∈ s, a e • g e := by
  have hmem : ∑ e ∈ s, a e • e ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun e _ => ha0 e) ha1 fun e he => subset_convexHull ℝ _ he
  rw [hGA hmem]
  have h := affine_sum_weights' A.toAffineMap ha1
  rw [ContinuousAffineMap.coe_toAffineMap] at h
  rw [h]
  exact Finset.sum_congr rfl fun e he => by rw [hAg e he]

end Interp

/-! ### Radial extension from the unit sphere -/

section Radial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

/-- The **radial extension** `u ↦ ‖u‖ • g (‖u‖⁻¹ • u)` of a map from the unit sphere of the sup
norm. -/
def radExt (g : (Fin p → ℝ) → F) (u : Fin p → ℝ) : F :=
  ‖u‖ • g (‖u‖⁻¹ • u)

theorem radExt_zero (g : (Fin p → ℝ) → F) : radExt g 0 = 0 := by
  simp [radExt]

theorem radExt_of_norm_eq_one (g : (Fin p → ℝ) → F) {u : Fin p → ℝ} (hu : ‖u‖ = 1) :
    radExt g u = g u := by
  simp [radExt, hu]

/-- **The radial extension is PL** on every set of points `u` with `‖u‖⁻¹ • u` in a set on which
`g` is piecewise affine (for `u ≠ 0`). -/
theorem isPLOn_radExt {g : (Fin p → ℝ) → F} {T : Set (Fin p → ℝ)}
    (hg : TauCeti.IsPiecewiseAffineOn g T) {X : Set (Fin p → ℝ)}
    (hX : ∀ u ∈ X, u ≠ 0 → ‖u‖⁻¹ • u ∈ T) : TauCeti.IsPLOn (radExt g) X := by
  have h1 : TauCeti.IsPLOn (fun u : Fin p → ℝ => (u, ‖u‖)) X :=
    (TauCeti.isPLOn_id X).prodMk (isPLOn_norm X)
  have h2 : MapsTo (fun u : Fin p → ℝ => (u, ‖u‖)) X (T.cone ℝ) := by
    intro u hu
    refine Set.mem_cone.2 ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · exact Or.inl (by simp)
    · exact Or.inr ⟨norm_pos_iff.2 hu0, hX u hu hu0⟩
  have h3 := hg.coneMap.isPLOn.comp h1 h2
  have h4 := (isPLOn_clm (ContinuousLinearMap.fst ℝ F ℝ) univ).comp h3 (fun _ _ => mem_univ _)
  exact h4.congr fun u _ => by
    simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', TauCeti.coneMap_fst, radExt]

end Radial

/-! ### Clamping -/

section Clamp

/-- The truncation `max (-m) (min m t)` of `t` to `[-m, m]`. -/
def clampAt (m t : ℝ) : ℝ :=
  max (-m) (min m t)

theorem abs_clampAt_le {m : ℝ} (hm : 0 ≤ m) (t : ℝ) : |clampAt m t| ≤ m := by
  unfold clampAt
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clampAt_of_abs_le {m t : ℝ} (h : |t| ≤ m) : clampAt m t = t := by
  unfold clampAt
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem clampAt_ne_zero {m t : ℝ} (hm : 0 < m) (ht : t ≠ 0) : clampAt m t ≠ 0 := by
  unfold clampAt
  rcases lt_or_gt_of_ne ht with h | h
  · have : min m t < 0 := min_lt_of_right_lt h
    have : max (-m) (min m t) < 0 := max_lt (by linarith) this
    exact this.ne
  · have : 0 < min m t := lt_min hm h
    exact (lt_max_of_lt_right this).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sums of PL maps are PL. -/
theorem isPLOn_add' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    {s : Set E} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => f x + g x) s :=
  ((isPLOn_clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) univ).comp
    (hf.prodMk hg) (fun _ _ => mem_univ _)).congr fun x _ => by simp

theorem isPLOn_clampAt {m f : E → ℝ} {s : Set E} (hm : TauCeti.IsPLOn m s)
    (hf : TauCeti.IsPLOn f s) : TauCeti.IsPLOn (fun x => clampAt (m x) (f x)) s :=
  isPLOn_max (isPLOn_neg hm) (isPLOn_min hm hf)

end Clamp

end TopComb.HW
