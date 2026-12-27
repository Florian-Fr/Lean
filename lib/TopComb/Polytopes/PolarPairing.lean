module

public import TopComb.Polytopes.Facets
public import TopComb.Polytope.HalfspaceDescription
public import TopComb.Polytope.BoundaryCx
public import TauCeti.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The polar of a polytope with respect to a perfect pairing

Let `B : E × F → ℝ` be a perfect pairing of finite-dimensional real vector spaces, and let `P` be a
polytope in `E` with `0` in its interior. The polar `P° = {y | B x y ≤ 1 for all x ∈ P}`
(`LinearMap.oneSidedPolar`) is a polytope with `0` in its interior, and the faces of `P°` correspond
to the faces of `P` with reversed inclusions: to `G` corresponds the *dual face*
`polarFace B P G = {y ∈ P° | B x y = 1 for all x ∈ G}`.

The two pairings that are used most are treated in `TopComb.Polytopes.PolarDuality`: `F` is the dual
space of `E`, or `E = F` is a Euclidean space with its inner product. Both follow from this file,
and the symmetry between `P` and `P°` is the passage from `B` to `B.flip`.

* `isPolytope_polar`, `zero_mem_interior_polar`: `P°` is a polytope with `0` in its interior.
* `polar_polar`: `P°° = P` for closed convex sets `P` with `0 ∈ P`.
* `polar_setOf_forall_le_one`: if `P = {x | B x a ≤ 1 for all a ∈ A}` is bounded, `A` finite and
  nonempty, then `P° = conv A`; `polarFace_eq_convexHull`: in this case the dual face of `G ⊆ P` is
  the convex hull of the `a ∈ A` with `B x a = 1` for all `x ∈ G`.
* `zero_mem_interior_iff_exists_finset`: `0` is an interior point of a polytope `P` if and only if
  `P = {x | B x a ≤ 1 for all a ∈ A}` for a finite set `A`.
* `isFace_polarFace`, `polarFace_polarFace`, `polarFace_subset_polarFace_iff`, `polarFaceOrderIso`:
  **the face lattice of `P°` is the opposite of the face lattice of `P`**.
* `faceRank_add_faceRank_polarFace`: the ranks of a face and of its dual face add up to `dim E + 1`.
* `isFacet_polarFace_iff`, `polarFace_eq_singleton_iff`: vertices correspond to facets.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.3: Theorems 2.11 and 2.12,
  Corollaries 2.13 and 2.14.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The bounded set of solutions of a finite system of linear inequalities is a polytope. -/
theorem isPolytope_setOf_forall_le {ι : Type*} [Finite ι] (l : ι → StrongDual ℝ E) (c : ι → ℝ)
    (hb : Bornology.IsBounded {x | ∀ i, l i x ≤ c i}) : IsPolytope {x | ∀ i, l i x ≤ c i} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine TopComb.Polytope.isPolytope_iff_isBounded_and_exists_halfspaces.2
    ⟨hb, n, l ∘ e.symm, c ∘ e.symm, ?_⟩
  ext x
  exact e.symm.surjective.forall

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- The linear functional `x ↦ B x y`. -/
noncomputable def pairingRight (y : F) : StrongDual ℝ E := (B.flip y).toContinuousLinearMap

omit [FiniteDimensional ℝ F] in
@[simp] theorem pairingRight_apply (y : F) (x : E) : pairingRight B y x = B x y := rfl

/-- The dual face of a set `G ⊆ P`: the points `y` of the polar of `P` with `B x y = 1` for all
`x ∈ G`. -/
def polarFace (P G : Set E) : Set F := {y | y ∈ B.oneSidedPolar P ∧ ∀ x ∈ G, B x y = 1}

variable {B} {P G G' : Set E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem mem_polarFace {y : F} :
    y ∈ polarFace B P G ↔ (∀ x ∈ P, B x y ≤ 1) ∧ ∀ x ∈ G, B x y = 1 :=
  and_congr_left fun _ => LinearMap.mem_oneSidedPolar B

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem polarFace_subset : polarFace B P G ⊆ B.oneSidedPolar P := fun _ h => h.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem polarFace_empty : polarFace B P ∅ = B.oneSidedPolar P := by
  ext y
  simp [mem_polarFace]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem polarFace_eq_empty_of_zero_mem (h0 : 0 ∈ G) : polarFace B P G = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  have := hy.2 0 h0
  simp at this

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem polarFace_antitone (h : G ⊆ G') : polarFace B P G' ⊆ polarFace B P G :=
  fun _ hy => ⟨hy.1, fun x hx => hy.2 x (h hx)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The dual face of a convex hull is given by the points that span it (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 2.12): for `P = conv V` and `G = conv V'` it consists of the solutions of the
inequalities `B v y ≤ 1`, `v ∈ V`, and of the equations `B v y = 1`, `v ∈ V'`. -/
theorem polarFace_convexHull {V V' : Set E} :
    polarFace B (convexHull ℝ V) (convexHull ℝ V') =
      {y | (∀ v ∈ V, B v y ≤ 1) ∧ ∀ v ∈ V', B v y = 1} := by
  ext y
  rw [polarFace, mem_ofPred_eq, LinearMap.oneSidedPolar_convexHull,
    LinearMap.mem_oneSidedPolar]
  refine and_congr_right fun _ => ⟨fun h v hv => h v (subset_convexHull ℝ V' hv), fun h x hx => ?_⟩
  have hc : Convex ℝ {x | B.flip y x = 1} := convex_hyperplane (B.flip y).isLinear 1
  exact convexHull_min (fun v hv => h v hv) hc hx

section PerfectPairing

variable (B) [B.IsPerfPair]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem exists_pairing_eq (l : StrongDual ℝ E) : ∃ y : F, ∀ x, B x y = l x := by
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right B).2 l.toLinearMap
  exact ⟨y, fun x => LinearMap.congr_fun hy x⟩

/-- The isomorphism of `F` with the dual space of `E` given by a perfect pairing. -/
noncomputable def pairingEquiv : F ≃L[ℝ] StrongDual ℝ E :=
  (LinearEquiv.ofBijective (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B.flip)
    (LinearMap.toContinuousLinearMap.bijective.comp
      (LinearMap.IsPerfPair.bijective_right B))).toContinuousLinearEquiv

@[simp] theorem pairingEquiv_apply (y : F) (x : E) : pairingEquiv B y x = B x y := rfl

omit [FiniteDimensional ℝ F] in
/-- **The bipolar theorem** for a perfect pairing: the double polar of a set `S` is the closed
convex hull of `S ∪ {0}`. -/
theorem polar_polar_eq_closure (S : Set E) :
    B.flip.oneSidedPolar (B.oneSidedPolar S) = closure (convexHull ℝ (insert 0 S)) := by
  rw [← StrongDual.bipolar_oneSidedPolar]
  ext x
  simp only [LinearMap.mem_oneSidedPolar, StrongDual.mem_oneSidedPolar, mem_ofPred_eq]
  constructor
  · intro hx f hf
    obtain ⟨y, hy⟩ := exists_pairing_eq B f
    rw [← hy]
    exact hx y fun z hz => (hy z).trans_le (hf z hz)
  · exact fun hx y hy => hx (pairingRight B y) fun z hz => hy z hz

omit [FiniteDimensional ℝ F] in
/-- A closed convex set that contains `0` is its double polar (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 2.11(v)). -/
theorem polar_polar_of_isClosed (hc : IsClosed P) (hP : Convex ℝ P) (h0 : 0 ∈ P) :
    B.flip.oneSidedPolar (B.oneSidedPolar P) = P := by
  rw [polar_polar_eq_closure, insert_eq_of_mem h0, hP.convexHull_eq, hc.closure_eq]

omit [FiniteDimensional ℝ F] in
/-- A polytope that contains `0` is its double polar (G. M. Ziegler, *Lectures on Polytopes*,
Theorem 2.11(v)). -/
theorem polar_polar (hP : IsPolytope P) (h0 : 0 ∈ P) :
    B.flip.oneSidedPolar (B.oneSidedPolar P) = P :=
  polar_polar_of_isClosed B hP.isCompact.isClosed hP.convex h0

/-- The polar of a set with `0` in its interior is bounded. -/
theorem isBounded_polar (h0 : 0 ∈ interior P) : Bornology.IsBounded (B.oneSidedPolar P) := by
  obtain ⟨r, hr, hrP⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have hsub : B.oneSidedPolar P ⊆
      (pairingEquiv B).symm '' Metric.closedBall (0 : StrongDual ℝ E) r⁻¹ := by
    intro y hy
    refine ⟨pairingEquiv B y, ?_, (pairingEquiv B).symm_apply_apply y⟩
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [pairingEquiv_apply]
    have key : ∀ z : E, B z y ≤ r⁻¹ * ‖z‖ := by
      intro z
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
      have h1 : (r / ‖z‖) • z ∈ P := hrP (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hz'.ne'])
      have h2 := (LinearMap.mem_oneSidedPolar B).1 hy _ h1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_le_one hz'] at h2
      rw [inv_mul_eq_div, le_div_iff₀ hr]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, key x⟩
    have := key (-x)
    rw [map_neg, LinearMap.neg_apply, norm_neg] at this
    linarith
  exact (((isCompact_closedBall _ _).image (pairingEquiv B).symm.continuous).isBounded).subset hsub

/-- The polar of a bounded set has `0` in its interior. -/
theorem zero_mem_interior_polar (hP : Bornology.IsBounded P) :
    0 ∈ interior (B.oneSidedPolar P) := by
  obtain ⟨R, hR0, hR⟩ := hP.subset_closedBall_lt 0 0
  have hopen : IsOpen {y : F | ‖pairingEquiv B y‖ < R⁻¹} :=
    isOpen_lt (pairingEquiv B).continuous.norm continuous_const
  refine mem_interior.2 ⟨_, fun y hy => (LinearMap.mem_oneSidedPolar B).2 fun x hx => ?_, hopen,
    by simpa using hR0⟩
  have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
  calc B x y ≤ ‖pairingEquiv B y x‖ := le_abs_self _
    _ ≤ ‖pairingEquiv B y‖ * ‖x‖ := (pairingEquiv B y).le_opNorm x
    _ ≤ R⁻¹ * R := mul_le_mul (le_of_lt hy) h1 (norm_nonneg x) (by positivity)
    _ = 1 := inv_mul_cancel₀ hR0.ne'

/-- **The polar of a polytope with `0` in its interior is a polytope** (G. M. Ziegler, *Lectures on
Polytopes*, Section 2.3). Its interior contains `0` by `zero_mem_interior_polar`. -/
theorem isPolytope_polar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsPolytope (B.oneSidedPolar P) := by
  have hb := isBounded_polar B h0
  obtain ⟨S, rfl⟩ := hP
  have h : B.oneSidedPolar (convexHull ℝ (S : Set E)) =
      {y | ∀ s : S, pairingRight B.flip (s : E) y ≤ 1} := by
    rw [LinearMap.oneSidedPolar_convexHull]
    ext y
    rw [LinearMap.mem_oneSidedPolar]
    exact ⟨fun hy s => hy s s.2, fun hy s hs => hy ⟨s, hs⟩⟩
  rw [h] at hb ⊢
  exact isPolytope_setOf_forall_le _ _ hb

omit [FiniteDimensional ℝ E] in
/-- **The polar of a polytope given by inequalities**: if `A` is finite and nonempty and the set
`{x | B x a ≤ 1 for all a ∈ A}` is bounded, then its polar is the convex hull of `A` (G. M. Ziegler,
*Lectures on Polytopes*, Theorem 2.11(vii)). -/
theorem polar_setOf_forall_le_one {A : Set F} (hA : A.Finite) (hne : A.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ a ∈ A, B x a ≤ 1}) :
    B.oneSidedPolar {x : E | ∀ a ∈ A, B x a ≤ 1} = convexHull ℝ A := by
  have hcl : IsClosed (convexHull ℝ A) := hA.isClosed_convexHull ℝ
  have h0 : (0 : F) ∈ convexHull ℝ A := by
    by_contra hcon
    obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ A) hcl hcon
    rw [map_zero] at hu
    obtain ⟨x, hx⟩ := exists_pairing_eq B.flip f
    have hfa : ∀ a ∈ A, B x a < 0 := fun a ha =>
      ((hx a).trans_lt (hfu a (subset_convexHull ℝ A ha))).trans hu
    obtain ⟨R, hR0, hR⟩ := hb.subset_closedBall_lt 0 0
    have hx0 : x ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha⟩ := hne
      simpa using hfa a ha
    have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 : ((R + 1) / ‖x‖) • x ∈ {x : E | ∀ a ∈ A, B x a ≤ 1} := fun a ha => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have : 0 ≤ (R + 1) / ‖x‖ := by positivity
      nlinarith [hfa a ha]
    have h2 := hR h1
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hx0'.ne'] at h2
    linarith
  have h := polar_polar_of_isClosed B.flip hcl (convex_convexHull ℝ A) h0
  rw [LinearMap.oneSidedPolar_convexHull, LinearMap.oneSidedPolar_def B.flip] at h
  exact h

/-- **Interior points and inequalities with right-hand side one**: `0` is an interior point of a
polytope `P` if and only if `P = {x | B x a ≤ 1 for all a ∈ A}` for a finite set `A` (G. M. Ziegler,
*Lectures on Polytopes*, Section 2.3). -/
theorem zero_mem_interior_iff_exists_finset (hP : IsPolytope P) :
    0 ∈ interior P ↔ ∃ A : Finset F, A.Nonempty ∧ P = {x | ∀ a ∈ A, B x a ≤ 1} := by
  constructor
  · intro h0
    obtain ⟨A, hA⟩ := isPolytope_polar B hP h0
    refine ⟨A, ?_, ?_⟩
    · have h1 : (convexHull ℝ (A : Set F)).Nonempty := by
        rw [hA]
        exact ⟨0, LinearMap.zero_mem_oneSidedPolar B P⟩
      exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 h1)
    · conv_lhs => rw [← polar_polar B hP (interior_subset h0), ← hA,
        LinearMap.oneSidedPolar_convexHull, LinearMap.oneSidedPolar_def]
      rfl
  · rintro ⟨A, -, rfl⟩
    refine mem_interior.2 ⟨{x | ∀ a ∈ A, B x a < 1}, fun x hx a ha => (hx a ha).le, ?_, by simp⟩
    have : {x : E | ∀ a ∈ A, B x a < 1} = ⋂ a ∈ A, {x | pairingRight B a x < 1} := by
      ext x
      simp
    rw [this]
    exact isOpen_biInter_finset fun a _ => isOpen_lt (pairingRight B a).continuous continuous_const

/-! ### Dual faces -/

variable {B}

/-- **The dual face is a face of the polar** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 2.13(i)). -/
theorem isFace_polarFace (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : G ⊆ P) :
    IsFace (B.oneSidedPolar P) (polarFace B P G) := by
  have h : polarFace B P G = B.oneSidedPolar P ∩
      ⋂₀ ((fun x => {y ∈ B.oneSidedPolar P | B x y = 1}) '' G) := by
    ext y
    simp only [mem_polarFace, sInter_image, mem_inter_iff, LinearMap.mem_oneSidedPolar, mem_iInter,
      mem_ofPred_eq]
    exact and_congr_right fun h => forall₂_congr fun x _ => (and_iff_right h).symm
  rw [h]
  refine isFace_sInter (isPolytope_polar B hP h0) ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y₀, hy₀, hy₀'⟩
  refine ⟨pairingRight B.flip x, ?_⟩
  ext y
  have hle : ∀ z ∈ B.oneSidedPolar P, B x z ≤ 1 :=
    fun z hz => (LinearMap.mem_oneSidedPolar B).1 hz x (hG hx)
  exact and_congr_right fun hy => ⟨fun h z hz => (hle z hz).trans_eq h.symm,
    fun h => (hle y hy).antisymm (hy₀'.symm.trans_le (h y₀ hy₀))⟩

omit [FiniteDimensional ℝ F] in
/-- **The dual face of the dual face is the given face** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 2.13(ii)). -/
theorem polarFace_polarFace (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : IsFace P G) :
    polarFace B.flip (B.oneSidedPolar P) (polarFace B P G) = G := by
  have hPP := polar_polar B hP (interior_subset h0)
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [polarFace_empty]
    exact polarFace_eq_empty_of_zero_mem (LinearMap.zero_mem_oneSidedPolar B P)
  by_cases hGP : G = P
  · rw [hGP, polarFace_eq_empty_of_zero_mem (interior_subset h0), polarFace_empty, hPP]
  obtain ⟨l, hl⟩ := hG ⟨x₀, hx₀⟩
  have hx₀' : x₀ ∈ {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} := hl ▸ hx₀
  have hl0 : l ≠ 0 := by
    rintro rfl
    refine hGP (hl.trans ?_)
    ext x
    simp
  have hpos : 0 < l x₀ := by
    by_contra hcon
    refine TopComb.Polytope.not_mem_interior_of_isMaxOn hl0 (fun z hz => ?_) h0
    rw [map_zero]
    exact (hx₀'.2 z hz).trans (not_lt.1 hcon)
  obtain ⟨y₀, hy₀⟩ := exists_pairing_eq B ((l x₀)⁻¹ • l)
  have hy₀' : ∀ x, B x y₀ = (l x₀)⁻¹ * l x := hy₀
  have hmem : ∀ x ∈ G, l x = l x₀ := fun x hx => by
    rw [hl] at hx
    exact (hx₀'.2 x hx.1).antisymm (hx.2 x₀ hx₀'.1)
  have hy₀G : y₀ ∈ polarFace B P G := by
    refine mem_polarFace.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hy₀', inv_mul_le_iff₀ hpos, mul_one]
      exact hx₀'.2 x hx
    · rw [hy₀', hmem x hx, inv_mul_cancel₀ hpos.ne']
  refine Subset.antisymm ?_ fun x hx => ⟨hPP.symm ▸ hG.subset hx, fun y hy => hy.2 x hx⟩
  rintro x ⟨hxP, hx⟩
  rw [hPP] at hxP
  have h1 : B x y₀ = 1 := hx y₀ hy₀G
  rw [hy₀', inv_mul_eq_iff_eq_mul₀ hpos.ne', mul_one] at h1
  rw [hl]
  exact ⟨hxP, fun y hy => (hx₀'.2 y hy).trans_eq h1.symm⟩

omit [FiniteDimensional ℝ F] in
/-- **Duality reverses inclusion** (G. M. Ziegler, *Lectures on Polytopes*, Corollary 2.13(iii)). -/
theorem polarFace_subset_polarFace_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : IsFace P G)
    (hG' : IsFace P G') : polarFace B P G' ⊆ polarFace B P G ↔ G ⊆ G' := by
  refine ⟨fun h => ?_, polarFace_antitone⟩
  rw [← polarFace_polarFace (B := B) hP h0 hG, ← polarFace_polarFace (B := B) hP h0 hG']
  exact polarFace_antitone h

variable (B) in
/-- **The face lattice of the polar polytope is the opposite of the face lattice of the polytope**
(G. M. Ziegler, *Lectures on Polytopes*, Corollary 2.14). The isomorphism maps a face to its dual
face. -/
noncomputable def polarFaceOrderIso (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    FaceLattice P ≃o (FaceLattice (B.oneSidedPolar P))ᵒᵈ where
  toFun G := OrderDual.toDual ⟨polarFace B P G.1, isFace_polarFace hP h0 G.2.subset⟩
  invFun G := ⟨polarFace B.flip (B.oneSidedPolar P) (OrderDual.ofDual G).1, by
    have h := isFace_polarFace (B := B.flip) (isPolytope_polar B hP h0)
      (zero_mem_interior_polar B hP.isBounded) (OrderDual.ofDual G).2.subset
    rwa [polar_polar B hP (interior_subset h0)] at h⟩
  left_inv G := Subtype.ext (polarFace_polarFace hP h0 G.2)
  right_inv G := by
    refine congrArg OrderDual.toDual (Subtype.ext ?_)
    have h := polarFace_polarFace (B := B.flip) (isPolytope_polar B hP h0)
      (zero_mem_interior_polar B hP.isBounded) (OrderDual.ofDual G).2
    rwa [polar_polar B hP (interior_subset h0)] at h
  map_rel_iff' {G G'} := polarFace_subset_polarFace_iff hP h0 G.2 G'.2

@[simp] theorem coe_polarFaceOrderIso (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (G : FaceLattice P) :
    (OrderDual.ofDual (polarFaceOrderIso B hP h0 G)).1 = polarFace B P G.1 := rfl

@[simp] theorem coe_polarFaceOrderIso_symm (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (G : (FaceLattice (B.oneSidedPolar P))ᵒᵈ) :
    ((polarFaceOrderIso B hP h0).symm G).1 =
      polarFace B.flip (B.oneSidedPolar P) (OrderDual.ofDual G).1 := rfl

/-- Every face of the polar is the dual face of a unique face. -/
theorem exists_eq_polarFace (hP : IsPolytope P) (h0 : 0 ∈ interior P) {K : Set F}
    (hK : IsFace (B.oneSidedPolar P) K) : ∃ G, IsFace P G ∧ polarFace B P G = K :=
  ⟨_, ((polarFaceOrderIso B hP h0).symm (OrderDual.toDual ⟨K, hK⟩)).2,
    congrArg (fun G => (OrderDual.ofDual G).1)
      ((polarFaceOrderIso B hP h0).apply_symm_apply (OrderDual.toDual ⟨K, hK⟩))⟩

omit [FiniteDimensional ℝ F] in
/-- The dual face of a face is empty for the whole polytope only. -/
theorem polarFace_eq_empty_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : IsFace P G) :
    polarFace B P G = ∅ ↔ G = P := by
  constructor
  · intro h
    rw [← polarFace_polarFace (B := B) hP h0 hG, h, polarFace_empty,
      polar_polar B hP (interior_subset h0)]
  · rintro rfl
    exact polarFace_eq_empty_of_zero_mem (interior_subset h0)

/-! ### The dual face in terms of the inequalities -/

/-- **The dual face in terms of inequalities**: if `P = {x | B x a ≤ 1 for all a ∈ A}` is bounded,
with a finite nonempty set `A`, then the dual face of a set `G ⊆ P` is the convex hull of the
`a ∈ A` whose inequalities hold with equality on `G` (G. M. Ziegler, *Lectures on Polytopes*,
Theorem 2.12). -/
theorem polarFace_eq_convexHull {A : Set F} (hA : A.Finite) (hne : A.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ a ∈ A, B x a ≤ 1})
    (hG : G ⊆ {x : E | ∀ a ∈ A, B x a ≤ 1}) :
    polarFace B {x : E | ∀ a ∈ A, B x a ≤ 1} G = convexHull ℝ {a ∈ A | ∀ x ∈ G, B x a = 1} := by
  set P := {x : E | ∀ a ∈ A, B x a ≤ 1} with hPdef
  have hpolar : B.oneSidedPolar P = convexHull ℝ A := polar_setOf_forall_le_one B hA hne hb
  have hP : IsPolytope P := by
    have : P = {x | ∀ a : A, pairingRight B (a : F) x ≤ 1} := by
      ext x
      exact ⟨fun h a => h a a.2, fun h a ha => h ⟨a, ha⟩⟩
    have := hA.to_subtype
    rw [‹P = _›] at hb ⊢
    exact isPolytope_setOf_forall_le _ _ hb
  have h0 : 0 ∈ interior P := by
    refine (zero_mem_interior_iff_exists_finset B hP).2 ⟨hA.toFinset, by simpa using hne, ?_⟩
    ext x
    simp [hPdef]
  have hF : IsFace (B.oneSidedPolar P) (polarFace B P G) := isFace_polarFace hP h0 hG
  rw [hpolar] at hF
  have hset : {a ∈ A | ∀ x ∈ G, B x a = 1} = A ∩ polarFace B P G := by
    ext a
    refine and_congr_right fun ha => ⟨fun h => mem_polarFace.2 ⟨fun x hx => hx a ha, h⟩,
      fun h => h.2⟩
  rw [hset]
  refine Subset.antisymm (fun y hy => ?_)
    (convexHull_min inter_subset_right (hF.convex (convex_convexHull ℝ A)))
  exact hF.isExtreme.convexHull_inter_subset Subset.rfl ⟨hF.subset hy, hy⟩

/-! ### Dimensions, vertices and facets -/

omit [FiniteDimensional ℝ E] in
/-- A set with interior points has the dimension of the space. -/
theorem affineDim_eq_finrank (h : (interior P).Nonempty) :
    affineDim P = Module.finrank ℝ E := by
  rw [affineDim_eq_finrank_direction_affineSpan, affineSpan_eq_top_of_nonempty_interior
    (h.mono (interior_mono (subset_convexHull ℝ P))), AffineSubspace.direction_top, finrank_top]

/-- **Dimensions of dual faces**: `r(G) + r(G◇) = dim E + 1`, where `r = dim + 1` is the rank in the
face lattice (G. M. Ziegler, *Lectures on Polytopes*, Section 2.3). -/
theorem faceRank_add_faceRank_polarFace (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hG : IsFace P G) :
    faceRank G + faceRank (polarFace B P G) = Module.finrank ℝ E + 1 := by
  have := Fact.mk hP
  have := Fact.mk (isPolytope_polar B hP h0)
  have h := grade_add_grade_of_orderIso (by simp) (polarFaceOrderIso B hP h0) ⟨G, hG⟩
  have h1 := zero_mem_interior_polar B hP.isBounded
  have h3 : faceRank (B.oneSidedPolar P) = Module.finrank ℝ E + 1 := by
    rw [faceRank_of_nonempty ⟨0, interior_subset h1⟩, affineDim_eq_finrank ⟨0, h1⟩,
      ← Module.finrank_of_isPerfPair B]
  exact h.trans h3

/-- The dimensions of a proper nonempty face and of its dual face add up to `dim E - 1`. -/
theorem affineDim_add_affineDim_polarFace (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hG : IsFace P G) (hne : G.Nonempty) (hGP : G ≠ P) :
    affineDim G + affineDim (polarFace B P G) + 1 = Module.finrank ℝ E := by
  have h := faceRank_add_faceRank_polarFace (B := B) hP h0 hG
  have hne' : (polarFace B P G).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, polarFace_eq_empty_iff hP h0 hG]
    exact hGP
  rw [faceRank_of_nonempty hne, faceRank_of_nonempty hne'] at h
  omega

/-- **Vertices correspond to facets**: a face of `P` is a facet if and only if its dual face is a
vertex of the polar. -/
theorem polarFace_eq_singleton_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ Module.finrank ℝ E) (hG : IsFace P G) :
    (∃ y ∈ (B.oneSidedPolar P).extremePoints ℝ, polarFace B P G = {y}) ↔ IsFacet P G := by
  have hd : 1 ≤ affineDim P := by rwa [affineDim_eq_finrank ⟨0, h0⟩]
  rw [← isCoatom_iff_isFacet hP hd (F := ⟨G, hG⟩),
    ← (polarFaceOrderIso B hP h0).isCoatom_iff, ← isAtom_dual_iff_isCoatom]
  exact (isAtom_iff (isPolytope_polar B hP h0) (F := ⟨_, isFace_polarFace hP h0 hG.subset⟩)).symm

/-- **Facets of the polar correspond to vertices**: the dual face of a face `G` of `P` is a facet of
the polar if and only if `G` consists of a vertex. -/
theorem isFacet_polarFace_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ Module.finrank ℝ E) (hG : IsFace P G) :
    IsFacet (B.oneSidedPolar P) (polarFace B P G) ↔ ∃ v ∈ P.extremePoints ℝ, G = {v} := by
  have h := polarFace_eq_singleton_iff (B := B.flip) (isPolytope_polar B hP h0)
    (zero_mem_interior_polar B hP.isBounded)
    (by rwa [← Module.finrank_of_isPerfPair B])
    (isFace_polarFace (B := B) hP h0 hG.subset)
  rw [polarFace_polarFace hP h0 hG, polar_polar B hP (interior_subset h0)] at h
  exact h.symm

/-- **The facet inequalities**: for a polytope `P` with `0` in its interior, `P` is the set of
solutions of the inequalities `B x a ≤ 1`, where `a` runs over the vertices of the polar. -/
theorem eq_setOf_extremePoints_polar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    P = {x | ∀ a ∈ (B.oneSidedPolar P).extremePoints ℝ, B x a ≤ 1} := by
  conv_lhs => rw [← polar_polar B hP (interior_subset h0),
    (isPolytope_polar B hP h0).convexHull_extremePoints, LinearMap.oneSidedPolar_convexHull,
    LinearMap.oneSidedPolar_def]
  rfl

/-- For a facet `H` of `P` there is exactly one `a` such that `B x a ≤ 1` holds on `P` and
`B x a = 1` holds on `H`; it is a vertex of the polar, and `H = {x ∈ P | B x a = 1}`. -/
theorem existsUnique_facet_normal (hP : IsPolytope P) (h0 : 0 ∈ interior P) {H : Set E}
    (hH : IsFacet P H) :
    ∃ a ∈ (B.oneSidedPolar P).extremePoints ℝ, H = {x ∈ P | B x a = 1} ∧
      ∀ b : F, (∀ x ∈ P, B x b ≤ 1) → (∀ x ∈ H, B x b = 1) → b = a := by
  have hE : 1 ≤ Module.finrank ℝ E := by
    rw [← affineDim_eq_finrank ⟨0, h0⟩]
    exact hH.affineDim_pos
  obtain ⟨a, ha, hHa⟩ := (polarFace_eq_singleton_iff (B := B) hP h0 hE hH.1).2 hH
  refine ⟨a, ha, ?_, fun b hb hb' => mem_singleton_iff.1 (hHa ▸ mem_polarFace.2 ⟨hb, hb'⟩)⟩
  conv_lhs => rw [← polarFace_polarFace (B := B) hP h0 hH.1, hHa]
  ext x
  rw [polarFace, polar_polar B hP (interior_subset h0)]
  simp

end PerfectPairing

end TopComb.Polytopes
