module

public import TopComb.Unknot.VerticalGP
public import TopComb.PLMfd.Geometric
public import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Moving vertices of a triangulation of a column (Lemma 22, ambient part)

Zeeman proves Lemma 22 by moving the vertices of a triangulation `K` of the cube slightly. This
file shows that such a move is realized by a PL self-homeomorphism of the column
`P = Q × [lo, top]`, where `Q ⊆ F` is closed and convex. The move is allowed when:
* only vertices `u` with `u.1 ∈ interior Q` move;
* every move is horizontal (heights are kept) and small.

Then the simplicial map `x ↦ ∑ᵤ zᵤ(x) • u'` is such a homeomorphism, where `zᵤ(x)` are the
barycentric coordinates in `K`. It carries every simplex `conv t` of `K` onto the moved simplex
`conv t'`. All vertices move at once, so no intermediate triangulation is needed.

## Proof

Write the map as `φ = id + G` with `G x = ∑ᵤ zᵤ(x) • (u' - u)`.
* **Lipschitz bound.** On each simplex of `K`, `G` is affine with linear part of norm `≤ C · δ`,
  where `δ = ∑ ‖u' - u‖`. A function that is `c`-Lipschitz on finitely many closed sets covering a
  convex set is `c`-Lipschitz on that set (`lipOn_of_closed_cover`). So `G` is `Cδ`-Lipschitz on
  `P`.
* **Injectivity.** `φ x = φ y` gives `‖x - y‖ = ‖G y - G x‖ ≤ Cδ ‖x - y‖`, and `Cδ < 1`.
* **Surjectivity, slice by slice.** `G` is horizontal and vanishes where `x.1 ∉ interior Q`: a
  supporting functional at `x.1` is strictly smaller at every moving vertex (Hahn–Banach). On a
  slice `Q × {t}`, the extension of `G` by `0` is `Cδ`-Lipschitz on `F`, and `u + G u = y` is
  solved by the contraction mapping theorem.
* `φ` is PL (affine on each simplex), so `PLEquiv.ofInjOn'` makes it a PL homeomorphism.

## Main results

* `TopComb.VertexMove.lipOn_of_closed_cover`, `TopComb.VertexMove.lipOn_indicator`,
  `TopComb.VertexMove.exists_add_eq`: the analysis.
* `TopComb.VertexMove.exists_plEquiv_moveVertices`: the stability lemma.
-/

noncomputable section

open Set Metric

namespace TopComb

namespace VertexMove

/-! ### Lipschitz bounds -/

section Analysis

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']

/-- `f` is `c`-Lipschitz on `s`, with a real constant. -/
def LipOn (c : ℝ) (f : E → E') (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖

omit [NormedSpace ℝ E] in
theorem LipOn.mono {c : ℝ} {f : E → E'} {s t : Set E} (h : LipOn c f t) (hst : s ⊆ t) :
    LipOn c f s :=
  fun x hx y hy => h x (hst hx) y (hst hy)

/-- **Gluing Lipschitz bounds.** A function that is `c`-Lipschitz on each of finitely many
closed sets covering a convex set `C` is `c`-Lipschitz on `C`. -/
theorem lipOn_of_closed_cover {C : Set E} (hC : Convex ℝ C) {ι : Type*} [Finite ι]
    (A : ι → Set E) (hA : ∀ i, IsClosed (A i)) (hcov : C ⊆ ⋃ i, A i) {c : ℝ} (hc : 0 ≤ c)
    {f : E → E'} (hf : ∀ i, LipOn c f (A i)) : LipOn c f C := by
  intro x hx y hy
  set d := ‖y - x‖ with hd
  let γ : ℝ → E := fun t => x + t • (y - x)
  have hγC : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht => hC.add_smul_sub_mem hx hy ht
  have hγd : ∀ s t, ‖γ s - γ t‖ = |s - t| * d := by
    intro s t
    simp only [γ, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hd]
  -- local bound: near `t`, `γ s` lies in a piece that contains `γ t`
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < δ →
      ‖f (γ s) - f (γ t)‖ ≤ c * (|s - t| * d) := by
    intro t _
    let B : Set E := ⋃ i ∈ {i | γ t ∉ A i}, A i
    have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun i _ => hA i
    have htB : γ t ∉ B := by
      intro h
      obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 h
      exact hi hti
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB.isOpen_compl (γ t) htB
    refine ⟨r / (d + 1), by positivity, fun s hs hst => ?_⟩
    have hγs : γ s ∉ B := by
      refine hrB ?_
      rw [Metric.mem_ball, dist_eq_norm, hγd]
      calc |s - t| * d ≤ |s - t| * (d + 1) := by gcongr; linarith
        _ < r := by rwa [lt_div_iff₀ (by positivity)] at hst
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hγC s hs))
    have hti : γ t ∈ A i := by
      by_contra h
      exact hγs (mem_biUnion (show i ∈ {i | γ t ∉ A i} from h) hi)
    rw [← hγd]
    exact hf i _ hi _ hti
  -- continuity of `f ∘ γ` on `[0, 1]`
  have hcont : ContinuousOn (fun t => f (γ t)) (Icc 0 1) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := hloc t ht
    refine ⟨min δ (ε / (c * d + 1)), lt_min hδ (by positivity), fun s hs hst => ?_⟩
    rw [Real.dist_eq] at hst
    rw [dist_eq_norm]
    have h₁ := hδf s hs (hst.trans_le (min_le_left _ _))
    have h₂ : |s - t| < ε / (c * d + 1) := hst.trans_le (min_le_right _ _)
    have hcd : 0 ≤ c * d := mul_nonneg hc (norm_nonneg _)
    calc ‖f (γ s) - f (γ t)‖ ≤ c * (|s - t| * d) := h₁
      _ = |s - t| * (c * d) := by ring
      _ ≤ |s - t| * (c * d + 1) := by gcongr; linarith
      _ < ε := by rwa [lt_div_iff₀ (by positivity)] at h₂
  -- real induction along `[0, 1]`
  let S : Set ℝ := {t | ‖f (γ t) - f (γ 0)‖ ≤ c * (t * d)}
  have hS : IsClosed (S ∩ Icc 0 1) := by
    have := isClosed_Icc.isClosed_le (f := fun t => ‖f (γ t) - f (γ 0)‖)
      (g := fun t => c * (t * d)) (hcont.sub continuousOn_const).norm (by fun_prop)
    convert this using 1
    ext t
    simp only [S, mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have h1 : (1 : ℝ) ∈ S := by
    refine hS.mem_of_ge_of_forall_exists_gt (by simp [S]) zero_le_one ?_
    rintro t ⟨htS, ht0, ht1⟩
    obtain ⟨δ, hδ, hδf⟩ := hloc t ⟨ht0, ht1.le⟩
    refine ⟨min (t + δ / 2) 1, ?_, lt_min (by linarith) ht1, min_le_right _ _⟩
    have hs : min (t + δ / 2) 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have hst : |min (t + δ / 2) 1 - t| < δ := by
      rw [abs_of_nonneg (by have := lt_min (show t < t + δ / 2 by linarith) ht1; linarith)]
      have := min_le_left (t + δ / 2) 1
      linarith
    have h₁ := hδf _ hs hst
    rw [abs_of_nonneg (by have := lt_min (show t < t + δ / 2 by linarith) ht1; linarith)] at h₁
    show ‖f (γ _) - f (γ 0)‖ ≤ c * (_ * d)
    calc ‖f (γ (min (t + δ / 2) 1)) - f (γ 0)‖
        ≤ ‖f (γ (min (t + δ / 2) 1)) - f (γ t)‖ + ‖f (γ t) - f (γ 0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ c * ((min (t + δ / 2) 1 - t) * d) + c * (t * d) := add_le_add h₁ htS
      _ = c * (min (t + δ / 2) 1 * d) := by ring
  have : ‖f (γ 1) - f (γ 0)‖ ≤ c * (1 * d) := h1
  simp only [γ, one_smul, add_sub_cancel, zero_smul, add_zero, one_mul] at this
  rw [norm_sub_rev, norm_sub_rev x]
  exact this

/-- **Extension by zero.** If `μ` is `c`-Lipschitz on a closed set `Q` and vanishes at the
points of `Q` outside its interior, then its extension by `0` is `c`-Lipschitz everywhere. -/
theorem lipOn_indicator {Q : Set E} (hQ : IsClosed Q) {c : ℝ} (hc : 0 ≤ c) {μ : E → E'}
    (hμ : LipOn c μ Q) (h0 : ∀ u ∈ Q, u ∉ interior Q → μ u = 0) :
    LipOn c (Q.indicator μ) univ := by
  -- from a point of `Q` to a point outside: the last point of `Q` on the segment
  have key : ∀ u ∈ Q, ∀ u' ∉ Q, ‖μ u‖ ≤ c * ‖u - u'‖ := by
    intro u hu u' hu'
    let γ : ℝ → E := fun θ => u + θ • (u' - u)
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hKc : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Q) :=
      isCompact_Icc.inter_right (hQ.preimage hγc)
    obtain ⟨θ, ⟨hθI, hθQ⟩, hθmax⟩ := hKc.exists_isGreatest ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
      simpa [γ] using hu⟩⟩
    have hθ1 : θ < 1 := by
      refine lt_of_le_of_ne hθI.2 fun h => hu' ?_
      have : γ θ = u' := by simp [γ, h]
      exact this ▸ hθQ
    have hnot : γ θ ∉ interior Q := by
      intro hint
      obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 isOpen_interior (γ θ) hint
      obtain ⟨η, hη, hηr⟩ := Metric.continuous_iff.1 hγc θ r hr
      set θ' := min (θ + η / 2) 1
      have hθ' : θ < θ' := lt_min (by linarith) hθ1
      have hθ'I : θ' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθI.1], min_le_right _ _⟩
      have hd : dist θ' θ < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_left (θ + η / 2) 1
        linarith
      have : γ θ' ∈ Q := interior_subset (hrQ (hηr θ' hd))
      exact absurd (hθmax ⟨hθ'I, this⟩) (not_le.2 hθ')
    have hzero := h0 _ hθQ hnot
    calc ‖μ u‖ = ‖μ u - μ (γ θ)‖ := by rw [hzero, sub_zero]
      _ ≤ c * ‖u - γ θ‖ := hμ u hu _ hθQ
      _ ≤ c * ‖u - u'‖ := by
        gcongr
        simp only [γ, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hθI.1]
        rw [norm_sub_rev u u']
        exact mul_le_of_le_one_left (norm_nonneg _) hθI.2
  intro x _ y _
  by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
  · rw [indicator_of_mem hx, indicator_of_mem hy]
    exact hμ x hx y hy
  · rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero]
    exact key x hx y hy
  · rw [indicator_of_notMem hx, indicator_of_mem hy, zero_sub, norm_neg, norm_sub_rev]
    exact key y hy x hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
    exact mul_nonneg hc (norm_nonneg _)

omit [NormedSpace ℝ E] in
/-- **Perturbations of the identity are onto.** If `G` is `c`-Lipschitz on a complete space with
`c < 1`, then `u ↦ u + G u` is surjective (contraction mapping theorem). -/
theorem exists_add_eq [CompleteSpace E] {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) {G : E → E}
    (hG : LipOn c G univ) (y : E) : ∃ u, u + G u = y := by
  let T : E → E := fun u => y - G u
  have hT : ContractingWith ⟨c, hc0⟩ T := by
    refine ⟨by exact_mod_cast hc, LipschitzWith.of_dist_le_mul fun u u' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    simp only [T, sub_sub_sub_cancel_left]
    rw [norm_sub_rev]
    exact hG u trivial u' trivial
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := T) hT
  refine ⟨ContractingWith.fixedPoint T hT, ?_⟩
  have : T (ContractingWith.fixedPoint T hT) = ContractingWith.fixedPoint T hT := hfix
  simp only [T] at this
  exact eq_sub_iff_add_eq.1 this.symm

end Analysis

/-- A uniform constant for finitely many upward-closed bounds. -/
theorem exists_uniform {α : Type*} {S : Set α} (hS : S.Finite) (P : α → ℝ → Prop)
    (hmono : ∀ a c c', P a c → c ≤ c' → P a c') (h : ∀ a ∈ S, ∃ c ≥ 0, P a c) :
    ∃ C ≥ 0, ∀ a ∈ S, P a C := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, fun a ha => ha.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨C, hC0, hC⟩ := ih fun b hb => h b (Set.mem_insert_of_mem _ hb)
    obtain ⟨c, hc0, hc⟩ := h a (Set.mem_insert _ _)
    refine ⟨c + C, by positivity, fun b hb => ?_⟩
    rcases Set.mem_insert_iff.1 hb with rfl | hb
    · exact hmono _ _ _ hc (by linarith)
    · exact hmono _ _ _ (hC b hb) (by linarith)

theorem LipOn.mono_const {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {c c' : ℝ} {f : E → E'} {s : Set E} (h : LipOn c f s) (hcc : c ≤ c') : LipOn c' f s :=
  fun x hx y hy => (h x hx y hy).trans (by gcongr)

/-! ### Barycentric coordinates in a triangulation -/

section Coord

open Geometry TauCeti PreAbstractSimplicialComplex
open TopComb.RegNbhd (simplexCoord simplexCoord_self simplexCoord_ne
  simplexCoord_eq_zero_of_mem_affineSpan)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (K : SimplicialComplex ℝ (F × ℝ)) [Fintype K.vertices]

/-- The barycentric coordinates of a point of `|K|` (meaningless outside `|K|`). -/
def coord (x : F × ℝ) : K.vertices → ℝ :=
  Function.invFunOn (baryMap K) (realizedCoords (vertexComplex K)) x

variable {K} [DecidableEq K.vertices]

theorem coord_spec {x : F × ℝ} (hx : x ∈ K.space) :
    coord K x ∈ realizedCoords (vertexComplex K) ∧ baryMap K (coord K x) = x := by
  have h : ∃ z ∈ realizedCoords (vertexComplex K), baryMap K z = x := by
    rw [← image_baryMap] at hx
    exact hx
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem coord_nonneg {x : F × ℝ} (hx : x ∈ K.space) (u : K.vertices) : 0 ≤ coord K x u :=
  (mem_realizedCoords_iff.1 (coord_spec hx).1).1 u

theorem sum_coord {x : F × ℝ} (hx : x ∈ K.space) : ∑ u, coord K x u = 1 :=
  (mem_realizedCoords_iff.1 (coord_spec hx).1).2.1

theorem sum_coord_smul {x : F × ℝ} (hx : x ∈ K.space) :
    ∑ u, coord K x u • (u : F × ℝ) = x := by
  rw [← baryMap_apply]
  exact (coord_spec hx).2

open Classical in
/-- On a simplex `conv t` of `K`, the coordinates are the barycentric coordinates of `t`. -/
theorem coord_eq_of_mem {t : Finset (F × ℝ)} (ht : t ∈ K.faces) {x : F × ℝ}
    (hx : x ∈ convexHull ℝ (t : Set (F × ℝ))) (u : K.vertices) :
    coord K x u = if h : (u : F × ℝ) ∈ t then simplexCoord (K.indep ht) ⟨u, h⟩ x else 0 := by
  classical
  obtain ⟨hz, hBz⟩ := coord_spec (K.convexHull_subset_space ht hx)
  generalize coord K x = z at hz hBz ⊢
  have hsub : suppFace z ⊆ t := by
    intro y hy
    by_contra hyt
    have hx' : x ∈ convexHull ℝ ((suppFace z ∩ t : Finset (F × ℝ)) : Set (F × ℝ)) := by
      rw [Finset.coe_inter]
      refine K.inter_subset_convexHull (suppFace_mem hz) ht ⟨?_, hx⟩
      have := baryMap_mem_convexHull hz
      rwa [hBz] at this
    have h0 := simplexCoord_eq_zero_of_mem_affineSpan (K.indep (suppFace_mem hz))
      Finset.inter_subset_left (convexHull_subset_affineSpan _ hx') (i := ⟨y, hy⟩)
      (fun h => hyt (Finset.mem_inter.1 h).2)
    rw [← hBz, simplexCoord_baryMap_of_subset hz (suppFace_mem hz) le_rfl] at h0
    change extWeights z y = 0 at h0
    obtain ⟨v, hv, hvy⟩ := Finset.mem_map.1 hy
    rw [← hvy, Function.Embedding.subtype_apply, extWeights_coe] at h0
    exact (Finset.mem_filter.1 hv).2 h0
  split_ifs with hu
  · have h := simplexCoord_baryMap_of_subset hz ht hsub ⟨u, hu⟩
    rw [hBz] at h
    rw [h]
    exact (extWeights_coe _ u).symm
  · by_contra hne
    exact hu (hsub (Finset.mem_map.2 ⟨u, by simpa using hne, rfl⟩))

open Classical in
/-- The coordinates of a vertex. -/
theorem coord_vertex {t : Finset (F × ℝ)} (ht : t ∈ K.faces) {y : F × ℝ} (hy : y ∈ t)
    (u : K.vertices) : coord K y u = if (u : F × ℝ) = y then 1 else 0 := by
  rw [coord_eq_of_mem ht (subset_convexHull ℝ _ hy) u]
  split_ifs with hu huy huy
  · subst huy
    exact simplexCoord_self (K.indep ht) ⟨_, hu⟩
  · exact simplexCoord_ne (K.indep ht) (i := ⟨u, hu⟩) (j := ⟨y, hy⟩)
      fun h => huy (congrArg Subtype.val h)
  · exact absurd (huy ▸ hy) hu
  · rfl

/-- The coordinates are uniformly Lipschitz on the simplices. -/
theorem exists_lipOn_coord (hK : K.faces.Finite) :
    ∃ C ≥ 0, ∀ t ∈ K.faces, ∀ u : K.vertices,
      LipOn C (fun x => coord K x u) (convexHull ℝ (t : Set (F × ℝ))) := by
  refine exists_uniform hK (fun t C => ∀ u : K.vertices,
      LipOn C (fun x => coord K x u) (convexHull ℝ (t : Set (F × ℝ))))
    (fun t c c' h hcc u => (h u).mono_const hcc) fun t ht => ?_
  have hu : ∀ u : K.vertices, ∃ c ≥ 0,
      LipOn c (fun x => coord K x u) (convexHull ℝ (t : Set (F × ℝ))) := by
    intro u
    by_cases hu : (u : F × ℝ) ∈ t
    · let g := simplexCoord (K.indep ht) ⟨u, hu⟩
      refine ⟨‖g.contLinear‖, norm_nonneg _, fun x hx y hy => ?_⟩
      simp only [coord_eq_of_mem ht hx, coord_eq_of_mem ht hy, hu, dite_true]
      rw [← vsub_eq_sub, ← g.contLinear_apply_vsub, vsub_eq_sub, Real.norm_eq_abs]
      exact g.contLinear.le_opNorm _
    · refine ⟨0, le_rfl, fun x hx y hy => ?_⟩
      simp [coord_eq_of_mem ht hx, coord_eq_of_mem ht hy, hu]
  obtain ⟨C, hC0, hC⟩ := exists_uniform (Set.finite_univ (α := K.vertices))
    (fun u C => LipOn C (fun x => coord K x u) (convexHull ℝ (t : Set (F × ℝ))))
    (fun u c c' h hcc => h.mono_const hcc) fun u _ => hu u
  exact ⟨C, hC0, fun u => hC u trivial⟩

/-- **Vanishing on the side walls.** Let `|K| = Q × [lo, top]` with `Q` closed and convex. At a
point `x` of `|K|` with `x.1 ∉ interior Q`, every vertex `u` with `u.1 ∈ interior Q` has
coordinate `0`: a supporting functional at `x.1` is strictly smaller at `u.1`. -/
theorem coord_eq_zero_of_not_mem_interior {Q : Set F} (hQ : IsClosed Q) (hQc : Convex ℝ Q)
    {lo top : ℝ} (hK : K.space = Q ×ˢ Icc lo top) {x : F × ℝ} (hx : x ∈ K.space)
    (hxQ : x.1 ∉ interior Q) {u : K.vertices} (hu : (u : F × ℝ).1 ∈ interior Q) :
    coord K x u = 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hQc.interior isOpen_interior hxQ
  -- every vertex lies over `Q = closure (interior Q)`
  have hle : ∀ v : K.vertices, f (v : F × ℝ).1 ≤ f x.1 := by
    intro v
    have hvK : (v : F × ℝ) ∈ K.space := K.vertices_subset_space v.2
    have hvQ : (v : F × ℝ).1 ∈ closure (interior Q) := by
      rw [hQc.closure_interior_eq_closure_of_nonempty_interior ⟨_, hu⟩, hQ.closure_eq]
      rw [hK] at hvK
      exact hvK.1
    exact closure_minimal (fun a ha => (hf a ha).le)
      (isClosed_le f.continuous continuous_const) hvQ
  have hx1 : x.1 = ∑ v, coord K x v • (v : F × ℝ).1 := by
    conv_lhs => rw [← sum_coord_smul hx]
    simp [Prod.fst_sum]
  have hzero : ∑ v, coord K x v * (f x.1 - f (v : F × ℝ).1) = 0 := by
    have h1 : f x.1 = ∑ v, coord K x v * f (v : F × ℝ).1 := by
      conv_lhs => rw [hx1]
      simp [map_sum, map_smul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_coord hx, one_mul, ← h1,
      sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (coord_nonneg hx v) (sub_nonneg.2 (hle v))).1 hzero u (Finset.mem_univ u)
  rcases mul_eq_zero.1 hterm with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) (hf _ hu).ne'

end Coord

/-! ### The vertex move -/

section Move

open Geometry TauCeti PreAbstractSimplicialComplex
open TopComb.RegNbhd (simplexCoord)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The simplicial map of `|K|` moving each vertex `u` of `K` to `pos' u`. -/
def moveMap (K : SimplicialComplex ℝ (F × ℝ)) [Fintype K.vertices] (pos' : F × ℝ → F × ℝ)
    (x : F × ℝ) : F × ℝ :=
  x + ∑ u : K.vertices, coord K x u • (pos' u - u)

variable {K : SimplicialComplex ℝ (F × ℝ)} [Fintype K.vertices] [DecidableEq K.vertices]
  (pos' : F × ℝ → F × ℝ)

theorem moveMap_eq_sum {x : F × ℝ} (hx : x ∈ K.space) :
    moveMap K pos' x = ∑ u, coord K x u • pos' u := by
  simp only [moveMap, smul_sub, Finset.sum_sub_distrib, sum_coord_smul hx]
  abel

/-- The map moves the vertices of `K` as prescribed. -/
theorem moveMap_vertex {t : Finset (F × ℝ)} (ht : t ∈ K.faces) {y : F × ℝ} (hy : y ∈ t) :
    moveMap K pos' y = pos' y := by
  classical
  have hyV : y ∈ K.vertices :=
    K.down_closed ht (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y)
  simp only [moveMap, coord_vertex ht hy, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single ⟨y, hyV⟩ (fun u _ hu => by
    have : (u : F × ℝ) ≠ y := fun h => hu (Subtype.ext h)
    simp [this]) (by simp)]
  simp

/-- On a simplex of `K`, the map is affine. -/
theorem exists_affine_moveMap [FiniteDimensional ℝ F] {t : Finset (F × ℝ)} (ht : t ∈ K.faces) :
    ∃ A : (F × ℝ) →ᴬ[ℝ] (F × ℝ), ∀ x ∈ convexHull ℝ (t : Set (F × ℝ)),
      moveMap K pos' x = A x := by
  classical
  let g : K.vertices → (F × ℝ) →ᴬ[ℝ] ℝ := fun u =>
    if h : (u : F × ℝ) ∈ t then simplexCoord (K.indep ht) ⟨u, h⟩
    else ContinuousAffineMap.const ℝ (F × ℝ) (0 : ℝ)
  let A : (F × ℝ) →ᵃ[ℝ] (F × ℝ) := AffineMap.id ℝ _ +
    ∑ u : K.vertices,
      (AffineMap.lineMap (0 : F × ℝ) (pos' (u : F × ℝ) - (u : F × ℝ))).comp (g u).toAffineMap
  refine ⟨⟨A, A.continuous_of_finiteDimensional⟩, fun x hx => ?_⟩
  have hg : ∀ u, g u x = coord K x u := by
    intro u
    rw [coord_eq_of_mem ht hx]
    simp only [g]
    split_ifs <;> rfl
  show _ = A x
  simp [A, hg, moveMap, AffineMap.lineMap_apply]

omit [DecidableEq K.vertices] in
/-- On a simplex of `K`, `moveMap - id` is Lipschitz with constant `C · ∑ ‖u' - u‖`. -/
theorem lipOn_moveMap_sub {C : ℝ} {s : Set (F × ℝ)}
    (hC : ∀ u : K.vertices, LipOn C (fun x => coord K x u) s) :
    LipOn (C * ∑ u : K.vertices, ‖pos' u - u‖) (fun x => moveMap K pos' x - x) s := by
  intro x hx y hy
  simp only [moveMap, add_sub_cancel_left, ← Finset.sum_sub_distrib, ← sub_smul]
  calc ‖∑ u, (coord K x u - coord K y u) • (pos' u - u)‖
      ≤ ∑ u, ‖(coord K x u - coord K y u) • (pos' u - u)‖ := norm_sum_le _ _
    _ ≤ ∑ u : K.vertices, C * ‖x - y‖ * ‖pos' u - u‖ := Finset.sum_le_sum fun u _ => by
        rw [norm_smul]
        gcongr
        exact hC u x hx y hy
    _ = C * (∑ u : K.vertices, ‖pos' u - u‖) * ‖x - y‖ := by
        rw [← Finset.mul_sum]
        ring

end Move

/-! ### The stability lemma -/

section Stability

open Geometry TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Stability of vertex moves (Lemma 22, ambient part).** Let `K` triangulate the column
`P = Q × [lo, top]`, `Q` closed and convex. There is `δ > 0` such that for every horizontal move
`u ↦ pos' u` of the vertices of `K` by less than `δ`, which moves only vertices over
`interior Q`, the simplicial map `φ` of the move is a PL self-homeomorphism of `P` and carries
every simplex `conv t` of `K` onto `conv (pos' '' t)`. -/
theorem exists_plEquiv_moveVertices {Q : Set F} (hQ : IsClosed Q) (hQc : Convex ℝ Q)
    {lo top : ℝ} {K : SimplicialComplex ℝ (F × ℝ)} (hK : Triangulates K (Q ×ˢ Icc lo top)) :
    ∃ δ > 0, ∀ pos' : F × ℝ → F × ℝ,
      (∀ u ∈ K.vertices, (pos' u).2 = u.2) →
      (∀ u ∈ K.vertices, ‖pos' u - u‖ < δ) →
      (∀ u ∈ K.vertices, pos' u ≠ u → u.1 ∈ interior Q) →
      ∃ (e : PLEquiv (Q ×ˢ Icc lo top) (Q ×ˢ Icc lo top)) (φ : F × ℝ → F × ℝ),
        (∀ x, (e.toHomeomorph x : F × ℝ) = φ x) ∧ InjOn φ (Q ×ˢ Icc lo top) ∧
        (∀ t ∈ K.faces, ∃ g : (F × ℝ) →ᵃ[ℝ] (F × ℝ), EqOn φ g (convexHull ℝ (t : Set (F × ℝ)))) ∧
        ∀ t ∈ K.faces, φ '' convexHull ℝ (t : Set (F × ℝ)) = convexHull ℝ (pos' '' t) := by
  classical
  set P := Q ×ˢ Icc lo top with hPdef
  have hKP : K.space = P := hK.2
  have hPc : Convex ℝ P := hQc.prod (convex_Icc lo top)
  let : Fintype K.vertices := (finite_vertices hK.1).fintype
  obtain ⟨C, hC0, hC⟩ := exists_lipOn_coord hK.1
  set N := Fintype.card K.vertices
  obtain ⟨r, hr, hrU⟩ := VerticalGP.exists_pos_forall_mem (ι := K.vertices)
    (fun u => (u : F × ℝ).1)
    (U := fun u => if (u : F × ℝ).1 ∈ interior Q then interior Q else univ)
    (fun u => by split_ifs; exacts [isOpen_interior, isOpen_univ])
    (fun u => by split_ifs with h; exacts [h, trivial])
  set δ := min r (1 / ((C + 1) * (N + 1)))
  have hδ0 : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ, hδ0, fun pos' hh hsmall hmove => ?_⟩
  have hh' : ∀ u : K.vertices, (pos' u).2 = (u : F × ℝ).2 := fun u => hh u u.2
  set S := ∑ u : K.vertices, ‖pos' u - u‖
  set c := C * S
  have hc0 : 0 ≤ c := mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hc1 : c < 1 := by
    have hS : S ≤ N * δ := by
      calc S ≤ ∑ _u : K.vertices, δ := Finset.sum_le_sum fun u _ => (hsmall u u.2).le
        _ = N * δ := by simp [N]
    have hδ : δ * ((C + 1) * (N + 1)) ≤ 1 := by
      have := min_le_right r (1 / ((C + 1) * (N + 1)))
      rwa [le_div_iff₀ (by positivity)] at this
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc c = C * S := rfl
      _ ≤ C * (N * δ) := by gcongr
      _ < δ * ((C + 1) * (N + 1)) := by nlinarith
      _ ≤ 1 := hδ
  -- the moved vertices stay in `P`
  have hposP : ∀ u : K.vertices, pos' u ∈ P := by
    intro u
    have huP : (u : F × ℝ) ∈ P := hKP ▸ K.vertices_subset_space u.2
    refine ⟨?_, by rw [hh' u]; exact huP.2⟩
    by_cases hmv : pos' u = u
    · rw [hmv]
      exact huP.1
    · have hint := hmove u u.2 hmv
      have := hrU (fun v => (pos' v).1) (fun v => ?_) u
      · simp only [hint, ↓reduceIte] at this
        exact interior_subset this
      · calc dist (pos' v).1 (v : F × ℝ).1 ≤ dist (pos' v) v := by
              rw [Prod.dist_eq]; exact le_max_left _ _
          _ = ‖pos' v - v‖ := dist_eq_norm _ _
          _ < δ := hsmall v v.2
          _ ≤ r := min_le_left _ _
  set φ := moveMap K pos' with hφ
  -- Lipschitz bound on `P`
  have hlip : LipOn c (fun x => φ x - x) P := by
    have hcov : P ⊆ ⋃ t : {t // t ∈ K.faces}, convexHull ℝ (t.1 : Set (F × ℝ)) := by
      intro x hx
      rw [← hKP] at hx
      obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩
    have : Finite {t // t ∈ K.faces} := hK.1.to_subtype
    exact lipOn_of_closed_cover hPc _ (fun t => (isCell_of_mem_faces t.2).2.isClosed) hcov hc0
      fun t => lipOn_moveMap_sub pos' (hC t.1 t.2)
  -- injectivity
  have hinj : InjOn φ P := by
    intro x hx y hy hxy
    have h := hlip y hy x hx
    simp only at h
    rw [← hxy, sub_sub_sub_cancel_left, norm_sub_rev y x] at h
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  -- `φ` maps `P` into `P`
  have hmaps : ∀ x ∈ P, φ x ∈ P := by
    intro x hx
    have hxK : x ∈ K.space := hKP ▸ hx
    rw [hφ, moveMap_eq_sum pos' hxK]
    exact hPc.sum_mem (fun u _ => coord_nonneg hxK u) (sum_coord hxK) fun u _ => hposP u
  -- `φ` is horizontal and fixes the side walls
  have hhorz : ∀ x, (φ x - x).2 = 0 := by
    intro x
    simp [hφ, moveMap, Prod.snd_sum, hh']
  have hwall : ∀ x ∈ P, x.1 ∉ interior Q → φ x - x = 0 := by
    intro x hx hxQ
    have hxK : x ∈ K.space := hKP ▸ hx
    simp only [hφ, moveMap, add_sub_cancel_left]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hmv : pos' u = u
    · simp [hmv]
    · rw [coord_eq_zero_of_not_mem_interior hQ hQc hKP hxK hxQ (hmove u u.2 hmv), zero_smul]
  -- surjectivity, slice by slice
  have hsurj : P ⊆ φ '' P := by
    intro y hy
    set t := y.2
    let μ : F → F := fun a => (φ (a, t) - (a, t)).1
    have hμ : LipOn c μ Q := by
      intro a ha b hb
      have h := hlip (a, t) ⟨ha, hy.2⟩ (b, t) ⟨hb, hy.2⟩
      calc ‖μ a - μ b‖ = ‖((φ (a, t) - (a, t)) - (φ (b, t) - (b, t))).1‖ := by
            simp [μ]
        _ ≤ ‖(φ (a, t) - (a, t)) - (φ (b, t) - (b, t))‖ := norm_fst_le _
        _ ≤ c * ‖(a, t) - (b, t)‖ := h
        _ = c * ‖a - b‖ := by
            rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
              max_eq_left (norm_nonneg _)]
    have h0 : ∀ a ∈ Q, a ∉ interior Q → μ a = 0 := fun a ha haQ => by
      show (φ (a, t) - (a, t)).1 = 0
      rw [hwall (a, t) ⟨ha, hy.2⟩ haQ]
      rfl
    obtain ⟨a, ha⟩ := exists_add_eq hc0 hc1 (lipOn_indicator hQ hc0 hμ h0) y.1
    have haQ : a ∈ Q := by
      by_contra h
      rw [indicator_of_notMem h, add_zero] at ha
      exact h (ha ▸ hy.1)
    rw [indicator_of_mem haQ] at ha
    refine ⟨(a, t), ⟨haQ, hy.2⟩, Prod.ext ?_ ?_⟩
    · have : (φ (a, t)).1 = a + μ a := by
        simp only [μ, Prod.fst_sub]
        abel
      rw [this, ha]
    · have := hhorz (a, t)
      simp only [Prod.snd_sub] at this
      linarith
  have himage : φ '' P = P := Subset.antisymm (image_subset_iff.2 hmaps) hsurj
  -- `φ` is PL
  have hPL : TauCeti.IsPLOn φ P := by
    choose! A hA using fun t (ht : t ∈ K.faces) => exists_affine_moveMap pos' ht
    refine IsPiecewiseAffineOn.isPLOn ?_
    rw [isPiecewiseAffineOn_iff]
    let FS := hK.1.toFinset
    refine ⟨FS.card, fun i => convexHull ℝ ((FS.equivFin.symm i).1 : Set (F × ℝ)),
      fun i => A (FS.equivFin.symm i).1,
      fun i => (isCell_of_mem_faces (hK.1.mem_toFinset.1 (FS.equivFin.symm i).2)).1, ?_,
      fun i x hx => hA _ (hK.1.mem_toFinset.1 (FS.equivFin.symm i).2) x hx.2⟩
    intro x hx
    rw [← hKP] at hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    refine mem_iUnion.2 ⟨FS.equivFin ⟨t, hK.1.mem_toFinset.2 ht⟩, ?_⟩
    simpa using hxt
  refine ⟨PLEquiv.ofInjOn' ⟨K, hK⟩ hPL hinj himage, φ,
    fun x => PLEquiv.ofInjOn'_apply _ _ _ _ x, hinj, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨A, hA⟩ := exists_affine_moveMap pos' ht
    exact ⟨A.toAffineMap, fun x hx => hA x hx⟩
  obtain ⟨A, hA⟩ := exists_affine_moveMap pos' ht
  calc φ '' convexHull ℝ (t : Set (F × ℝ)) = A '' convexHull ℝ (t : Set (F × ℝ)) :=
        Set.image_congr fun x hx => hA x hx
    _ = convexHull ℝ (A '' t) := A.toAffineMap.image_convexHull _
    _ = convexHull ℝ (pos' '' t) := by
        congr 1
        exact Set.image_congr fun y hy =>
          (hA y (subset_convexHull ℝ _ hy)).symm.trans (moveMap_vertex pos' ht hy)

end Stability

end VertexMove

end TopComb
