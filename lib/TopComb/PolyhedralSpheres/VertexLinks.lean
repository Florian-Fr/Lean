module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.Equiv
public import TopComb.LocalHomology.VertexStar
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import TopComb.Polytope.BoundaryPoly

/-!
# Links of vertices in triangulated manifolds

Let `K` be a finite simplicial complex whose polyhedron is a `d`-dimensional topological manifold.
**The link of every vertex of `K` is homotopy equivalent to the sphere `S^{d-1}`**, although it need
not be a manifold. Small punctured neighbourhoods of the vertex are homotopy equivalent to the link
by the cone structure of the star, and to the sphere by a chart.

## Main results

* `TopComb.nonempty_homotopyEquiv_punctured`: if a point `x₀` of a space has a neighbourhood that is
  homeomorphic to `E` with `x₀` as origin, and a punctured neighbourhood that is homeomorphic to
  `L × ℝ`, where `x₀` is the end of `L × ℝ` for `∞`, then `L` is homotopy equivalent to `E ∖ {0}`.
* `TopComb.LocalHomology.nonempty_link_homotopyEquiv_sphere`: links of vertices in manifolds.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Section 11.
-/

@[expose] public section

open Set Metric Topology Filter ContinuousMap

namespace TopComb

section Punctured

variable {L X E : Type*} [TopologicalSpace L] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Two descriptions of a punctured neighbourhood.** Let `j : E → X` be an embedding of a normed
space, and let `a : L × ℝ → X` be an embedding whose image does not contain `j 0`. If the points
`a (y, r)` tend to `j 0` for `r → ∞`, uniformly in `y`, and if the sets `a (L × (s, ∞))` are
punctured neighbourhoods of `j 0`, then `L` is homotopy equivalent to `E ∖ {0}`. -/
theorem nonempty_homotopyEquiv_punctured {j : E → X} (hj : IsOpenEmbedding j) {a : L × ℝ → X}
    (ha : IsEmbedding a) (h0 : ∀ p, a p ≠ j 0)
    (hlim : ∀ U ∈ 𝓝 (j 0), ∃ c : ℝ, ∀ p : L × ℝ, c < p.2 → a p ∈ U)
    (hnhds : ∀ s : ℝ, ∀ᶠ x in 𝓝 (j 0), x ≠ j 0 → ∃ p : L × ℝ, s < p.2 ∧ a p = x) :
    Nonempty (L ≃ₕ {w : E // w ≠ 0}) := by
  let A : L × ℝ ≃ₜ range a := ha.toHomeomorph
  let J : E ≃ₜ range j := hj.isEmbedding.toHomeomorph
  have hA (x : range a) : a (A.symm x) = x := congrArg Subtype.val (A.apply_symm_apply x)
  have hA' (p : L × ℝ) (h : a p ∈ range a) : A.symm ⟨a p, h⟩ = p := A.symm_apply_apply p
  have hJ (x : range j) : j (J.symm x) = x := congrArg Subtype.val (J.apply_symm_apply x)
  have hJ' (w : E) (h : j w ∈ range j) : J.symm ⟨j w, h⟩ = w := J.symm_apply_apply w
  -- the choice of the three neighbourhoods
  obtain ⟨c₀, hc₀⟩ := hlim _ (hj.isOpen_range.mem_nhds (mem_range_self 0))
  obtain ⟨r', hr', hball⟩ : ∃ r' > 0, ∀ w : E, ‖w‖ < r' → w ≠ 0 →
      ∃ p : L × ℝ, c₀ < p.2 ∧ a p = j w := by
    have h1 := hj.continuous.tendsto 0 (hnhds c₀)
    obtain ⟨r', hr', h2⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨r', hr', fun w hw hne => h2 (mem_ball_zero_iff.2 hw) (hj.injective.ne hne)⟩
  obtain ⟨r, hr, hr1, hrr⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ r' :=
    ⟨min 1 r', lt_min one_pos hr', min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c, hc⟩ := hlim (j '' ball 0 r) (hj.isOpenMap.image_mem_nhds (ball_mem_nhds 0 hr))
  -- the pushing maps
  let σ : L × ℝ → ℝ → L × ℝ := fun p t => (p.1, (1 - t) * p.2 + t * max p.2 (c + 1))
  have hσ (p : L × ℝ) : c < (σ p 1).2 := by
    simp only [σ, sub_self, zero_mul, one_mul, zero_add]
    exact (lt_add_one c).trans_le (le_max_right _ _)
  have hσ' (p : L × ℝ) (t : unitInterval) : p.2 ≤ (σ p t).2 := by
    have h1 := le_max_left p.2 (c + 1)
    have h2 := t.2.1
    simp only [σ]
    nlinarith
  have hσ0 (p : L × ℝ) : σ p 0 = p := by simp [σ]
  have hσc : Continuous fun q : (L × ℝ) × ℝ => σ q.1 q.2 := by fun_prop
  let ρ : E → ℝ → E := fun w t => ((1 - t) + t * (r / (1 + ‖w‖))) • w
  have hq (w : E) : 0 < r / (1 + ‖w‖) ∧ r / (1 + ‖w‖) ≤ 1 := by
    have := norm_nonneg w
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hρpos (w : E) (t : unitInterval) : 0 < (1 - (t : ℝ)) + t * (r / (1 + ‖w‖)) ∧
      (1 - (t : ℝ)) + t * (r / (1 + ‖w‖)) ≤ 1 := by
    obtain ⟨h1, h2⟩ := hq w
    obtain ⟨h3, h4⟩ := t.2
    constructor
    · rcases h3.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · have := mul_pos h h1
        linarith
    · nlinarith
  have hρ0 (w : E) : ρ w 0 = w := by simp [ρ]
  have hρne (w : E) (hw : w ≠ 0) (t : unitInterval) : ρ w t ≠ 0 :=
    smul_ne_zero (hρpos w t).1.ne' hw
  have hρ1 (w : E) : ‖ρ w 1‖ < r := by
    have := norm_nonneg w
    simp only [ρ, sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (hq w).1]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hρle (w : E) (t : unitInterval) : ‖ρ w t‖ ≤ ‖w‖ := by
    simp only [ρ, norm_smul, Real.norm_eq_abs, abs_of_pos (hρpos w t).1]
    exact mul_le_of_le_one_left (norm_nonneg w) (hρpos w t).2
  have hρc : Continuous fun q : E × ℝ => ρ q.1 q.2 := by
    refine Continuous.smul ((continuous_const.sub continuous_snd).add
      (continuous_snd.mul (continuous_const.div (by fun_prop) fun q => ?_))) continuous_fst
    have := norm_nonneg q.1
    positivity
  -- the two maps
  have hf (p : L × ℝ) : a (σ p 1) ∈ range j := image_subset_range _ _ (hc _ (hσ p))
  have hfne (p : L × ℝ) (h : a p ∈ range j) : J.symm ⟨a p, h⟩ ≠ 0 := fun h1 =>
    h0 p (by rw [← h1, hJ])
  have hfr (p : L × ℝ) : ‖J.symm ⟨a (σ p 1), hf p⟩‖ < r := by
    obtain ⟨w, hw, h⟩ := hc _ (hσ p)
    rw [show J.symm ⟨a (σ p 1), hf p⟩ = w from hj.injective ((hJ _).trans h.symm)]
    exact mem_ball_zero_iff.1 hw
  have hg {w : E} (hw : ‖w‖ < r) (hne : w ≠ 0) : j w ∈ range a := by
    obtain ⟨p, -, hp⟩ := hball w (hw.trans_le hrr) hne
    exact ⟨p, hp⟩
  have hgc {w : E} (hw : ‖w‖ < r) (hne : w ≠ 0) (h : j w ∈ range a) :
      c₀ < (A.symm ⟨j w, h⟩).2 := by
    obtain ⟨p, hp, hpw⟩ := hball w (hw.trans_le hrr) hne
    rwa [show A.symm ⟨j w, h⟩ = p from ha.injective ((hA _).trans hpw.symm)]
  let f : C(L × ℝ, {w : E // w ≠ 0}) :=
    { toFun := fun p => ⟨J.symm ⟨a (σ p 1), hf p⟩, hfne _ _⟩
      continuous_toFun := (J.symm.continuous.comp ((ha.continuous.comp
        (hσc.comp (by fun_prop : Continuous fun p : L × ℝ => (p, (1 : ℝ))))).subtype_mk
          _)).subtype_mk _ }
  let g : C({w : E // w ≠ 0}, L × ℝ) :=
    { toFun := fun w => A.symm ⟨j (ρ w.1 1), hg (hρ1 w.1) (hρne w.1 w.2 1)⟩
      continuous_toFun := A.symm.continuous.comp ((hj.continuous.comp (hρc.comp
        (by fun_prop : Continuous fun w : {w : E // w ≠ 0} => (w.1, (1 : ℝ))))).subtype_mk _) }
  -- the homotopies
  let σ₁ : C(L × ℝ, L × ℝ) := ⟨fun p => σ p 1,
    hσc.comp (by fun_prop : Continuous fun p : L × ℝ => (p, (1 : ℝ)))⟩
  let ρ₁ : C({w : E // w ≠ 0}, {w : E // w ≠ 0}) :=
    ⟨fun w => ⟨ρ w.1 1, hρne w.1 w.2 1⟩, (hρc.comp
      (by fun_prop : Continuous fun w : {w : E // w ≠ 0} => (w.1, (1 : ℝ)))).subtype_mk _⟩
  have hσid : (ContinuousMap.id _).Homotopic σ₁ :=
    ⟨{ toFun := fun q => σ q.2 q.1
       continuous_toFun := hσc.comp
         (by fun_prop : Continuous fun q : unitInterval × (L × ℝ) => (q.2, (q.1 : ℝ)))
       map_zero_left := hσ0
       map_one_left := fun _ => rfl }⟩
  have hρid : (ContinuousMap.id _).Homotopic ρ₁ :=
    ⟨{ toFun := fun q => ⟨ρ q.2.1 q.1, hρne _ q.2.2 _⟩
       continuous_toFun := (hρc.comp (by fun_prop : Continuous fun q : unitInterval ×
         {w : E // w ≠ 0} => (q.2.1, (q.1 : ℝ)))).subtype_mk _
       map_zero_left := fun w => Subtype.ext (hρ0 w.1)
       map_one_left := fun _ => rfl }⟩
  have hgf : σ₁.Homotopic (g.comp f) := by
    have hmem (q : unitInterval × (L × ℝ)) : j (ρ (f q.2).1 q.1) ∈ range a :=
      hg ((hρle _ _).trans_lt (hfr q.2)) (hρne _ (f q.2).2 _)
    refine ⟨{ toFun := fun q => A.symm ⟨j (ρ (f q.2).1 q.1), hmem q⟩
              continuous_toFun := A.symm.continuous.comp ((hj.continuous.comp (hρc.comp
                (by fun_prop : Continuous fun q : unitInterval × (L × ℝ) =>
                  ((f q.2).1, (q.1 : ℝ))))).subtype_mk _)
              map_zero_left := fun p => ?_
              map_one_left := fun p => rfl }⟩
    refine ha.injective ((hA _).trans ?_)
    change j (ρ (f p).1 0) = a (σ p 1)
    rw [hρ0]
    exact hJ _
  have hfg : ρ₁.Homotopic (f.comp g) := by
    have hmem (q : unitInterval × {w : E // w ≠ 0}) : a (σ (g q.2) q.1) ∈ range j :=
      hc₀ _ ((hgc (hρ1 q.2.1) (hρne q.2.1 q.2.2 1) _).trans_le (hσ' _ _))
    refine ⟨{ toFun := fun q => ⟨J.symm ⟨a (σ (g q.2) q.1), hmem q⟩, hfne _ _⟩
              continuous_toFun := (J.symm.continuous.comp ((ha.continuous.comp (hσc.comp
                (by fun_prop : Continuous fun q : unitInterval × {w : E // w ≠ 0} =>
                  (g q.2, (q.1 : ℝ))))).subtype_mk _)).subtype_mk _
              map_zero_left := fun w => ?_
              map_one_left := fun p => rfl }⟩
    refine Subtype.ext (hj.injective ((hJ _).trans ?_))
    change a (σ (g w) 0) = j (ρ w.1 1)
    rw [hσ0]
    exact hA _
  let e : L × ℝ ≃ₕ {w : E // w ≠ 0} :=
    ⟨f, g, (hσid.trans hgf).symm, (hρid.trans hfg).symm⟩
  let e' : L × ℝ ≃ₕ L × Unit := (ContinuousMap.HomotopyEquiv.refl L).prodCongr
    (ContractibleSpace.hequiv_unit ℝ).some
  exact ⟨((Homeomorph.prodPUnit L).symm.toHomotopyEquiv.trans e'.symm).trans e⟩

end Punctured

namespace LocalHomology

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}
  {d : ℕ}

/-- **Links of vertices in manifolds.** If the polyhedron of a finite complex is homeomorphic to a
topological manifold of dimension `d`, then the link of every vertex is homotopy equivalent to the
sphere of dimension `d - 1`. For `d = 0` both spaces are empty. -/
theorem nonempty_link_homotopyEquiv_sphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (e : Nerve.Poly K ≃ₜ M) (hv : {v} ∈ K) :
    Nonempty (Nerve.Poly (link K {v}) ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have := Fintype.ofFinite ι
  let E := EuclideanSpace ℝ (Fin d)
  let h : M ≃ₜ coordSpace K := e.symm.trans (polyHomeomorphCoordSpace K)
  let x₀ : coordSpace K := vertexPoint hv
  let φ := chartAt E (h.symm x₀)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source
    (mem_chart_source E (h.symm x₀)))
  let ψ := (OpenPartialHomeomorph.univBall (φ (h.symm x₀)) r).trans φ.symm
  have hψ : ψ.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter,
      eq_univ_iff_forall]
    intro w
    refine hball ?_
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact (OpenPartialHomeomorph.univBall _ _).map_source (by simp)
  have hj : IsOpenEmbedding (h ∘ ψ) :=
    h.isOpenEmbedding.comp (ψ.isOpenEmbedding hψ)
  have hj0 : (h ∘ ψ) 0 = x₀ := by
    change h (φ.symm (OpenPartialHomeomorph.univBall (φ (h.symm x₀)) r 0)) = x₀
    rw [OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv (mem_chart_source E _),
      h.apply_symm_apply]
  have hcont : Continuous fun x : coordSpace K => x.1 v :=
    (continuous_apply v).comp continuous_subtype_val
  have hx₀ : x₀.1 v = 1 := by simp [x₀, vertexPoint]
  have hval (p : coordSpace (link K {v}) × ℝ) :
      (starHomeomorph K v p).1.1 v = Real.exp p.2 / (1 + Real.exp p.2) := rayPoint_self p.1 _
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_punctured hj
    (isOpenEmbedding_starHomeomorph K v).isEmbedding
    (fun p hp => by
      have := (starHomeomorph K v p).2.2
      rw [show (starHomeomorph K v p).1 = x₀ from hp.trans hj0, hx₀] at this
      exact lt_irrefl _ this)
    (by
      intro U hU
      rw [hj0] at hU
      obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
      refine ⟨Real.log (1 / ε), fun p hp => hU ?_⟩
      have h1 : 1 / ε < Real.exp p.2 := (Real.log_lt_iff_lt_exp (by positivity)).1 hp
      have hpos := Real.exp_pos p.2
      set x := (starHomeomorph K v p).1 with hx
      have h2 : 1 - x.1 v < ε := by
        rw [hx, hval, one_sub_div (by positivity), add_sub_cancel_right,
          div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at h1
        nlinarith
      have h3 := coord_le_one x v
      rw [mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]
      intro w
      rw [Real.dist_eq]
      by_cases hw : w = v
      · rw [hw, hx₀, abs_lt]
        constructor <;> linarith
      · have h4 : x₀.1 w = 0 := by simp [x₀, vertexPoint, hw]
        have h5 : x.1 w + x.1 v ≤ 1 := by
          rw [← x.2.2.1, ← Finset.sum_pair hw]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun u _ _ => x.2.1 u
        rw [h4, sub_zero, abs_of_nonneg (x.2.1 w)]
        linarith)
    (by
      intro s
      rw [hj0]
      have hs := Real.exp_pos s
      have h1 : Real.exp s / (1 + Real.exp s) < x₀.1 v := by
        rw [hx₀, div_lt_one (by positivity)]
        linarith
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h1] with x hx hne
      have h2 : x.1 v < 1 := (coord_le_one x v).lt_of_ne fun h => hne
        (Subtype.ext ((eq_one_iff x v).1 h))
      have h3 : 0 < x.1 v := lt_trans (by positivity) hx
      obtain ⟨p, hp⟩ := (starHomeomorph K v).surjective ⟨x, h3, h2⟩
      have hp' : (starHomeomorph K v p).1 = x := congrArg Subtype.val hp
      refine ⟨p, ?_, hp'⟩
      have h4 : Real.exp s / (1 + Real.exp s) < x.1 v := hx
      rw [← hp', hval, div_lt_div_iff₀ (by positivity) (by positivity)] at h4
      exact Real.exp_lt_exp.1 (by linarith))
  have hfr : frontier (closedBall (0 : E) 1) = sphere 0 1 := frontier_closedBall 0 one_ne_zero
  let e₂ := Polytope.frontierHomotopyEquiv (convex_closedBall (0 : E) 1)
    (closedBall_mem_nhds 0 one_pos) isBounded_closedBall
  exact ⟨((polyHomeomorphCoordSpace _).toHomotopyEquiv.trans e₁).trans
    (e₂.symm.trans (Homeomorph.setCongr hfr).toHomotopyEquiv)⟩

end LocalHomology

end TopComb
