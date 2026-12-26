module

public import TopComb.HomologyInference.HomologyMaps
public import TopComb.HomologyInference.SymmetricNormals
public import TopComb.MetricThickening.ReachBall
public import TopComb.Nerve.ConvexNerve
public import TopComb.Nerve.OpenConvexNerve
public import TopComb.Persistence.GeometricComplexes

/-!
# Čech complexes of samples of sets of positive reach

Let `S` be a set of points of `ℝᵈ`, and let `X ⊆ ℝᵈ` be a set of reach at least `τ`.

* **Ambient balls.** The Čech complex with open balls of radius `r`, the nerve of the family
  `s ↦ ball s r` for `s ∈ S`, is homotopy equivalent to the union of the balls
  (`nonempty_homotopyEquiv_thickening_nerve`). For a finite set `S` the Čech complex
  `TopComb.Persistence.ambientCechComplex S univ r` with closed balls is homotopy equivalent to the
  union of the closed balls (`nonempty_homotopyEquiv_iUnion_closedBall_ambientCechComplex`). So it
  has the homotopy type of `X` if `S` is a sample as in `TopComb.HomologyInference.UnionBalls`
  (`nonempty_homotopyEquiv_nerve_ball_sample`, `nonempty_homotopyEquiv_ambientCechComplex_sample`).
* **Intrinsic balls.** The nerve of the family `s ↦ ball s r ∩ X` is homotopy equivalent to `X` for
  every `r ≤ τ` such that the balls cover `X`: **no further condition on the density of `S` is
  needed** (`nonempty_homotopyEquiv_nerve_ball_inter`). The points of `S` need not be in `X`, and
  the radii may differ. The reason is that a nonempty intersection of `X` with balls of radius at
  most `τ` is contractible (`contractibleSpace_iInter_ball_inter`).
* `singularHomologyIso` of `TopComb.HomologyInference.HomologyMaps` then gives isomorphisms of the
  homology groups, for example `nonempty_singularHomology_nerve_ball_sample_iso`.

J. Kim, J. Shin, F. Chazal, A. Rinaldo and L. Wasserman, *Homotopy reconstruction via the Čech
complex and the Vietoris–Rips complex*, arXiv:1903.06955, show that the intersections are
contractible for the larger radii `r s ≤ √(τ² + (τ - dist(s, X))²)`; they call the nerve of the sets
`ball s r ∩ X` the restricted Čech complex.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory AlgebraicTopology TopComb.Nerve TopComb.Persistence
open scoped ContinuousMap

namespace TopComb.HomologyInference

variable {d : ℕ} {X S : Set (EuclideanSpace ℝ (Fin d))} {τ ε η r : ℝ}

/-! ### Ambient balls -/

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Čech complex with open balls.** The union of the open balls of radius `r` about the points
of a set `S` in a normed space is homotopy equivalent to the nerve of these balls. -/
theorem nonempty_homotopyEquiv_thickening_nerve (S : Set E) (r : ℝ) :
    Nonempty (thickening r S ≃ₕ
      Poly (PreAbstractSimplicialComplex.nerve univ fun s : S => ball (s : E) r)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex
    (A := fun s : S => ball (s : E) r)
    (fun s => ⟨ball s r, isOpen_ball, (inter_eq_left.2 (subset_iUnion (fun s : S => ball (s : E) r)
      s)).symm⟩) fun s => convex_ball _ _
  refine ⟨(Homeomorph.setCongr ?_).toHomotopyEquiv.trans e⟩
  rw [thickening_eq_biUnion_ball, biUnion_eq_iUnion]

/-- The ambient Čech complex of a set `S` with closed balls is the nerve of the balls. -/
theorem ambientCechComplex_univ_eq_nerve {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : ℝ) :
    ambientCechComplex S univ r =
      PreAbstractSimplicialComplex.nerve univ fun s : S => closedBall (s : E) r := by
  refine SetLike.ext fun σ => ?_
  rw [mem_dowkerComplex, PreAbstractSimplicialComplex.mem_nerve_iff]
  refine and_congr_right fun _ => ⟨fun ⟨w, hw⟩ => ⟨subset_univ _, w, mem_iInter₂.2 fun s hs => ?_⟩,
    fun ⟨_, w, hw⟩ => ⟨⟨w, mem_univ _⟩, fun s hs => ?_⟩⟩
  · rw [mem_closedBall, dist_comm]
    exact hw s hs
  · have := mem_iInter₂.1 hw s hs
    rwa [mem_closedBall, dist_comm] at this

/-- **The Čech complex with closed balls.** The union of the closed balls of radius `r` about the
points of a finite set `S` in a finite-dimensional normed space is homotopy equivalent to the
ambient Čech complex of `S` at the scale `r`. -/
theorem nonempty_homotopyEquiv_iUnion_closedBall_ambientCechComplex [FiniteDimensional ℝ E]
    {S : Set E} (hS : S.Finite) (r : ℝ) :
    Nonempty (↥(⋃ s ∈ S, closedBall s r) ≃ₕ Poly (ambientCechComplex S univ r)) := by
  have := hS.to_subtype
  obtain ⟨e⟩ := nonempty_homotopyEquiv_iUnion_of_convex (A := fun s : S => closedBall (s : E) r)
    (fun s => isClosed_closedBall) fun s => convex_closedBall _ _
  refine ⟨(Homeomorph.setCongr (biUnion_eq_iUnion S fun s _ => closedBall s
    r)).toHomotopyEquiv.trans (e.trans (congrHomeomorph (ambientCechComplex_univ_eq_nerve S
    r).symm).toHomotopyEquiv)⟩

end Ambient

/-- **The Čech complex of a sample.** Under the conditions of `deformsOnto_thickening_sample` the
Čech complex of the sample `S` with open balls of radius `r` is homotopy equivalent to `X`. -/
theorem nonempty_homotopyEquiv_nerve_ball_sample (h : HasReachAtLeast X τ) (hr : 0 < r)
    (hη : 0 ≤ η) (hητ : η ≤ τ) (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η) (hc : r ^ 2 + (τ + ε - r) ^ 2 ≤ (τ - η) ^ 2) :
    Nonempty (Poly (PreAbstractSimplicialComplex.nerve univ
      fun s : S => ball (s : EuclideanSpace ℝ (Fin d)) r) ≃ₕ X) :=
  let ⟨e⟩ := nonempty_homotopyEquiv_thickening_nerve S r
  (deformsOnto_thickening_sample h hr hη hητ hX hS hc).nonempty_homotopyEquiv.map e.symm.trans

/-- **The Čech complex of a finite sample, with closed balls.** Under the conditions of
`deformsOnto_iUnion_closedBall_sample` the ambient Čech complex of the finite sample `S` at the
scale `r` is homotopy equivalent to `X`. -/
theorem nonempty_homotopyEquiv_ambientCechComplex_sample (h : HasReachAtLeast X τ) (hr : 0 < r)
    (hrτ : r < τ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hητ : η ≤ τ) (hfin : S.Finite)
    (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η)
    (hc : r ^ 2 + (τ + ε - r) ^ 2 ≤ (τ - η) ^ 2) :
    Nonempty (Poly (ambientCechComplex S univ r) ≃ₕ X) :=
  let ⟨e⟩ := nonempty_homotopyEquiv_iUnion_closedBall_ambientCechComplex hfin r
  (deformsOnto_iUnion_closedBall_sample h hr hrτ hε hη hητ hX hS hc).nonempty_homotopyEquiv.map
    e.symm.trans

/-- **The homology of a set of positive reach from a sample.** Under the conditions of
`deformsOnto_thickening_sample` the singular homology of `X` is isomorphic to the homology of the
Čech complex of the sample with open balls of radius `r`, with coefficients in an object of any
preadditive category with coproducts and homology. -/
theorem nonempty_singularHomology_nerve_ball_sample_iso {C : Type*} [Category C]
    [Limits.HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)
    (h : HasReachAtLeast X τ) (hr : 0 < r)
    (hη : 0 ≤ η) (hητ : η ≤ τ) (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η) (hc : r ^ 2 + (τ + ε - r) ^ 2 ≤ (τ - η) ^ 2) :
    Nonempty (((singularHomologyFunctor C i).obj R).obj (TopCat.of
        (Poly (PreAbstractSimplicialComplex.nerve univ
          fun s : S => ball (s : EuclideanSpace ℝ (Fin d)) r))) ≅
      ((singularHomologyFunctor C i).obj R).obj (TopCat.of X)) :=
  (nonempty_homotopyEquiv_nerve_ball_sample h hr hη hητ hX hS hc).map (singularHomologyIso C R i)

/-! ### Intrinsic balls -/

/-- The projection of a segment between two points of `X` in a ball of radius at most `τ` stays in
the ball. The centre of the ball need not be in `X`. -/
theorem lineMap_mem_thickening_and_dist_proj_lt (h : HasReachAtLeast X τ) (hrτ : r ≤ τ)
    {x y c : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) (hxc : x ∈ ball c r)
    (hyc : y ∈ ball c r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ thickening τ X ∧ h.proj (AffineMap.lineMap x y t) ∈ ball c r := by
  rw [mem_ball] at hxc hyc
  have hr : 0 < r := dist_nonneg.trans_lt hxc
  let w : Bool → ℝ := fun b => cond b t (1 - t)
  let p : Bool → EuclideanSpace ℝ (Fin d) := fun b => cond b y x
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ => by
    cases i
    · exact sub_nonneg.2 ht.2
    · exact ht.1
  have hw1 : ∑ i, w i = 1 := by simp [w]
  have hz : ∑ i, w i • p i = AffineMap.lineMap x y t := by
    simp [w, p, AffineMap.lineMap_apply_module, add_comm]
  have hp : ∀ i ∈ Finset.univ, p i ∈ X := fun i _ => by
    cases i
    · exact hx
    · exact hy
  have hm : ∑ i, w i * dist (p i) c ^ 2 < r ^ 2 := by
    have h1 : dist x c ^ 2 < r ^ 2 := pow_lt_pow_left₀ hxc dist_nonneg two_ne_zero
    have h2 : dist y c ^ 2 < r ^ 2 := pow_lt_pow_left₀ hyc dist_nonneg two_ne_zero
    simp only [w, p, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rcases ht.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left h2 h0, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ht.2)]
  have hm' : ∑ i, w i * dist (p i) c ^ 2 < τ ^ 2 := hm.trans_le (pow_le_pow_left₀ hr.le hrτ 2)
  refine ⟨HasReachAtLeast.mean_mem_thickening_of_moment_lt (hr.trans_le hrτ) hp hw hw1 hz hm', ?_⟩
  have := h.proj_dist_sq_le_moment (hr.trans_le hrτ) hp hw hw1 hz hm'
  rw [mem_ball, dist_comm]
  exact (sq_lt_sq₀ dist_nonneg hr.le).1 (this.trans_lt hm)

/-- **Intersections of balls with a set of positive reach are contractible.** Let `X` be a set of
reach at least `τ`. If the intersection of `X` with a family of open balls of radii at most `τ` is
nonempty, then it is contractible. The centres of the balls need not be in `X`, and the family is
nonempty but need not be finite. -/
theorem contractibleSpace_iInter_ball_inter (h : HasReachAtLeast X τ) {ι : Type*}
    {c : ι → EuclideanSpace ℝ (Fin d)} {r : ι → ℝ} (hrτ : ∀ i, r i ≤ τ) {J : Set ι}
    (hJ : J.Nonempty) (hne : (⋂ i ∈ J, ball (c i) (r i) ∩ X).Nonempty) :
    ContractibleSpace ↥(⋂ i ∈ J, ball (c i) (r i) ∩ X) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨j, hj⟩ := hJ
  have hmem {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ⋂ i ∈ J, ball (c i) (r i) ∩ X) :
      x ∈ X := (mem_iInter₂.1 hx j hj).2
  have hτ : 0 < τ :=
    (dist_nonneg.trans_lt (mem_ball.1 (mem_iInter₂.1 hx₀ j hj).1)).trans_le (hrτ j)
  have key (x : ↥(⋂ i ∈ J, ball (c i) (r i) ∩ X)) (t : unitInterval) :
      AffineMap.lineMap (x : EuclideanSpace ℝ (Fin d)) x₀ (t : ℝ) ∈ thickening τ X ∧
      h.proj (AffineMap.lineMap (x : EuclideanSpace ℝ (Fin d)) x₀ (t : ℝ)) ∈
        ⋂ i ∈ J, ball (c i) (r i) ∩ X := by
    have hi (i : ι) (hi : i ∈ J) := lineMap_mem_thickening_and_dist_proj_lt h (hrτ i) (hmem x.2)
      (hmem hx₀) (mem_iInter₂.1 x.2 i hi).1 (mem_iInter₂.1 hx₀ i hi).1 t.2
    exact ⟨(hi j hj).1, mem_iInter₂.2 fun i hiJ => ⟨(hi i hiJ).2, h.proj_mem (hi j hj).1⟩⟩
  have hline : Continuous fun p : unitInterval × ↥(⋂ i ∈ J, ball (c i) (r i) ∩ X) =>
      AffineMap.lineMap (p.2 : EuclideanSpace ℝ (Fin d)) x₀ (p.1 : ℝ) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hproj := h.continuousOn_proj.comp_continuous hline fun p => (key p.2 p.1).1
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨x₀, hx₀⟩, ⟨{
    toFun := fun p => ⟨h.proj (AffineMap.lineMap (p.2 : EuclideanSpace ℝ (Fin d)) x₀ (p.1 : ℝ)),
      (key p.2 p.1).2⟩
    continuous_toFun := hproj.subtype_mk _
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩⟩
  · refine Subtype.ext ?_
    change h.proj (AffineMap.lineMap (x : EuclideanSpace ℝ (Fin d)) x₀ (0 : ℝ)) = x
    rw [AffineMap.lineMap_apply_zero, h.proj_eq_self hτ (hmem x.2)]
  · refine Subtype.ext ?_
    change h.proj (AffineMap.lineMap (x : EuclideanSpace ℝ (Fin d)) x₀ (1 : ℝ)) = x₀
    rw [AffineMap.lineMap_apply_one, h.proj_eq_self hτ (hmem hx₀)]

/-- **The Čech complex with intrinsic balls.** Let `X` be a set of reach at least `τ`, covered by
open balls with centres `c i` in `ℝᵈ` and radii `r i ≤ τ`. Suppose that every ball meets `X`. Then
the nerve of the sets `ball (c i) (r i) ∩ X` is homotopy equivalent to `X`.

This is a case of a theorem of J. Kim et al., arXiv:1903.06955, on restricted Čech complexes. -/
theorem nonempty_homotopyEquiv_nerve_ball_inter (h : HasReachAtLeast X τ) {ι : Type*}
    {c : ι → EuclideanSpace ℝ (Fin d)} {r : ι → ℝ} (hrτ : ∀ i, r i ≤ τ)
    (hne : ∀ i, (Subtype.val ⁻¹' ball (c i) (r i) : Set X).Nonempty)
    (hcov : X ⊆ ⋃ i, ball (c i) (r i)) :
    Nonempty (X ≃ₕ (AbstractSimplicialComplex.nerve
      (fun i => (Subtype.val ⁻¹' ball (c i) (r i) : Set X)) hne).Realization) := by
  refine AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric _
    (fun i => isOpen_ball.preimage continuous_subtype_val) hne (eq_univ_of_forall fun x => ?_)
    fun σ hσ hσne => ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov x.2)
    exact mem_iUnion.2 ⟨i, hi⟩
  · have h1 : Subtype.val '' (⋂ i ∈ σ, (Subtype.val ⁻¹' ball (c i) (r i) : Set X)) =
        ⋂ i ∈ (σ : Set ι), ball (c i) (r i) ∩ X := by
      obtain ⟨j, hj⟩ := hσ
      ext y
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_iInter₂.2 fun i hi => ⟨mem_iInter₂.1 hy i hi, y.2⟩
      · intro hy
        exact ⟨⟨y, (mem_iInter₂.1 hy j hj).2⟩,
          mem_iInter₂.2 fun i hi => (mem_iInter₂.1 hy i hi).1, rfl⟩
    have := contractibleSpace_iInter_ball_inter h hrτ (J := σ) hσ
      (h1 ▸ hσne.image Subtype.val)
    exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr h1)).contractibleSpace

end TopComb.HomologyInference
