module

public import TopComb.MW.LML.FixedHandleHalf
public import TopComb.MW.LML.FixedLevelManifold
public import TopComb.MW.LML.FixedTangentDirection
public import TopComb.Unknot.LMLHudsonSublevel

@[expose] public section

/-!
# Repeated angular cuts of a common regular neighborhood

The original radial gauge is kept at every stage. A second scalar records the
common zero set of the preceding angular equations. A regular angular motion
preserves both scalars, so that the two exact halves and the new wall are balls
at every sufficiently small value of the original radial gauge.
-/

noncomputable section
open Set Metric Filter Topology TauCeti TopComb.MW.LML

namespace TopComb.MW.LinearFrame.LML

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {n m : ℕ} {M S : Set (V n)} {ψ f : V n → ℝ}

/-- The carrier of a residual angular section, with its original radial gauge
and a scalar whose zero set records all previous angular equations. -/
structure HandleCarrier (m : ℕ) (M S : Set (V n)) (ψ : V n → ℝ) where
  mask : V n → ℝ
  mask_pl : TauCeti.IsPLOn mask (Cube n)
  subset : M ⊆ Cube n
  mem_iff : ∀ z ∈ Cube n, z∈M ↔ mask z=0
  manifold : IsPLManifold m M
  inner : ∀ z ∈ M, z ∈ ball 0 1 → IsPLInteriorPoint m M z
  gauge : IsNbhdFn M S ψ
  spine_subset : S ⊆ M
  inside : S ⊆ ball 0 1
  collapse : ∃ p ∈ S, Collapses S {p}

namespace HandleCarrier

def cube (hψ : IsNbhdFn (Cube n) S ψ) (inside : S ⊆ ball 0 1)
    (col : ∃ p∈S, Collapses S {p}) : HandleCarrier n (Cube n) S ψ where
  mask := fun _ => 0
  mask_pl := Cap.isPLOn_const 0 _
  subset := subset_rfl
  mem_iff := fun _ hz => iff_of_true hz rfl
  manifold := (isPLBall_closedBall n).isPLManifold
  inner := fun z _ hz => by
    refine ⟨Cube n,subset_rfl,isPLBall_closedBall n,self_mem_nhdsWithin,?_⟩
    rw [plBoundary_closedBall,mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.1 hz).ne
  gauge := hψ
  spine_subset := inside.trans ball_subset_closedBall
  inside := inside
  collapse := col

/-- The common sublevel is a ball whose intrinsic boundary is exactly the
radial level, also when the carrier is a lower-dimensional wall. -/
theorem eventually_ball (H : HandleCarrier m M S ψ) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    let N := {z ∈ M | ψ z ≤ ε}
    IsPLBallE m N ∧ ∀ z ∈ N, z ∈ plBoundary m N ↔ ψ z=ε := by
  have ball := collapsibleSublevelBall supportedC2Stmt H.manifold H.collapse H.spine_subset
    (fun z hz => H.inner z (H.spine_subset hz) (H.inside hz))
    (H.gauge.1.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional H.manifold.1.isCompact) H.gauge.2.1 H.gauge.2.2
  filter_upwards [ball] with ε hb
  obtain ⟨g,gpl,gi,gim,gb⟩ := hb
  let e := PLEquiv.ofInjOn' (isCell_closedBall m).isCompactPolyhedron gpl.isPLOn gi gim
  refine ⟨(isPLBall_closedBall m).of_plEquiv e,fun z hz => ?_⟩
  obtain ⟨x,hx,rfl⟩ := gim.ge hz
  have eg (x : Cube m) : (e.toHomeomorph x : V n)=g x := PLEquiv.ofInjOn'_apply _ _ _ _ _
  rw [← eg ⟨x,hx⟩,e.image_plBoundary (isPLBall_closedBall m),plBoundary_closedBall,eg]
  exact (gb x hx).symm

private def onWall (H : HandleCarrier (m+1) M S ψ) (hf : TauCeti.IsPLOn f (Cube n)) (t : ℝ)
    (inter : ∀ z∈M, f z=t → IsPLInteriorPoint m (cutLevel M f t) z)
    (col : ∃ p∈cutLevel S f t, Collapses (cutLevel S f t) {p}) :
    HandleCarrier m (cutLevel M f t) (cutLevel S f t) ψ := by
  have eq : ({t}:Set ℝ) = Icc t t := by simp
  have cp : IsCompactPolyhedron (cutLevel M f t) := by
    change IsCompactPolyhedron (M ∩ f ⁻¹' ({t}:Set ℝ))
    rw [eq]
    exact H.manifold.1.inter_preimage (hf.mono H.subset) (isCompactPolyhedron_Icc t t)
  let μ (z : V n) := |H.mask z| + |f z-t|
  refine ⟨μ,?_,fun _ hz => H.subset hz.1,?_,⟨cp,?_⟩,fun z hz _ => inter z hz.1 hz.2,
    ⟨H.gauge.1.mono (fun _ hz => hz.1),fun z hz => H.gauge.2.1 z hz.1,?_⟩,
    fun _ hz => ⟨H.spine_subset hz.1,hz.2⟩,fun _ hz => H.inside hz.1,col⟩
  · exact isPLOn_add ((isPLOn_abs univ).comp H.mask_pl (mapsTo_univ _ _))
      ((isPLOn_abs univ).comp (Cap.isPLOn_sub hf (Cap.isPLOn_const t _)) (mapsTo_univ _ _))
  · intro z hz
    change (z ∈ M ∧ f z=t) ↔ |H.mask z| + |f z-t| = 0
    rw [H.mem_iff z hz,add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),abs_eq_zero,abs_eq_zero,sub_eq_zero]
  · intro z hz
    obtain ⟨B,sub,ball,near,_⟩ := inter z hz.1 hz.2
    exact ⟨B,sub,ball,near⟩
  · intro z hz
    exact (H.gauge.2.2 z hz.1).trans (and_iff_left hz.2).symm

/-- One angular cut produces the next residual carrier and both half-balls.
The angular value is fixed before the common neighborhood radius is chosen. -/
theorem exists_regularCut (H : HandleCarrier (m+1) M S ψ) (hψ : TauCeti.IsPLOn ψ (Cube n))
    (hf : TauCeti.IsPLOn f (Cube n)) (outer : ∀ z∈CubeBd n, f z=2)
    (clips : ∀ t∈Ioo (-1:ℝ) 1,
      (∀ side, ∃ p∈cutSide S f t side, Collapses (cutSide S f t side) {p}) ∧
      ∃ p∈cutLevel S f t, Collapses (cutLevel S f t) {p}) :
    ∃ t∈Ioo (-1:ℝ) 1, Nonempty (HandleCarrier m (cutLevel M f t) (cutLevel S f t) ψ) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), LevelCutGeometry m {z∈M | ψ z≤ε} f t := by
  have hm := hf.mono H.subset
  obtain ⟨bad,finite,charts⟩ := exists_relative_regular_charts H.manifold hm (fun z hz h => H.inner z hz (by
    rw [mem_ball_zero_iff]
    apply (mem_closedBall_zero_iff.1 (H.subset hz)).lt_of_ne
    intro e
    have eq := outer z (mem_sphere_zero_iff_norm.2 e)
    linarith [h.2]))
  let g (z : V n) := (ψ z,H.mask z)
  have cp := (isCell_closedBall n).2
  obtain ⟨bad',finite',dirs⟩ := exists_tangent_directions (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional cp)
    ((hψ.prodMk H.mask_pl).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional cp) ((0:ℝ),(0:ℝ))
  obtain ⟨t,ht,avoid⟩ := (Ioo_infinite (by norm_num : (-1:ℝ)<1)).exists_notMem_finite (finite.union finite')
  have inter (z) (hz : z ∈ M) (e : f z=t) : IsPLInteriorPoint m (cutLevel M f t) z := by
    simpa only [Nat.add_sub_cancel] using charts t ht (fun h => avoid (Or.inl h)) z hz e
  obtain ⟨sides,face⟩ := clips t ht
  let W := H.onWall hf t inter face
  obtain ⟨_,_,col⟩ := H.collapse
  have sp := isCompactPolyhedron_of_collapses_point col
  have sub := H.spine_subset.trans H.subset
  have compact : IsCompact (cutLevel S f t) := sp.isCompact.of_isClosed_subset
    ((hf.continuousOn.mono sub).preimage_isClosed_of_isClosed sp.isClosed (isClosed_singleton (x:=t))) (fun _ hz => hz.1)
  have direction (x) (hx : x∈cutLevel S f t) : ∃ d : HandleDirection f g, d.c=x := by
    have hi : x∈interior (Cube n) := by rw [interior_closedBall _ one_ne_zero]; exact H.inside hx.1
    have hg : (ψ x,H.mask x) = ((0:ℝ),(0:ℝ)) :=
      Prod.ext ((H.gauge.2.2 x (H.spine_subset hx.1)).2 hx.1) ((H.mem_iff x (sub hx.1)).1 (H.spine_subset hx.1))
    obtain ⟨v,r,hr,br,go⟩ := dirs x hi hg (fun h => avoid (Or.inr (hx.2 ▸ h)))
    exact ⟨⟨x,r,hr,br,v,go⟩,rfl⟩
  obtain ⟨motion,O,op,cov,unit⟩ := exists_handleMotion compact direction
  have ints (x) (hx : x∈S) := H.inner x (H.spine_subset hx) (H.inside hx)
  have low := eventually_relativeHandleHalf H.manifold H.subset H.mem_iff H.gauge H.spine_subset ints hm t
    (sides true) motion op cov unit
  have pos (X : Set (V n)) : cutSide X f t false = X ∩ {z | -f z ≤ -t} := by
    ext z; exact and_congr_right fun _ => neg_le_neg_iff.symm
  have hi := sides false
  rw [pos] at hi
  have upper := eventually_relativeHandleHalf H.manifold H.subset H.mem_iff H.gauge H.spine_subset ints
    (Cap.isPLOn_neg hm) (-t) hi motion.reverse op (fun _ hz => cov ⟨hz.1,neg_inj.1 hz.2⟩) unit
  refine ⟨t,ht,⟨W⟩,?_⟩
  filter_upwards [low,upper,H.eventually_ball,W.eventually_ball] with ε lo hi ambient wall
  let N := {z∈M | ψ z ≤ ε}
  let F := {z∈cutLevel M f t | ψ z≤ε}
  have eq : F = cutLevel N f t := by
    ext z; exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have hw : IsPLBallE m F ∧ ∀ z∈F, z∈plBoundary m F ↔ ψ z=ε := wall
  rw [eq] at hw
  refine ⟨fun s => ?_,hw.1,fun s z hz => ?_,fun z hz => (hw.2 z hz).trans (ambient.2 z hz.1).symm⟩
  · cases s
    · exact pos N ▸ hi.1
    · exact lo.1
  · cases s
    · rw [pos] at hz ⊢
      rw [hi.2 z hz,ambient.2 z hz.1,neg_inj]
    · exact (lo.2 z hz).trans (or_congr_left (ambient.2 z hz.1).symm)

end HandleCarrier
end TopComb.MW.LinearFrame.LML
