module

public import TauCeti.Topology.MetricSpace.Isometry.Group
public import TopComb.TransformationGroups.ProperActions
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Isometry groups of locally compact metric spaces

Let `X` be a locally compact metric space, and let the group `I(X)` of the isometries of `X` onto
itself carry the compact-open topology, which is the topology of pointwise convergence.

* `TopComb.properSMul_isometryGroup`: if `X` is connected, `I(X)` acts properly on `X`
  (T. tom Dieck, *Transformation Groups*, Exercise I.(3.25).26, for connected spaces);
  `TopComb.properSMul_isometryGroup_of_properSpace`: the same holds if the closed balls are compact.
* `TopComb.locallyCompactSpace_isometryGroup`: if `X` has finitely many components, `I(X)` is a
  locally compact group (van Dantzig and van der Waerden; tom Dieck, I.(2.11), Theorem 2).

These results follow from `TopComb.exists_tendsto_isometryEquiv`: let an ultrafilter on `I(X)` be
given such that each component contains points `s` and `t` for which `g(s)` and `g⁻¹(t)` converge.
Then the ultrafilter converges.
-/

@[expose] public section

open Set Filter Topology Metric MulAction

namespace TopComb

variable {X : Type*} [MetricSpace X]

variable (X) in
/-- The action of the group of isometries of `X` on `X` by `g • x = g(x)`. -/
abbrev isometryGroupMulAction : MulAction (X ≃ᵢ X) X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The points `x` at which an ultrafilter of isometries converges. -/
def isometryLimitPoints (V : Ultrafilter (X ≃ᵢ X)) : Set X :=
  {x | ∃ y, Tendsto (fun g : X ≃ᵢ X => g x) V (𝓝 y)}

/-- If the ball of radius `3 δ` about a point `p` is compact, and an ultrafilter of isometries
converges at `p`, then it converges at the points of distance less than `δ` from `p`. -/
theorem mem_isometryLimitPoints_of_dist_lt {V : Ultrafilter (X ≃ᵢ X)} {p q : X} {δ : ℝ}
    (hc : IsCompact (closedBall p (3 * δ))) (hp : p ∈ isometryLimitPoints V) (hq : dist q p < δ) :
    q ∈ isometryLimitPoints V := by
  obtain ⟨y, hy⟩ := hp
  have hδ : 0 < δ := dist_nonneg.trans_lt hq
  have h1 : ∀ᶠ g : X ≃ᵢ X in V, dist (g p) y < δ := tendsto_nhds.1 hy δ hδ
  obtain ⟨g₀, hg₀⟩ := h1.exists
  have hK : IsCompact (closedBall y (2 * δ)) := by
    refine (hc.image g₀.continuous).of_isClosed_subset isClosed_closedBall fun z hz => ?_
    refine ⟨g₀.symm z, ?_, g₀.apply_symm_apply z⟩
    rw [mem_closedBall, ← g₀.isometry.dist_eq, g₀.apply_symm_apply]
    linarith [dist_triangle_right z (g₀ p) y, mem_closedBall.1 hz]
  obtain ⟨z, -, hz⟩ := hK.ultrafilter_le_nhds (V.map fun g : X ≃ᵢ X => g q) (by
    rw [le_principal_iff, Ultrafilter.coe_map]
    refine mem_map.2 (h1.mono fun g hg => ?_)
    change dist (g q) y ≤ 2 * δ
    linarith [dist_triangle (g q) (g p) y, g.isometry.dist_eq q p])
  exact ⟨z, by rwa [Ultrafilter.coe_map] at hz⟩

variable [LocallyCompactSpace X]

/-- In a locally compact space, the set of the points at which an ultrafilter of isometries
converges is open and closed. -/
theorem isClopen_isometryLimitPoints (V : Ultrafilter (X ≃ᵢ X)) :
    IsClopen (isometryLimitPoints V) := by
  have hball : ∀ x : X, ∃ δ > 0, IsCompact (closedBall x (4 * δ)) := fun x => by
    obtain ⟨r, hr, h⟩ := exists_isCompact_closedBall x
    exact ⟨r / 4, by positivity, by rwa [mul_div_cancel₀ r four_ne_zero]⟩
  constructor
  · refine isClosed_of_closure_subset fun q hq => ?_
    obtain ⟨δ, hδ, hc⟩ := hball q
    obtain ⟨p, hp, hpq⟩ := Metric.mem_closure_iff.1 hq δ hδ
    refine mem_isometryLimitPoints_of_dist_lt (hc.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall' ?_)) hp hpq
    linarith [dist_comm p q]
  · refine isOpen_iff.2 fun p hp => ?_
    obtain ⟨δ, hδ, hc⟩ := hball p
    exact ⟨δ, hδ, fun q hq => mem_isometryLimitPoints_of_dist_lt
      (hc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith))) hp
      hq⟩

/-- **Convergence of isometries.** Let `V` be an ultrafilter on the group of isometries of a locally
compact metric space, such that every component contains a point `s` for which `g(s)` converges, and
a point `t` for which `g⁻¹(t)` converges. Then `V` converges to an isometry, uniformly on compact
subsets. -/
theorem exists_tendsto_isometryEquiv (V : Ultrafilter (X ≃ᵢ X))
    (h₁ : ∀ x : X, ∃ s ∈ connectedComponent x, ∃ y, Tendsto (fun g : X ≃ᵢ X => g s) V (𝓝 y))
    (h₂ : ∀ x : X, ∃ t ∈ connectedComponent x, ∃ y, Tendsto (fun g : X ≃ᵢ X => g⁻¹ t) V (𝓝 y)) :
    ∃ f : X ≃ᵢ X, (V : Filter (X ≃ᵢ X)) ≤ 𝓝 f := by
  have key : ∀ W : Ultrafilter (X ≃ᵢ X),
      (∀ x : X, ∃ s ∈ connectedComponent x, ∃ y, Tendsto (fun g : X ≃ᵢ X => g s) W (𝓝 y)) →
        ∀ x : X, ∃ y, Tendsto (fun g : X ≃ᵢ X => g x) W (𝓝 y) := fun W hW x => by
    obtain ⟨s, hs, hy⟩ := hW x
    refine (isClopen_isometryLimitPoints W).connectedComponent_subset (x := s) hy ?_
    rw [← connectedComponent_eq hs]
    exact mem_connectedComponent
  choose f hf using key V h₁
  choose f' hf' using key (V.map fun g => g⁻¹) h₂
  replace hf' : ∀ x, Tendsto (fun g : X ≃ᵢ X => g⁻¹ x) V (𝓝 (f' x)) := fun x => by
    have h := hf' x
    rwa [Ultrafilter.coe_map, tendsto_map'_iff] at h
  have hfi : Isometry f := Isometry.of_dist_eq fun x y =>
    tendsto_nhds_unique ((hf x).dist (hf y))
      (tendsto_const_nhds.congr fun g => (g.isometry.dist_eq x y).symm)
  have hff' : ∀ y, f (f' y) = y := fun y => by
    refine dist_eq_zero.1 (tendsto_nhds_unique ((hf (f' y)).dist tendsto_const_nhds) ?_)
    refine (tendsto_iff_dist_tendsto_zero.1 (hf' y)).congr fun g => ?_
    rw [← g.isometry.dist_eq, dist_comm]
    exact congrArg₂ dist rfl (g.apply_symm_apply y)
  refine ⟨IsometryEquiv.mk' f f' hff' hfi, ?_⟩
  exact (IsometryEquiv.tendsto_nhds_iff (l := (V : Filter (X ≃ᵢ X))) (e := id)).2 hf

/-- The action of the isometry group is proper, if the following holds for every ultrafilter `V` on
`I(X)` and all points `x`, `y`: when `g(x)` converges to `y` and `g⁻¹(y)` converges to `x`, then
every component contains a point `s` for which `g(s)` converges, and a point `t` for which `g⁻¹(t)`
converges. -/
theorem properSMul_isometryGroup_of_forall_ultrafilter
    (H : ∀ (V : Ultrafilter (X ≃ᵢ X)) (x y : X), Tendsto (fun g : X ≃ᵢ X => g x) V (𝓝 y) →
      Tendsto (fun g : X ≃ᵢ X => g⁻¹ y) V (𝓝 x) → ∀ z : X,
        (∃ s ∈ connectedComponent z, ∃ w, Tendsto (fun g : X ≃ᵢ X => g s) V (𝓝 w)) ∧
          ∃ t ∈ connectedComponent z, ∃ w, Tendsto (fun g : X ≃ᵢ X => g⁻¹ t) V (𝓝 w)) :
    letI := isometryGroupMulAction X
    ProperSMul (X ≃ᵢ X) X := by
  let := isometryGroupMulAction X
  have : ContinuousSMul (X ≃ᵢ X) X := ⟨ContinuousEval.continuous_eval⟩
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.2 ⟨this, fun 𝒰 y x h => ?_⟩
  have hy : Tendsto (fun p : (X ≃ᵢ X) × X => p.1 p.2) 𝒰 (𝓝 y) :=
    (continuous_fst.tendsto (y, x)).comp h
  have hx : Tendsto (fun p : (X ≃ᵢ X) × X => p.2) 𝒰 (𝓝 x) :=
    (continuous_snd.tendsto (y, x)).comp h
  have h1 : Tendsto (fun p : (X ≃ᵢ X) × X => p.1 x) 𝒰 (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun p =>
      (dist_triangle (p.1 x) (p.1 p.2) y).trans_eq
        (congrArg (· + dist (p.1 p.2) y) (p.1.isometry.dist_eq x p.2))) ?_)
    simpa only [dist_comm x, add_zero] using
      (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  have h2 : Tendsto (fun p : (X ≃ᵢ X) × X => p.1⁻¹ y) 𝒰 (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 h1).congr fun p => ?_)
    rw [dist_comm, ← p.1.isometry.dist_eq (p.1⁻¹ y)]
    exact congrArg (dist · _) (p.1.apply_symm_apply y).symm
  have h3 := H (𝒰.map Prod.fst) x y (by rwa [Ultrafilter.coe_map, tendsto_map'_iff])
    (by rwa [Ultrafilter.coe_map, tendsto_map'_iff])
  obtain ⟨f, hf⟩ := exists_tendsto_isometryEquiv (𝒰.map Prod.fst) (fun z => (h3 z).1)
    fun z => (h3 z).2
  exact ⟨f, by rwa [Ultrafilter.coe_map] at hf⟩

/-- **The isometry group of a connected locally compact metric space acts properly** (tom Dieck,
*Transformation Groups*, Exercise I.(3.25).26, for connected spaces). The group carries the
compact-open topology. -/
theorem properSMul_isometryGroup [PreconnectedSpace X] :
    letI := isometryGroupMulAction X
    ProperSMul (X ≃ᵢ X) X :=
  properSMul_isometryGroup_of_forall_ultrafilter fun _ x y h1 h2 z =>
    ⟨⟨x, by simp [PreconnectedSpace.connectedComponent_eq_univ], y, h1⟩,
      ⟨y, by simp [PreconnectedSpace.connectedComponent_eq_univ], x, h2⟩⟩

omit [LocallyCompactSpace X] in
/-- **The isometry group of a proper metric space acts properly.** Here the closed balls of `X` are
compact, and `X` may have any number of components. -/
theorem properSMul_isometryGroup_of_properSpace [ProperSpace X] :
    letI := isometryGroupMulAction X
    ProperSMul (X ≃ᵢ X) X := by
  have key : ∀ (V : Ultrafilter (X ≃ᵢ X)) (φ : (X ≃ᵢ X) → X ≃ᵢ X) (x y : X),
      Tendsto (fun g => φ g x) V (𝓝 y) → ∀ z, ∃ w, Tendsto (fun g => φ g z) V (𝓝 w) := by
    intro V φ x y h z
    have h1 : ∀ᶠ g in (V : Filter (X ≃ᵢ X)), φ g z ∈ closedBall y (dist z x + 1) := by
      refine (tendsto_nhds.1 h 1 one_pos).mono fun g hg => ?_
      rw [mem_closedBall]
      linarith [dist_triangle (φ g z) (φ g x) y, (φ g).isometry.dist_eq z x]
    obtain ⟨w, -, hw⟩ := (isCompact_closedBall y (dist z x + 1)).ultrafilter_le_nhds
      (V.map fun g => φ g z) (by
        rw [le_principal_iff, Ultrafilter.coe_map]
        exact h1)
    exact ⟨w, by rwa [Ultrafilter.coe_map] at hw⟩
  exact properSMul_isometryGroup_of_forall_ultrafilter fun V x y h1 h2 z =>
    ⟨⟨z, mem_connectedComponent, key V id x y h1 z⟩,
      ⟨z, mem_connectedComponent, key V (·⁻¹) y x h2 z⟩⟩

variable (X) in
/-- **The isometry group of a locally compact metric space with finitely many components is locally
compact** (van Dantzig and van der Waerden; tom Dieck, *Transformation Groups*, I.(2.11),
Theorem 2). The group carries the compact-open topology. -/
theorem locallyCompactSpace_isometryGroup [Finite (ConnectedComponents X)] :
    LocallyCompactSpace (X ≃ᵢ X) := by
  let r : ConnectedComponents X → X := Quotient.out
  have hr : ∀ x : X, r (x : ConnectedComponents X) ∈ connectedComponent x := fun x => by
    have h : ((r (x : ConnectedComponents X) : X) : ConnectedComponents X) = x := Quotient.out_eq _
    exact ConnectedComponents.coe_eq_coe'.1 h
  choose δ hδ hc using fun c => exists_isCompact_closedBall (r c)
  let W : Set (X ≃ᵢ X) := {g | ∀ c, dist (g (r c)) (r c) ≤ δ c}
  have hev : ∀ x : X, Continuous fun g : X ≃ᵢ X => g x := fun x =>
    IsometryEquiv.continuous_iff.1 continuous_id x
  have hW : W ∈ 𝓝 (1 : X ≃ᵢ X) := by
    refine mem_of_superset (iInter_mem.2 fun c => ((hev (r c)).tendsto 1).eventually
      (ball_mem_nhds (r c) (hδ c))) fun g hg c => ?_
    exact (mem_iInter.1 hg c : dist (g (r c)) (r c) < δ c).le
  have hWc : IsCompact W := by
    refine isCompact_iff_ultrafilter_le_nhds.2 fun V hV => ?_
    have hVW : ∀ᶠ g in (V : Filter (X ≃ᵢ X)), g ∈ W := le_principal_iff.1 hV
    have hlim : ∀ φ : (X ≃ᵢ X) → X, ∀ c, (∀ g ∈ W, dist (φ g) (r c) ≤ δ c) →
        ∃ y, Tendsto φ V (𝓝 y) := fun φ c hφ => by
      obtain ⟨y, -, hy⟩ := (hc c).ultrafilter_le_nhds (V.map φ) (by
        rw [le_principal_iff, Ultrafilter.coe_map]
        exact hVW.mono hφ)
      exact ⟨y, by rwa [Ultrafilter.coe_map] at hy⟩
    obtain ⟨f, hf⟩ := exists_tendsto_isometryEquiv V
      (fun x => ⟨_, hr x, hlim _ _ fun g hg => hg _⟩)
      fun x => ⟨_, hr x, hlim _ (x : ConnectedComponents X) fun g hg => by
        rw [← g.isometry.dist_eq, dist_comm]
        exact (congrArg (dist _) (g.apply_symm_apply _)).trans_le (hg _)⟩
    refine ⟨f, ?_, hf⟩
    have hcl : IsClosed W := by
      simp only [W, ofPred_forall]
      exact isClosed_iInter fun c => isClosed_le ((hev (r c)).dist continuous_const)
        continuous_const
    exact hcl.mem_of_tendsto (b := (V : Filter (X ≃ᵢ X))) (f := id) hf hVW
  exact hWc.locallyCompactSpace_of_mem_nhds_of_group hW

end TopComb
