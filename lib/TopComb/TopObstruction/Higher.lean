module

public import TopComb.TopObstruction.HigherStep
public import TopComb.MW.LinearFrame.GLPath
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Homotopy.PuncturedStarConvex

@[expose] public section

/-!
# Equivariant maps from cohomological vanishing

Theorem 6.3 of arXiv:1502.02975 for a finite free simplicial complex with a regular action.
For a representation of dimension `w ≥ 3`, a generic choice of vertex images gives a map on
the `(w − 1)`-skeleton to the punctured representation. The target is simply connected, and
each orientation-preserving linear automorphism is homotopic there to the identity. Thus the
obstruction groups in the induction over skeleta have constant coefficients. Integral
cohomology vanishing on the quotient in degrees `≥ w` gives the same vanishing for every
abelian coefficient group, so the induction reaches the entire complex.
-/

noncomputable section

open TauCeti

namespace TopComb.TopObstruction

section Target

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The complement of the origin in a real vector space of dimension at least three is
simply connected by radial projection to its unit sphere. -/
theorem simplyConnectedSpace_punctured (hV : 3 ≤ Module.finrank ℝ V) :
    SimplyConnectedSpace {x : V // x ≠ 0} := by
  have : SimplyConnectedSpace (Metric.sphere (0 : V) 1) :=
    simplyConnectedSpace_sphere (by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (show 2 < Module.finrank ℝ V from hV)) 0 zero_le_one
  exact (complSingletonHomotopyEquivSphere (0 : V)).simplyConnectedSpace

/-- An automorphism with positive determinant acts on the punctured space by a map
homotopic to the identity. The homotopy comes from a path through invertible matrices. -/
theorem exists_punctured_homotopy (e : V ≃L[ℝ] V)
    (hdet : 0 < LinearMap.det ((e : V →L[ℝ] V) : V →ₗ[ℝ] V)) :
    ∃ H : C(unitInterval × {x : V // x ≠ 0}, {x : V // x ≠ 0}),
      (∀ x, (H (0, x)).1 = e x.1) ∧ ∀ x, (H (1, x)).1 = x.1 := by
  let b := Module.finBasis ℝ V
  let A := LinearMap.toMatrix b b ((e : V →L[ℝ] V) : V →ₗ[ℝ] V)
  have hA : 0 < A.det := by simpa only [A, LinearMap.det_toMatrix] using hdet
  have hJ := MW.LinearFrame.glPos_joinedIn_one _ A hA
  let γ := hJ.somePath
  let L := (Matrix.toLin b b).trans LinearMap.toContinuousLinearMap
  have hL : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  have hne : ∀ (t : unitInterval) (x : {x : V // x ≠ 0}), L (γ t) x.1 ≠ 0 := by
    intro t x
    have hd : 0 < LinearMap.det (Matrix.toLin b b (γ t)) := by
      rw [LinearMap.det_toLin]
      exact hJ.somePath_mem t
    let u := LinearMap.equivOfDetNeZero _ hd.ne'
    exact u.map_ne_zero_iff.mpr x.2
  refine ⟨⟨fun p => ⟨L (γ p.1) p.2.1, hne p.1 p.2⟩,
    (((hL.comp γ.continuous).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩, fun x => ?_, fun x => ?_⟩
  · change Matrix.toLin b b (γ 0) x.1 = e x.1
    rw [γ.source]
    dsimp only [A]
    rw [Matrix.toLin_toMatrix]
    rfl
  · change Matrix.toLin b b (γ 1) x.1 = x.1
    rw [γ.target, Matrix.toLin_one, LinearMap.id_apply]

end Target

variable {G : Type*} [Group G] {ι : Type} [Fintype ι] [MulAction G ι]
  (K : AbstractSimplicialComplex ι) [Smith.IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)]

/-- **Induction over the skeleta.** Let `Y` be simply connected with a group action by maps
homotopic to the identity. If the quotient of a finite free regular complex has vanishing
integral cohomology in degrees `≥ w ≥ 3`, existence of an equivariant map from its
`(w − 1)`-skeleton to `Y` implies existence of an equivariant map from the whole complex.
The map may change on the skeleton. -/
theorem exists_equivariant_of_skeleton {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    (hact : ∀ g : G, (g • ContinuousMap.id Y).Homotopic (ContinuousMap.id Y))
    {w : ℕ} (hw : 3 ≤ w)
    (hcoh : ∀ i, w ≤ i → Subsingleton (Smith.relCohomology (K.quotient G) ⊥ ℤ Smith.intCoeff i))
    {f : (ι → ℝ) → Y} (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) w)))
    (he : ∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) w), f (AKS.pAct g p) = g • f p) :
    ∃ F : (ι → ℝ) → Y, ContinuousOn F (Realization (faceSet K)) ∧
      ∀ g : G, ∀ p ∈ Realization (faceSet K), F (AKS.pAct g p) = g • F p := by
  have hind : ∀ k, w ≤ k → ∃ F : (ι → ℝ) → Y, ContinuousOn F (Realization (AKS.skel
      (faceSet K) k)) ∧ ∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) k),
        F (AKS.pAct g p) = g • F p := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨f, hf, he⟩
    | succ k hk ih =>
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
      obtain ⟨F, hF, hFe⟩ := ih
      refine higher_step K hfree hact (n := n) ?_ hF hFe
      intro A _
      exact Smith.subsingleton_relCohomology_of_int (K.quotient G) ⊥ (ModuleCat.of ℤ A)
        (w - 1) (fun i hi => hcoh i (by omega)) (n + 3) (by omega)
  obtain ⟨F, hF, hFe⟩ := hind (w + Fintype.card ι) (by omega)
  have hsub : Realization (faceSet K) ⊆ Realization (AKS.skel (faceSet K) (w + Fintype.card ι)) :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2, (Finset.card_le_univ _).trans (by omega)⟩
  exact ⟨F, hF.mono hsub, fun g p hp => hFe g p (hsub hp)⟩

/-- **Equivariant maps to a punctured representation**, the obstruction argument of Theorem 6.3
of arXiv:1502.02975. A finite group acts freely and regularly on a finite simplicial complex
`K` and linearly on `V` of dimension `w ≥ 3`. If the quotient has zero integral cohomology in
degrees `≥ w`, and the action on `V` preserves orientation when `K` has dimension at least `w`,
there is an equivariant map `|K| → V ∖ {0}`. -/
theorem exists_equivariant_ne_zero_of_subsingleton_ge [Fintype G]
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : 3 ≤ Module.finrank ℝ V) (ρ : G →* (V ≃L[ℝ] V))
    (hdet : (∃ s ∈ K, Module.finrank ℝ V + 1 ≤ s.card) →
      ∀ g, 0 < LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V))
    (hcoh : ∀ i, Module.finrank ℝ V ≤ i →
      Subsingleton (Smith.relCohomology (K.quotient G) ⊥ ℤ Smith.intCoeff i)) :
    ∃ F : (ι → ℝ) → V, ContinuousOn F (Realization (faceSet K)) ∧
      (∀ p ∈ Realization (faceSet K), F p ≠ 0) ∧
      ∀ (g : G), ∀ p ∈ Realization (faceSet K), F (AKS.pAct g p) = ρ g (F p) := by
  classical
  let w := Module.finrank ℝ V
  have hK := freeCx_faceSet K hfree
  have htr : ∀ c ∈ faceSet K, ∀ u ∈ c, ∀ g : G, g • u ∈ c → g • u = u :=
    fun _ hc u hu g hgu => Smith.IsRegularAction.conditionA' (K := K) (G := G) g hc u hu hgu
  obtain ⟨m, hm⟩ : ∃ m, w = m + 1 := ⟨w - 1, by dsimp [w]; omega⟩
  let b : Module.Basis (Fin (m + 1)) ℝ V := Module.finBasisOfFinrankEq ℝ V hm
  obtain ⟨y, hy, hlin, -⟩ := exists_generic b ρ hK htr ∅ (by simp)
  have hne : ∀ p ∈ Realization (AKS.skel (faceSet K) w), linMap y p ≠ 0 :=
    fun p hp => linMap_ne_zero hp.2.1 fun z hz hzs =>
      hlin _ hp.2.2.1 _ z (hp.2.2.2.trans hm.le) hz hzs
  by_cases htop : ∃ s ∈ K, w + 1 ≤ s.card
  case neg =>
    refine ⟨linMap y, (continuous_linMap y).continuousOn, fun p hp => ?_,
      fun g p _ => linMap_pAct ρ hy g p⟩
    exact hne p ⟨hp.1, hp.2.1, hp.2.2, Nat.le_of_not_gt fun h => htop ⟨_, hp.2.2, h⟩⟩
  let Y := {x : V // x ≠ 0}
  have : SimplyConnectedSpace Y := simplyConnectedSpace_punctured hV
  let : MulAction G Y :=
    { smul := fun g x => ⟨ρ g x.1, (ρ g).toLinearEquiv.map_ne_zero_iff.mpr x.2⟩
      one_smul := fun x => Subtype.ext (by change ρ 1 x.1 = x.1; rw [map_one]; rfl)
      mul_smul := fun g h x => Subtype.ext (by
        change ρ (g * h) x.1 = ρ g (ρ h x.1)
        rw [map_mul]; rfl) }
  have : ContinuousConstSMul G Y :=
    ⟨fun g => ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hact : ∀ g : G, (g • ContinuousMap.id Y).Homotopic (ContinuousMap.id Y) := by
    intro g
    obtain ⟨H, h₀, h₁⟩ := exists_punctured_homotopy (ρ g) (hdet htop g)
    exact ⟨{ toFun := H
             continuous_toFun := H.continuous
             map_zero_left := fun x => Subtype.ext (h₀ x)
             map_one_left := fun x => Subtype.ext (h₁ x) }⟩
  let f : (ι → ℝ) → Y := fun p =>
    if h : linMap y p ≠ 0 then ⟨linMap y p, h⟩ else Classical.choice inferInstance
  have hval : ∀ p ∈ Realization (AKS.skel (faceSet K) w), (f p).1 = linMap y p :=
    fun p hp => by simp only [f, dite_eq_left (hne p hp)]
  have hfc : ContinuousOn f (Realization (AKS.skel (faceSet K) w)) := by
    have hInd : Topology.IsInducing (Subtype.val : Y → V) := ⟨rfl⟩
    rw [hInd.continuousOn_iff]
    exact (continuous_linMap y).continuousOn.congr fun p hp => hval p hp
  have hfe : ∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) w), f (AKS.pAct g p) = g • f p := by
    intro g p hp
    apply Subtype.ext
    change (f _).1 = ρ g (f p).1
    rw [hval _ (AKS.pAct_mem_realization_skel hK g hp), hval p hp, linMap_pAct ρ hy]
  obtain ⟨F, hF, hFe⟩ := exists_equivariant_of_skeleton K hfree hact hV hcoh hfc hfe
  exact ⟨fun p => (F p).1, continuous_subtype_val.comp_continuousOn hF, fun p _ => (F p).2,
    fun g p hp => congrArg Subtype.val (hFe g p hp)⟩

end TopComb.TopObstruction
