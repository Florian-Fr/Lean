module

public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.LocallySmoothRestrict

/-!
# Connected fixed point sets of finite groups

T. tom Dieck, *Transformation Groups*, Exercise I.(3.25).20 (i): if a finite group `G` acts smoothly
on a manifold `M`, and the fixed point set `M^H` of a subgroup `H` is nonempty and connected, then
`M^H` is the fixed point set of an isotropy group.

* `TopComb.fixedPoints_subset_of_eventually`: for a locally smooth action of a finite group and a
  connected set `X^H`, if `X^H ⊆ X^K` holds near one point of `X^H`, then it holds everywhere.
* `TopComb.IsLocallySmooth.exists_fixedPoints_stabilizer_eq`: the statement of the exercise for
  locally smooth actions; `TopComb.exists_fixedPoints_stabilizer_eq_of_contMDiffConstSMul` for
  smooth actions.
-/

@[expose] public section

open Set Topology MulAction Manifold
open scoped ContDiff Manifold

namespace TopComb

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X] [T2Space X] [MulAction G X]

section LocallySmooth

variable [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X]

/-- Let a finite group act locally smoothly on `X`, and let `y ∈ X^H` be a limit of points of `X^H`
near which `X^H` is contained in `X^K`. Then `X^H` is contained in `X^K` near `y`: in a linear chart
at `y` the two sets are linear subspaces. -/
theorem eventually_fixedPoints_of_mem_closure (hX : IsLocallySmooth G X) {H K : Subgroup G} {y : X}
    (hy : y ∈ closure {z | z ∈ fixedPoints H X ∧ ∀ᶠ w in 𝓝 z, w ∈ fixedPoints H X →
      w ∈ fixedPoints K X}) :
    ∀ᶠ w in 𝓝 y, w ∈ fixedPoints H X → w ∈ fixedPoints K X := by
  have hcl : ∀ L : Subgroup G, IsClosed (fixedPoints L X) := fun L => by
    simp only [fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul (g : G)) continuous_id
  have hyH : y ∈ fixedPoints H X := closure_minimal (fun _ hz => And.left hz) (hcl H) hy
  have hyK : y ∈ fixedPoints K X :=
    closure_minimal (fun _ hz => (And.right hz).self_of_nhds hz.1) (hcl K) hy
  have hH : ∀ h ∈ H, h ∈ stabilizer G y := fun h hh => hyH ⟨h, hh⟩
  have hK : ∀ k ∈ K, k ∈ stabilizer G y := fun k hk => hyK ⟨k, hk⟩
  have hL : IsLocallySmooth (stabilizer G y) X :=
    hX.subgroup isFiniteDimRealLieGroup_of_finite _ (isClosed_discrete _)
  obtain ⟨U, m, ρ, f, hU, -, hf, ⟨hyU, -⟩, -⟩ := hL.exists_fixedPoints_chart (x := y) fun g => g.2
  have hfix : ∀ (g : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)),
      (g : G) • (f.symm v : X) = f.symm v ↔ orthogonalOp ρ g v = v := fun g v => by
    rw [← (f.symm.injective.eq_iff : _ ↔ orthogonalOp ρ g v = v), Subtype.ext_iff, hf]
    rfl
  obtain ⟨z, hzU, hzH, hz⟩ := mem_closure_iff.1 hy U hU hyU
  have hv : f.symm (f ⟨z, hzU⟩) = ⟨z, hzU⟩ := f.symm_apply_apply _
  generalize f ⟨z, hzU⟩ = v at hv
  have hz' : (f.symm v : X) = z := congrArg Subtype.val hv
  have hvH : ∀ (h : G) (hh : h ∈ H), orthogonalOp ρ ⟨h, hH h hh⟩ v = v := fun h hh =>
    (hfix ⟨h, hH h hh⟩ v).1 (by rw [hz']; exact hzH ⟨h, hh⟩)
  have hvK : ∀ (k : G) (hk : k ∈ K), orthogonalOp ρ ⟨k, hK k hk⟩ v = v := fun k hk =>
    (hfix ⟨k, hK k hk⟩ v).1 (by rw [hz']; exact hz.self_of_nhds hzH ⟨k, hk⟩)
  have key : ∀ u : EuclideanSpace ℝ (Fin m),
      (∀ (h : G) (hh : h ∈ H), orthogonalOp ρ ⟨h, hH h hh⟩ u = u) →
        ∀ (k : G) (hk : k ∈ K), orthogonalOp ρ ⟨k, hK k hk⟩ u = u := fun u hu k hk => by
    have hc : Continuous fun t : ℝ => (f.symm (v + t • u) : X) :=
      continuous_subtype_val.comp (f.symm.continuous.comp (by fun_prop))
    have h0 : Filter.Tendsto (fun t : ℝ => (f.symm (v + t • u) : X)) (𝓝[≠] 0) (𝓝 z) := by
      have h := hc.tendsto 0
      rw [zero_smul, add_zero, hz'] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h0.eventually hz).and self_mem_nhdsWithin).exists
    have h1 := (hfix ⟨k, hK k hk⟩ (v + t • u)).1 (ht (fun h => (hfix ⟨h, hH h h.2⟩ _).2 (by
      rw [map_add, map_smul, hvH h h.2, hu h h.2])) ⟨k, hk⟩)
    rw [map_add, map_smul, hvK k hk, add_right_inj] at h1
    exact smul_right_injective _ ht0 h1
  filter_upwards [hU.mem_nhds hyU] with w hwU hwH k
  have hw : (f.symm (f ⟨w, hwU⟩) : X) = w := congrArg Subtype.val (f.symm_apply_apply ⟨w, hwU⟩)
  have h2 := (hfix ⟨k, hK k k.2⟩ (f ⟨w, hwU⟩)).2 (key _ (fun h hh =>
    (hfix ⟨h, hH h hh⟩ _).1 (by rw [hw]; exact hwH ⟨h, hh⟩)) k k.2)
  rw [hw] at h2
  exact h2

/-- Let a finite group act locally smoothly on `X`, and let `X^H` be connected. If `X^H ⊆ X^K` holds
in a neighbourhood of one point of `X^H`, then `X^H ⊆ X^K`. -/
theorem fixedPoints_subset_of_eventually (hX : IsLocallySmooth G X) {H K : Subgroup G}
    (hH : IsPreconnected (fixedPoints H X)) {x : X} (hx : x ∈ fixedPoints H X)
    (h : ∀ᶠ w in 𝓝 x, w ∈ fixedPoints H X → w ∈ fixedPoints K X) :
    fixedPoints H X ⊆ fixedPoints K X := by
  have : PreconnectedSpace (fixedPoints H X) := isPreconnected_iff_preconnectedSpace.1 hH
  let A : Set (fixedPoints H X) := {z | ∀ᶠ w in 𝓝 (z : X), w ∈ fixedPoints H X →
    w ∈ fixedPoints K X}
  have hA : IsClopen A := by
    constructor
    · refine isClosed_of_closure_subset fun y hy => eventually_fixedPoints_of_mem_closure hX
        (closure_mono (s := Subtype.val '' A) ?_ (closure_subtype.1 hy))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · exact isOpen_setOfPred_eventually_nhds.preimage continuous_subtype_val
  intro z hz
  have h1 : (⟨z, hz⟩ : fixedPoints H X) ∈ A := by
    rw [hA.eq_univ ⟨⟨x, hx⟩, h⟩]
    trivial
  exact Filter.Eventually.self_of_nhds h1 hz

/-- **A connected fixed point set is the fixed point set of an isotropy group** (tom Dieck,
*Transformation Groups*, Exercise I.(3.25).20 (i)), for locally smooth actions of finite groups. -/
theorem IsLocallySmooth.exists_fixedPoints_stabilizer_eq (hX : IsLocallySmooth G X)
    (H : Subgroup G) (hH : IsConnected (fixedPoints H X)) :
    ∃ x ∈ fixedPoints H X, fixedPoints H X = fixedPoints (stabilizer G x) X := by
  -- Take a point `x` of `X^H` with an isotropy group of the smallest order.
  let N : fixedPoints H X → ℕ := fun x => Nat.card (stabilizer G (x : X))
  have : Nonempty (fixedPoints H X) := hH.nonempty.to_subtype
  let x := Function.argmin N
  refine ⟨x, x.2, Subset.antisymm (fixedPoints_subset_of_eventually hX hH.isPreconnected x.2 ?_)
    fun z hz h => hz ⟨h, x.2 h⟩⟩
  have h1 : ∀ᶠ w in 𝓝 (x : X), ∀ g : G, g ∉ stabilizer G (x : X) → g • w ≠ w := by
    refine Filter.eventually_all.2 fun g => ?_
    by_cases hg : g ∈ stabilizer G (x : X)
    · exact .of_forall fun _ h => absurd hg h
    · have h : {w : X | g • w ≠ w} ∈ 𝓝 (x : X) :=
        (isOpen_ne_fun (continuous_const_smul g) continuous_id).mem_nhds hg
      exact Filter.mem_of_superset h fun w hw _ => hw
  filter_upwards [h1] with w hw hwH g
  have hle : stabilizer G w ≤ stabilizer G (x : X) := fun g hg => by
    by_contra h
    exact hw g h hg
  have heq : stabilizer G w = stabilizer G (x : X) :=
    Subgroup.eq_of_le_of_card_ge hle (Function.argmin_le N ⟨w, hwH⟩)
  exact heq.ge g.2

end LocallySmooth

/-- **A connected fixed point set is the fixed point set of an isotropy group** (tom Dieck,
*Transformation Groups*, Exercise I.(3.25).20 (i)). Let the finite group `G` act by diffeomorphisms
on a manifold, and let the fixed point set of the subgroup `H` be connected and nonempty. Then it is
the fixed point set of the isotropy group of one of its points. -/
theorem exists_fixedPoints_stabilizer_eq_of_contMDiffConstSMul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {HM : Type*} [TopologicalSpace HM]
    (I : ModelWithCorners ℝ E HM) [I.Boundaryless] [ChartedSpace HM X] [IsManifold I ∞ X]
    [SecondCountableTopology X] [ContMDiffConstSMul I ∞ G X] (H : Subgroup G)
    (hH : IsConnected (fixedPoints H X)) :
    ∃ x ∈ fixedPoints H X, fixedPoints H X = fixedPoints (stabilizer G x) X := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology _
  have : LieGroup (𝓡 0) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have : ContMDiffSMul (𝓡 0) I ∞ G X := ⟨fun p => by
    refine (((contMDiff_const_smul (I := I) (n := ∞) p.1).comp
      contMDiff_snd) p).congr_of_eventuallyEq
      ?_
    have h : ∀ᶠ q : G × X in 𝓝 p, q.1 = p.1 :=
      continuous_fst.continuousAt.eventually (mem_nhds_discrete.2 rfl : {p.1} ∈ 𝓝 p.1)
    exact h.mono fun q hq => by simp [hq]⟩
  have : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := 𝓡 0) (I' := I) ∞
  exact (isLocallySmooth_of_contMDiffSMul (𝓡 0) I G X).exists_fixedPoints_stabilizer_eq H hH

end TopComb
