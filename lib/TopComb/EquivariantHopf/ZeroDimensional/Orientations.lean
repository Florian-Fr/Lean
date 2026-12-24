module

public import TopComb.GCW.HopfTheorem.Conjugation
public import TopComb.EquivariantHopf.SuspendedPairs.SuspensionComplex
public import TopComb.EquivariantHopf.ZeroDimensional.Assumptions

/-!
# Orientations for `n(K) = 0`: conjugate groups, and the two-point space

T. tom Dieck, *Transformation Groups*, p. 126.

* `TopComb.ZeroHopfOrientation.exists_invariant`: for the groups `K` with `n(K) = 0` the
  orientations can be chosen such that `d(f^K) = d(f^L)` for conjugate `K` and `L`.
* `TopComb.TwoPoints.assumptions`: the space with two points and trivial action satisfies the
  assumptions II(4.10) with `n = 0`.
* `TopComb.TwoPoints.exists_not_isGHomotopic`: there are two maps of degree zero of this space to
  itself which are not homotopic.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

section Transport

variable {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U']
  [TopologicalSpace V']

theorem reducedPullback_homeomorph_comp_symm (h : U ≃ₜ U') (v : reducedCohomologyZero U) :
    reducedPullback (h : C(U, U')) (reducedPullback (h.symm : C(U', U)) v) = v :=
  reducedCohomologyZero_ext fun x y ↦ by
    rw [valueDifference_pullback, valueDifference_pullback]
    exact congrArg₂ (fun a b ↦ valueDifference a b v) (h.symm_apply_apply x) (h.symm_apply_apply y)

theorem reducedPullback_homeomorph_symm_comp (h : U ≃ₜ U') (v : reducedCohomologyZero U') :
    reducedPullback (h.symm : C(U', U)) (reducedPullback (h : C(U, U')) v) = v :=
  reducedCohomologyZero_ext fun x y ↦ by
    rw [valueDifference_pullback, valueDifference_pullback]
    exact congrArg₂ (fun a b ↦ valueDifference a b v) (h.apply_symm_apply x) (h.apply_symm_apply y)

/-- The transport of a reduced orientation along a homeomorphism. -/
def ReducedOrientation.congr (o : ReducedOrientation U) (h : U ≃ₜ U') : ReducedOrientation U' :=
  (LinearEquiv.ofBijective (reducedPullback (h : C(U, U')))
    ⟨Function.LeftInverse.injective (reducedPullback_homeomorph_symm_comp h),
      Function.RightInverse.surjective (reducedPullback_homeomorph_comp_symm h)⟩).trans o

/-- Transporting the orientations along homeomorphisms does not change the degree. -/
theorem reducedDegree_congr (oU : ReducedOrientation U) (oV : ReducedOrientation V)
    (hU : U ≃ₜ U') (hV : V ≃ₜ V') (f : C(U, V)) (f' : C(U', V'))
    (h : ∀ u, f' (hU u) = hV (f u)) :
    reducedDegree (oU.congr hU) (oV.congr hV) f' = reducedDegree oU oV f := by
  have h1 : reducedPullback (hV : C(V, V')) (oV.congr hV).generator = oV.generator :=
    oV.injective (((oV.congr hV).apply_symm_apply 1).trans (oV.apply_symm_apply 1).symm)
  have h2 : f'.comp (hU : C(U, U')) = (hV : C(V, V')).comp f := ContinuousMap.ext h
  change oU (reducedPullback (hU : C(U, U')) (reducedPullback f' _)) = _
  rw [← reducedPullback_comp, h2, reducedPullback_comp, h1]
  rfl

end Transport

variable {G : Type} [Group G]

namespace ZeroHopfOrientation

variable {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y] {n : Subgroup G → ℕ}

/-- Orientations of the fixed point sets of `L`, transported to `H = gLg⁻¹`. -/
theorem exists_transport {L H : Subgroup G} (g : G) (h : mapConjSubgroup g L = H)
    (oX : ReducedOrientation (MulAction.fixedPoints L X))
    (oY : ReducedOrientation (MulAction.fixedPoints L Y)) :
    ∃ (oX' : ReducedOrientation (MulAction.fixedPoints H X))
      (oY' : ReducedOrientation (MulAction.fixedPoints H Y)),
      ∀ f : GMap G X Y, reducedDegree oX' oY' (f.fixed H) = reducedDegree oX oY (f.fixed L) := by
  subst h
  exact ⟨oX.congr (conjHomeomorph X g L), oY.congr (conjHomeomorph Y g L), fun f ↦
    reducedDegree_congr _ _ _ _ _ _ fun x ↦ Subtype.ext (f.2 g x)⟩

/-- **Orientations which are constant on conjugacy classes** (tom Dieck, p. 126), for the groups `K`
with `n(K) = 0`. If `X` and `Y` can be oriented and `n(K)` depends only on the conjugacy class of
`K`, there are orientations such that `d(f^K) = d(f^L)` for all `G`-maps `f` and all conjugate `K`
and `L` in `φ(G, X, Y)`. -/
theorem exists_invariant (O : ZeroHopfOrientation G X Y n)
    (hn : ∀ g H, n (mapConjSubgroup g H) = n H) :
    ∃ O' : ZeroHopfOrientation G X Y n, ∀ (g : G) (H : Subgroup G) (hH : H ∈ hopfSupport X Y n)
      (hH' : mapConjSubgroup g H ∈ hopfSupport X Y n) (h0 : n H = 0)
      (h0' : n (mapConjSubgroup g H) = 0) (f : GMap G X Y),
      O'.degree hH' h0' f = O'.degree hH h0 f := by
  let S : Setoid (Subgroup G) :=
    { r := fun H L ↦ ∃ g, mapConjSubgroup g H = L
      iseqv :=
        { refl := fun H ↦ ⟨1, mapConjSubgroup_one H⟩
          symm := by
            rintro H _ ⟨g, rfl⟩
            exact ⟨g⁻¹, mapConjSubgroup_inv_mapConjSubgroup g H⟩
          trans := by
            rintro H _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
            exact ⟨g' * g, mapConjSubgroup_mul g' g H⟩ } }
  let r : Subgroup G → Subgroup G := fun H ↦ (Quotient.mk S H).out
  have hr (H : Subgroup G) : ∃ g, mapConjSubgroup g (r H) = H := Quotient.mk_out (s := S) H
  have hr' (g : G) (H : Subgroup G) : r (mapConjSubgroup g H) = r H :=
    congrArg Quotient.out (Quotient.sound (s := S) ⟨g⁻¹, mapConjSubgroup_inv_mapConjSubgroup g H⟩)
  have hnr (H : Subgroup G) : n (r H) = n H := by
    obtain ⟨g, hg⟩ := hr H
    exact (hn g (r H)).symm.trans (congrArg n hg)
  have hφ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) : r H ∈ hopfSupport X Y n := by
    obtain ⟨g, hg⟩ := hr H
    rw [show r H = mapConjSubgroup g⁻¹ H by
      conv_rhs => rw [← hg]
      exact (mapConjSubgroup_inv_mapConjSubgroup g _).symm]
    exact conj_mem_hopfSupport hn _ hH
  have ht (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) :=
    exists_transport (X := X) (Y := Y) (hr H).choose (hr H).choose_spec
      (O.source (r H) (hφ H hH) ((hnr H).trans h0)) (O.target (r H) (hφ H hH) ((hnr H).trans h0))
  let O' : ZeroHopfOrientation G X Y n :=
    { source := fun H hH h0 ↦ (ht H hH h0).choose
      target := fun H hH h0 ↦ (ht H hH h0).choose_spec.choose }
  have hO (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) (f : GMap G X Y) :
      O'.degree hH h0 f = O.degree (hφ H hH) ((hnr H).trans h0) f :=
    (ht H hH h0).choose_spec.choose_spec f
  have he {L L' : Subgroup G} (h : L = L') (hL : L ∈ hopfSupport X Y n)
      (hL' : L' ∈ hopfSupport X Y n) (h0 : n L = 0) (h0' : n L' = 0) (f : GMap G X Y) :
      O.degree hL h0 f = O.degree hL' h0' f := by
    subst h
    rfl
  refine ⟨O', fun g H hH hH' h0 h0' f ↦ ?_⟩
  rw [hO, hO]
  exact he (hr' g H) _ _ _ _ f

end ZeroHopfOrientation

/-! ### The two-point space -/

namespace TwoPoints

variable [TopologicalSpace G]

variable (G) in
/-- The space `SuspensionPole` with two points and trivial action as a `G`-complex of dimension
zero. -/
def complex : RelGCWComplex.{0, 0} G (univ : Set SuspensionPole) ∅ :=
  (SuspensionPole.complex (G := G)).ofPoint fun _ ↦ rfl

variable (G) in
/-- The point `b` as a constant `G`-map. -/
def const (b : Bool) : GMap G SuspensionPole SuspensionPole :=
  ⟨ContinuousMap.const _ ⟨b⟩, fun _ _ ↦ rfl⟩

/-- The pole `b` in the fixed set of `H`. -/
def pole (H : Subgroup G) (b : Bool) : MulAction.fixedPoints H SuspensionPole :=
  ⟨⟨b⟩, fun _ ↦ rfl⟩

omit [TopologicalSpace G] in
theorem not_joined_pole (H : Subgroup G) : ¬ Joined (pole H false) (pole H true) := fun h ↦
  Bool.noConfusion (congrArg (fun z ↦ SuspensionPole.top (Subtype.val z))
    h.eq_of_totallyDisconnectedSpace)

omit [TopologicalSpace G] in
theorem joined_or (H : Subgroup G) (z : MulAction.fixedPoints H SuspensionPole) :
    Joined z (pole H false) ∨ Joined z (pole H true) := by
  obtain ⟨⟨_ | _⟩, hz⟩ := z
  exacts [.inl (Joined.refl _), .inr (Joined.refl _)]

variable [DiscreteTopology G]

/-- **The two-point space** with trivial action, as source and target, satisfies the assumptions
II(4.10) for `n = 0`. -/
theorem assumptions : ZeroHopfAssumptions (complex G) SuspensionPole fun _ ↦ 0 where
  dim_le _ _ := subset_univ _
  nonempty H _ := ⟨pole H false⟩
  connected _ _ _ hk := absurd hk (Nat.not_lt_zero _)
  cohomology _ _ h := absurd h (lt_irrefl 0)
  homotopy_equiv _ _ _ h := absurd h (Nat.succ_ne_zero _).symm
  behaviour _ _ h := absurd h (lt_irrefl 0)
  cohomology_zero H _ _ := ⟨differenceOrientation (not_joined_pole H) (joined_or H)⟩
  components H _ _ :=
    (card_zerothHomotopy_eq_two_iff _).2 ⟨_, _, not_joined_pole H, joined_or H⟩
  behaviour_zero _ _ _ := ⟨.refl _ _, fun _ _ ↦ rfl⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The group `G` belongs to `φ(G, X, Y)` for the two-point space. -/
theorem top_mem_hopfSupport :
    (⊤ : Subgroup G) ∈ hopfSupport SuspensionPole SuspensionPole fun _ ↦ 0 := by
  refine ⟨⟨⟨false⟩, eq_top_iff.2 fun _ _ ↦ rfl⟩, pole _ false, ?_⟩
  rw [(HomotopyGroup.pi0EquivZerothHomotopy).nontrivial_congr]
  exact ⟨.mk (pole _ false), .mk (pole _ true), fun h ↦ not_joined_pole _ (Quotient.exact h)⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **Maps of degree zero which are not homotopic.** For the two-point space the constant maps with
different values have the degree `d(f^K) = 0` for all `K` in `φ(G, X, Y)`, and they are not
`G`-homotopic. -/
theorem exists_not_isGHomotopic : ∃ f₀ f₁ : GMap G SuspensionPole SuspensionPole,
    (∀ (O : ZeroHopfOrientation G SuspensionPole SuspensionPole fun _ ↦ 0) (H : Subgroup G)
      (hH : H ∈ hopfSupport SuspensionPole SuspensionPole fun _ ↦ 0),
      O.degree hH rfl f₀ = 0 ∧ O.degree hH rfl f₁ = 0) ∧ ¬ IsGHomotopic G f₀.1 f₁.1 :=
  ⟨const G false, const G true, fun _ _ _ ↦
    ⟨(reducedDegree_eq_zero_iff _ _ _).2 fun _ _ ↦ Joined.refl _,
      (reducedDegree_eq_zero_iff _ _ _).2 fun _ _ ↦ Joined.refl _⟩,
    fun h ↦ not_joined_pole ⊤ (joined_fixed_of_isGHomotopic h ⊤ (pole ⊤ false))⟩

end TwoPoints

end TopComb
