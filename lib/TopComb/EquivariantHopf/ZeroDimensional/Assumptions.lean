module

public import TopComb.EquivariantHopf.CircleTargets.Classification
public import TauCeti.Topology.CWComplex.Classical.Zero
public import TopComb.AdditiveInvariant.GComplex.ProductComplex
public import TopComb.EquivariantHopf.ZeroDimensional.ReducedCohomology

/-!
# The equivariant Hopf theorem for groups `K` with `n(K) = 0`

T. tom Dieck, *Transformation Groups*, (4.10) and (4.11), pp. 125–127, for a finite group `G`. The
structure `TopComb.HopfAssumptions` has no conditions on the groups `K ∈ φ(G, X, Y)` with
`n(K) = 0` besides `dim X^K ≤ 0` and `Y^K ≠ ∅`. Here the remaining conditions of (4.10) are added:
`H̃⁰(X^K; ℤ) ≅ ℤ`, the space `Y^K` has two path components, and `H̃⁰(Y^K; ℤ)` and `H̃⁰(X^K; ℤ)` are
isomorphic `WK`-modules.

* `TopComb.ZeroHopfAssumptions`: all conditions of (4.10).
* `TopComb.ZeroHopfAssumptions.exists_eq_or_eq`: `X^K` is discrete with two points.
* `TopComb.ZeroHopfAssumptions.card_normalizerQuotient_le`: `|WK| ≤ 2`.
* `TopComb.ZeroHopfAssumptions.smul_ne`, `TopComb.ZeroHopfAssumptions.not_joined_smul`: if
  `w ∈ WK` is not `1`, it interchanges the points of `X^K` and the path components of `Y^K`.
* `TopComb.ZeroHopfOrientation.degree`: the degree `d(f^K)` for `n(K) = 0`.
* `TopComb.ZeroHopfAssumptions.degree_modEq`: `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|` for all `f₀`, `f₁`.
* `TopComb.ZeroHopfAssumptions.exists_degree_eq`: if `X^{>K} = ∅`, the integers `-1`, `0` and `1`
  which are congruent to `d(f^K)` modulo `|WK|` are degrees of `G`-maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X]
  [ContinuousSMul G Y]

/-- **The assumptions II(4.10), including the groups with `n(K) = 0`**, for a `G`-complex `X`, a
`G`-space `Y` and the integers `n(K)`. For a group `K` in `φ(G, X, Y)` with `n(K) = 0` we assume
that `H̃⁰(X^K; ℤ) ≅ ℤ`, that `π₀(Y^K)` has two elements and that `H̃⁰(Y^K; ℤ)` and `H̃⁰(X^K; ℤ)` are
isomorphic `WK`-modules. -/
structure ZeroHopfAssumptions (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (Y : Type)
    [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y] (n : Subgroup G → ℕ) : Prop
    extends HopfAssumptions K Y n where
  cohomology_zero : ∀ H ∈ hopfSupport X Y n, n H = 0 →
    Nonempty (ReducedOrientation (MulAction.fixedPoints H X))
  components : ∀ H ∈ hopfSupport X Y n, n H = 0 →
    Nat.card (ZerothHomotopy (MulAction.fixedPoints H Y)) = 2
  behaviour_zero : ∀ H ∈ hopfSupport X Y n, n H = 0 →
    ∃ φ : reducedCohomologyZero (MulAction.fixedPoints H Y) ≃ₗ[ℤ]
      reducedCohomologyZero (MulAction.fixedPoints H X),
    ∀ (w : NormalizerQuotient H) v,
      φ (reducedPullback (translation (MulAction.fixedPoints H Y) w) v) =
        reducedPullback (translation (MulAction.fixedPoints H X) w) (φ v)

/-- **Orientations for `n(K) = 0`** (tom Dieck, p. 126): generators `z(K, X)` of `H̃⁰(X^K; ℤ)` and
`z(K, Y)` of `H̃⁰(Y^K; ℤ)` for all `K` in `φ(G, X, Y)` with `n(K) = 0`. -/
structure ZeroHopfOrientation (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y]
    [TopologicalSpace X] [TopologicalSpace Y] (n : Subgroup G → ℕ) where
  /-- The generator `z(K, X)`. -/
  source : ∀ H ∈ hopfSupport X Y n, n H = 0 → ReducedOrientation (MulAction.fixedPoints H X)
  /-- The generator `z(K, Y)`. -/
  target : ∀ H ∈ hopfSupport X Y n, n H = 0 → ReducedOrientation (MulAction.fixedPoints H Y)

variable {n : Subgroup G → ℕ} {H : Subgroup G}

namespace ZeroHopfOrientation

/-- The degree `d(f^K)` of a `G`-map `f`, for `K` in `φ(G, X, Y)` with `n(K) = 0`. -/
def degree (O : ZeroHopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0)
    (f : GMap G X Y) : ℤ :=
  reducedDegree (O.source H hH h0) (O.target H hH h0) (f.fixed H)

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- `(f^K)^* z(K, Y) = d(f^K) z(K, X)`. -/
theorem degree_spec (O : ZeroHopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0)
    (f : GMap G X Y) :
    reducedPullback (f.fixed H) (O.target H hH h0).generator =
      O.degree hH h0 f • (O.source H hH h0).generator :=
  reducedDegree_spec _ _ _

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- The degree `d(f^K)` for `n(K) = 0` is `-1`, `0` or `1`. -/
theorem degree_mem (O : ZeroHopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0)
    (f : GMap G X Y) : O.degree hH h0 f = -1 ∨ O.degree hH h0 f = 0 ∨ O.degree hH h0 f = 1 :=
  reducedDegree_mem _ _ _

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- A `G`-homotopy gives paths between the values on the fixed sets. -/
theorem _root_.TopComb.joined_fixed_of_isGHomotopic {f₀ f₁ : GMap G X Y}
    (h : IsGHomotopic G f₀.1 f₁.1) (H : Subgroup G) (x : MulAction.fixedPoints H X) :
    Joined (f₀.fixed H x) (f₁.fixed H x) := by
  obtain ⟨F, hG, hF0, hF1⟩ := h
  exact ⟨{
    toFun := fun t ↦ ⟨F (t, x), fun l ↦
      (hG l t x).symm.trans (congrArg (fun x ↦ F (t, x)) (x.2 l))⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (hF0 x)
    target' := Subtype.ext (hF1 x) }⟩

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- `G`-homotopic maps have the same degrees. -/
theorem degree_eq_of_isGHomotopic (O : ZeroHopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) {f₀ f₁ : GMap G X Y}
    (h : IsGHomotopic G f₀.1 f₁.1) : O.degree hH h0 f₀ = O.degree hH h0 f₁ :=
  reducedDegree_eq_of_joined _ _ (joined_fixed_of_isGHomotopic h H)

end ZeroHopfOrientation

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅}

/-- The subspace of `X` of the points in cells of dimension zero is discrete. -/
theorem discreteTopology_of_subset_skeletonLT_one [T2Space X] {S : Set X}
    (hS : S ⊆ K.skeletonLT 1) : DiscreteTopology S := by
  have hs := K.coe_skeletonLT_toRelCWComplex 1
  let _ := K.toCWComplex
  have h1 : DiscreteTopology (↑(RelCWComplex.skeletonLT (univ : Set X) ((1 : ℕ) : ℕ∞))) :=
    inferInstance
  exact DiscreteTopology.of_subset h1 (hS.trans hs.ge)

theorem HopfAssumptions.discreteTopology [T2Space X] (A : HopfAssumptions K Y n)
    (hH : H ∈ isotropyTypes G X) (h0 : n H = 0) : DiscreteTopology (MulAction.fixedPoints H X) :=
  discreteTopology_of_subset_skeletonLT_one (K := K) (by simpa [h0] using A.dim_le H hH)

namespace ZeroHopfAssumptions

variable (A : ZeroHopfAssumptions K Y n)

include A

/-- The assumption (4.10)(iii) on `Y` gives `H̃⁰(Y^K; ℤ) ≅ ℤ`, for `n(K) = 0`. -/
theorem nonempty_target_zero (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) :
    Nonempty (ReducedOrientation (MulAction.fixedPoints H Y)) :=
  (nonempty_reducedOrientation_iff _).2 (A.components H hH h0)

theorem nonempty_zeroHopfOrientation : Nonempty (ZeroHopfOrientation G X Y n) :=
  ⟨⟨fun H hH h0 ↦ (A.cohomology_zero H hH h0).some,
    fun _ hH h0 ↦ (A.nonempty_target_zero hH h0).some⟩⟩

variable [T2Space X]

/-- **For `n(K) = 0` the space `X^K` is discrete with two points.** -/
theorem exists_eq_or_eq (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) :
    ∃ x y : MulAction.fixedPoints H X, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  have := A.discreteTopology hH.1 h0
  obtain ⟨o⟩ := A.cohomology_zero H hH h0
  obtain ⟨x, y, h, hz⟩ := o.exists_points
  exact ⟨x, y, fun e ↦ h (e ▸ Joined.refl x),
    fun z ↦ (hz z).imp Joined.eq_of_totallyDisconnectedSpace Joined.eq_of_totallyDisconnectedSpace⟩

/-- For `n(K) = 0` the space `X^K` has two points. -/
theorem card_fixedPoints (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) :
    Nat.card (MulAction.fixedPoints H X) = 2 := by
  obtain ⟨x, y, hxy, h⟩ := A.exists_eq_or_eq hH h0
  exact Nat.card_eq_two_iff.2 ⟨x, y, hxy, eq_univ_of_forall h⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul G X] [ContinuousSMul G Y] [T2Space X] A in
/-- A point `x` with isotropy group `K` is not fixed by the elements `w ≠ 1` of `WK`. -/
theorem _root_.TopComb.smul_ne_of_stabilizer_eq {x : MulAction.fixedPoints H X}
    (hx : MulAction.stabilizer G (x : X) = H) {w : NormalizerQuotient H} (hw : w ≠ 1) :
    w • x ≠ x := by
  intro h
  induction w using QuotientGroup.induction_on with | H g =>
  refine hw ((QuotientGroup.eq_one_iff g).2 ?_)
  exact hx.le (show (g : G) • (x : X) = x from congrArg Subtype.val h)

/-- If `n(K) = 0`, an element `w ≠ 1` of `WK` **interchanges the two points** of `X^K`. -/
theorem smul_ne (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) {w : NormalizerQuotient H}
    (hw : w ≠ 1) (x : MulAction.fixedPoints H X) : w • x ≠ x := by
  obtain ⟨a, b, hab, h⟩ := A.exists_eq_or_eq hH h0
  obtain ⟨x₀, hx₀⟩ := hH.1
  have h1 := smul_ne_of_stabilizer_eq (x := ⟨x₀, fun g ↦ hx₀.ge g.2⟩) hx₀ hw
  intro hx
  have h2 : ∀ z : MulAction.fixedPoints H X, z = x := by
    intro z
    by_contra hz
    -- otherwise `w` fixes `x` and hence the second point
    have h3 : w • z = z := by
      have h4 : w • z ≠ x := fun e ↦ hz (smul_left_cancel w (e.trans hx.symm))
      rcases h x with rfl | rfl <;> rcases h z with rfl | rfl <;> rcases h (w • z) with e | e <;>
        first | exact e | exact absurd e h4 | exact absurd rfl hz
    rcases h x with rfl | rfl <;> rcases h z with rfl | rfl <;>
      rcases h ⟨x₀, fun g ↦ hx₀.ge g.2⟩ with e | e <;> rw [e] at h1 <;>
        first | exact h1 h3 | exact h1 hx | exact absurd rfl hz
  exact hab ((h2 a).trans (h2 b).symm)

/-- **For `n(K) = 0` the group `WK` has at most two elements.** -/
theorem card_normalizerQuotient_le (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) :
    Nat.card (NormalizerQuotient H) ≤ 2 := by
  obtain ⟨x₀, hx₀⟩ := hH.1
  have hc := A.card_fixedPoints hH h0
  have := Nat.finite_of_card_ne_zero (α := MulAction.fixedPoints H X) (by omega)
  rw [← hc]
  refine Nat.card_le_card_of_injective
    (fun w : NormalizerQuotient H ↦ w • (⟨x₀, fun g ↦ hx₀.ge g.2⟩ : MulAction.fixedPoints H X))
    fun v w h ↦ ?_
  by_contra hvw
  refine smul_ne_of_stabilizer_eq (x := ⟨x₀, fun g ↦ hx₀.ge g.2⟩) hx₀ (w := w⁻¹ * v)
    (fun e ↦ hvw (inv_mul_eq_one.1 e).symm) ?_
  rw [mul_smul, inv_smul_eq_iff]
  exact h

/-- If `n(K) = 0`, an element `w ≠ 1` of `WK` acts on `H̃⁰(X^K; ℤ)` and `H̃⁰(Y^K; ℤ)` by `-1`, and
it **interchanges the two path components** of `Y^K`. -/
theorem not_joined_smul (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) {w : NormalizerQuotient H}
    (hw : w ≠ 1) (y : MulAction.fixedPoints H Y) : ¬ Joined (w • y) y := by
  have hd := A.discreteTopology hH.1 h0
  obtain ⟨oX⟩ := A.cohomology_zero H hH h0
  obtain ⟨oY⟩ := A.nonempty_target_zero hH h0
  obtain ⟨φ, hφ⟩ := A.behaviour_zero H hH h0
  have hφ' := reducedDegree_eq_of_commute oX oY φ (hφ w)
  -- the degree of `w` on `X^K` is `-1`
  obtain ⟨a, b, hab, h⟩ := A.exists_eq_or_eq hH h0
  have ha : w • a = b := (h _).resolve_left (A.smul_ne hH h0 hw a)
  have hb : w • b = a := (h _).resolve_right (A.smul_ne hH h0 hw b)
  have hX := reducedDegree_mul oX oX (translation (MulAction.fixedPoints H X) w) a b
  rw [show translation (MulAction.fixedPoints H X) w a = b from ha,
    show translation (MulAction.fixedPoints H X) w b = a from hb, valueDifference_swap a b] at hX
  have hj : ¬ Joined a b := fun e ↦ hab e.eq_of_totallyDisconnectedSpace
  have hX' : reducedDegree oX oX (translation (MulAction.fixedPoints H X) w) = -1 := by
    rcases oX.valueDifference_generator hj with e | e <;> rw [e] at hX <;> linarith
  rw [hX'] at hφ'
  intro hy
  obtain ⟨z, hz⟩ : ∃ z, ¬ Joined y z := by
    obtain ⟨p, q, hpq, -⟩ := oY.exists_points
    by_contra! hc
    exact hpq ((hc p).symm.trans (hc q))
  have hY := reducedDegree_mul oY oY (translation (MulAction.fixedPoints H Y) w) y z
  rw [hφ'] at hY
  have hne := fun e ↦ hz (oY.valueDifference_generator_eq_zero_iff (x := y) (y := z).1 e)
  have e1 : valueDifference (translation (MulAction.fixedPoints H Y) w y)
      (translation (MulAction.fixedPoints H Y) w z) oY.generator =
      valueDifference z y oY.generator := by
    rw [← hY, valueDifference_swap y z]
    ring
  have e2 : ¬ Joined z y := fun e ↦ hz e.symm
  exact hz ((oY.joined_of_valueDifference_eq e2 e1.symm).1.trans hy).symm

/-- If `n(K) = 0` and `WK` has an element `w ≠ 1`, then `d(f^K)` is `1` or `-1`. -/
theorem degree_eq_one_or (O : ZeroHopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : n H = 0) {w : NormalizerQuotient H} (hw : w ≠ 1) (f : GMap G X Y) :
    O.degree hH h0 f = 1 ∨ O.degree hH h0 f = -1 := by
  have h1 : O.degree hH h0 f ≠ 0 := by
    intro h
    obtain ⟨x, -⟩ := A.exists_eq_or_eq hH h0
    have h2 := (reducedDegree_eq_zero_iff _ _ _).1 h (w • x) x
    rw [show f.fixed H (w • x) = w • f.fixed H x from fixedPointsMap_smul f.1 f.2 H w x] at h2
    exact A.not_joined_smul hH h0 hw _ h2
  rcases O.degree_mem hH h0 f with h | h | h
  exacts [.inr h, absurd h h1, .inl h]

/-- **II(4.11)(iii) for `n(K) = 0`**: the degrees `d(f^K)` of all `G`-maps `f` are congruent modulo
`|WK|`. There is no condition on the restrictions to `X^{>K}`. -/
theorem degree_modEq [Finite G] (O : ZeroHopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : n H = 0) (f₀ f₁ : GMap G X Y) :
    O.degree hH h0 f₀ ≡ O.degree hH h0 f₁ [ZMOD Nat.card (NormalizerQuotient H)] := by
  rcases subsingleton_or_nontrivial (NormalizerQuotient H) with hs | hs
  · rw [Nat.card_unique, Nat.cast_one]
    exact Int.modEq_one
  · obtain ⟨w, hw⟩ := exists_ne (1 : NormalizerQuotient H)
    have h2 : Nat.card (NormalizerQuotient H) = 2 :=
      le_antisymm (A.card_normalizerQuotient_le hH h0) Finite.one_lt_card
    rw [h2]
    rcases A.degree_eq_one_or O hH h0 hw f₀ with e | e <;>
      rcases A.degree_eq_one_or O hH h0 hw f₁ with e' | e' <;> rw [e, e'] <;> decide

omit A in
/-- A `WK`-map `X^K → Y^K` extends to a `G`-map `X → Y`, if `X^{>K} = ∅`. -/
theorem _root_.TopComb.HopfAssumptions.exists_fixed_eq [Finite G] (A : HopfAssumptions K Y n)
    (hdim : fixedAbove H X = ∅)
    (g : C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y))
    (hg : ∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) :
    ∃ h : GMap G X Y, h.fixed H = g := by
  obtain ⟨⟨f⟩⟩ := A.nonempty_gHomotopySet
  have h𝔉 := isClosedFamily_aboveFamily (H := H)
  have hH' : ∀ L, H < L → L ∈ aboveFamily H := fun _ ↦ mem_aboveFamily_of_lt
  have he := isotropyIn_inter_fixedPoints (X := X) (notMem_aboveFamily (H := H)) hH'
  obtain ⟨F, hFc, hFG, -, hFg⟩ := exists_glue_fixedPoints (T := Unit) h𝔉 hH'
    (K.isSubcomplex_of_isClosedFamily h𝔉).isClosed (isClosed_fixedPoints_of_subgroup H)
    (fun p ↦ f.1 p.2) (by fun_prop) (fun g _ x _ ↦ f.2 g x) (g.comp ContinuousMap.snd)
    (fun w _ x ↦ hg w x) fun _ x hx ↦ ((he.trans hdim).le ⟨hx, x.2⟩).elim
  obtain ⟨h, hh⟩ := A.exists_extension (h𝔉.addClass hH') (fun x ↦ F ((), x))
    (hFc.comp (by fun_prop) fun x hx ↦ ⟨mem_univ _, hx⟩) fun g x hx ↦ hFG g () x hx
  refine ⟨h, ContinuousMap.ext fun x ↦ Subtype.ext ?_⟩
  refine (hh x ((mem_isotropyIn_addClass_iff h𝔉 hH' _).2 (.inr ⟨1, ?_⟩))).trans (hFg () x)
  rw [inv_one, one_smul]
  exact x.2

/-- **II(4.11)(ii) for `n(K) = 0`.** Let `dim X^{>K} < 0`, that is, `X^{>K} = ∅`. If `d` is `-1`,
`0` or `1` and `d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map `h` with `d(h^K) = d`. -/
theorem exists_degree_eq [Finite G] (O : ZeroHopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : n H = 0) (hdim : fixedAbove H X = ∅) (f : GMap G X Y) {d : ℤ}
    (hd1 : d = -1 ∨ d = 0 ∨ d = 1)
    (hd : d ≡ O.degree hH h0 f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH h0 h = d := by
  classical
  have hD := A.discreteTopology hH.1 h0
  obtain ⟨a, b, hab, h⟩ := A.exists_eq_or_eq hH h0
  have hj : ¬ Joined a b := fun e ↦ hab e.eq_of_totallyDisconnectedSpace
  rcases subsingleton_or_nontrivial (NormalizerQuotient H) with hs | hs
  · -- every map `X^K → Y^K` is a `WK`-map
    obtain ⟨p, q, hpq, -⟩ := (O.target H hH h0).exists_points
    have hex (u v : MulAction.fixedPoints H Y) : ∃ h : GMap G X Y,
        O.degree hH h0 h * valueDifference a b (O.source H hH h0).generator =
          valueDifference u v (O.target H hH h0).generator := by
      obtain ⟨h, hh⟩ := A.exists_fixed_eq hdim
        ⟨fun x ↦ if x = a then u else v, continuous_of_discreteTopology⟩ fun w x ↦ by
          rw [Subsingleton.elim w 1, one_smul, one_smul]
      refine ⟨h, (reducedDegree_mul _ _ _ a b).trans ?_⟩
      rw [hh]
      change valueDifference (if a = a then u else v) (if b = a then u else v) _ = _
      rw [ite_eq_left rfl, ite_eq_right hab.symm]
    obtain ⟨h₀, e₀⟩ := hex p p
    obtain ⟨h₁, e₁⟩ := hex p q
    obtain ⟨h₂, e₂⟩ := hex q p
    rw [valueDifference_self] at e₀
    rw [valueDifference_swap p q] at e₂
    rcases (O.source H hH h0).valueDifference_generator hj with s | s <;>
      rcases (O.target H hH h0).valueDifference_generator hpq with t | t <;>
      rw [s] at e₀ e₁ e₂ <;> rw [t] at e₁ e₂ <;> rcases hd1 with rfl | rfl | rfl <;>
      first
        | exact ⟨h₀, by linarith⟩
        | exact ⟨h₁, by linarith⟩
        | exact ⟨h₂, by linarith⟩
  · obtain ⟨w, hw⟩ := exists_ne (1 : NormalizerQuotient H)
    have h2 : Nat.card (NormalizerQuotient H) = 2 :=
      le_antisymm (A.card_normalizerQuotient_le hH h0) Finite.one_lt_card
    have hw2 (v : NormalizerQuotient H) : v = 1 ∨ v = w := or_iff_not_imp_left.2 fun hv ↦
      ((Nat.card_eq_two_iff' 1).1 h2).unique hv hw
    have hf := A.degree_eq_one_or O hH h0 hw f
    by_cases hdf : O.degree hH h0 f = d
    · exact ⟨f, hdf⟩
    -- otherwise `d = -d(f^K)`, the degree of `f^K` composed with `w`
    have hneg : d = -O.degree hH h0 f := by
      rw [h2] at hd
      rcases hf with e | e <;> rw [e] at hd hdf ⊢ <;> rcases hd1 with rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl hdf | exact absurd hd (by decide)
    obtain ⟨g, hg⟩ := A.exists_fixed_eq hdim
      ((f.fixed H).comp (translation (MulAction.fixedPoints H X) w)) fun v x ↦ by
        change f.fixed H (w • v • x) = v • f.fixed H (w • x)
        rw [← show f.fixed H (v • w • x) = v • f.fixed H (w • x) from
          fixedPointsMap_smul f.1 f.2 H v _]
        rcases hw2 v with rfl | rfl
        · rw [one_smul, one_smul]
        · rfl
    refine ⟨g, hneg.symm ▸ ?_⟩
    have ha : w • a = b := (h _).resolve_left (A.smul_ne hH h0 hw a)
    have hb : w • b = a := (h _).resolve_right (A.smul_ne hH h0 hw b)
    have e1 := reducedDegree_mul (O.source H hH h0) (O.target H hH h0) (g.fixed H) a b
    have e2 := reducedDegree_mul (O.source H hH h0) (O.target H hH h0) (f.fixed H) b a
    rw [hg] at e1
    change _ = valueDifference (f.fixed H (w • a)) (f.fixed H (w • b)) _ at e1
    rw [ha, hb, ← e2, valueDifference_swap a b, ← hg] at e1
    change O.degree hH h0 g * _ = O.degree hH h0 f * _ at e1
    rcases (O.source H hH h0).valueDifference_generator hj with s | s <;> rw [s] at e1 <;> linarith

end ZeroHopfAssumptions

end TopComb
