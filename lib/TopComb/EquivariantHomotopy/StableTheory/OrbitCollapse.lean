module

public import TopComb.EquivariantHomotopy.StableTheory.Transfer

/-!
# The collapse of a representation sphere onto a ball about a point of an orbit

Let `V` be a real representation of a finite group `G` with invariant norm, `v₀ ∈ V` a point with
isotropy group `H`, `‖v₀‖ ≤ 1`, and let `ε` be so small that the balls of radius `ε` about the
points
of the orbit of `v₀` are disjoint. The map `q : S^V → S^V`,
`q(v) = (v - v₀) / (ε - ‖v - v₀‖)` for `‖v - v₀‖ < ε` and `q(v) = ∞` otherwise, is an `H`-map which
is constant outside the ball about `v₀` (`TopComb.ballCollapse`), and it is `H`-homotopic to the
identity (`TopComb.ballCollapse_homotopic`). See T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, pp. 148–149.

The permutation representation `ℂ^{G/H}` with the point `v₀ = eH` is an example
(`TopComb.OrbitRep`, `TopComb.orbitCollapse`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint Metric

namespace TopComb

section Collapse

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v₀ : V) (ε : ℝ)

/-- The denominator `s + (1 - s)(ε - ‖v - v₀‖)`. -/
def ballScale (s : I) (v : V) : ℝ := s + (1 - s) * (ε - ‖v - v₀‖)

/-- The numerator `v - (1 - s) v₀`. -/
def ballShift (s : I) (v : V) : V := v - (1 - (s : ℝ)) • v₀

open Classical in
/-- The homotopy `q_s(v) = (v - (1 - s) v₀) / (s + (1 - s)(ε - ‖v - v₀‖))` where the denominator is
positive, and `q_s(v) = ∞` elsewhere. -/
def sphereBallMap (s : I) (x : OnePoint V) : OnePoint V :=
  x.elim ∞ fun v ↦ if 0 < ballScale v₀ ε s v then
    (((ballScale v₀ ε s v)⁻¹ • ballShift v₀ s v : V) : OnePoint V) else ∞

theorem sphereBallMap_infty (s : I) : sphereBallMap v₀ ε s ∞ = ∞ := rfl

theorem sphereBallMap_of_pos {s : I} {v : V} (h : 0 < ballScale v₀ ε s v) :
    sphereBallMap v₀ ε s (v : OnePoint V) =
      (((ballScale v₀ ε s v)⁻¹ • ballShift v₀ s v : V) : OnePoint V) :=
  ite_eq_left h

theorem sphereBallMap_of_not_pos {s : I} {v : V} (h : ¬ 0 < ballScale v₀ ε s v) :
    sphereBallMap v₀ ε s (v : OnePoint V) = ∞ :=
  ite_eq_right h

theorem sphereBallMap_eq_coe {s : I} {x : OnePoint V} {w : V}
    (h : sphereBallMap v₀ ε s x = (w : OnePoint V)) :
    ∃ v : V, x = v ∧ 0 < ballScale v₀ ε s v ∧ w = (ballScale v₀ ε s v)⁻¹ • ballShift v₀ s v := by
  cases x with
  | infty => exact absurd h (OnePoint.infty_ne_coe _)
  | coe v =>
    by_cases hv : 0 < ballScale v₀ ε s v
    · rw [sphereBallMap_of_pos v₀ ε hv] at h
      exact ⟨v, rfl, hv, (OnePoint.coe_injective h).symm⟩
    · rw [sphereBallMap_of_not_pos v₀ ε hv] at h
      exact absurd h (OnePoint.infty_ne_coe _)

variable {v₀ ε}

omit [NormedSpace ℝ V] in
theorem ballScale_le_one (hε : ε ≤ 1) (s : I) (v : V) : ballScale v₀ ε s v ≤ 1 := by
  have h1 := s.2.1
  have h2 := s.2.2
  have h3 := norm_nonneg (v - v₀)
  rw [ballScale]
  nlinarith

theorem ballShift_ne_zero (hv₀ : ‖v₀‖ ≤ 1) (hε : 0 < ε) {s : I} {v : V}
    (h : ¬ 0 < ballScale v₀ ε s v) : ballShift v₀ s v ≠ 0 := by
  intro h0
  have h1 := s.2.1
  have h2 := s.2.2
  have h3 : v - v₀ = -((s : ℝ) • v₀) := by
    rw [ballShift, sub_eq_zero] at h0
    rw [h0, sub_smul, one_smul]
    abel
  have h4 : ‖v - v₀‖ ≤ s := by
    rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg h1]
    exact mul_le_of_le_one_right h1 hv₀
  refine h ?_
  rw [ballScale]
  rcases h1.eq_or_lt with h5 | h5
  · rw [← h5] at h4 ⊢
    linarith
  · nlinarith

omit [NormedSpace ℝ V] in
theorem continuous_ballScale : Continuous fun p : I × V ↦ ballScale v₀ ε p.1 p.2 := by
  unfold ballScale
  fun_prop

theorem continuous_ballShift : Continuous fun p : I × V ↦ ballShift v₀ p.1 p.2 := by
  unfold ballShift
  fun_prop

omit [NormedSpace ℝ V] in
/-- A function into `S^V` converges to `∞` if the norms of its values tend to infinity. -/
theorem tendsto_infty_of_norm {T : Type*} {l : Filter T} {f : T → OnePoint V}
    (h : ∀ R : ℝ, ∀ᶠ t in l, ∀ w : V, f t = w → R < ‖w‖) : Filter.Tendsto f l (𝓝 ∞) := by
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.2.isBounded.exists_norm_le
  filter_upwards [h R] with t ht
  rcases hx : f t with _ | w
  · exact Or.inr rfl
  · exact Or.inl ⟨w, fun hw ↦ (ht w hx).not_ge (hR w hw), rfl⟩

theorem continuous_sphereBallMap [FiniteDimensional ℝ V] (hv₀ : ‖v₀‖ ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ 1) :
    Continuous fun p : I × OnePoint V ↦ sphereBallMap v₀ ε p.1 p.2 := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ ↦ ?_
  cases x with
  | infty =>
    refine tendsto_infty_of_norm fun R ↦ ?_
    have hU : IsOpen (((↑) : V → OnePoint V) '' closedBall (0 : V) (R + 1))ᶜ :=
      OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [(hU.preimage (continuous_snd (X := I))).mem_nhds
      (show (s, (∞ : OnePoint V)) ∈ _ from OnePoint.infty_notMem_image_coe)] with ⟨t, x⟩ hx w hw
    obtain ⟨v, rfl, h1, rfl⟩ := sphereBallMap_eq_coe v₀ ε hw
    have h2 : R + 1 < ‖v‖ := not_le.1 fun h ↦ hx ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
    have h3 : ‖v‖ - 1 ≤ ‖ballShift v₀ t v‖ := by
      refine le_trans ?_ (norm_sub_norm_le _ _)
      have h4 : ‖(1 - (t : ℝ)) • v₀‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
        exact (mul_le_of_le_one_right (sub_nonneg.2 t.2.2) hv₀).trans (sub_le_self _ t.2.1)
      linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le]
    have h5 := (one_le_inv₀ h1).2 (ballScale_le_one hε' t v)
    have h6 := le_mul_of_one_le_left (norm_nonneg (ballShift v₀ t v)) h5
    linarith
  | coe v =>
    refine (((IsOpenEmbedding.id (X := I)).prodMap
      (OnePoint.isOpenEmbedding_coe (X := V))).continuousAt_iff (x := (s, v))).1 ?_
    by_cases hv : 0 < ballScale v₀ ε s v
    · have h1 : ∀ᶠ p : I × V in 𝓝 (s, v), 0 < ballScale v₀ ε p.1 p.2 :=
        continuous_ballScale.continuousAt.eventually (lt_mem_nhds hv)
      have h2 : ContinuousAt (fun p : I × V ↦ (((ballScale v₀ ε p.1 p.2)⁻¹ • ballShift v₀ p.1 p.2 :
          V) : OnePoint V)) (s, v) :=
        OnePoint.continuous_coe.continuousAt.comp
          ((continuous_ballScale.continuousAt.inv₀ hv.ne').smul continuous_ballShift.continuousAt)
      refine h2.congr ?_
      filter_upwards [h1] with p hp using (sphereBallMap_of_pos v₀ ε hp).symm
    · have h9 : ((fun p : I × OnePoint V ↦ sphereBallMap v₀ ε p.1 p.2) ∘ Prod.map id OnePoint.some)
          (s, v) =
          ∞ := sphereBallMap_of_not_pos v₀ ε hv
      rw [ContinuousAt, h9]
      refine tendsto_infty_of_norm fun R ↦ ?_
      have h0 := norm_pos_iff.2 (ballShift_ne_zero hv₀ hε hv)
      set c := ‖ballShift v₀ s v‖ / 2 with hc
      have hc0 : 0 < c := half_pos h0
      have h1 : ∀ᶠ p : I × V in 𝓝 (s, v), c < ‖ballShift v₀ p.1 p.2‖ :=
        continuous_ballShift.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self h0))
      have h2 : ∀ᶠ p : I × V in 𝓝 (s, v), ballScale v₀ ε p.1 p.2 < c / (|R| + 1) :=
        continuous_ballScale.continuousAt.eventually
          (gt_mem_nhds ((not_lt.1 hv).trans_lt (by positivity)))
      filter_upwards [h1, h2] with ⟨t, u⟩ h1 h2 w hw
      obtain ⟨v', h3, h4, rfl⟩ := sphereBallMap_eq_coe v₀ ε hw
      obtain rfl : u = v' := OnePoint.coe_injective h3
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h4.le, ← div_eq_inv_mul, lt_div_iff₀ h4]
      rw [lt_div_iff₀ (by positivity)] at h2
      have h5 := le_abs_self R
      change c < ‖ballShift v₀ t u‖ at h1
      change ballScale v₀ ε t u * (|R| + 1) < c at h2
      change R * ballScale v₀ ε t u < ‖ballShift v₀ t u‖
      change 0 < ballScale v₀ ε t u at h4
      nlinarith [mul_le_mul_of_nonneg_right h5 h4.le]

theorem sphereBallMap_one (x : OnePoint V) : sphereBallMap v₀ ε 1 x = x := by
  cases x with
  | infty => rfl
  | coe v =>
    have h1 : ballScale v₀ ε 1 v = 1 := by simp [ballScale]
    have h2 : ballShift v₀ 1 v = v := by simp [ballShift]
    rw [sphereBallMap_of_pos v₀ ε (h1 ▸ one_pos), h1, h2, inv_one, one_smul]

variable {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℝ V] {H : Subgroup G}

theorem sphereBallMap_smul (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (hfix : ∀ h ∈ H, h • v₀ = v₀)
    (h : H) (s : I) (x : OnePoint V) :
    sphereBallMap v₀ ε s (h • x) = h • sphereBallMap v₀ ε s x := by
  cases x with
  | infty => rfl
  | coe v =>
    have h0 := hfix h h.2
    have h1 : ballScale v₀ ε s ((h : G) • v) = ballScale v₀ ε s v := by
      have : (h : G) • v - v₀ = (h : G) • (v - v₀) := by rw [smul_sub, h0]
      rw [ballScale, this, hnorm]
      rfl
    have h2 : ballShift v₀ s ((h : G) • v) = (h : G) • ballShift v₀ s v := by
      rw [ballShift, ballShift, smul_sub, smul_comm (h : G) (1 - (s : ℝ)) v₀, h0]
    change sphereBallMap v₀ ε s (((h : G) • v : V) : OnePoint V) = _
    by_cases hv : 0 < ballScale v₀ ε s v
    · rw [sphereBallMap_of_pos v₀ ε (h1 ▸ hv), sphereBallMap_of_pos v₀ ε hv, h1, h2, ← smul_comm]
      rfl
    · rw [sphereBallMap_of_not_pos v₀ ε (h1 ▸ hv), sphereBallMap_of_not_pos v₀ ε hv]
      rfl

variable [FiniteDimensional ℝ V]

/-- **The collapse** `q : S^V → S^V` of the outside of a ball of radius `ε` about a point `v₀` with
isotropy group `H`. -/
def ballCollapse (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (hfix : ∀ h ∈ H, h • v₀ = v₀)
    (hv₀ : ‖v₀‖ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1) (hsep : ∀ g ∉ H, 2 * ε < ‖g • v₀ - v₀‖) :
    CollapseMap H (∞ : OnePoint V) where
  map := ⟨⟨⟨sphereBallMap v₀ ε 0, (continuous_sphereBallMap hv₀ hε hε').comp
    (continuous_const.prodMk continuous_id)⟩, fun h x ↦ sphereBallMap_smul hnorm hfix h 0 x⟩, rfl⟩
  support := (↑) '' closedBall v₀ ε
  isClosed_support :=
    have : ProperSpace V := FiniteDimensional.proper_real V
    OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
  map_of_notMem x hx := by
    cases x with
    | infty => rfl
    | coe v =>
      refine sphereBallMap_of_not_pos v₀ ε fun h ↦ hx ⟨v, mem_closedBall_iff_norm.2 ?_, rfl⟩
      simp only [ballScale, Icc.coe_zero] at h
      linarith
  mem_of_smul_mem g := by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    obtain rfl : w = g • v := OnePoint.coe_injective h
    by_contra hg
    have h1 := hsep g hg
    have h2 : g • v₀ - v₀ = (g • v - v₀) - g • (v - v₀) := by
      rw [smul_sub]
      abel
    rw [h2] at h1
    have h3 := norm_sub_le (g • v - v₀) (g • (v - v₀))
    rw [hnorm] at h3
    rw [mem_closedBall_iff_norm] at hv hw
    linarith

/-- The collapse `q` is `H`-homotopic to the identity. -/
theorem ballCollapse_homotopic (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
    (hfix : ∀ h ∈ H, h • v₀ = v₀) (hv₀ : ‖v₀‖ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hsep : ∀ g ∉ H, 2 * ε < ‖g • v₀ - v₀‖) :
    PointedEquivariantHomotopic (ballCollapse hnorm hfix hv₀ hε hε' hsep).map (.id H ∞) :=
  ⟨{
    toFun := fun p ↦ sphereBallMap v₀ ε p.1 p.2
    continuous_toFun := continuous_sphereBallMap hv₀ hε hε'
    map_zero_left := fun _ ↦ rfl
    map_one_left := sphereBallMap_one
    prop' := fun s h x ↦ sphereBallMap_smul hnorm hfix h s x }, fun _ ↦ rfl⟩

end Collapse

/-! ### The permutation representation `ℂ^{G/H}` -/

section Orbit

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The permutation representation `ℂ^{G/H}`: the functions `f : G/H → ℂ` with
`(g f)(c) = f(g⁻¹ c)`. -/
def OrbitRep : Type _ := G ⧸ H → ℂ

variable [Finite G]

/-- The quotient `G/H` of a finite group is a finite type. -/
@[implicit_reducible]
def orbitFintype (H : Subgroup G) : Fintype (G ⧸ H) := Fintype.ofFinite _

attribute [local instance] orbitFintype

instance : NormedAddCommGroup (OrbitRep H) := inferInstanceAs (NormedAddCommGroup (G ⧸ H → ℂ))

instance : NormedSpace ℂ (OrbitRep H) := inferInstanceAs (NormedSpace ℂ (G ⧸ H → ℂ))

instance : FiniteDimensional ℂ (OrbitRep H) :=
  inferInstanceAs (FiniteDimensional ℂ (G ⧸ H → ℂ))

instance : DistribMulAction G (OrbitRep H) where
  smul g f := fun c ↦ f (g⁻¹ • c)
  one_smul f := funext fun c ↦ congrArg f (by rw [inv_one, one_smul])
  mul_smul g g' f := funext fun c ↦ congrArg f (by rw [mul_inv_rev, mul_smul])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem OrbitRep.smul_apply (g : G) (f : OrbitRep H) (c : G ⧸ H) : (g • f) c = f (g⁻¹ • c) := rfl

instance : SMulCommClass G ℂ (OrbitRep H) := ⟨fun _ _ _ ↦ rfl⟩

theorem OrbitRep.norm_smul (g : G) (f : OrbitRep H) : ‖g • f‖ = ‖f‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦ norm_le_pi_norm f _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦ ?_)
  have h := norm_le_pi_norm (g • f) (g • c)
  rwa [OrbitRep.smul_apply, inv_smul_smul] at h

open Classical in
/-- The point `eH` of `ℂ^{G/H}`, whose isotropy group is `H`. -/
def cosetPoint : OrbitRep H := fun c ↦ if c = ((1 : G) : G ⧸ H) then 1 else 0

omit [Finite G] in
theorem cosetPoint_one : cosetPoint H ((1 : G) : G ⧸ H) = 1 := ite_eq_left rfl

omit [Finite G] in
theorem cosetPoint_of_ne {c : G ⧸ H} (hc : c ≠ ((1 : G) : G ⧸ H)) : cosetPoint H c = 0 :=
  ite_eq_right hc

theorem smul_cosetPoint_of_mem {h : G} (hh : h ∈ H) : h • cosetPoint H = cosetPoint H := by
  have h1 : h⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.2 (by simpa using hh)
  funext c
  rw [OrbitRep.smul_apply]
  by_cases hc : c = ((1 : G) : G ⧸ H)
  · rw [hc, h1]
  · rw [cosetPoint_of_ne H hc, cosetPoint_of_ne H fun h2 ↦ hc ?_]
    rw [← smul_inv_smul h c, h2, ← h1, smul_inv_smul, h1]

theorem norm_cosetPoint_le : ‖cosetPoint H‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ ?_
  by_cases hc : c = ((1 : G) : G ⧸ H)
  · rw [hc, cosetPoint_one, norm_one]
  · rw [cosetPoint_of_ne H hc, norm_zero]
    exact zero_le_one

theorem one_le_norm_smul_cosetPoint_sub {g : G} (hg : g ∉ H) :
    1 ≤ ‖g • cosetPoint H - cosetPoint H‖ := by
  refine le_trans ?_ (norm_le_pi_norm (g • cosetPoint H - cosetPoint H) ((1 : G) : G ⧸ H))
  have h1 : g⁻¹ • ((1 : G) : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := fun h ↦ hg (by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at h
    simpa using QuotientGroup.eq.1 h)
  change 1 ≤ ‖cosetPoint H (g⁻¹ • ((1 : G) : G ⧸ H)) - cosetPoint H ((1 : G) : G ⧸ H)‖
  rw [cosetPoint_of_ne H h1, cosetPoint_one, zero_sub, norm_neg, norm_one]

instance : SMulCommClass G ℝ (OrbitRep H) := ⟨fun _ _ _ ↦ rfl⟩

instance : FiniteDimensional ℝ (OrbitRep H) := FiniteDimensional.complexToReal _

/-- The collapse `q : S^A → S^A` for the representation `A = ℂ^{G/H}` and the point `eH`. -/
def orbitCollapse : CollapseMap H (∞ : OnePoint (OrbitRep H)) :=
  ballCollapse (v₀ := cosetPoint H) (ε := 1 / 3) (OrbitRep.norm_smul H)
    (fun _ hh ↦ smul_cosetPoint_of_mem H hh) (norm_cosetPoint_le H) (by norm_num) (by norm_num)
    fun _ hg ↦ (by norm_num : (2 : ℝ) * (1 / 3) < 1).trans_le (one_le_norm_smul_cosetPoint_sub H hg)

theorem orbitCollapse_homotopic :
    PointedEquivariantHomotopic (orbitCollapse H).map (.id H ∞) :=
  ballCollapse_homotopic _ _ _ _ _ _

end Orbit

end TopComb
