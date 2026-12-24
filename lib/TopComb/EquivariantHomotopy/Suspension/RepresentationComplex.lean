module

public import TopComb.EquivariantHomotopy.Suspension.SignCones
public import TopComb.TransformationGroups.OnePointAction
public import TopComb.GCW.Whitehead

/-!
# The sphere of a representation of a finite group as a relative `G`-complex

Let a finite group `G` act linearly on the finite dimensional real vector space `V`, and let
`S^V = V ∪ {∞}` be the one-point compactification. The stereographic projection identifies `S^V`
with the sphere `T` of `V ⊕ ℝ` for an invariant radial function
(`TopComb.RepSphere.homeomorph`), which is a `G`-complex by `TopComb.OrderCone.isCellularAction`.
The fixed point set is a subcomplex, and an `n`-cell with isotropy group `K` satisfies
`n ≤ dim V^K` (`TopComb.RepSphere.exists_relGCWComplex`). Compare T. tom Dieck, *Transformation
Groups*, p. 109, where the obstruction theory for `S^V` relative to `S^{V^H}` is used.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module Filter OnePoint
open TopComb.CW TopComb.CW.ConeCell TopComb.CW.ConeComplex

universe u v

namespace TopComb

section FixedSubspace

variable {G : Type v} [Group G] (V : Type u) [AddCommGroup V] [Module ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V]

/-- The subspace `V^K` of vectors fixed by the subgroup `K`. -/
def repFixed (K : Subgroup G) : Submodule ℝ V where
  carrier := {v | ∀ g ∈ K, g • v = v}
  add_mem' {u v} hu hv g hg := by rw [smul_add, hu g hg, hv g hg]
  zero_mem' g _ := smul_zero g
  smul_mem' c v hv g hg := by
    change g • c • v = c • v
    rw [smul_comm, hv g hg]

variable {V}

theorem mem_repFixed {K : Subgroup G} {v : V} : v ∈ repFixed V K ↔ ∀ g ∈ K, g • v = v := Iff.rfl

theorem repFixed_anti {K H : Subgroup G} (h : K ≤ H) : repFixed V H ≤ repFixed V K :=
  fun _ hv g hg ↦ hv g (h hg)

end FixedSubspace

/-- An action of a discrete group by homeomorphisms is continuous. -/
theorem continuousSMul_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : ContinuousSMul G X :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦ continuous_const_smul g⟩

section Transport

variable {G : Type v} [Group G] [TopologicalSpace G] {X X' : Type u} [TopologicalSpace X]
  [TopologicalSpace X'] [MulAction G X] [MulAction G X']

/-- Transport of a family of equivariant cells along a `G`-homeomorphism. -/
def GCellAttachment.preimageHomeomorph {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, u} G A B n)
    (e : X' ≃ₜ X) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    GCellAttachment.{u, v, u} G (e ⁻¹' A) (e ⁻¹' B) n where
  ι := c.ι
  isotropy := c.isotropy
  isClosed_isotropy := c.isClosed_isotropy
  charMap j := (e.symm : C(X, X')).comp (c.charMap j)
  smul_charMap j h hh x := e.injective (by
    rw [he]
    simpa using c.smul_charMap j h hh x)
  subset := preimage_mono c.subset
  smul_mem_base g a ha := by
    rw [mem_preimage, he]
    exact c.smul_mem_base g _ ha
  smul_charMap_mem j g x := by
    rw [mem_preimage, he]
    simpa using c.smul_charMap_mem j g x
  charMap_mem_base j x hx := by simpa using c.charMap_mem_base j x hx
  charMap_notMem_base j x hx := by simpa using c.charMap_notMem_base j x hx
  injective {j j' g g' x x'} hx hx' h := c.injective hx hx' (by
    have h1 := congrArg e h
    rw [he, he] at h1
    simpa using h1)
  exists_eq y hy hy' := by
    obtain ⟨j, g, x, hx, h⟩ := c.exists_eq (e y) hy hy'
    refine ⟨j, g, x, hx, e.injective ?_⟩
    rw [he]
    simpa using h
  isClosed_of S hS hSA hSc := by
    have h1 : IsClosed (e.symm ⁻¹' S) := by
      refine c.isClosed_of _ (fun x hx ↦ by simpa using hS hx) ?_ fun j ↦ ?_
      · have : e.symm ⁻¹' S ∩ A = e.symm ⁻¹' (S ∩ e ⁻¹' A) := by
          ext x
          simp
        rw [this]
        exact hSA.preimage e.symm.continuous
      · have : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ e.symm ⁻¹' S} =
            {p : G × CubeDisk n | p.1 • ((e.symm : C(X, X')).comp (c.charMap j)) p.2 ∈ S} := by
          ext p
          have h2 : e.symm (p.1 • c.charMap j p.2) = p.1 • e.symm (c.charMap j p.2) :=
            e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
          exact Iff.of_eq (congrArg (· ∈ S) h2)
        rw [this]
        exact hSc j
    simpa [← preimage_comp] using h1.preimage e.continuous

/-- Transport of a relative `G`-complex along a `G`-homeomorphism. -/
def RelGCWComplex.preimageHomeomorph {C D : Set X} (K : RelGCWComplex G C D) (e : X' ≃ₜ X)
    (he : ∀ (g : G) x, e (g • x) = g • e x) : RelGCWComplex G (e ⁻¹' C) (e ⁻¹' D) where
  skeletonLT n := e ⁻¹' K.skeletonLT n
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment n := (K.isGCellAttachment n).map fun c ↦ c.preimageHomeomorph e he
  isClosed_base := K.isClosed_base.preimage e.continuous
  iUnion_skeletonLT := by rw [← preimage_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter S hS h := by
    have h1 : IsClosed (e.symm ⁻¹' S) := by
      refine K.isClosed_of_inter _ (fun x hx ↦ by simpa using hS hx) fun n ↦ ?_
      have : e.symm ⁻¹' S ∩ K.skeletonLT n = e.symm ⁻¹' (S ∩ e ⁻¹' K.skeletonLT n) := by
        ext x
        simp
      rw [this]
      exact (h n).preimage e.symm.continuous
    simpa [← preimage_comp] using h1.preimage e.continuous

end Transport

namespace RepSphere

variable (G : Type v) [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-! ### An invariant norm -/

/-- The invariant norm `∑_g ‖g v‖`. -/
def invNorm [Finite G] (v : V) : ℝ :=
  letI := Fintype.ofFinite G
  ∑ g : G, ‖g • v‖

section Norm

variable [Finite G]

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem norm_le_invNorm (v : V) : ‖v‖ ≤ invNorm G v := by
  let _ := Fintype.ofFinite G
  have h : ‖(1 : G) • v‖ ≤ ∑ g : G, ‖g • v‖ := Finset.single_le_sum
    (f := fun g : G ↦ ‖g • v‖) (fun g _ ↦ norm_nonneg _) (Finset.mem_univ (1 : G))
  rw [one_smul] at h
  exact h

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem invNorm_nonneg (v : V) : 0 ≤ invNorm G v := (norm_nonneg v).trans (norm_le_invNorm G v)

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem invNorm_smul_group (g : G) (v : V) : invNorm G (g • v) = invNorm G v := by
  let _ := Fintype.ofFinite G
  change ∑ h : G, ‖h • g • v‖ = ∑ h : G, ‖h • v‖
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ by rw [smul_smul]; rfl

theorem invNorm_smul {t : ℝ} (ht : 0 ≤ t) (v : V) : invNorm G (t • v) = t * invNorm G v := by
  let _ := Fintype.ofFinite G
  change ∑ h : G, ‖h • t • v‖ = t * ∑ h : G, ‖h • v‖
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [smul_comm, norm_smul, Real.norm_of_nonneg ht]

theorem invNorm_zero : invNorm G (0 : V) = 0 := by
  have := invNorm_smul G (le_refl (0 : ℝ)) (0 : V)
  rwa [zero_smul, zero_mul] at this

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem continuous_invNorm [ContinuousConstSMul G V] : Continuous (invNorm G (V := V)) := by
  let _ := Fintype.ofFinite G
  exact continuous_finsetSum _ fun g _ ↦ (continuous_const_smul g).norm

end Norm

/-! ### The representation `V ⊕ ℝ` -/

/-- The representation `V ⊕ ℝ` with trivial action on the second summand. -/
def RepPlus (V : Type u) : Type u := V × ℝ

instance : NormedAddCommGroup (RepPlus V) := inferInstanceAs (NormedAddCommGroup (V × ℝ))

instance : NormedSpace ℝ (RepPlus V) := inferInstanceAs (NormedSpace ℝ (V × ℝ))

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (RepPlus V) :=
  inferInstanceAs (FiniteDimensional ℝ (V × ℝ))

instance : MulAction G (RepPlus V) where
  smul g x := (g • x.1, x.2)
  one_smul x := Prod.ext (one_smul G x.1) rfl
  mul_smul g h x := Prod.ext (mul_smul g h x.1) rfl

variable {G}

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem smul_def (g : G) (x : RepPlus V) : g • x = (g • x.1, x.2) := rfl

variable (G V) in
/-- The invariant radial function `(v, t) ↦ (N(v)² + t²)^{1/2}` on `V ⊕ ℝ`. -/
def radius [Finite G] (x : RepPlus V) : ℝ := √(invNorm G x.1 ^ 2 + x.2 ^ 2)

theorem isRadial_radius [Finite G] [ContinuousConstSMul G V] : IsRadial (radius G V) where
  continuous := by
    have h1 : Continuous fun x : RepPlus V ↦ invNorm G x.1 :=
      (continuous_invNorm G).comp continuous_fst
    have h2 : Continuous fun x : RepPlus V ↦ x.2 := continuous_snd
    exact ((h1.pow 2).add (h2.pow 2)).sqrt
  smul {t} ht x := by
    change √(invNorm G (t • x.1) ^ 2 + (t * x.2) ^ 2) = t * √(invNorm G x.1 ^ 2 + x.2 ^ 2)
    rw [invNorm_smul G ht.le, show (t * invNorm G x.1) ^ 2 + (t * x.2) ^ 2 =
      t ^ 2 * (invNorm G x.1 ^ 2 + x.2 ^ 2) by ring, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le]
  pos {x} hx := by
    refine Real.sqrt_pos.2 ?_
    by_contra h
    have h0 : invNorm G x.1 = 0 ∧ x.2 = 0 := by
      constructor <;> nlinarith [sq_nonneg (invNorm G x.1), sq_nonneg x.2]
    have h1 : x.1 = 0 := norm_le_zero_iff.1 ((norm_le_invNorm G x.1).trans h0.1.le)
    exact hx (Prod.ext h1 h0.2)

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem radius_smul [Finite G] (g : G) (x : RepPlus V) : radius G V (g • x) = radius G V x := by
  change √(invNorm G (g • x.1) ^ 2 + x.2 ^ 2) = _
  rw [invNorm_smul_group]
  rfl

variable (G V) in
/-- The invariant sphere `{(v, t) | N(v)² + t² = 1}` of `V ⊕ ℝ`. -/
def sphere [Finite G] : Set (RepPlus V) := {x | radius G V x = 1}

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem mem_sphere_iff [Finite G] {x : RepPlus V} :
    x ∈ sphere G V ↔ invNorm G x.1 ^ 2 + x.2 ^ 2 = 1 := by
  change √_ = 1 ↔ _
  rw [Real.sqrt_eq_one]

instance [Finite G] : MulAction G (sphere G V) :=
  OrderCone.sphereAction (ν := radius G V) (fun _ ↦ Iff.rfl) radius_smul

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem coe_smul_sphere [Finite G] (g : G) (x : sphere G V) :
    ((g • x : sphere G V) : RepPlus V) = g • x.1 := rfl

/-! ### Stereographic projection -/

variable (G V) in
/-- The inverse of the stereographic projection, `w ↦ (2w, N(w)² - 1) / (N(w)² + 1)` and
`∞ ↦ (0, 1)`. -/
def inverseProj [Finite G] (p : OnePoint V) : RepPlus V :=
  p.elim (0, 1) fun w ↦ ((2 / (invNorm G w ^ 2 + 1)) • w,
    (invNorm G w ^ 2 - 1) / (invNorm G w ^ 2 + 1))

theorem inverseProj_mem [Finite G] (p : OnePoint V) : inverseProj G V p ∈ sphere G V := by
  rw [mem_sphere_iff]
  cases p with
  | infty =>
    change invNorm G (0 : V) ^ 2 + (1 : ℝ) ^ 2 = 1
    rw [invNorm_zero]
    norm_num
  | coe w =>
    change invNorm G ((2 / (invNorm G w ^ 2 + 1)) • w) ^ 2 +
      ((invNorm G w ^ 2 - 1) / (invNorm G w ^ 2 + 1)) ^ 2 = 1
    have h : 0 < invNorm G w ^ 2 + 1 := by positivity
    rw [invNorm_smul G (by positivity)]
    field_simp
    ring

omit [SMulCommClass G ℝ V] in
theorem continuous_inverseProj [Finite G] [FiniteDimensional ℝ V] [ContinuousConstSMul G V] :
    Continuous (inverseProj G V) := by
  rw [OnePoint.continuous_iff]
  have hc := continuous_invNorm G (V := V)
  have hpos : ∀ w : V, invNorm G w ^ 2 + 1 ≠ 0 := fun w ↦ by positivity
  refine ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun w : V ↦ invNorm G w) (cocompact V) atTop :=
      tendsto_atTop_mono (norm_le_invNorm G) tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun r : ℝ ↦ 2 * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    have ha : Tendsto (fun w : V ↦ (2 / (invNorm G w ^ 2 + 1)) • w) (cocompact V) (𝓝 0) := by
      refine squeeze_zero_norm (fun w ↦ ?_) (h2.comp h1)
      have h3 := norm_le_invNorm G w
      have h4 := invNorm_nonneg G w
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      change _ ≤ 2 * (invNorm G w)⁻¹
      rcases h4.eq_or_lt with h0 | h0
      · rw [← h0] at h3 ⊢
        have : ‖w‖ = 0 := le_antisymm h3 (norm_nonneg _)
        rw [this]
        simp
      · rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h0]
        nlinarith
    have hb : Tendsto (fun w : V ↦ (invNorm G w ^ 2 - 1) / (invNorm G w ^ 2 + 1)) (cocompact V)
        (𝓝 1) := by
      have h3 : Tendsto (fun r : ℝ ↦ 1 - 2 * (r ^ 2 + 1)⁻¹) atTop (𝓝 1) := by
        have h4 : Tendsto (fun r : ℝ ↦ r ^ 2 + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
        simpa using ((tendsto_inv_atTop_zero.comp h4).const_mul (2 : ℝ)).const_sub 1
      refine (h3.comp h1).congr fun w ↦ ?_
      change 1 - 2 * (invNorm G w ^ 2 + 1)⁻¹ = (invNorm G w ^ 2 - 1) / (invNorm G w ^ 2 + 1)
      have := hpos w
      field_simp
      ring
    exact ha.prodMk_nhds hb
  · exact ((continuous_const.div ((hc.pow 2).add continuous_const) hpos).smul
      continuous_id).prodMk (((hc.pow 2).sub continuous_const).div
        ((hc.pow 2).add continuous_const) hpos)

omit [SMulCommClass G ℝ V] in
theorem inverseProj_injective [Finite G] : Function.Injective (inverseProj G V) := by
  have h1 : ∀ w : V, inverseProj G V w ≠ inverseProj G V ∞ := fun w h ↦ by
    have h2 : (invNorm G w ^ 2 - 1) / (invNorm G w ^ 2 + 1) = 1 := congrArg Prod.snd h
    have h3 : (0 : ℝ) < invNorm G w ^ 2 + 1 := by positivity
    rw [div_eq_one_iff_eq h3.ne'] at h2
    linarith
  intro p q h
  cases p with
  | infty =>
    cases q with
    | infty => rfl
    | coe w => exact (h1 w h.symm).elim
  | coe w =>
    cases q with
    | infty => exact (h1 w h).elim
    | coe w' =>
      have h2 : (invNorm G w ^ 2 - 1) / (invNorm G w ^ 2 + 1) =
        (invNorm G w' ^ 2 - 1) / (invNorm G w' ^ 2 + 1) := congrArg Prod.snd h
      have h3 : (2 / (invNorm G w ^ 2 + 1)) • w = (2 / (invNorm G w' ^ 2 + 1)) • w' :=
        congrArg Prod.fst h
      have h4 : (0 : ℝ) < invNorm G w ^ 2 + 1 := by positivity
      have h5 : (0 : ℝ) < invNorm G w' ^ 2 + 1 := by positivity
      have h6 : invNorm G w ^ 2 = invNorm G w' ^ 2 := by
        rw [div_eq_div_iff h4.ne' h5.ne'] at h2
        linarith
      rw [h6] at h3
      exact congrArg _ (smul_right_injective V (div_pos two_pos h5).ne' h3)

theorem exists_inverseProj_eq [Finite G] {x : RepPlus V} (hx : x ∈ sphere G V) :
    ∃ p, inverseProj G V p = x := by
  rw [mem_sphere_iff] at hx
  have h1 := invNorm_nonneg G x.1
  by_cases ht : x.2 = 1
  · refine ⟨∞, Prod.ext ?_ ht.symm⟩
    have h2 : invNorm G x.1 = 0 := by
      rw [ht] at hx
      nlinarith
    exact (norm_le_zero_iff.1 ((norm_le_invNorm G x.1).trans h2.le)).symm
  · have ht1 : 0 < 1 - x.2 := by
      have : x.2 ≤ 1 := by nlinarith
      exact sub_pos.2 (this.lt_of_ne ht)
    have h2 : invNorm G ((1 - x.2)⁻¹ • x.1) ^ 2 + 1 = 2 / (1 - x.2) := by
      rw [invNorm_smul G (by positivity)]
      field_simp
      linarith
    have h3 : invNorm G ((1 - x.2)⁻¹ • x.1) ^ 2 - 1 = 2 / (1 - x.2) - 2 := by linarith
    refine ⟨((1 - x.2)⁻¹ • x.1 : V), Prod.ext ?_ ?_⟩
    · change (2 / (invNorm G ((1 - x.2)⁻¹ • x.1) ^ 2 + 1)) • (1 - x.2)⁻¹ • x.1 = x.1
      rw [h2, smul_smul]
      have : 2 / (2 / (1 - x.2)) * (1 - x.2)⁻¹ = 1 := by field_simp
      rw [this, one_smul]
    · change (invNorm G ((1 - x.2)⁻¹ • x.1) ^ 2 - 1) / (invNorm G ((1 - x.2)⁻¹ • x.1) ^ 2 + 1) = x.2
      rw [h2, h3]
      field_simp
      ring

theorem inverseProj_smul [Finite G] (g : G) (p : OnePoint V) :
    inverseProj G V (g • p) = g • inverseProj G V p := by
  cases p with
  | infty => exact Prod.ext (smul_zero g).symm rfl
  | coe w =>
    refine Prod.ext ?_ ?_
    · change (2 / (invNorm G (g • w) ^ 2 + 1)) • g • w = g • (2 / (invNorm G w ^ 2 + 1)) • w
      rw [invNorm_smul_group, smul_comm g]
    · change (invNorm G (g • w) ^ 2 - 1) / (invNorm G (g • w) ^ 2 + 1) = _
      rw [invNorm_smul_group]
      rfl

variable (G V) in
/-- The `G`-homeomorphism between `S^V` and the invariant sphere of `V ⊕ ℝ`, the inverse of the
stereographic projection. -/
def homeomorph [Finite G] [FiniteDimensional ℝ V] [ContinuousConstSMul G V] :
    OnePoint V ≃ₜ sphere G V :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun p ↦ (⟨inverseProj G V p, inverseProj_mem p⟩ : sphere G V))
    ⟨fun _ _ h ↦ inverseProj_injective (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨p, hp⟩ := exists_inverseProj_eq x.2
      exact ⟨p, Subtype.ext hp⟩⟩) (continuous_inverseProj.subtype_mk _)

theorem homeomorph_smul [Finite G] [FiniteDimensional ℝ V] [ContinuousConstSMul G V] (g : G)
    (p : OnePoint V) : homeomorph G V (g • p) = g • homeomorph G V p :=
  Subtype.ext (inverseProj_smul g p)

/-! ### Linear forms -/

/-- The indices of a finite invariant family of linear forms on `V ⊕ ℝ`: the form `0`, the second
coordinate, and the forms `v ↦ b_i(g⁻¹ v)` for `g ∈ G` and the coordinates `b_i` of a basis. -/
inductive FormIndex (G : Type v) (n : ℕ) : Type v
  /-- The form `0`. -/
  | zero : FormIndex G n
  /-- The second coordinate. -/
  | height : FormIndex G n
  /-- The form `v ↦ b_i(g⁻¹ v)`. -/
  | coord (g : G) (i : Fin n) : FormIndex G n

instance (n : ℕ) : MulAction G (FormIndex G n) where
  smul g x := match x with
    | .zero => .zero
    | .height => .height
    | .coord h i => .coord (g * h) i
  one_smul x := by
    cases x with
    | zero => rfl
    | height => rfl
    | coord h i => exact congrArg (FormIndex.coord · i) (one_mul h)
  mul_smul g g' x := by
    cases x with
    | zero => rfl
    | height => rfl
    | coord h i => exact congrArg (FormIndex.coord · i) (mul_assoc g g' h)

instance [Finite G] (n : ℕ) : Finite (FormIndex G n) :=
  Finite.of_surjective (α := Option (Option (G × Fin n)))
    (fun x ↦ x.elim .zero fun y ↦ y.elim .height fun p ↦ .coord p.1 p.2) (by
      rintro (_ | _ | ⟨g, i⟩)
      exacts [⟨none, rfl⟩, ⟨Option.some none, rfl⟩, ⟨Option.some (Option.some (g, i)), rfl⟩])

variable [FiniteDimensional ℝ V]

variable (G V) in
/-- The finite invariant family of linear forms on `V ⊕ ℝ`. -/
def forms : FormIndex G (finrank ℝ V) → RepPlus V →L[ℝ] ℝ
  | .zero => 0
  | .height => ContinuousLinearMap.snd ℝ V ℝ
  | .coord g i => (LinearMap.toContinuousLinearMap (((LinearMap.proj i).comp
      (finBasis ℝ V).equivFun.toLinearMap).comp (DistribSMul.toLinearMap ℝ V g⁻¹))).comp
        (ContinuousLinearMap.fst ℝ V ℝ)

theorem forms_coord (g : G) (i : Fin (finrank ℝ V)) (x : RepPlus V) :
    forms G V (.coord g i) x = (finBasis ℝ V).equivFun (g⁻¹ • x.1) i := rfl

theorem forms_height (x : RepPlus V) : forms G V .height x = x.2 := rfl

theorem forms_smul (g : G) (i : FormIndex G (finrank ℝ V)) (x : RepPlus V) :
    forms G V (g • i) (g • x) = forms G V i x := by
  cases i with
  | zero => rfl
  | height => rfl
  | coord h i =>
    change (finBasis ℝ V).equivFun ((g * h)⁻¹ • g • x.1) i = (finBasis ℝ V).equivFun (h⁻¹ • x.1) i
    rw [smul_smul, mul_inv_rev, inv_mul_cancel_right]

theorem eq_of_forms_eq {x y : RepPlus V} (h : ∀ i, forms G V i x = forms G V i y) : x = y := by
  refine Prod.ext ((finBasis ℝ V).equivFun.injective (funext fun i ↦ ?_)) (h .height)
  have := h (.coord 1 i)
  rwa [forms_coord, forms_coord, inv_one, one_smul, one_smul] at this

/-! ### The relative complex -/

section Complex

variable (G V) [Finite G]

theorem isConePartition_forms : IsConePartition (OrderCone.orderCones (forms G V)) :=
  OrderCone.isConePartition .zero rfl fun _ hx ↦
    eq_of_forms_eq (G := G) fun i ↦ (hx i).trans (map_zero _).symm

variable [ContinuousConstSMul G V]

/-- The complex of order cones on the invariant sphere of `V ⊕ ℝ`. -/
abbrev sphereCW : CWComplex (univ : Set (sphere G V)) :=
  cw (isConePartition_forms G V) (isRadial_radius (G := G) (V := V)) fun _ ↦ Iff.rfl

theorem isCellularAction_sphere :
    letI := sphereCW G V
    IsCellularAction G (univ : Set (sphere G V)) :=
  OrderCone.isCellularAction (isConePartition_forms G V) isRadial_radius (fun _ ↦ Iff.rfl)
    radius_smul forms_smul (fun _ _ h ↦ eq_of_forms_eq h) fun g ↦
      ⟨{  toFun := fun x ↦ g • x
          invFun := fun x ↦ g⁻¹ • x
          map_add' := fun x y ↦ Prod.ext (smul_add g x.1 y.1) rfl
          map_smul' := fun c x ↦ Prod.ext (smul_comm g c x.1) rfl
          left_inv := inv_smul_smul g
          right_inv := smul_inv_smul g }, fun _ ↦ rfl⟩

instance : ContinuousConstSMul G (sphere G V) := ⟨fun g ↦ by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun x : RepPlus V ↦ (g • x.1, x.2) :=
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd
  exact h.comp continuous_subtype_val⟩

/-- **The sphere of a representation is a relative `G`-complex.** Let `G` be a finite discrete
group and let `D` be a closed invariant subset of the invariant sphere `S` of `V ⊕ ℝ` which is a
union of open order cones, intersected with `S`. The pair `(S, D)` is a relative `G`-complex, and a
point of an open `n`-cell with isotropy group `K` satisfies `n ≤ dim V^K` and is not in `D`. -/
theorem exists_relGCWComplex_of_isClosed [TopologicalSpace G] [DiscreteTopology G]
    [ContinuousSMul G (sphere G V)] {D : Set (sphere G V)} (hcl : IsClosed D)
    (hinv : ∀ (g : G), ∀ x ∈ D, g • x ∈ D)
    (hcell : ∀ z, ∀ x ∈ D, x.1 ∈ OrderCone.orderCone (forms G V) z → ∀ y : sphere G V,
      y.1 ∈ OrderCone.orderCone (forms G V) z → y ∈ D) :
    ∃ K : RelGCWComplex G (univ : Set (sphere G V)) D,
      ∀ n, ∀ x ∈ K.skeletonLT (n + 1), x ∉ K.skeletonLT n →
        n ≤ finrank ℝ (repFixed V (MulAction.stabilizer G x)) ∧ x ∉ D := by
  let _ := sphereCW G V
  have hact := isCellularAction_sphere G V
  let E : RelCWComplex.Subcomplex (univ : Set (sphere G V)) :=
    { carrier := D
      I := fun n ↦ {i | RelCWComplex.openCell n i ⊆ D}
      closed' := hcl
      union' := by
        rw [empty_union]
        refine Subset.antisymm (iUnion_subset fun n ↦ iUnion_subset fun i ↦ i.2) fun x hx ↦ ?_
        have hxu : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set (sphere G V)) n),
            RelCWComplex.openCell n j := by
          rw [CWComplex.iUnion_openCell_eq_complex]
          exact mem_univ x
        simp only [mem_iUnion] at hxu ⊢
        obtain ⟨n, i, hi⟩ := hxu
        refine ⟨n, ⟨i, fun y hy ↦ ?_⟩, hi⟩
        revert i
        rintro (⟨_, ⟨z, rfl⟩, h0, hn⟩ : Cell (OrderCone.orderCones (forms G V)) n) hi hy
        have ho := openCell_eq (T := sphere G V) (isConePartition_forms G V) isRadial_radius
          (fun _ ↦ Iff.rfl) n ⟨_, ⟨z, rfl⟩, h0, hn⟩
        exact hcell z x hx (ho.le hi) y (ho.le hy) }
  refine ⟨hact.toRelGCWComplex E hinv, fun n x hx hx' ↦ ?_⟩
  rw [IsCellularAction.toRelGCWComplex_skeletonLT, mem_union, not_or] at hx'
  rw [IsCellularAction.toRelGCWComplex_skeletonLT] at hx
  refine ⟨?_, hx'.1⟩
  have hx1 := hx.resolve_left hx'.1
  rw [SetLike.mem_coe, RelCWComplex.mem_skeletonLT_iff] at hx1
  obtain ⟨m, hm, i, hi⟩ := hx1.resolve_left (notMem_empty x)
  have hmn : n = m := by
    have h1 : m < n + 1 := by exact_mod_cast hm
    by_contra hne
    refine hx'.2 ?_
    rw [SetLike.mem_coe, RelCWComplex.mem_skeletonLT_iff]
    exact .inr ⟨m, by exact_mod_cast (by omega : m < n), i, hi⟩
  subst hmn
  revert i
  rintro (⟨_, ⟨z, rfl⟩, h0, hn⟩ : Cell (OrderCone.orderCones (forms G V)) n) hi
  have ho := openCell_eq (T := sphere G V) (isConePartition_forms G V) isRadial_radius
    (fun _ ↦ Iff.rfl) n ⟨_, ⟨z, rfl⟩, h0, hn⟩
  have hx2 : x.1 ∈ OrderCone.orderCone (forms G V) z := ho.le hi
  -- The cone of the cell lies in the fixed space of the isotropy group.
  let F := repFixed V (MulAction.stabilizer G x)
  let F' : Submodule ℝ (RepPlus V) := (F.prod ⊤ : Submodule ℝ (V × ℝ))
  have hsub : Submodule.span ℝ (OrderCone.orderCone (forms G V) z) ≤ F' := by
    refine Submodule.span_le.2 fun y hy ↦ ⟨fun g hg ↦ ?_, trivial⟩
    have hgx : g • x.1 = x.1 := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)
    have := OrderCone.smul_eq_of_mem_of_smul_eq forms_smul (fun _ _ h ↦ eq_of_forms_eq h) hgx
      (y := y) (by
        rw [OrderCone.orderCone_eq_of_mem hx2]
        exact hy)
    exact congrArg Prod.fst this
  have h1 := Submodule.finrank_mono hsub
  have h2 : finrank ℝ F' ≤ finrank ℝ (F × ℝ) := by
    let L : F' →ₗ[ℝ] F × ℝ :=
      { toFun := fun y ↦ (⟨y.1.1, y.2.1⟩, y.1.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := L) fun y y' h ↦ ?_
    exact Subtype.ext (Prod.ext (congrArg (fun z : F × ℝ ↦ z.1.1) h)
      (congrArg (fun z : F × ℝ ↦ z.2) h))
  rw [finrank_prod, finrank_self] at h2
  have h3 : finrank ℝ (Submodule.span ℝ (OrderCone.orderCone (forms G V) z)) = n + 1 := hn
  have h4 := h1.trans h2
  rw [h3] at h4
  exact Nat.succ_le_succ_iff.1 h4

/-- The pair `(S, S^G)`, for the invariant sphere `S` of `V ⊕ ℝ`, is a relative `G`-complex, and
a point of an open `n`-cell with isotropy group `K` satisfies `n ≤ dim V^K` and is not fixed by
`G`. -/
theorem exists_relGCWComplex [TopologicalSpace G] [DiscreteTopology G]
    [ContinuousSMul G (sphere G V)] :
    ∃ K : RelGCWComplex G (univ : Set (sphere G V)) (MulAction.fixedPoints G (sphere G V)),
      ∀ n, ∀ x ∈ K.skeletonLT (n + 1), x ∉ K.skeletonLT n →
        n ≤ finrank ℝ (repFixed V (MulAction.stabilizer G x)) ∧
          x ∉ MulAction.fixedPoints G (sphere G V) := by
  refine exists_relGCWComplex_of_isClosed G V ?_ (fun g x hx ↦ ?_) fun z x hx hxz y hyz g ↦ ?_
  · rw [show MulAction.fixedPoints G (sphere G V) = ⋂ g : G, {x | g • x = x} by
      ext x
      simp [MulAction.mem_fixedPoints]]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id
  · rw [show g • x = x from hx g]
    exact hx
  · refine Subtype.ext (OrderCone.smul_eq_of_mem_of_smul_eq forms_smul
      (fun _ _ h ↦ eq_of_forms_eq h) (congrArg Subtype.val (hx g)) ?_)
    rw [OrderCone.orderCone_eq_of_mem hxz]
    exact hyz

/-- The image of the point at infinity, `(0, 1)`. -/
def pole : sphere G V := homeomorph G V ∞

theorem coe_pole : (pole G V).1 = ((0 : V), (1 : ℝ)) := rfl

/-- The pair consisting of the invariant sphere `S` of `V ⊕ ℝ` and the point `(0, 1)` is a relative
`G`-complex, and a point of an open `n`-cell with isotropy group `K` satisfies `n ≤ dim V^K`. -/
theorem exists_relGCWComplex_pole [TopologicalSpace G] [DiscreteTopology G]
    [ContinuousSMul G (sphere G V)] :
    ∃ K : RelGCWComplex G (univ : Set (sphere G V)) {pole G V},
      ∀ n, ∀ x ∈ K.skeletonLT (n + 1), x ∉ K.skeletonLT n →
        n ≤ finrank ℝ (repFixed V (MulAction.stabilizer G x)) ∧ x ∉ ({pole G V} : Set _) := by
  refine exists_relGCWComplex_of_isClosed G V isClosed_singleton ?_ ?_
  · rintro g _ rfl
    exact ((homeomorph_smul g ∞).symm.trans rfl : g • pole G V = pole G V)
  · rintro z _ rfl hz y hy
    rw [← OrderCone.orderCone_eq_of_mem hz] at hy
    have h0 : ∀ g i, forms G V (.coord g i) (pole G V).1 = 0 := fun g i ↦ by
      rw [forms_coord, coe_pole, smul_zero, map_zero]
      rfl
    have h1 : ∀ g i, forms G V (.coord g i) y.1 = 0 := fun g i ↦ by
      have h2 := OrderCone.lt_iff_of_mem hy (.coord g i) .zero
      have h3 := OrderCone.lt_iff_of_mem hy .zero (.coord g i)
      rw [h0] at h2 h3
      exact le_antisymm (not_lt.1 fun h ↦ lt_irrefl _ (h3.1 h))
        (not_lt.1 fun h ↦ lt_irrefl _ (h2.1 h))
    have h4 : 0 < y.1.2 := (OrderCone.lt_iff_of_mem hy .zero .height).2 (by
      change (0 : ℝ) < 1
      exact one_pos)
    have h5 : y.1.1 = 0 := by
      refine (finBasis ℝ V).equivFun.injective (funext fun i ↦ ?_)
      have := h1 1 i
      rw [forms_coord, inv_one, one_smul] at this
      rw [this, map_zero]
      rfl
    have h6 := mem_sphere_iff.1 y.2
    rw [h5, invNorm_zero] at h6
    have h7 : y.1.2 = 1 := by nlinarith
    exact Subtype.ext (Prod.ext h5 h7)

/-- **The pair `(S^V, S^{V^G})` is a relative `G`-complex** for a finite discrete group `G`; the
isotropy group `J` of an `n`-cell satisfies `n ≤ dim V^J` and `dim V^G < dim V^J`. -/
theorem exists_relGCWComplex_onePoint [TopologicalSpace G] [DiscreteTopology G] :
    ∃ K : RelGCWComplex G (univ : Set (OnePoint V)) (MulAction.fixedPoints G (OnePoint V)),
      ∀ n (j : K.cell n), n ≤ finrank ℝ (repFixed V (K.isotropy n j)) ∧
        finrank ℝ (repFixed V (⊤ : Subgroup G)) < finrank ℝ (repFixed V (K.isotropy n j)) := by
  have : ContinuousSMul G V := continuousSMul_of_discreteTopology G V
  have : ContinuousSMul G (sphere G V) := continuousSMul_of_discreteTopology G _
  obtain ⟨K, hK⟩ := exists_relGCWComplex G V
  have he := homeomorph_smul (G := G) (V := V)
  let K' := (K.preimageHomeomorph (homeomorph G V) he).copy (C' := univ)
    (D' := MulAction.fixedPoints G (OnePoint V)) preimage_univ.symm (by
      ext p
      refine forall_congr' fun g ↦ ?_
      rw [← he, (homeomorph G V).injective.eq_iff])
  refine ⟨K', fun n j ↦ ?_⟩
  obtain ⟨h1, h2⟩ := K'.charMap_center_mem n j
  have h3 := K'.stabilizer_charMap_center n j
  obtain ⟨h4, h5⟩ := hK n _ h1 h2
  have hst : ∀ p : OnePoint V, MulAction.stabilizer G (homeomorph G V p) =
      MulAction.stabilizer G p := fun p ↦ by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← he,
      (homeomorph G V).injective.eq_iff]
  rw [hst, h3] at h4
  refine ⟨h4, Submodule.finrank_lt_finrank_of_lt ((repFixed_anti le_top).lt_of_not_ge fun hle ↦
    h5 fun g ↦ ?_)⟩
  rw [← he]
  refine congrArg _ ?_
  revert h3
  generalize K'.charMap n j (CubeDisk.center n) = p
  intro h3
  cases p with
  | infty => rfl
  | coe v =>
    have hv : v ∈ repFixed V (K'.isotropy n j) := fun g hg ↦ by
      rw [← h3] at hg
      exact OnePoint.coe_injective (MulAction.mem_stabilizer_iff.1 hg)
    exact congrArg _ (hle hv g (Subgroup.mem_top g))

/-- **The pair `(S^V, {∞})` is a relative `G`-complex** for a finite discrete group `G`; the
isotropy group `J` of an `n`-cell satisfies `n ≤ dim V^J`. -/
theorem exists_pointedGCWComplex_onePoint [TopologicalSpace G] [DiscreteTopology G] :
    ∃ K : RelGCWComplex G (univ : Set (OnePoint V)) {∞},
      ∀ n (j : K.cell n), n ≤ finrank ℝ (repFixed V (K.isotropy n j)) := by
  have : ContinuousSMul G V := continuousSMul_of_discreteTopology G V
  have : ContinuousSMul G (sphere G V) := continuousSMul_of_discreteTopology G _
  obtain ⟨K, hK⟩ := exists_relGCWComplex_pole G V
  have he := homeomorph_smul (G := G) (V := V)
  let K' := (K.preimageHomeomorph (homeomorph G V) he).copy (C' := univ)
    (D' := {∞}) preimage_univ.symm (by
      ext p
      exact (homeomorph G V).injective.eq_iff.symm)
  refine ⟨K', fun n j ↦ ?_⟩
  obtain ⟨h1, h2⟩ := K'.charMap_center_mem n j
  have h3 := K'.stabilizer_charMap_center n j
  obtain ⟨h4, -⟩ := hK n _ h1 h2
  have hst : ∀ p : OnePoint V, MulAction.stabilizer G (homeomorph G V p) =
      MulAction.stabilizer G p := fun p ↦ by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← he,
      (homeomorph G V).injective.eq_iff]
  rwa [hst, h3] at h4

end Complex

end RepSphere

end TopComb
