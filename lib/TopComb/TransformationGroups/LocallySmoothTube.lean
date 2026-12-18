module

public import TopComb.TransformationGroups.LocallySmooth
public import TopComb.TransformationGroups.Mostow
public import TopComb.TransformationGroups.SliceRestrict
public import TopComb.TransformationGroups.OrbitStructure

/-!
# Linear slices and linear tubes

Basic properties of the linear slices and locally smooth actions of G. E. Bredon, *Introduction
to Compact Transformation Groups* (Academic Press, 1972), Section IV.1 (`TopComb.IsLinearSlice`,
`TopComb.IsLocallySmooth`).

* `contRepMulAction`: the action `l • v = π(l) v` of a continuous representation;
* `isLinearSlice_of_isTube`: a tube `G ×_{G_x} V → X` about `G(x)`, with `G_x` acting on the
  finite-dimensional space `V` by a continuous representation, makes `[e, V]` a linear slice
  (every continuous representation of the compact group `G_x` is orthogonal in a suitable basis,
  Theorem 0.3.5);
* `IsLinearSlice.exists_zero`: the homeomorphism of a linear slice may be taken to send `x` to
  `0` (p. 171);
* `IsLinearSlice.exists_subset_nhds`: there are linear slices at `x` inside every neighborhood;
* `IsLinearSlice.smul`: translates of linear slices are linear slices;
* `IsLinearSlice.comap`, `IsLinearSlice.map`: linear slices are carried along equivariant
  embeddings and equivariant open embeddings; `isLocallySmooth_congr`: local smoothness is
  invariant under equivariant homeomorphisms; `IsLocallySmooth.subtype`: invariant open subsets
  of locally smooth `G`-spaces are locally smooth;
* `isLocallySmooth_iff_forall_exists_linearTube`: the book's definition (p. 170), a linear tube
  `G ×_H ℝᵐ → X` about each orbit, `H` acting orthogonally on `ℝᵐ`;
* `IsLocallySmooth.exists_fixedPoints_chart`: near a stationary point `x` the action is equivalent
  to an orthogonal action, and the fixed set corresponds to a linear subspace (p. 171);
  `IsLocallySmooth.exists_fixedPoints_homeomorph`: the fixed set is locally Euclidean.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function Metric

namespace TopComb

open TwistedProduct

/-! ### Actions of continuous representations -/

section ContRep

variable {L V : Type*} [Group L] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The action of a continuous representation.** `l • v = π(l) v`. It is a definition, to be
used through `letI`. -/
abbrev contRepMulAction (π : ContRepresentation ℝ L V) : MulAction L V where
  smul l v := π l v
  one_smul v := by
    change π 1 v = v
    rw [map_one]
    rfl
  mul_smul l l' v := by
    change π (l * l') v = π l (π l' v)
    rw [map_mul]
    rfl

theorem continuousSMul_of_contRepresentation [TopologicalSpace L] [MulAction L V]
    (π : ContRepresentation ℝ L V) (hπ : Continuous π) (hsmul : ∀ l v, l • v = π l v) :
    ContinuousSMul L V := by
  refine ⟨?_⟩
  simp_rw [hsmul]
  exact (hπ.comp continuous_fst).clm_apply continuous_snd

end ContRep

/-! ### Balls -/

section Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The homeomorphism `w ↦ r (1 + ‖w‖²)^(-1/2) w` of `F` onto the ball `B(0, r)`. -/
def ballHomeomorph {r : ℝ} (hr : 0 < r) : F ≃ₜ ball (0 : F) r :=
  Homeomorph.unitBall.trans
    (((Homeomorph.smulOfNeZero r hr.ne').image (ball (0 : F) 1)).trans
      (Homeomorph.setCongr (by
        change (fun w : F => (Units.mk0 r hr.ne') • w) '' ball (0 : F) 1 = ball (0 : F) r
        rw [image_smul, Units.smul_def, Units.val_mk0, smul_unitBall hr.ne',
          Real.norm_of_nonneg hr.le])))

theorem coe_ballHomeomorph {r : ℝ} (hr : 0 < r) (w : F) :
    (ballHomeomorph hr w : F) = (r * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
  change r • (Homeomorph.unitBall w : F) = _
  rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

/-- `ballHomeomorph` commutes with linear isometries. -/
theorem coe_ballHomeomorph_map {r : ℝ} (hr : 0 < r) (T : F →L[ℝ] F) (hT : ∀ w, ‖T w‖ = ‖w‖)
    (w : F) : (ballHomeomorph hr (T w) : F) = T (ballHomeomorph hr w) := by
  rw [coe_ballHomeomorph, coe_ballHomeomorph, hT, _root_.map_smul]

end Ball

/-! ### Linear slices from tubes -/

section Tube

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
theorem IsLinearSlice.isSlice {x : X} {S : Set X} (h : IsLinearSlice G x S) : IsSlice G x S :=
  h.1

omit [IsTopologicalGroup G] in
/-- The isotropy groups of a continuous action of a compact group on a `T₁` space are compact. -/
theorem compactSpace_stabilizer_of_t1 [T1Space X] (x : X) : CompactSpace (stabilizer G x) :=
  isCompact_iff_compactSpace.mp
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)).isCompact

/-- **Linear slices from tubes.** Let `G` be compact, `x ∈ X`, and let `G_x` act on a
finite-dimensional real normed space `V` by a continuous representation `π`. If
`φ : G ×_{G_x} V → X` is a tube about `G(x)` with `φ[e, v₀] = x`, then `φ[e, V]` is a linear slice
at `x`: `π` is equivalent to an orthogonal representation (Theorem 0.3.5 of Bredon, *Introduction
to Compact Transformation Groups*). The isotropy group may be given as any subgroup `H` equal to
`G_x`. -/
theorem isLinearSlice_of_isTube [T1Space X] {x : X} {H : Subgroup G} (hH : H = stabilizer G x)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MulAction H V]
    (π : ContRepresentation ℝ H V) (hπ : Continuous π) (hsmul : ∀ h v, h • v = π h v)
    {φ : TwistedProduct H V → X} (hφ : IsTube φ (orbit G x)) (v₀ : V) (hv₀ : φ (mk 1 v₀) = x) :
    IsLinearSlice G x (range fun v => φ (mk 1 v)) := by
  subst hH
  have := continuousSMul_of_contRepresentation π hπ hsmul
  have := compactSpace_stabilizer_of_t1 (G := G) x
  refine ⟨isSlice_of_isTube hφ rfl ⟨v₀, hv₀⟩, ?_⟩
  obtain ⟨m, ρ, c, hρ, hc⟩ := exists_orthogonalOp_of_contRepresentation π hπ
  have hβ : IsEmbedding fun v => φ (mk 1 v) := hφ.isOpenEmbedding.isEmbedding.comp
    (isClosedEmbedding_mk_one
      (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))).isEmbedding
  refine ⟨m, ρ, hβ.toHomeomorph.symm.trans c.toHomeomorph, hρ, fun h w => ?_⟩
  have hcs : c.symm (orthogonalOp ρ h w) = π h (c.symm w) := by
    rw [c.symm_apply_eq, hc, c.apply_symm_apply]
  change φ (mk 1 (c.symm (orthogonalOp ρ h w))) = (h : G) • φ (mk 1 (c.symm w))
  rw [hcs, ← hsmul, mk_one_smul, hφ.equivariant]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- The point `x` corresponds to a fixed point of the representation of a linear slice. -/
theorem IsLinearSlice.orthogonalOp_apply_self {x : X} {S : Set X} {m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (e.symm v : X))
    (hx : x ∈ S) (h : stabilizer G x) : orthogonalOp ρ h (e ⟨x, hx⟩) = e ⟨x, hx⟩ := by
  apply e.symm.injective
  apply Subtype.ext
  rw [he, e.symm_apply_apply]
  exact h.2

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- **Normalizing a linear slice** (Bredon, *Introduction to Compact Transformation Groups*,
p. 171). The homeomorphism `e : S ≃ₜ ℝᵐ` of a linear slice may be taken with `e(x) = 0`: the
translation of `ℝᵐ` moving `e(x)` to `0` is equivariant, since `e(x)` is fixed by `G_x`. -/
theorem IsLinearSlice.exists_zero {x : X} {S : Set X} (h : IsLinearSlice G x S) :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
      (e : S ≃ₜ EuclideanSpace ℝ (Fin m)), Continuous ρ ∧
      (∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
        ((e.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (e.symm v : X)) ∧
      e ⟨x, h.1.mem⟩ = 0 := by
  obtain ⟨hS, m, ρ, e, hρ, he⟩ := h
  set v₀ := e ⟨x, hS.mem⟩
  have hfix := IsLinearSlice.orthogonalOp_apply_self he hS.mem
  refine ⟨m, ρ, e.trans (Homeomorph.addRight (-v₀)), hρ, fun h v => ?_, ?_⟩
  · change ((e.symm (orthogonalOp ρ h v + -(-v₀)) : S) : X) = (h : G) • (e.symm (v + -(-v₀)) : X)
    have hf : orthogonalOp ρ h v₀ = v₀ := hfix h
    rw [neg_neg]
    conv_lhs => rw [← hf, ← map_add, he]
  · simp [v₀]

/-- The orthogonal action of a continuous representation preserves norms. -/
theorem norm_orthogonalOp_apply {L : Type*} [Group L] {m : ℕ}
    (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (l : L) (v : EuclideanSpace ℝ (Fin m)) :
    ‖orthogonalOp ρ l v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ l) v

variable [T1Space X]

/-- **Small linear slices.** A linear slice at `x` contains a linear slice at `x` inside any
neighborhood of `x`: the part of the slice corresponding to a small ball about `0 = e(x)`. -/
theorem IsLinearSlice.exists_subset_nhds {x : X} {S : Set X} (h : IsLinearSlice G x S)
    {U : Set X} (hU : U ∈ 𝓝 x) : ∃ S' ⊆ S ∩ U, IsLinearSlice G x S' := by
  obtain ⟨m, ρ, e, hρ, he, hx⟩ := h.exists_zero
  have hc : Continuous fun v => (e.symm v : X) := continuous_subtype_val.comp e.symm.continuous
  have h0 : (e.symm 0 : X) = x := by rw [← hx, e.symm_apply_apply]
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ball (0 : EuclideanSpace ℝ (Fin m)) r ⊆
      (fun v => (e.symm v : X)) ⁻¹' U :=
    Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds (by rwa [h0]))
  set β : ball (0 : EuclideanSpace ℝ (Fin m)) r → X := fun u => (e.symm u : X) with hβdef
  have hβ : IsEmbedding β :=
    (IsEmbedding.subtypeVal.comp e.symm.isEmbedding).comp IsEmbedding.subtypeVal
  obtain ⟨W', hW', hW'eq⟩ : ∃ W' : Set X, IsOpen W' ∧
      ((↑) : S → X) ⁻¹' W' = e ⁻¹' ball 0 r :=
    isOpen_induced_iff.mp (isOpen_ball.preimage e.continuous)
  have hmemW' : ∀ s : S, (s : X) ∈ W' ↔ e s ∈ ball 0 r := fun s => by
    rw [← mem_preimage, ← mem_preimage, ← hW'eq, mem_preimage]
  set W : Set X := ⋃ k : stabilizer G x, (k : G) • W' with hWdef
  have hW : IsOpen W := isOpen_iUnion fun k => hW'.smul _
  have hxW : x ∈ W := mem_iUnion.mpr ⟨1, by
    rw [Subgroup.coe_one, one_smul]
    exact (hmemW' ⟨x, h.1.mem⟩).mpr (by rw [hx]; exact mem_ball_self hr)⟩
  have hWinv : ∀ k ∈ stabilizer G x, ∀ w ∈ W, k • w ∈ W := by
    intro k hk w hw
    obtain ⟨k', hk'⟩ := mem_iUnion.mp hw
    obtain ⟨w', hw', rfl⟩ := mem_smul_set.mp hk'
    refine mem_iUnion.mpr ⟨⟨k, hk⟩ * k', ?_⟩
    rw [Subgroup.coe_mul, mul_smul]
    exact smul_mem_smul_set (smul_mem_smul_set hw')
  have hTeq : S ∩ W = range β := by
    ext y
    constructor
    · rintro ⟨hyS, hyW⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hyW
      obtain ⟨w', hw', rfl⟩ := mem_smul_set.mp hk
      have hw'S : w' ∈ S := by
        have := h.1.smul_mem ((stabilizer G x).inv_mem k.2) hyS
        rwa [inv_smul_smul] at this
      have hball : e ⟨w', hw'S⟩ ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r :=
        (hmemW' ⟨w', hw'S⟩).mp hw'
      refine ⟨⟨orthogonalOp ρ k (e ⟨w', hw'S⟩), ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_orthogonalOp_apply]
        exact mem_ball_zero_iff.mp hball
      · change (e.symm (orthogonalOp ρ k (e ⟨w', hw'S⟩)) : X) = (k : G) • w'
        rw [he, e.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      refine ⟨(e.symm u).2, mem_iUnion.mpr ⟨1, ?_⟩⟩
      rw [Subgroup.coe_one, one_smul]
      exact (hmemW' (e.symm u)).mpr (by rw [e.apply_symm_apply]; exact u.2)
  have hT : IsSlice G x (range β) := hTeq ▸ h.1.inter_isOpen hW hxW hWinv
  refine ⟨range β, ?_, hT, m, ρ, hβ.toHomeomorph.symm.trans (ballHomeomorph hr).symm, hρ,
    fun k v => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨(e.symm u).2, hrU u.2⟩
  · change (e.symm (ballHomeomorph hr (orthogonalOp ρ k v) : EuclideanSpace ℝ (Fin m)) : X) =
      (k : G) • (e.symm (ballHomeomorph hr v : EuclideanSpace ℝ (Fin m)) : X)
    rw [coe_ballHomeomorph_map hr (orthogonalOp ρ k) (norm_orthogonalOp_apply ρ k), he]

/-- Conjugation `k ↦ g⁻¹ k g`, from the isotropy group of `g • x` to that of `x`. -/
def stabilizerSMulHom (g : G) (x : X) : stabilizer G (g • x) →* stabilizer G x where
  toFun k := ⟨g⁻¹ * k * g, by
    have : (k : G) • g • x = g • x := k.2
    rw [mem_stabilizer_iff, mul_smul, mul_smul, this, inv_smul_smul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' k k' := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

omit [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X] [T1Space X] in
theorem continuous_stabilizerSMulHom (g : G) (x : X) : Continuous (stabilizerSMulHom g x) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- **Translates of linear slices** (Corollary II.4.3 of Bredon, *Introduction to Compact
Transformation Groups*, for linear slices). If `S` is a linear slice at `x`, then `g S` is a linear
slice at `g x`. -/
theorem IsLinearSlice.smul {x : X} {S : Set X} (h : IsLinearSlice G x S) (g : G) :
    IsLinearSlice G (g • x) (g • S) := by
  obtain ⟨hS, m, ρ, e, hρ, he⟩ := h
  set β : S → X := fun s => g • (s : X) with hβdef
  have hβ : IsEmbedding β :=
    (Homeomorph.smul g).isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range β = g • S := by
    ext y
    simp [β, mem_smul_set]
  let E : S ≃ₜ (g • S : Set X) := hβ.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨hS.smul g, m, ρ.comp (stabilizerSMulHom g x), E.symm.trans e,
    hρ.comp (continuous_stabilizerSMulHom g x), fun k v => ?_⟩
  change g • (e.symm (orthogonalOp ρ (stabilizerSMulHom g x k) v) : X) =
    (k : G) • g • (e.symm v : X)
  rw [he, smul_smul, smul_smul]
  change (g * (g⁻¹ * k * g)) • _ = _
  rw [show g * (g⁻¹ * (k : G) * g) = k * g by group]

/-! ### Equivariant embeddings -/

section Embedding

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T1Space Y]
  {f : Y → X}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [ContinuousSMul G X] [T1Space X] [TopologicalSpace Y] [ContinuousSMul G Y] [T1Space Y] in
theorem stabilizer_eq_of_injective (hfi : Injective f) (hfe : ∀ (g : G) y, f (g • y) = g • f y)
    (y : Y) : stabilizer G (f y) = stabilizer G y := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hfe, hfi.eq_iff]

/-- **Slices along equivariant maps.** The preimage of a slice at `f(y)` under a continuous,
injective, equivariant map `f` is a slice at `y`. -/
theorem IsSlice.comap (hf : Continuous f) (hfi : Injective f)
    (hfe : ∀ (g : G) y, f (g • y) = g • f y) {y : Y} {S : Set X} (hS : IsSlice G (f y) S) :
    IsSlice G y (f ⁻¹' S) := by
  obtain ⟨h1, h2, h3, h4⟩ := (isSlice_iff hS.mem).mp hS
  have hst := stabilizer_eq_of_injective hfi hfe (G := G) y
  have hsat : (univ : Set G) • (f ⁻¹' S) = f ⁻¹' ((univ : Set G) • S) := by
    ext z
    simp only [mem_univ_smul_iff, mem_preimage, hfe]
  refine (isSlice_iff (S := f ⁻¹' S) hS.mem).mpr ⟨fun z hz hcl => ?_, ?_, fun k hk s hs => ?_,
    fun g s hs hgs => ?_⟩
  · rw [hsat] at hz
    exact h1 _ hz (hf.closure_preimage_subset S hcl)
  · rw [hsat]
    exact h2.preimage hf
  · rw [mem_preimage, hfe]
    exact h3 k (hst ▸ hk) _ hs
  · rw [mem_preimage, hfe] at hgs
    exact hst ▸ h4 g _ hs hgs

/-- **Linear slices along equivariant embeddings.** If `f : Y → X` is an equivariant embedding
and `S ⊆ f(Y)` is a linear slice at `f(y)`, then `f⁻¹(S)` is a linear slice at `y`. -/
theorem IsLinearSlice.comap (hf : IsEmbedding f) (hfe : ∀ (g : G) y, f (g • y) = g • f y)
    {y : Y} {S : Set X} (hS : IsLinearSlice G (f y) S) (hSf : S ⊆ range f) :
    IsLinearSlice G y (f ⁻¹' S) := by
  obtain ⟨hS, m, ρ, e, hρ, he⟩ := hS
  have hst := stabilizer_eq_of_injective hf.injective hfe (G := G) y
  set β : (f ⁻¹' S : Set Y) → X := fun z => f z with hβdef
  have hβ : IsEmbedding β := hf.comp IsEmbedding.subtypeVal
  have hrange : range β = S := by
    refine Subset.antisymm (by rintro _ ⟨z, rfl⟩; exact z.2) fun s hs => ?_
    obtain ⟨z, rfl⟩ := hSf hs
    exact ⟨⟨z, hs⟩, rfl⟩
  let E : (f ⁻¹' S : Set Y) ≃ₜ S := hβ.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hE : ∀ s : S, f (E.symm s) = s := fun s => congrArg Subtype.val (E.apply_symm_apply s)
  refine ⟨hS.comap hf.continuous hf.injective hfe, m, ρ.comp (Subgroup.inclusion hst.ge),
    E.trans e, hρ.comp (continuous_subtype_val.subtype_mk _), fun k v => hf.injective ?_⟩
  change f (E.symm (e.symm (orthogonalOp ρ (Subgroup.inclusion hst.ge k) v))) =
    f ((k : G) • (E.symm (e.symm v) : Y))
  rw [hE, hfe, hE, he]
  rfl

/-- **Slices along equivariant open embeddings.** The image of a slice at `x` under an
equivariant open embedding `f` is a slice at `f(x)`. -/
theorem IsSlice.map {f : X → Y} (hf : IsOpenEmbedding f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    {x : X} {S : Set X} (hS : IsSlice G x S) : IsSlice G (f x) (f '' S) := by
  obtain ⟨h1, h2, h3, h4⟩ := (isSlice_iff hS.mem).mp hS
  have hst := stabilizer_eq_of_injective hf.injective hfe (G := G) x
  have hsat : (univ : Set G) • (f '' S) = f '' ((univ : Set G) • S) := by
    ext w
    simp only [mem_univ_smul_iff, mem_image]
    constructor
    · rintro ⟨g, z, hz, hzw⟩
      exact ⟨g • z, ⟨g, by rwa [inv_smul_smul]⟩, by rw [hfe, hzw, smul_inv_smul]⟩
    · rintro ⟨z, ⟨g, hg⟩, rfl⟩
      exact ⟨g, g⁻¹ • z, hg, hfe _ _⟩
  refine (isSlice_iff (S := f '' S) (mem_image_of_mem f hS.mem)).mpr
    ⟨fun w hw hcl => ?_, ?_, fun k hk w hw => ?_, fun g w hw hgw => ?_⟩
  · rw [hsat] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine mem_image_of_mem f (h1 z hz ?_)
    rw [hf.isEmbedding.closure_eq_preimage_closure_image]
    exact hcl
  · rw [hsat]
    exact hf.isOpenMap _ h2
  · obtain ⟨z, hz, rfl⟩ := hw
    rw [← hfe]
    exact mem_image_of_mem f (h3 k (hst ▸ hk) z hz)
  · obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨z', hz', hz'eq⟩ := hgw
    rw [← hfe] at hz'eq
    rw [hf.injective hz'eq] at hz'
    exact hst ▸ h4 g z hz hz'

/-- **Linear slices along equivariant open embeddings.** The image of a linear slice at `x` under
an equivariant open embedding `f` is a linear slice at `f(x)`. -/
theorem IsLinearSlice.map {f : X → Y} (hf : IsOpenEmbedding f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) {x : X} {S : Set X} (hS : IsLinearSlice G x S) :
    IsLinearSlice G (f x) (f '' S) := by
  obtain ⟨hS, m, ρ, e, hρ, he⟩ := hS
  have hst := stabilizer_eq_of_injective hf.injective hfe (G := G) x
  set β : S → Y := fun s => f s with hβdef
  have hβ : IsEmbedding β := hf.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range β = f '' S := by
    ext w
    simp [β]
  let E : S ≃ₜ (f '' S : Set Y) := hβ.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨hS.map hf hfe, m, ρ.comp (Subgroup.inclusion hst.le), E.symm.trans e,
    hρ.comp (continuous_subtype_val.subtype_mk _), fun k v => ?_⟩
  change f (e.symm (orthogonalOp ρ (Subgroup.inclusion hst.le k) v)) =
    (k : G) • f (e.symm v)
  rw [← hfe, he]
  rfl

/-- **Invariance under equivalence.** Local smoothness is invariant under equivariant
homeomorphisms. -/
theorem isLocallySmooth_congr (f : X ≃ₜ Y) (hfe : ∀ (g : G) x, f (g • x) = g • f x) :
    IsLocallySmooth G X ↔ IsLocallySmooth G Y := by
  have hfe' : ∀ (g : G) y, f.symm (g • y) = g • f.symm y := fun g y => by
    rw [f.symm_apply_eq, hfe, f.apply_symm_apply]
  constructor
  · intro hX y
    obtain ⟨S, hS⟩ := hX (f.symm y)
    exact ⟨_, by simpa using hS.map f.isOpenEmbedding hfe⟩
  · intro hY x
    obtain ⟨S, hS⟩ := hY (f x)
    exact ⟨_, by simpa using hS.map f.symm.isOpenEmbedding hfe'⟩

end Embedding

/-- **Invariant open subspaces.** An invariant open subset of a locally smooth `G`-space is
locally smooth. -/
theorem IsLocallySmooth.subtype (hX : IsLocallySmooth G X) (U : SubMulAction G X)
    (hU : IsOpen (U : Set X)) : IsLocallySmooth G U := by
  intro y
  obtain ⟨S, hS⟩ := hX y
  obtain ⟨S', hS'S, hS'⟩ := hS.exists_subset_nhds (hU.mem_nhds y.2)
  refine ⟨_, hS'.comap (f := ((↑) : U → X)) IsEmbedding.subtypeVal (fun _ _ => rfl) ?_⟩
  rw [Subtype.range_coe]
  exact fun z hz => (hS'S hz).2

/-! ### Linear tubes -/

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T1Space X] in
/-- **The tube of a linear slice.** For a linear slice `S` at `x`, with `e : S ≃ₜ ℝᵐ` carrying the
action of `G_x` to the orthogonal representation `ρ`, the map `G ×_{G_x} ℝᵐ → X`,
`[g, v] ↦ g e⁻¹(v)`, is a linear tube about `G(x)` sending `[e, e(x)]` to `x`. -/
theorem IsLinearSlice.exists_linearTube {x : X} {S : Set X} (h : IsLinearSlice G x S) :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      letI := orthogonalMulAction ρ
      ∃ φ : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m)) → X,
        IsTube φ (orbit G x) ∧ φ (mk 1 0) = x := by
  obtain ⟨m, ρ, e, hρ, he, hx⟩ := h.exists_zero
  obtain ⟨-, hS, ht⟩ := h.1
  let _ := orthogonalMulAction ρ
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS.subset
  let e' : EuclideanSpace ℝ (Fin m) ≃ₜ T := e.symm
  have he' : ∀ (k : stabilizer G x) v, e' (k • v) = k • e' v := fun k v => Subtype.ext (he k v)
  let E := mapHomeomorph e' he'
  refine ⟨m, ρ, hρ, twistedSMul T ∘ E, ⟨isOrbitOfType_orbit_stabilizer x, fun g z => ?_,
    ht.isOpenEmbedding.comp E.isOpenEmbedding, ?_⟩, ?_⟩
  · change twistedSMul T (TwistedProduct.map e' he' (g • z)) =
      g • twistedSMul T (TwistedProduct.map e' he' z)
    rw [TwistedProduct.map_smul, twistedSMul_smul]
  · rw [range_comp, E.range_coe, image_univ]
    exact ht.subset_range
  · change twistedSMul T (TwistedProduct.map e' he' (mk 1 0)) = x
    rw [TwistedProduct.map_mk, twistedSMul_mk, one_smul]
    change (e.symm 0 : X) = x
    rw [← hx, e.symm_apply_apply]

/-- **Locally smooth actions through linear tubes** (Bredon, *Introduction to Compact
Transformation Groups*, p. 170). A `G`-space `X` (`G` compact) is locally smooth if and only if
there is a linear tube about each orbit: a tube `G ×_H ℝᵐ → X` (`TopComb.IsTube`) about the orbit,
for a subgroup `H` acting orthogonally on `ℝᵐ` by a continuous `ρ : H →* O(m)`. -/
theorem isLocallySmooth_iff_forall_exists_linearTube :
    IsLocallySmooth G X ↔ ∀ x : X, ∃ (H : Subgroup G) (m : ℕ)
      (ρ : H →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      letI := orthogonalMulAction ρ
      ∃ φ : TwistedProduct H (EuclideanSpace ℝ (Fin m)) → X, IsTube φ (orbit G x) := by
  constructor
  · intro hX x
    obtain ⟨S, hS⟩ := hX x
    obtain ⟨m, ρ, hρ, φ, hφ, -⟩ := hS.exists_linearTube
    exact ⟨_, m, ρ, hρ, φ, hφ⟩
  · intro hT x
    obtain ⟨H, m, ρ, hρ, φ, hφ⟩ := hT x
    let _ := orthogonalMulAction ρ
    have := continuousSMul_orthogonalMulAction ρ hρ
    obtain ⟨z, hz⟩ := hφ.subset_range (mem_orbit_self x)
    obtain ⟨g, v, rfl⟩ := mk_surjective z
    set y := φ (mk 1 v) with hydef
    have hxy : x = g • y := by rw [← hz, mk_eq_smul_mk_one, hφ.equivariant]
    have hstab : stabilizer G y = (stabilizer H v).map H.subtype := by
      rw [← stabilizer_mk_one]
      ext k
      rw [mem_stabilizer_iff, mem_stabilizer_iff, hydef, ← hφ.equivariant,
        hφ.isOpenEmbedding.injective.eq_iff]
    have hle : stabilizer G y ≤ H := by
      rw [hstab]
      exact Subgroup.map_subtype_le _
    obtain ⟨z', hz', c, hc⟩ := hφ.isOrbitOfType
    have hy : y ∈ orbit G z' := by
      rw [← hz', hxy, orbit_smul]
      exact mem_orbit_self y
    obtain ⟨d, hd⟩ := hy
    have hconj : H.map (MulAut.conj (d * c)).toMonoidHom = stabilizer G y := by
      rw [← hd, stabilizer_smul_eq_stabilizer_map_conj, hc, Subgroup.map_map]
      congr 1
      ext k
      simp [MulAut.conj_apply, mul_assoc]
    have hHy : H = stabilizer G y := eq_of_le_of_map_conj_eq
      (TauCeti.isClosed_stabilizer (x := y) (continuous_id.smul continuous_const)) hle hconj
    have hφy : IsTube φ (orbit G y) := by
      rwa [hxy, orbit_smul] at hφ
    have hS := isLinearSlice_of_isTube hHy (orthogonalContRep ρ) (continuous_orthogonalContRep hρ)
      (fun _ _ => rfl) hφy v rfl
    rw [hxy]
    exact ⟨_, hS.smul g⟩

/-! ### Stationary points -/

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T1Space X] in
/-- **Locally smooth actions near a stationary point** (Bredon, *Introduction to Compact
Transformation Groups*, p. 171). If `X` is locally smooth and `x` is a stationary point, then a
neighborhood of `x` is equivalent to an orthogonal action: there are an invariant open set
`U ∋ x`, a continuous `ρ : G →* O(m)` and a homeomorphism `f : U ≃ₜ ℝᵐ` with `f(x) = 0` carrying
the action of `G` to `ρ`. The fixed set `X^G` corresponds to the linear subspace of `ρ`-fixed
vectors, so `X^G` is a topological submanifold of `X`. -/
theorem IsLocallySmooth.exists_fixedPoints_chart (hX : IsLocallySmooth G X) {x : X}
    (hx : ∀ g : G, g • x = x) :
    ∃ (U : Set X) (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (f : U ≃ₜ EuclideanSpace ℝ (Fin m)), IsOpen U ∧ Continuous ρ ∧
      (∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
        ((f.symm (orthogonalOp ρ g v) : U) : X) = g • (f.symm v : X)) ∧
      (∃ hxU : x ∈ U, f ⟨x, hxU⟩ = 0) ∧
      ∀ y : U, (∀ g : G, g • (y : X) = y) ↔ ∀ g : G, orthogonalOp ρ g (f y) = f y := by
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let ι : G →* stabilizer G x :=
    { toFun g := ⟨g, hx g⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hι : Continuous ι := continuous_id.subtype_mk _
  have hopen : IsOpen S := by
    obtain ⟨-, hS', ht⟩ := hS.1
    have hR := ht.isOpenEmbedding.isOpen_range
    rw [range_twistedSMul] at hR
    convert hR using 1
    refine Subset.antisymm (subset_saturation S) fun y hy => ?_
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hy
    have := hS.1.smul_mem (show g ∈ stabilizer G x from hx g) hg
    rwa [smul_inv_smul] at this
  have he' : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp (ρ.comp ι) g v) : S) : X) = g • (e.symm v : X) :=
    fun g v => he (ι g) v
  refine ⟨S, m, ρ.comp ι, e, hopen, hρ.comp hι, he', ⟨hS.1.mem, hx0⟩, fun y => ?_⟩
  refine forall_congr' fun g => ?_
  conv_lhs => rw [← e.symm_apply_apply y, ← he']
  rw [← Subtype.ext_iff, e.symm.injective.eq_iff]

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T1Space X] in
/-- **The fixed set is locally Euclidean** (Bredon, *Introduction to Compact Transformation
Groups*, p. 171). In a locally smooth `G`-space, every stationary point `x` has an open
neighborhood `U` such that `U ∩ X^G` is homeomorphic to some `ℝᵏ`. -/
theorem IsLocallySmooth.exists_fixedPoints_homeomorph (hX : IsLocallySmooth G X) {x : X}
    (hx : x ∈ fixedPoints G X) :
    ∃ (U : Set X) (k : ℕ), IsOpen U ∧ x ∈ U ∧
      Nonempty ((U ∩ fixedPoints G X : Set X) ≃ₜ EuclideanSpace ℝ (Fin k)) := by
  obtain ⟨U, m, ρ, f, hU, -, hf, ⟨hxU, -⟩, hfix⟩ := hX.exists_fixedPoints_chart hx
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    ⨅ g : G, LinearMap.ker ((orthogonalOp ρ g : _ →L[ℝ] _).toLinearMap - LinearMap.id)
  have hV : ∀ w, w ∈ V ↔ ∀ g : G, orthogonalOp ρ g w = w := fun w => by
    simp [V, sub_eq_zero]
  set β : V → X := fun w => (f.symm w : X) with hβdef
  have hβ : IsEmbedding β :=
    (IsEmbedding.subtypeVal.comp f.symm.isEmbedding).comp IsEmbedding.subtypeVal
  have hrange : range β = U ∩ fixedPoints G X := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(f.symm w).2, fun g => ?_⟩
      have := (hfix (f.symm w)).mpr (by rw [f.apply_symm_apply]; exact (hV w).mp w.2)
      exact this g
    · rintro ⟨hyU, hyfix⟩
      refine ⟨⟨f ⟨y, hyU⟩, (hV _).mpr ((hfix ⟨y, hyU⟩).mp hyfix)⟩, ?_⟩
      change (f.symm (f ⟨y, hyU⟩) : X) = y
      rw [f.symm_apply_apply]
  exact ⟨U, Module.finrank ℝ V, hU, hxU, ⟨(hβ.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).symm.trans
      (ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm).toHomeomorph⟩⟩

end Tube

end TopComb
