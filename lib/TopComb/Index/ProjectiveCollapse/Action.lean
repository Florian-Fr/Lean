module

public import TopComb.Index.OrbitDegree.LocallyLinear
public import TopComb.Index.OrbitDegree.FixedDimension
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# An involution of the complex projective plane

The group `{1, -1}` acts on the complex projective plane by `u [z₀ : z₁ : z₂] = [z₀ : u z₁ : u z₂]`.
The fixed set consists of the point `[1 : 0 : 0]` and of the line `z₀ = 0`. So its dimension is at
least `2`; the line and the point have different dimensions. The group acts on
`V = ℝ ⊕ ℂ²` by `u (a, w) = (a, u w)`, and the fixed set in the unit sphere `S⁴` of `V` consists of
two points.

* `TopComb.ProjectiveCollapse.Source`: the projective plane with this action;
* `TopComb.ProjectiveCollapse.isLocallyLinear_source`: the action is smooth and locally linear;
* `TopComb.ProjectiveCollapse.mem_fixed_iff`: the fixed set;
* `TopComb.ProjectiveCollapse.two_le_coveringDim_fixed`,
  `TopComb.ProjectiveCollapse.coveringDim_fixed_target`: the dimensions of the fixed sets.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Metric Module MulAction TauCeti TopComb.OrbitDegree
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace TopComb.ProjectiveCollapse

/-! ### The projective plane -/

/-- The complex projective plane. -/
def Source : Type := ℙ ℂ (Fin 3 → ℂ)

instance : TopologicalSpace Source := inferInstanceAs (TopologicalSpace (ℙ ℂ (Fin 3 → ℂ)))

instance : T2Space Source := inferInstanceAs (T2Space (ℙ ℂ (Fin 3 → ℂ)))

instance : CompactSpace Source := inferInstanceAs (CompactSpace (ℙ ℂ (Fin 3 → ℂ)))

instance : SecondCountableTopology Source :=
  inferInstanceAs (SecondCountableTopology (ℙ ℂ (Fin 3 → ℂ)))

instance : ChartedSpace (Fin 2 → ℂ) Source :=
  inferInstanceAs (ChartedSpace (Fin 2 → ℂ) (ℙ ℂ (Fin (2 + 1) → ℂ)))

instance : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ Source :=
  have : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ (ℙ ℂ (Fin (2 + 1) → ℂ)) := inferInstance
  IsManifold.restrictScalars ℝ this

instance : SimplyConnectedSpace Source :=
  (ComplexProjectiveSpace.homeomorphProjectivization 2).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The point `[v]`. -/
def pt (v : Fin 3 → ℂ) (hv : v ≠ 0) : Source := Projectivization.mk ℂ v hv

theorem exists_pt (x : Source) : ∃ v hv, x = pt v hv :=
  ⟨_, Projectivization.rep_ne_zero x, (Projectivization.mk_rep x).symm⟩

theorem pt_eq_pt_iff {v w : Fin 3 → ℂ} {hv : v ≠ 0} {hw : w ≠ 0} :
    pt v hv = pt w hw ↔ ∃ c : ℂ, c • w = v := Projectivization.mk_eq_mk_iff' ℂ _ _ _ _

/-! ### The action -/

/-- The linear map `(z₀, z₁, z₂) ↦ (z₀, u z₁, u z₂)`. -/
def flip (u : ℤˣ) : (Fin 3 → ℂ) →ₗ[ℂ] Fin 3 → ℂ where
  toFun v := ![v 0, ((u : ℤ) : ℂ) * v 1, ((u : ℤ) : ℂ) * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

theorem flip_one (v : Fin 3 → ℂ) : flip 1 v = v := by ext i; fin_cases i <;> simp [flip]

theorem flip_mul (u u' : ℤˣ) (v : Fin 3 → ℂ) : flip (u * u') v = flip u (flip u' v) := by
  ext i; fin_cases i <;> simp [flip, mul_assoc]

theorem flip_injective (u : ℤˣ) : Function.Injective (flip u) :=
  Function.LeftInverse.injective (g := flip u⁻¹) fun v => by
    rw [← flip_mul, inv_mul_cancel, flip_one]

instance : MulAction ℤˣ Source where
  smul u x := Projectivization.map (flip u) (flip_injective u) x
  one_smul x := by
    obtain ⟨v, hv, rfl⟩ := exists_pt x
    exact pt_eq_pt_iff.2 ⟨1, by rw [flip_one, one_smul]⟩
  mul_smul u u' x := by
    obtain ⟨v, hv, rfl⟩ := exists_pt x
    exact pt_eq_pt_iff.2 ⟨1, by rw [flip_mul, one_smul]⟩

theorem smul_pt (u : ℤˣ) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    u • pt v hv = pt (flip u v) ((map_ne_zero_iff _ (flip_injective u)).2 hv) := rfl

instance : ContMDiffConstSMul 𝓘(ℝ, Fin 2 → ℂ) ∞ ℤˣ Source where
  contMDiff_const_smul u := by
    have h : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞
        (Projectivization.map (flip u) (flip_injective u)) :=
      Projectivization.contMDiff_map (m := 2) (n := 2) (flip u) (flip_injective u) ∞
    have h' := h.restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at h'
    exact h'

instance : ContinuousConstSMul ℤˣ Source :=
  ⟨fun u => (contMDiff_const_smul (I := 𝓘(ℝ, Fin 2 → ℂ)) (n := ∞) u).continuous⟩

/-- The action is locally linear, since it is smooth. -/
theorem isLocallyLinear_source : IsLocallyLinear ℤˣ Source :=
  isLocallyLinear_of_contMDiff 𝓘(ℝ, Fin 2 → ℂ)

/-- A point `[z₀ : z₁ : z₂]` is fixed by `-1` if and only if `z₀ = 0` or `z₁ = z₂ = 0`. -/
theorem neg_one_smul_eq_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    (-1 : ℤˣ) • pt v hv = pt v hv ↔ v 0 = 0 ∨ v 1 = 0 ∧ v 2 = 0 := by
  rw [smul_pt, pt_eq_pt_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : c * v 0 = v 0 := by simpa [flip] using congrFun hc 0
    have h1 : c * v 1 = -v 1 := by simpa [flip] using congrFun hc 1
    have h2 : c * v 2 = -v 2 := by simpa [flip] using congrFun hc 2
    by_cases h : v 0 = 0
    · exact .inl h
    · have hc1 : c = 1 := mul_right_cancel₀ h (h0.trans (one_mul _).symm)
      rw [hc1, one_mul] at h1 h2
      exact .inr ⟨self_eq_neg.1 h1, self_eq_neg.1 h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨-1, by ext i; fin_cases i <;> simp [flip, h]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [flip, h1, h2]⟩

theorem mem_fixed_iff (x : Source) :
    x ∈ fixedSubMulAction (⊤ : Subgroup ℤˣ) Source ↔ (-1 : ℤˣ) • x = x := by
  refine ⟨fun h => h _ (Subgroup.mem_top _), fun h u _ => ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ x
  · exact h

/-- The isotropy groups are the trivial group and the whole group. -/
theorem stabilizer_eq (x : Source) : stabilizer ℤˣ x = ⊥ ∨ stabilizer ℤˣ x = ⊤ := by
  by_cases h : (-1 : ℤˣ) • x = x
  · exact .inr ((Subgroup.eq_top_iff' _).2 fun u => (mem_fixed_iff x).2 h u (Subgroup.mem_top u))
  · refine .inl ((Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_)
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · exact (h hu).elim

/-- The point `[1 : 1 : 0]`, whose isotropy group is trivial. -/
def freePoint : Source := pt ![1, 1, 0] fun h => one_ne_zero (congrFun h 0)

theorem stabilizer_freePoint : stabilizer ℤˣ freePoint = ⊥ := by
  refine (stabilizer_eq _).resolve_right fun h => ?_
  have h1 : (-1 : ℤˣ) • freePoint = freePoint := mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top _)
  simp [freePoint, neg_one_smul_eq_iff] at h1

/-- The points `[0 : 1 : z]` of the fixed line. -/
def line (z : ℂ) : fixedSubMulAction (⊤ : Subgroup ℤˣ) Source :=
  ⟨pt ![0, 1, z] fun h => one_ne_zero (congrFun h 1),
    (mem_fixed_iff _).2 ((neg_one_smul_eq_iff _ _).2 (.inl rfl))⟩

theorem line_injective : Function.Injective line := fun z z' h => by
  obtain ⟨c, hc⟩ := pt_eq_pt_iff.1 (congrArg Subtype.val h)
  have h1 : c * 1 = 1 := congrFun hc 1
  have h2 : c * z' = z := congrFun hc 2
  rw [← h2, ← mul_one c, h1, one_mul]

theorem continuous_line : Continuous line :=
  Continuous.subtype_mk (Projectivization.continuous_mk (by fun_prop) _) _

/-- **The dimension of the fixed set** in the projective plane is at least `2`. -/
theorem two_le_coveringDim_fixed :
    (2 : ℕ) ≤ coveringDim (fixedSubMulAction (⊤ : Subgroup ℤˣ) Source) := by
  have h1 : MetrizableSpace Source := isLocallyLinear_source.metrizableSpace
  exact le_coveringDim_of_injOn (isCompact_closedBall (0 : ℂ) 1) isOpen_ball ball_subset_closedBall
    (f := fun z => (line z : Source)) (continuous_subtype_val.comp continuous_line)
    (Subtype.val_injective.comp line_injective).injOn (mem_ball_self one_pos)
    (Complex.finrank_real_complex ▸ isLocallyEuclideanAt_of_chartedSpace (E := ℂ) (0 : ℂ))
    (image_subset_iff.2 fun z _ => (line z).2)

/-! ### The representation -/

/-- The representation `V = ℝ ⊕ ℂ²`. -/
abbrev Rep : Type := WithLp 2 (ℝ × EuclideanSpace ℂ (Fin 2))

theorem rep_ext {v w : Rep} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- The isometry `(a, w) ↦ (a, u w)`. -/
def repEquiv (u : ℤˣ) : Rep ≃ₗᵢ[ℝ] Rep where
  toFun v := WithLp.toLp 2 (v.fst, ((u : ℤ) : ℝ) • v.snd)
  invFun v := WithLp.toLp 2 (v.fst, ((u : ℤ) : ℝ) • v.snd)
  map_add' v w := rep_ext rfl (smul_add _ v.snd w.snd)
  map_smul' c v := rep_ext rfl (smul_comm _ c v.snd)
  left_inv v := rep_ext rfl (by rcases Int.units_eq_one_or u with rfl | rfl <;> simp)
  right_inv v := rep_ext rfl (by rcases Int.units_eq_one_or u with rfl | rfl <;> simp)
  norm_map' v := by
    change ‖WithLp.toLp 2 (v.fst, ((u : ℤ) : ℝ) • v.snd)‖ = ‖v‖
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The representation of `{1, -1}` on `ℝ ⊕ ℂ²` by `u (a, w) = (a, u w)`. -/
def rep : ℤˣ →* (Rep ≃ₗᵢ[ℝ] Rep) where
  toFun := repEquiv
  map_one' := LinearIsometryEquiv.ext fun v => rep_ext rfl (by simp [repEquiv])
  map_mul' u u' := LinearIsometryEquiv.ext fun v => rep_ext rfl (by simp [repEquiv, mul_smul])

theorem rep_apply (u : ℤˣ) (v : Rep) : rep u v = WithLp.toLp 2 (v.fst, ((u : ℤ) : ℝ) • v.snd) := rfl

/-- The unit sphere `S⁴` of the representation. -/
abbrev Target : Type := sphere (0 : Rep) 1

instance targetAction : MulAction ℤˣ Target := sphereAction rep

theorem coe_smul (u : ℤˣ) (x : Target) : ((u • x : Target) : Rep) = rep u x := rfl

theorem finrank_fixedVec_bot : finrank ℝ (fixedVec rep (⊥ : Subgroup ℤˣ)) = 4 + 1 := by
  have h : fixedVec rep (⊥ : Subgroup ℤˣ) = ⊤ := eq_top_iff.2 fun v _ u hu => by
    rw [Subgroup.mem_bot.1 hu, map_one]
    rfl
  rw [h, finrank_top, (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℂ (Fin 2))).finrank_eq,
    Module.finrank_prod, finrank_self, finrank_real_of_complex, finrank_euclideanSpace_fin]

theorem finrank_fixedVec_top : finrank ℝ (fixedVec rep (⊤ : Subgroup ℤˣ)) = 0 + 1 := by
  refine finrank_eq_one (⟨WithLp.toLp 2 (1, 0), fun u _ => ?_⟩ : fixedVec rep (⊤ : Subgroup ℤˣ))
    (fun h => ?_) fun w => ⟨w.1.fst, Subtype.ext ?_⟩
  · rw [rep_apply]
    simp
  · have h1 : (1 : ℝ) = 0 := congrArg (fun v : fixedVec rep (⊤ : Subgroup ℤˣ) => v.1.fst) h
    exact one_ne_zero h1
  · have h1 : rep (-1) w.1 = w.1 := w.2 _ (Subgroup.mem_top _)
    have h2 : (-1 : ℝ) • w.1.snd = w.1.snd := by
      simpa [rep_apply] using congrArg WithLp.snd h1
    have h3 : w.1.snd = 0 := by
      rw [neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h2
      exact h2.resolve_left two_ne_zero
    exact rep_ext (mul_one _) ((smul_zero _).trans h3.symm)

/-- **The fixed set in the sphere** has dimension `0`. -/
theorem coveringDim_fixed_target :
    coveringDim (fixedSubMulAction (⊤ : Subgroup ℤˣ) Target) = (0 : ℕ) :=
  coveringDim_fixedSphere coe_smul finrank_fixedVec_top

theorem coveringDim_target :
    coveringDim (fixedSubMulAction (⊥ : Subgroup ℤˣ) Target) = (4 : ℕ) :=
  coveringDim_fixedSphere coe_smul finrank_fixedVec_bot

theorem finrank_model : finrank ℝ (Fin 2 → ℂ) = 4 := by
  rw [finrank_real_of_complex, finrank_fin_fun]

theorem coveringDim_source :
    coveringDim (fixedSubMulAction (⊥ : Subgroup ℤˣ) Source) = (4 : ℕ) := by
  have : Nonempty Source := ⟨freePoint⟩
  rw [(fixedSubMulActionBotHomeomorph ℤˣ Source).coveringDim_congr,
    coveringDim_eq_of_chartedSpace (E := Fin 2 → ℂ), finrank_model]

end TopComb.ProjectiveCollapse
