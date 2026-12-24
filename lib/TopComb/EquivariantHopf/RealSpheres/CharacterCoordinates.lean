module

public import TopComb.EquivariantHopf.RepresentationSpheres.PowerMaps

/-!
# Orthogonal representations of commutative groups in coordinates

Let `V` be a finite-dimensional real orthogonal representation of a commutative group `G`. There are
characters `χⱼ : G → S¹` and a linear isometric embedding `e : V → ℂᴶ` with
`e(g v)ⱼ = χⱼ(g) e(v)ⱼ` whose image consists of the vectors with real `j`-th coordinate for all `j`
with `χⱼ² = 1` (`TopComb.RealRep.exists_coordinates`). Thus `V` is an orthogonal sum of lines, on
which `G` acts by characters with values `± 1`, and of planes, on which `G` acts by rotations.

* `TopComb.RealRep.IsIrreducibleSubspace`: irreducible invariant subspaces;
* `TopComb.RealRep.subRep`: the representation on an invariant subspace;
* `TopComb.RealRep.exists_character`: an irreducible representation is a line or a plane.
-/

@[expose] public section

noncomputable section

open Module Metric
open scoped InnerProductSpace

namespace TopComb.RealRep

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Invariant subspaces -/

/-- The orthogonal representation on an invariant subspace. -/
def subRep (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (U : Submodule ℝ V) (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) :
    G →* (U ≃ₗᵢ[ℝ] U) where
  toFun g :=
    { toFun := fun u ↦ ⟨ρ g u, hU g u u.2⟩
      invFun := fun u ↦ ⟨ρ g⁻¹ u, hU g⁻¹ u u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (ρ g) (u : V) v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (ρ g) c (u : V))
      left_inv := fun u ↦ Subtype.ext (by
        change ρ g⁻¹ (ρ g u) = u
        rw [map_inv]
        exact (ρ g).symm_apply_apply _)
      right_inv := fun u ↦ Subtype.ext (by
        change ρ g (ρ g⁻¹ u) = u
        rw [map_inv]
        exact (ρ g).apply_symm_apply _)
      norm_map' := fun u ↦ (ρ g).norm_map u }
  map_one' := LinearIsometryEquiv.ext fun u ↦ Subtype.ext (by
    change ρ 1 (u : V) = u
    rw [map_one]
    rfl)
  map_mul' g h := LinearIsometryEquiv.ext fun u ↦ Subtype.ext (by
    change ρ (g * h) (u : V) = ρ g (ρ h u)
    rw [map_mul]
    rfl)

theorem coe_subRep (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (U : Submodule ℝ V) (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U)
    (g : G) (u : U) : (subRep ρ U hU g u : V) = ρ g u := rfl

/-- An irreducible submodule of an orthogonal representation: a nonzero invariant subspace which
contains no invariant subspaces except zero and itself. -/
structure IsIrreducibleSubspace (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (U : Submodule ℝ V) : Prop where
  invariant : ∀ g, ∀ v ∈ U, ρ g v ∈ U
  ne_bot : U ≠ ⊥
  eq_bot_or : ∀ U' ≤ U, (∀ g, ∀ v ∈ U', ρ g v ∈ U') → U' = ⊥ ∨ U' = U

variable {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

theorem IsIrreducibleSubspace.subRep_top {U : Submodule ℝ V} (h : IsIrreducibleSubspace ρ U) :
    IsIrreducibleSubspace (subRep ρ U h.invariant) ⊤ where
  invariant _ _ _ := trivial
  ne_bot h0 := h.ne_bot (by
    rw [← Submodule.map_subtype_top U, h0, Submodule.map_bot])
  eq_bot_or U' _ hU' := by
    have h1 := h.eq_bot_or (U'.map U.subtype) (Submodule.map_subtype_le U U') (by
      rintro g _ ⟨u, hu, rfl⟩
      exact ⟨_, hU' g u hu, rfl⟩)
    refine h1.imp (fun h2 ↦ ?_) fun h2 ↦ ?_
    · exact Submodule.map_injective_of_injective U.subtype_injective
        (h2.trans (Submodule.map_bot _).symm)
    · exact Submodule.map_injective_of_injective U.subtype_injective
        (h2.trans (Submodule.map_subtype_top U).symm)

/-- Every nonzero finite-dimensional representation contains an irreducible submodule. -/
theorem exists_isIrreducibleSubspace [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : ∃ U, IsIrreducibleSubspace ρ U := by
  obtain ⟨U, ⟨h1, h2⟩, h3⟩ := wellFounded_lt.has_min
    {U : Submodule ℝ V | (∀ g, ∀ v ∈ U, ρ g v ∈ U) ∧ U ≠ ⊥} ⟨⊤, fun _ _ _ ↦ trivial, top_ne_bot⟩
  refine ⟨U, h1, h2, fun U' hU' hi ↦ or_iff_not_imp_left.2 fun h0 ↦ ?_⟩
  exact hU'.eq_or_lt.resolve_right (h3 U' ⟨hi, h0⟩)

/-! ### Irreducible representations -/

section Irreducible

variable [FiniteDimensional ℝ V]

/-- A symmetric endomorphism of an irreducible representation is a multiple of the identity. -/
theorem IsIrreducibleSubspace.exists_eq_smul (h : IsIrreducibleSubspace ρ ⊤) {T : V →ₗ[ℝ] V}
    (hT : T.IsSymmetric) (hG : ∀ g v, T (ρ g v) = ρ g (T v)) : ∃ c : ℝ, ∀ v, T v = c • v := by
  have : Nontrivial V := (Submodule.nontrivial_iff ℝ).1 ⟨⊤, ⊥, h.ne_bot⟩
  have h1 := hT.hasEigenvalue_iSup_of_finiteDimensional
  have h2 := (h.eq_bot_or _ le_top fun g v hv ↦ by
    rw [End.mem_eigenspace_iff] at hv ⊢
    rw [hG, hv, map_smul]).resolve_left h1
  exact ⟨_, fun v ↦ End.mem_eigenspace_iff.1 (h2.ge Submodule.mem_top)⟩

variable (ρ) in
/-- The endomorphism given by a group element. -/
def endo (g : G) : V →ₗ[ℝ] V := (ρ g).toLinearEquiv

omit [FiniteDimensional ℝ V] in
theorem endo_apply (g : G) (v : V) : endo ρ g v = ρ g v := rfl

omit [FiniteDimensional ℝ V] in
theorem inner_map_left (g : G) (v w : V) : ⟪ρ g v, w⟫_ℝ = ⟪v, ρ g⁻¹ w⟫_ℝ := by
  rw [← (ρ g).inner_map_map v, map_inv]
  exact congrArg _ ((ρ g).apply_symm_apply w).symm

omit [FiniteDimensional ℝ V] in
theorem inner_map_inv_left (g : G) (v w : V) : ⟪ρ g⁻¹ v, w⟫_ℝ = ⟪v, ρ g w⟫_ℝ := by
  rw [inner_map_left, inv_inv]

omit [FiniteDimensional ℝ V] in
/-- An isometric embedding in `ℂ` such that the group elements act by multiplications determines a
character. -/
theorem exists_character_of_mul (a : V →ₗᵢ[ℝ] ℂ) {u : V} (hu : ‖u‖ = 1)
    (ha : ∀ g, ∃ z : ℂ, ∀ v, a (ρ g v) = z * a v) :
    ∃ χ : G →* Circle, ∀ g v, a (ρ g v) = χ g * a v := by
  choose z hz using ha
  have h0 : a u ≠ 0 := by rw [← norm_ne_zero_iff, a.norm_map, hu]; exact one_ne_zero
  have hn (g : G) : ‖z g‖ = 1 := by
    have h1 := congrArg norm (hz g u)
    rwa [norm_mul, a.norm_map, a.norm_map, LinearIsometryEquiv.norm_map, hu, mul_one, eq_comm] at h1
  refine ⟨{ toFun := fun g ↦ ⟨z g, mem_sphere_zero_iff_norm.2 (hn g)⟩
            map_one' := Circle.ext (mul_right_cancel₀ h0 ?_)
            map_mul' := fun g h ↦ Circle.ext (mul_right_cancel₀ h0 ?_) }, hz⟩
  · change z 1 * a u = 1 * a u
    rw [← hz, map_one, one_mul]
    rfl
  · change z (g * h) * a u = z g * z h * a u
    rw [← hz, map_mul, mul_assoc, ← hz h, ← hz g]
    rfl

end Irreducible

section Commutative

variable {G : Type*} [CommGroup G] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

theorem map_comm (g h : G) (v : V) : ρ g (ρ h v) = ρ h (ρ g v) := by
  have h1 := congrArg (fun k ↦ ρ k v) (mul_comm g h)
  rwa [map_mul, map_mul] at h1

variable [FiniteDimensional ℝ V]

/-- **The irreducible representations of a commutative group** are lines with an action by `± 1` and
planes with an action by rotations: they have an isometric embedding in `ℂ` such that `G` acts by a
character `χ`, onto the real line if `χ² = 1` and onto `ℂ` otherwise. -/
theorem IsIrreducibleSubspace.exists_character (h : IsIrreducibleSubspace ρ ⊤) :
    ∃ (χ : G →* Circle) (a : V →ₗᵢ[ℝ] ℂ), (∀ g v, a (ρ g v) = χ g * a v) ∧
      ∀ z, z ∈ Set.range a ↔ ((∀ g, χ g ^ 2 = 1) → z.im = 0) := by
  have : Nontrivial V := (Submodule.nontrivial_iff ℝ).1 ⟨⊤, ⊥, h.ne_bot⟩
  obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
  -- the symmetric part of a group element is a scalar
  have hp (g : G) : ∃ p : ℝ, ∀ v, ρ g v + ρ g⁻¹ v = p • v := by
    refine h.exists_eq_smul (T := endo ρ g + endo ρ g⁻¹) (fun v w ↦ ?_) fun k v ↦ ?_
    · simp only [LinearMap.add_apply, endo_apply]
      rw [inner_add_left, inner_add_right, inner_map_left, inner_map_inv_left, add_comm]
    · simp only [LinearMap.add_apply, endo_apply]
      rw [map_add, map_comm g, map_comm g⁻¹]
  by_cases hs : ∀ g v, ρ g v = ρ g⁻¹ v
  · -- the group acts by signs
    have hc (g : G) : ∃ c : ℝ, ∀ v, ρ g v = c • v := by
      obtain ⟨p, hp⟩ := hp g
      refine ⟨p / 2, fun v ↦ ?_⟩
      have h1 := hp v
      rw [← hs, ← two_smul ℝ] at h1
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hspan : Submodule.span ℝ {u} = ⊤ := by
      refine (h.eq_bot_or _ le_top fun g v hv ↦ ?_).resolve_left
        fun h0 ↦ hu0 (Submodule.span_singleton_eq_bot.1 h0)
      obtain ⟨c, hc⟩ := hc g
      rw [hc]
      exact Submodule.smul_mem _ _ hv
    have hv (v : V) : ⟪u, v⟫_ℝ • u = v := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top : v ∈ _)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    let a : V →ₗᵢ[ℝ] ℂ :=
      { toLinearMap := Complex.ofRealLI.toLinearMap ∘ₗ (innerₛₗ ℝ u)
        norm_map' := fun v ↦ by
          change ‖((⟪u, v⟫_ℝ : ℝ) : ℂ)‖ = ‖v‖
          conv_rhs => rw [← hv v, norm_smul, hu, mul_one]
          exact Complex.norm_real _ }
    have ha (v : V) : a v = ((⟪u, v⟫_ℝ : ℝ) : ℂ) := rfl
    obtain ⟨χ, hχ⟩ := exists_character_of_mul (ρ := ρ) a hu fun g ↦ by
      obtain ⟨c, hc⟩ := hc g
      refine ⟨c, fun v ↦ ?_⟩
      rw [hc, ha, ha, real_inner_smul_right, Complex.ofReal_mul]
    refine ⟨χ, a, hχ, fun z ↦ ⟨?_, fun hz ↦ ?_⟩⟩
    · rintro ⟨v, rfl⟩ -
      rw [ha, Complex.ofReal_im]
    · refine ⟨z.re • u, ?_⟩
      rw [ha, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      refine Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hz fun g ↦ ?_).symm)
      refine Circle.ext (mul_right_cancel₀ (b := a u) ?_ ?_)
      · rw [← norm_ne_zero_iff, a.norm_map, hu]
        exact one_ne_zero
      · rw [Circle.coe_pow, sq, mul_assoc, ← hχ, ← hχ, hs g u, Circle.coe_one, one_mul]
        refine congrArg a ?_
        rw [map_inv]
        exact (ρ g).apply_symm_apply u
  · -- the skew part of a group element gives a complex structure
    push Not at hs
    obtain ⟨k, v₀, hk⟩ := hs
    let K : V →ₗ[ℝ] V := endo ρ k - endo ρ k⁻¹
    have hK (v : V) : K v = ρ k v - ρ k⁻¹ v := rfl
    have hKs (v w : V) : ⟪K v, w⟫_ℝ = -⟪v, K w⟫_ℝ := by
      rw [hK, hK, inner_sub_left, inner_sub_right, inner_map_left, inner_map_inv_left, neg_sub]
    have hKG (g : G) (v : V) : K (ρ g v) = ρ g (K v) := by
      rw [hK, hK, map_sub, map_comm k, map_comm k⁻¹]
    obtain ⟨c, hc⟩ := h.exists_eq_smul (T := K ∘ₗ K) (fun v w ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hKs, hKs, neg_neg]) fun g v ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hKG, hKG]
    have hc0 : c < 0 := by
      have h1 : ⟪K v₀, K v₀⟫_ℝ = -c * ⟪v₀, v₀⟫_ℝ := by
        rw [hKs, show K (K v₀) = c • v₀ from hc v₀, real_inner_smul_right, neg_mul]
      have h2 : 0 < ⟪K v₀, K v₀⟫_ℝ := real_inner_self_pos.2 (sub_ne_zero.2 hk)
      have h3 : 0 ≤ ⟪v₀, v₀⟫_ℝ := real_inner_self_nonneg
      by_contra! h4
      nlinarith
    let s := √(-c)
    have hs : s * s = -c := Real.mul_self_sqrt (neg_nonneg.2 hc0.le)
    have hs0 : s ≠ 0 := Real.sqrt_ne_zero'.2 (neg_pos.2 hc0)
    let J : V →ₗ[ℝ] V := s⁻¹ • K
    have hJ (v : V) : J v = s⁻¹ • K v := rfl
    have hJJ (v : V) : J (J v) = -v := by
      rw [hJ, hJ, map_smul, show K (K v) = c • v from hc v, smul_smul, smul_smul, ← mul_inv, hs,
        ← neg_inv, neg_mul, inv_mul_cancel₀ hc0.ne, neg_one_smul]
    have hJs (v w : V) : ⟪J v, w⟫_ℝ = -⟪v, J w⟫_ℝ := by
      rw [hJ, hJ, real_inner_smul_left, real_inner_smul_right, hKs, mul_neg]
    have hJG (g : G) (v : V) : J (ρ g v) = ρ g (J v) := by rw [hJ, hJ, hKG, map_smul]
    have h0 : ⟪u, J u⟫_ℝ = 0 := by
      have h1 := hJs u u
      rw [real_inner_comm] at h1
      linarith
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have h1 : ⟪J u, J u⟫_ℝ = 1 := by rw [hJs, hJJ, inner_neg_right, neg_neg, huu]
    -- every group element acts as `x + y J`
    have hxy (g : G) : ∃ x y : ℝ, ∀ v, ρ g v = x • v + y • J v := by
      obtain ⟨p, hp⟩ := hp g
      obtain ⟨q, hq⟩ := h.exists_eq_smul (T := J ∘ₗ (endo ρ g - endo ρ g⁻¹)) (fun v w ↦ by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, endo_apply]
        rw [hJs, map_sub, hJG, hJG, inner_sub_left, inner_sub_right, inner_map_left,
          inner_map_inv_left, neg_sub]) fun g' v ↦ by
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, endo_apply]
          rw [map_comm g, map_comm g⁻¹, ← map_sub, hJG]
      have hq' (v : V) : ρ g v - ρ g⁻¹ v = -(q • J v) := by
        have h2 := congrArg J (hq v)
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, endo_apply] at h2
        rw [hJJ, map_smul] at h2
        rw [← h2, neg_neg]
      refine ⟨p / 2, -q / 2, fun v ↦ ?_⟩
      have h3 : (2 : ℝ) • ρ g v = p • v - q • J v := by
        rw [two_smul, ← hp v, sub_eq_add_neg, ← hq' v]
        abel
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) (ρ g v), h3]
      module
    have hspan : Submodule.span ℝ {u, J u} = ⊤ := by
      refine (h.eq_bot_or _ le_top fun g v hv ↦ ?_).resolve_left fun h0 ↦ hu0
        ((Submodule.eq_bot_iff _).1 h0 u (Submodule.subset_span (Set.mem_insert _ _)))
      obtain ⟨x, y, hxy⟩ := hxy g
      rw [hxy]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ ?_)
      obtain ⟨b, d, rfl⟩ := Submodule.mem_span_pair.1 hv
      rw [map_add, map_smul, map_smul, hJJ]
      exact Submodule.mem_span_pair.2 ⟨-d, b, by module⟩
    let a₀ : V →ₗ[ℝ] ℂ := Complex.equivRealProdLm.symm.toLinearMap ∘ₗ
      ((innerₛₗ ℝ u).prod (innerₛₗ ℝ (J u)))
    have ha₀ (v : V) : a₀ v = ⟨⟪u, v⟫_ℝ, ⟪J u, v⟫_ℝ⟩ := rfl
    have ha₁ (x y : ℝ) : a₀ (x • u + y • J u) = ⟨x, y⟩ := by
      rw [ha₀, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, huu, h0, h1, real_inner_comm, h0]
      simp
    let a : V →ₗᵢ[ℝ] ℂ :=
      { toLinearMap := a₀
        norm_map' := fun v ↦ by
          obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 (hspan ▸ Submodule.mem_top : v ∈ _)
          rw [ha₁, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
            Complex.normSq_mk, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
            inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_smul_right, huu, h0, h1, real_inner_comm, h0]
          ring }
    have haJ (v : V) : a (J v) = Complex.I * a v := by
      obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 (hspan ▸ Submodule.mem_top : v ∈ _)
      rw [map_add, map_smul, map_smul, hJJ]
      change a₀ _ = Complex.I * a₀ _
      rw [show x • J u + y • -u = (-y) • u + x • J u by module, ha₁, ha₁]
      exact Complex.ext (by simp) (by simp)
    obtain ⟨χ, hχ⟩ := exists_character_of_mul (ρ := ρ) a hu fun g ↦ by
      obtain ⟨x, y, hxy⟩ := hxy g
      refine ⟨x + y * Complex.I, fun v ↦ ?_⟩
      rw [hxy, map_add, map_smul, map_smul, haJ, Complex.real_smul, Complex.real_smul]
      ring
    refine ⟨χ, a, hχ, fun z ↦ ⟨fun _ h2 ↦ ?_, fun _ ↦ ⟨z.re • u + z.im • J u, ha₁ _ _⟩⟩⟩
    refine (hk (a.injective ?_)).elim
    have h3 := h2 k
    rw [sq] at h3
    rw [hχ, hχ, map_inv, inv_eq_of_mul_eq_one_left h3]

/-! ### Coordinates -/

/-- **Coordinates of an orthogonal representation.** For a finite-dimensional orthogonal
representation `V` of a commutative group there are characters `χⱼ` and an isometric embedding `e`
of `V` in `ℂᴶ` with `e(g v)ⱼ = χⱼ(g) e(v)ⱼ`, onto the set of the vectors with real `j`-th coordinate
for all `j` with `χⱼ² = 1`. -/
theorem exists_coordinates (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → G →* Circle) (e : V →ₗᵢ[ℝ] EuclideanSpace ℂ J),
      (∀ g v j, e (ρ g v) j = χ j g * e v j) ∧
      ∀ z, z ∈ Set.range e ↔ ∀ j, (∀ g, χ j g ^ 2 = 1) → (z j).im = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · refine ⟨Empty, inferInstance, Empty.elim, ⟨0, fun v ↦ ?_⟩, fun _ _ j ↦ j.elim, fun z ↦
        ⟨fun _ j ↦ j.elim, fun _ ↦ ⟨0, PiLp.ext fun j ↦ j.elim⟩⟩⟩
      rw [Subsingleton.elim v 0, map_zero, norm_zero, norm_zero]
    · obtain ⟨U, hU⟩ := exists_isIrreducibleSubspace ρ
      obtain ⟨χ₀, a, ha, har⟩ := hU.subRep_top.exists_character
      have hU' (g : G) (v : V) (hv : v ∈ Uᗮ) : ρ g v ∈ Uᗮ := fun u hu ↦ by
        have h1 := hv (ρ g⁻¹ u) (hU.invariant _ _ hu)
        rwa [inner_map_inv_left] at h1
      have hlt : finrank ℝ Uᗮ < n := by
        have h1 := U.finrank_add_finrank_orthogonal
        have h2 : 0 < finrank ℝ U := Submodule.one_le_finrank_iff.2 hU.ne_bot
        omega
      obtain ⟨J, _, χ, e, he, her⟩ := ih _ hlt (subRep ρ Uᗮ hU') rfl
      let D := U.orthogonalDecomposition
      have hD (g : G) (v : V) : D (ρ g v) = WithLp.toLp 2
          (subRep ρ U hU.invariant g (D v).fst, subRep ρ Uᗮ hU' g (D v).snd) := by
        obtain ⟨p, rfl⟩ := D.symm.surjective v
        rw [D.apply_symm_apply]
        refine D.symm.injective ((D.symm_apply_apply _).trans ?_)
        exact map_add (ρ g) (p.fst : V) (p.snd : V)
      let f (v : V) : EuclideanSpace ℂ (Option J) :=
        WithLp.toLp 2 fun j ↦ j.elim (a (D v).fst) (e (D v).snd)
      have hfn (v : V) : ‖f v‖ = ‖v‖ := by
        rw [← D.norm_map, WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq, Fintype.sum_option,
          ← a.norm_map, ← e.norm_map, EuclideanSpace.norm_sq_eq]
        rfl
      let E : V →ₗᵢ[ℝ] EuclideanSpace ℂ (Option J) :=
        { toFun := f
          map_add' := fun v w ↦ PiLp.ext fun j ↦ by
            cases j with
            | none =>
              change a (D (v + w)).fst = a (D v).fst + a (D w).fst
              rw [D.map_add]
              exact a.map_add _ _
            | some j =>
              change e (D (v + w)).snd j = e (D v).snd j + e (D w).snd j
              rw [D.map_add]
              exact congrArg (fun y : EuclideanSpace ℂ J ↦ y j) (e.map_add _ _)
          map_smul' := fun c v ↦ PiLp.ext fun j ↦ by
            cases j with
            | none =>
              change a (D (c • v)).fst = c • a (D v).fst
              rw [D.map_smul]
              exact a.map_smul _ _
            | some j =>
              change e (D (c • v)).snd j = c • e (D v).snd j
              rw [D.map_smul]
              exact congrArg (fun y : EuclideanSpace ℂ J ↦ y j) (e.map_smul _ _)
          norm_map' := hfn }
      refine ⟨Option J, inferInstance, fun j ↦ j.elim χ₀ χ, E, fun g v j ↦ ?_, fun z ↦ ?_⟩
      · change f (ρ g v) j = _ * f v j
        cases j with
        | none =>
          change a (D (ρ g v)).fst = χ₀ g * a (D v).fst
          rw [hD]
          exact ha g _
        | some j =>
          change e (D (ρ g v)).snd j = χ j g * e (D v).snd j
          rw [hD]
          exact he g _ j
      · constructor
        · rintro ⟨v, rfl⟩ (_ | j)
          exacts [(har _).1 ⟨_, rfl⟩, (her _).1 ⟨_, rfl⟩ j]
        · intro hz
          obtain ⟨u, hu⟩ := (har (z none)).2 (hz none)
          obtain ⟨w, hw⟩ := (her (WithLp.toLp 2 fun j ↦ z (some j))).2 fun j ↦ hz (some j)
          refine ⟨D.symm (WithLp.toLp 2 (u, w)), PiLp.ext fun j ↦ ?_⟩
          cases j with
          | none =>
            change a (D (D.symm _)).fst = _
            rw [D.apply_symm_apply]
            exact hu
          | some j =>
            change e (D (D.symm _)).snd j = _
            rw [D.apply_symm_apply]
            exact congrArg (fun y : EuclideanSpace ℂ J ↦ y j) hw

end Commutative

end TopComb.RealRep
