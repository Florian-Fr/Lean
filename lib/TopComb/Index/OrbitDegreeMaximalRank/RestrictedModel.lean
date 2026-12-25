module

public import TopComb.Index.OrbitDegreeMaximalRank.RestrictedRows

/-!
# Normal models on the fixed set of a torus

Let a compact Lie group `G` act on `M` and by linear isometries on `V`, let `T` be a closed subgroup
with finite Weyl group, for example a maximal torus, and let `a` be a point of `M^T` with the
isotropy group `K`. The `T`-fixed directions of a linear chart for `K` at `a` give a linear chart
for the action of `W(T)` on `M^T`, and a normal model for `K` gives a normal model for the
admissible maps.

* `TopComb.OrbitDegreeMaximalRank.IsFixedTube`: the condition on the chart;
* `TopComb.OrbitDegreeMaximalRank.fixedTube`, `TopComb.OrbitDegreeMaximalRank.fixedModel`: the chart
  and the normal model for the action of `W(T)`;
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TauCeti.HomologicalOrientation

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact EquivHopf

local notation "I" => unitInterval

/-! ### The chart -/

section Chart

variable {G : Type*} [Group G] {M S : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Subgroup G} {a : fixedSubMulAction T M}

/-- The condition that a linear chart at the point `a` of `M^T` for its isotropy group `K` gives a
linear tube for the action of the normalizer of `T` on `M^T`, and that the isotropy groups of its
points in `M^T` are contained in `K`. -/
structure IsFixedTube (τ : LinearTube M S (stabilizer G (a : M)) (a : M)) : Prop where
  mem : ∀ n ∈ Subgroup.normalizer (T : Set G), ∀ t t', τ.e t ∈ fixedSubMulAction T M →
    τ.e t' ∈ fixedSubMulAction T M → n • τ.e t = τ.e t' → n ∈ stabilizer G (a : M)
  le : ∀ t, τ.e t ∈ fixedSubMulAction T M → stabilizer G (τ.e t) ≤ stabilizer G (a : M)

variable (τ : LinearTube M S (stabilizer G (a : M)) (a : M))

omit [TopologicalSpace M] in
theorem one_conj_mem (a : fixedSubMulAction T M) :
    ∀ h ∈ T, (1 : G)⁻¹ * h * 1 ∈ stabilizer G (a : M) := fun h hh => by
  simpa using le_stabilizer a hh

theorem mem_fixAt_one {t : S} : t ∈ τ.fixAt T 1 ↔ τ.e t ∈ fixedSubMulAction T M := by
  rw [← τ.smul_e_mem_iff (one_conj_mem a) t]
  simp only [one_smul]
  rfl

theorem fix_le_fixAt_one : τ.fix ≤ τ.fixAt T 1 := fun _ ht =>
  (mem_fixAt_one τ).mpr fun h hh => (mem_fix_iff_smul τ).mp ht h (le_stabilizer a hh)

/-- The directions of the chart along the points with the isotropy group of the centre, as a
subspace of the `T`-fixed directions. -/
def fixDirections : Submodule ℝ (τ.fixAt T 1) := τ.fix.comap (τ.fixAt T 1).subtype

theorem mem_fixDirections {t : τ.fixAt T 1} : t ∈ fixDirections τ ↔ (t : S) ∈ τ.fix := Iff.rfl

variable [ContinuousConstSMul G M]

/-- The chart of `M^T` on the `T`-fixed directions. -/
def fixedEmbedding : C(τ.fixAt T 1, fixedSubMulAction T M) :=
  ⟨fun t => ⟨τ.e t, (mem_fixAt_one τ).mp t.2⟩, by fun_prop⟩

theorem isOpenEmbedding_fixedEmbedding : IsOpenEmbedding (fixedEmbedding τ) := by
  convert τ.isOpenEmbedding_fixAt (one_conj_mem a) using 2 with t
  exact Subtype.ext (one_smul G _).symm

/-- **The chart for the action of the Weyl group**, given by the `T`-fixed directions. -/
def fixedTube : LinearTube (fixedSubMulAction T M) (τ.fixAt T 1)
    (stabilizer (NormalizerQuotient T) a) a :=
  linearTubeOfEmbedding (fixedEmbedding τ) (isOpenEmbedding_fixedEmbedding τ)
    (Subtype.ext τ.apply_zero) fun γ => by
      obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective γ.1
      have hnK : (n : G) ∈ stabilizer G (a : M) := by
        have h : (n : NormalizerQuotient T) • a = a := by rw [hn]; exact γ.2
        exact congrArg Subtype.val h
      have hp (t : S) : t ∈ τ.fixAt T 1 ↔ τ.rep ⟨n, hnK⟩ t ∈ τ.fixAt T 1 := by
        rw [mem_fixAt_one, mem_fixAt_one, τ.apply_smul]
        change τ.e t ∈ fixedSubMulAction T M ↔ (n : G) • τ.e t ∈ fixedSubMulAction T M
        have hn' := Subgroup.mem_normalizer_iff.mp n.2
        constructor
        · intro h k hk
          have h₂ := h ((n : G)⁻¹ * k * n) ((hn' _).mpr (by simpa [mul_assoc] using hk))
          rw [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at h₂
          exact h₂
        · intro h k hk
          have h₂ := h (n * k * (n : G)⁻¹) ((hn' _).mp hk)
          rw [smul_smul, inv_mul_cancel_right, mul_smul] at h₂
          exact smul_left_cancel _ h₂
      refine ⟨isoSub (τ.rep ⟨n, hnK⟩).toLinearIsometry _ _ hp
        fun b _ => (τ.rep ⟨n, hnK⟩).surjective b, fun t => Subtype.ext ?_⟩
      rw [← hn]
      exact τ.apply_smul ⟨n, hnK⟩ t

theorem coe_fixedTube_e (t : τ.fixAt T 1) : ((fixedTube τ).e t : M) = τ.e t := rfl

theorem coe_fixedTube_rep {n : Subgroup.normalizer (T : Set G)}
    (hn : (n : NormalizerQuotient T) ∈ stabilizer (NormalizerQuotient T) a)
    (hnK : (n : G) ∈ stabilizer G (a : M)) (t : τ.fixAt T 1) :
    ((fixedTube τ).rep ⟨n, hn⟩ t : S) = τ.rep ⟨n, hnK⟩ t := by
  apply τ.isOpenEmbedding.injective
  rw [τ.apply_smul, ← coe_fixedTube_e, (fixedTube τ).apply_smul]
  rfl

variable {τ}

theorem IsFixedTube.isTube (hτ : IsFixedTube τ) : (fixedTube τ).IsTube := by
  intro γ t t' h
  induction γ using QuotientGroup.induction_on with | H n =>
  exact Subtype.ext (hτ.mem n n.2 t t' ((mem_fixAt_one τ).mp t.2) ((mem_fixAt_one τ).mp t'.2)
    (congrArg Subtype.val h))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V))

omit [ContinuousConstSMul G M] in
theorem stabilizer_e_of_mem_fix (hτ : IsFixedTube τ) {u : S} (hu : u ∈ τ.fix) :
    stabilizer G (τ.e u) = stabilizer G (a : M) :=
  le_antisymm (hτ.le u ((mem_fixAt_one τ).mp (fix_le_fixAt_one τ hu)))
    fun k hk => (mem_fix_iff_smul τ).mp hu k hk

end Chart

section Model

variable {G : Type*} [Group G] {M V S : Type} [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  {T : Subgroup G} {a : fixedSubMulAction T M}
  {τ : LinearTube M S (stabilizer G (a : M)) (a : M)}

theorem IsFixedTube.directions (hτ : IsFixedTube τ) :
    Directions (weylIsometry T ρ) (isotropyVec ρ T) (fixedTube τ) (fixDirections τ) where
  smul_mem := smul_mem_isotropyVec
  rep_eq := by
    rintro ⟨γ, hγ⟩ u hu
    induction γ using QuotientGroup.induction_on with | H n =>
    have hnK : (n : G) ∈ stabilizer G (a : M) := congrArg Subtype.val hγ
    refine Subtype.ext ?_
    rw [coe_fixedTube_rep τ hγ hnK]
    exact LinearTube.mem_fix.mp hu _
  le t := fun _ hv => fixedVec_mono (hτ.le _ ((mem_fixAt_one τ).mp t.2)) hv
  eq u hu := by
    have h : stabilizer G (τ.e u) = _ := stabilizer_e_of_mem_fix hτ hu
    rw [isotropyVec, isotropyVec, coe_fixedTube_e, h]
  apply_eq := by
    rintro ⟨γ, hγ⟩ v hv
    induction γ using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (hv n (congrArg Subtype.val hγ))

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ V]

variable (τ) in
/-- The directions along the stratum of the centre as a subspace of the chart. -/
def fixEquiv : fixDirections τ ≃L[ℝ] τ.fix :=
  (Submodule.comapSubtypeEquivOfLe (fix_le_fixAt_one τ)).toContinuousLinearEquiv

variable (ρ a) in
/-- The vectors fixed by the isotropy group as a subspace of `V`. -/
def isotropyVecEquiv : isotropyVec ρ T a ≃L[ℝ] fixedVec ρ (stabilizer G (a : M)) :=
  (Submodule.comapSubtypeEquivOfLe
    (fixedVec_mono (ρ := ρ) (le_stabilizer a))).toContinuousLinearEquiv

omit [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
theorem coe_fixEquiv (u : fixDirections τ) : (fixEquiv τ u : S) = (u : τ.fixAt T 1) := rfl

omit [ContinuousConstSMul G M] in
/-- The projections to the directions along the stratum agree. -/
theorem fixEquiv_proj (t : τ.fixAt T 1) :
    fixEquiv τ (proj (fixDirections τ) t) = τ.proj (t : S) := by
  refine Subtype.ext ?_
  refine (τ.fix.eq_starProjection_of_mem_of_inner_eq_zero (fixEquiv τ _).2 fun w hw => ?_).symm
  exact (fixDirections τ).starProjection_inner_eq_zero t ⟨w, fix_le_fixAt_one τ hw⟩ hw

/-- **The normal model for the admissible maps** given by a normal model for the isotropy group. -/
def fixedModel (hτ : IsFixedTube τ) (D : NormalModel τ ρ) :
    AdmissibleModel (weylIsometry T ρ) (isotropyVec ρ T) (fixedTube τ) (fixDirections τ) where
  A := (((fixEquiv τ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans D.A).trans
    (isotropyVecEquiv ρ a).symm
  c := ⟨fun t => ⟨D.c t, fun h hh => by
    have hK := le_stabilizer a hh
    rw [← D.c_smul ⟨h, hK⟩]
    congr 1
    apply τ.isOpenEmbedding.injective
    rw [τ.apply_smul]
    exact (mem_fixAt_one τ).mp t.2 h hh⟩, by fun_prop⟩
  c_smul := by
    rintro ⟨γ, hγ⟩ t
    induction γ using QuotientGroup.induction_on with | H n =>
    have hnK : (n : G) ∈ stabilizer G (a : M) := congrArg Subtype.val hγ
    refine Subtype.ext ?_
    change D.c _ = ρ n (D.c t)
    rw [coe_fixedTube_rep τ hγ hnK]
    exact D.c_smul _ _
  c_mem_orthogonal t := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact (Submodule.mem_orthogonal _ _).mp (D.c_mem t) u hu
  c_mem t := fun g hg => by
    have hgK := hτ.le _ ((mem_fixAt_one τ).mp t.2) hg
    change ρ g (D.c t) = D.c t
    rw [← D.c_smul ⟨g, hgK⟩]
    congr 1
    apply τ.isOpenEmbedding.injective
    rw [τ.apply_smul]
    exact hg
  c_add t u hu := Subtype.ext (D.c_add t u hu)
  mem_of_c_eq_zero t ht := D.mem_of_c_eq_zero t (congrArg Subtype.val ht)

theorem coe_fixedModel_A (hτ : IsFixedTube τ) (D : NormalModel τ ρ) (x : fixDirections τ × ℝ) :
    (((fixedModel hτ D).A x : fixedVec ρ T) : V) = D.A (fixEquiv τ x.1, x.2) := rfl

theorem coe_fixedModel_c (hτ : IsFixedTube τ) (D : NormalModel τ ρ) (t : τ.fixAt T 1) :
    ((fixedModel hτ D).c t : V) = D.c t := rfl

end Model

end TopComb.OrbitDegreeMaximalRank
