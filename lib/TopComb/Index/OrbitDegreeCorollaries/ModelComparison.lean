module

public import TopComb.Index.OrbitDegree.PGroup
public import TopComb.Index.OrbitDegree.TypeSum
public import TopComb.Index.OrbitDegreeCorollaries.LocalDegreeCongruence

/-!
# Products of the coefficients of normal models

Let `H ⊆ K ⊆ L` be subgroups of a finite group `G`. A linear chart for `L` is also a linear chart
for `K`. Let `D` be a normal model for the chart of `L`, and `D'` one for the chart of `K`. Along
the directions fixed by `K` the first model is the composition of the second with a map `f` of
`T^K × ℝ` to itself, and the local degree of `f` is the coefficient of `D` in the row of `K`, up to
the sign of the coefficient of `D'` in this row. So the products `α(L, H) α(K, K)` and
`α(L, K) α(K, H)` are equal if the map of the normal directions for `L` is the sum of the one for
`K` and of a map of `T^K`. In general they are congruent modulo `|Q / H|` for a subgroup `Q` of `K`
which contains `H` as a normal subgroup, provided that the isotropy groups in `Q` of the vectors of
`T^H` outside `T^K` are equal to `H` or have fixed spaces of smaller dimension in `T` than in `V`.
These are the relations in Corollaries 3.8 and 3.9 of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (pp. 52 and 74).

* `TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_eq`: the equality of the products.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K L : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T L a} {H : Subgroup G}

/-! ### Two models in one chart -/

section Transition

variable (hKL : K ≤ L)

omit [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ T] in
/-- The vectors which are fixed by a subgroup `H` of `K` in the chart for `L` and in the chart for
`K` agree. -/
theorem LinearTube.mem_fixAt_restrict (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) {t : T} :
    t ∈ (τ.restrict hKL).fixAt H 1 ↔ t ∈ τ.fixAt H 1 := by
  constructor
  · intro ht l hl
    have hl' : (l : G) ∈ H := by
      change (1 : G) * l * 1⁻¹ ∈ H at hl
      simpa using hl
    exact ht ⟨l, by simpa using hg l hl'⟩ hl
  · exact fun ht k hk => ht (Subgroup.inclusion hKL k) hk

/-- The map `(u, s) ↦ A(u, s) + c(u)` of a normal model for `L`, on the `H`-fixed directions of the
chart for `K`. -/
def NormalModel.stdRestrict (D : NormalModel τ ρ) (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) :
    C((τ.restrict hKL).fixAt H 1 × ℝ, fixedVec ρ H) :=
  (D.std (fun h hh => hKL (hg h hh)) (ContinuousMap.id _)).comp
    ⟨fun p => (⟨p.1, (LinearTube.mem_fixAt_restrict hKL hg).mp p.1.2⟩, p.2), by fun_prop⟩

omit [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
theorem NormalModel.coe_stdRestrict (D : NormalModel τ ρ) (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K)
    (p : (τ.restrict hKL).fixAt H 1 × ℝ) :
    (D.stdRestrict hKL hg p : V) = D.A (τ.proj p.1, p.2) + D.c p.1 := by
  change ρ 1 _ = _
  rw [map_one]
  rfl

omit [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
theorem NormalModel.stdRestrict_eq_zero_iff (D : NormalModel τ ρ)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (p : (τ.restrict hKL).fixAt H 1 × ℝ) :
    D.stdRestrict hKL hg p = 0 ↔ p = 0 := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := D.apply_eq_zero (g := 1) (congrArg Subtype.val h)
    have h₃ : τ.proj p.1 = 0 := congrArg Prod.fst h₁
    have h₄ : ((p.1 : (τ.restrict hKL).fixAt H 1) : T) = 0 :=
      (congrArg Subtype.val (τ.proj_coe ⟨p.1, h₂⟩)).symm.trans (congrArg Subtype.val h₃)
    exact Prod.ext (Subtype.ext h₄) (congrArg Prod.snd h₁ :)
  · rintro rfl
    refine Subtype.ext ((D.coe_stdRestrict hKL hg _).trans ?_)
    change (D.A (τ.proj 0, 0) : V) + D.c 0 = 0
    rw [map_zero, D.c_eq_zero_iff.mpr (zero_mem _), add_zero, show ((0 : τ.fix), (0 : ℝ)) = 0 from
      rfl, map_zero]
    rfl

omit [ContinuousConstSMul G M] [T2Space M] [FiniteDimensional ℝ V] in
/-- Along the directions fixed by `K` the values of the model for `L` are fixed by `K`. -/
theorem NormalModel.apply_mem_fixedVec (D : NormalModel τ ρ) (u : (τ.restrict hKL).fix) (s : ℝ) :
    (D.A (τ.proj u, s) : V) + D.c u ∈ fixedVec ρ K := by
  refine add_mem (fun k hk => (D.A _).2 k (hKL hk)) fun k hk => ?_
  have h := D.c_smul ⟨k, hKL hk⟩ u
  rw [show τ.rep ⟨k, hKL hk⟩ u = u from u.2 ⟨k, hk⟩ (Subgroup.mem_top _)] at h
  exact h.symm

/-- The map `f` of `T^K × ℝ` to itself for which the model for `L` along the directions fixed by `K`
is the composition of `f` with the isomorphism of the model for `K`. -/
def NormalModel.transition (D : NormalModel τ ρ) (D' : NormalModel (τ.restrict hKL) ρ) :
    C((τ.restrict hKL).fix × ℝ, (τ.restrict hKL).fix × ℝ) where
  toFun p := D'.A.symm ⟨_, D.apply_mem_fixedVec hKL p.1 p.2⟩
  continuous_toFun := by
    refine D'.A.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop

omit [ContinuousConstSMul G M] [T2Space M] in
omit [FiniteDimensional ℝ V] in
theorem NormalModel.coe_A_transition (D : NormalModel τ ρ) (D' : NormalModel (τ.restrict hKL) ρ)
    (p : (τ.restrict hKL).fix × ℝ) :
    (D'.A (D.transition hKL D' p) : V) = D.A (τ.proj p.1, p.2) + D.c p.1 :=
  congrArg Subtype.val (D'.A.apply_symm_apply _)

omit [T2Space M] [ContinuousConstSMul G M] in
omit [FiniteDimensional ℝ V] in
theorem NormalModel.transition_eq_zero_iff (D : NormalModel τ ρ)
    (D' : NormalModel (τ.restrict hKL) ρ) (p : (τ.restrict hKL).fix × ℝ) :
    D.transition hKL D' p = 0 ↔ p = 0 := by
  have hz : (D'.A (D.transition hKL D' p) : V) = 0 ↔ D.transition hKL D' p = 0 := by
    rw [ZeroMemClass.coe_eq_zero]
    exact map_eq_zero_iff _ D'.A.injective
  rw [← hz, D.coe_A_transition]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := D.apply_eq_zero (g := 1) ((congrArg (ρ 1) h).trans (map_zero _))
    have h₃ : τ.proj p.1 = 0 := congrArg Prod.fst h₁
    have h₄ : (p.1 : T) = 0 :=
      (congrArg Subtype.val (τ.proj_coe ⟨p.1, h₂⟩)).symm.trans (congrArg Subtype.val h₃)
    exact Prod.ext (Subtype.ext h₄) (congrArg Prod.snd h₁ :)
  · rintro rfl
    change (D.A (τ.proj 0, 0) : V) + D.c 0 = 0
    rw [map_zero, D.c_eq_zero_iff.mpr (zero_mem _), add_zero, show ((0 : τ.fix), (0 : ℝ)) = 0 from
      rfl, map_zero]
    rfl

omit [T2Space M] [ContinuousConstSMul G M] in
omit [FiniteDimensional ℝ V] in
theorem NormalModel.isCompact_transition_zeros (D : NormalModel τ ρ)
    (D' : NormalModel (τ.restrict hKL) ρ) : IsCompact (D.transition hKL D' ⁻¹' {0}) := by
  have h : D.transition hKL D' ⁻¹' {0} = {0} := by
    ext p
    exact D.transition_eq_zero_iff hKL D' p
  rw [h]
  exact isCompact_singleton

namespace FixedRow

variable [CompactSpace M] (r : FixedRow ρ M H)

/-- The coefficient of a normal model for `L`, computed in the chart for `K`. -/
theorem coeff_eq_stdRestrict (D : NormalModel τ ρ) (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K)
    (hg' : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ L) :
    letI := r.chart (τ.restrict hKL) hg
    r.coeff D hg' = r.sign * (r.oP.comap ((τ.restrict hKL).isOpenEmbedding_cyl hg)).localDegree
      r.oV r.finrank_prod (D.stdRestrict hKL hg) 0 := by
  let _ := r.chart (τ.restrict hKL) hg
  let _ := r.chart τ hg'
  let i : (τ.restrict hKL).fixAt H 1 × ℝ ≃ₜ τ.fixAt H 1 × ℝ :=
    ((Homeomorph.refl T).subtype fun _ => LinearTube.mem_fixAt_restrict hKL hg).prodCongr
      (Homeomorph.refl ℝ)
  have h₁ : (r.oP.comap (τ.isOpenEmbedding_cyl hg')).comap i.isOpenEmbedding =
      r.oP.comap ((τ.restrict hKL).isOpenEmbedding_cyl hg) :=
    r.oP.comap_comap_of_comp_eq _ _ _ rfl
  have h₃ := (r.oP.comap (τ.isOpenEmbedding_cyl hg')).localDegree_comap_comp r.oV
    r.finrank_prod r.fact.out
    (j := (i : C((τ.restrict hKL).fixAt H 1 × ℝ, τ.fixAt H 1 × ℝ))) i.isOpenEmbedding
    (D.std hg' (ContinuousMap.id _)) (y := 0) fun x _ => by
      obtain ⟨y, hy⟩ := i.surjective x
      exact ⟨y, hy⟩
  rw [h₁] at h₃
  exact congrArg _ h₃.symm

/-- **The coefficient `α(L, K)`** is the product of `α(K, K)` and of the local degree of the
transition map of `T^K × ℝ`. -/
theorem coeff_mul_localDegree_transition (r : FixedRow ρ M K) (D : NormalModel τ ρ)
    (D' : NormalModel (τ.restrict hKL) ρ) (hK : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K)
    (hL : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ L) {p : ℕ}
    (s : HomologicalOrientation ((τ.restrict hKL).fix × ℝ) ((τ.restrict hKL).fix × ℝ) p)
    (hp : finrank ℝ ((τ.restrict hKL).fix × ℝ) = p) :
    r.coeff D hL = r.coeff D' hK * s.localDegree s hp (D.transition hKL D') 0 := by
  rw [r.coeff_eq_stdRestrict hKL D hK hL]
  refine r.localDegree_comap_eq_coeff_mul D' hK s hp _ (D.isCompact_transition_zeros hKL D') _
    isOpen_univ (subset_univ _) (subset_univ _) fun x _ => ⟨1, one_pos, ?_⟩
  have hx : (x.1 : T) ∈ (τ.restrict hKL).fix := fun k _ => x.1.2 k (by
    change (1 : G) * k * 1⁻¹ ∈ K
    simp)
  refine Subtype.ext ?_
  rw [one_smul, D.coe_stdRestrict]
  change _ = ρ 1 ((D'.A (D.transition hKL D' ((τ.restrict hKL).proj x.1, x.2)) : V) + D'.c x.1)
  rw [map_one, D'.c_eq_zero_iff.mpr hx, add_zero, D.coe_A_transition,
    show (τ.restrict hKL).proj x.1 = ⟨x.1, hx⟩ from (τ.restrict hKL).proj_coe ⟨x.1, hx⟩]
  rfl

/-- **Equality of the products of the coefficients.** Let `H ⊆ K ⊆ L`, and let `D` and `D'` be
normal models for `L` and for `K` in the same chart, such that the map of the normal directions for
`L` is the sum of its restriction to `T^K` and of the map of the normal directions for `K`. Then
`α(K, K) α(L, H) = α(K, H) α(L, K)`. -/
theorem coeff_mul_coeff_eq (r' : FixedRow ρ M K) (D : NormalModel τ ρ)
    (D' : NormalModel (τ.restrict hKL) ρ)
    (hc : ∀ t, D.c t = D.c ((τ.restrict hKL).proj t) + D'.c t)
    (hK : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) (hL : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ L)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (hg' : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ L) :
    r'.coeff D' hK * r.coeff D hg' = r.coeff D' hg * r'.coeff D hL := by
  obtain ⟨s⟩ : Nonempty (HomologicalOrientation ((τ.restrict hKL).fix × ℝ)
      ((τ.restrict hKL).fix × ℝ) (finrank ℝ ((τ.restrict hKL).fix × ℝ))) :=
    HomologicalOrientation.nonempty_of_simplyConnectedSpace rfl
  have h₁ := r'.coeff_mul_localDegree_transition hKL D D' hK hL s rfl
  have h₂ : r.coeff D hg' = r.coeff D' hg * s.localDegree s rfl (D.transition hKL D') 0 := by
    rw [r.coeff_eq_stdRestrict hKL D hg hg']
    refine r.localDegree_comap_eq_coeff_mul D' hg s rfl _ (D.isCompact_transition_zeros hKL D') _
      isOpen_univ (subset_univ _) (subset_univ _) fun x _ => ⟨1, one_pos, ?_⟩
    refine Subtype.ext ?_
    rw [one_smul, D.coe_stdRestrict]
    change _ = ρ 1 ((D'.A (D.transition hKL D' ((τ.restrict hKL).proj x.1, x.2)) : V) + D'.c x.1)
    have h₃ : τ.proj ((τ.restrict hKL).proj x.1 : T) = τ.proj x.1 := by
      have hle : τ.fix ≤ (τ.restrict hKL).fix := fun v hv k _ => hv _ (Subgroup.mem_top _)
      exact Submodule.orthogonalProjectionOnto_starProjection_of_le hle _
    rw [map_one, D.coe_A_transition, hc x.1, ← add_assoc]
    change _ = (D.A (τ.proj ((τ.restrict hKL).proj x.1 : T), x.2) : V) + _ + D'.c x.1
    rw [h₃]
  rw [h₁, h₂]
  ring

end FixedRow

end Transition

end TopComb.OrbitDegree
