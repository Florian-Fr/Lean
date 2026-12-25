module

public import TopComb.Index.OrbitDegreeCompact.CoefficientTransfer

/-!
# Restriction of normal models

Let `D` be a normal model in a linear chart `τ` for the subgroup `K` of `G`. Consider a second group
`Γ` which acts on a part `X` of `M` and on a subspace `W` of `V` through elements of `G`, and a
linear chart `τ'` of `X` for a subgroup `L` of `Γ`. If the vectors fixed by `L` are those fixed by
`K`, in the charts and in `V`, the model `D` restricts to a normal model in `τ'`, and the
coefficients of the two models in corresponding rows are equal.

* `TopComb.OrbitDegreeCompact.isoSub`: isometries of subspaces;
* `TopComb.OrbitDegreeCompact.ChartRestriction`: the compatibility of the two charts;
* `TopComb.OrbitDegreeCompact.ChartRestriction.model`: the restricted model;
* `TopComb.OrbitDegreeCompact.ChartRestriction.coeff_model`: the equality of the coefficients.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

/-- A linear isometry gives an isometry of corresponding subspaces. -/
def isoSub {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (f : A →ₗᵢ[ℝ] B) (p : Submodule ℝ A) (q : Submodule ℝ B)
    (h : ∀ a, a ∈ p ↔ f a ∈ q) (hs : ∀ b ∈ q, ∃ a, f a = b) : p ≃ₗᵢ[ℝ] q :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun a => ⟨f a, (h a).mp a.2⟩
      map_add' := fun a b => Subtype.ext (map_add f _ _)
      map_smul' := fun c a => Subtype.ext (map_smul f _ _)
      norm_map' := fun a => f.norm_map a } fun b => by
    obtain ⟨a, ha⟩ := hs b b.2
    exact ⟨⟨a, (h a).mpr (ha ▸ b.2)⟩, Subtype.ext ha⟩

@[simp] theorem coe_isoSub {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (f : A →ₗᵢ[ℝ] B) (p : Submodule ℝ A)
    (q : Submodule ℝ B) (h : ∀ a, a ∈ p ↔ f a ∈ q) (hs : ∀ b ∈ q, ∃ a, f a = b) (a : p) :
    (isoSub f p q h hs a : B) = f a := rfl

variable {G Γ : Type*} [Group G] [Group Γ] {M X T T' V W : Type} [TopologicalSpace M]
  [MulAction G M] [TopologicalSpace X] [MulAction Γ X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [NormedAddCommGroup T'] [InnerProductSpace ℝ T']
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Compatible charts.** The space `X` with the action of `Γ` is mapped to `M` by `j`, the space
`W` with the representation `σ` of `Γ` is mapped to `V` by the isometry `l`, and the elements of the
subgroup `L` act as elements of `K`. The chart `τ'` of `X` corresponds to the chart `τ` of `M` under
the isometry `i`. The vectors which are fixed by `L` are those which are fixed by `K`. -/
structure ChartRestriction {K : Subgroup G} {a : M} (τ : LinearTube M T K a)
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) {L : Subgroup Γ} {a' : X} (τ' : LinearTube X T' L a')
    (σ : Γ →* (W ≃ₗᵢ[ℝ] W)) where
  /-- The map of the spaces. -/
  j : X → M
  /-- The isometry of the coordinate spaces. -/
  i : T' →ₗᵢ[ℝ] T
  /-- The isometry of the representations. -/
  l : W →ₗᵢ[ℝ] V
  j_e : ∀ t, j (τ'.e t) = τ.e (i t)
  exists_mem : ∀ γ ∈ L, ∃ n ∈ K, (∀ x, j (γ • x) = n • j x) ∧ ∀ w, l (σ γ w) = ρ n (l w)
  mem_fix : ∀ t, t ∈ τ'.fix ↔ i t ∈ τ.fix
  exists_fix : ∀ t ∈ τ.fix, ∃ t', i t' = t
  mem_fixedVec : ∀ w, w ∈ fixedVec σ L ↔ l w ∈ fixedVec ρ K
  exists_fixedVec : ∀ v ∈ fixedVec ρ K, ∃ w, l w = v

namespace ChartRestriction

variable {K : Subgroup G} {a : M} {τ : LinearTube M T K a} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  {L : Subgroup Γ} {a' : X} {τ' : LinearTube X T' L a'} {σ : Γ →* (W ≃ₗᵢ[ℝ] W)}
  (C : ChartRestriction τ ρ τ' σ)

variable [FiniteDimensional ℝ T]

/-- **The restriction of a normal model** to a compatible chart. -/
def model (D : NormalModel τ ρ) (hc : ∀ t, ∃ w, C.l w = D.c (C.i t)) : NormalModel τ' σ where
  A := ((isoSub C.i τ'.fix τ.fix C.mem_fix
    C.exists_fix).toContinuousLinearEquiv.prodCongr (.refl ℝ ℝ)).trans
      (D.A.trans (isoSub C.l (fixedVec σ L) (fixedVec ρ K) C.mem_fixedVec
        C.exists_fixedVec).symm.toContinuousLinearEquiv)
  c := ⟨fun t => C.l.equivRange.symm ⟨D.c (C.i t), hc t⟩, by
    refine C.l.equivRange.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact D.c.continuous.comp C.i.continuous⟩
  c_smul k t := by
    obtain ⟨n, hn, h₁, h₂⟩ := C.exists_mem k k.2
    have h₃ (t) : C.l (C.l.equivRange.symm ⟨D.c (C.i t), hc t⟩) = D.c (C.i t) :=
      congrArg Subtype.val (C.l.equivRange.apply_symm_apply ⟨D.c (C.i t), hc t⟩)
    have h₄ : C.i (τ'.rep k t) = τ.rep ⟨n, hn⟩ (C.i t) := by
      apply τ.isOpenEmbedding.injective
      rw [τ.apply_smul, ← C.j_e, ← C.j_e, τ'.apply_smul]
      exact h₁ _
    apply C.l.injective
    change C.l (C.l.equivRange.symm ⟨D.c (C.i (τ'.rep k t)), hc _⟩) =
      C.l (σ k (C.l.equivRange.symm ⟨D.c (C.i t), hc t⟩))
    rw [h₂, h₃, h₃, h₄, D.c_smul]
  c_mem t := by
    have h₃ : C.l (C.l.equivRange.symm ⟨D.c (C.i t), hc t⟩) = D.c (C.i t) :=
      congrArg Subtype.val (C.l.equivRange.apply_symm_apply ⟨D.c (C.i t), hc t⟩)
    rw [Submodule.mem_orthogonal]
    intro w hw
    change inner ℝ w (C.l.equivRange.symm ⟨D.c (C.i t), hc t⟩) = 0
    rw [← C.l.inner_map_map, h₃]
    exact (Submodule.mem_orthogonal _ _).mp (D.c_mem _) _ ((C.mem_fixedVec w).mp hw)
  c_add t u hu := by
    change C.l.equivRange.symm ⟨D.c (C.i (t + u)), hc _⟩ =
      C.l.equivRange.symm ⟨D.c (C.i t), hc t⟩
    congr 2
    rw [map_add, D.c_add _ _ ((C.mem_fix u).mp hu)]
  mem_of_c_eq_zero t ht := by
    rw [C.mem_fix]
    refine D.mem_of_c_eq_zero _ ?_
    have h₁ := (C.l.equivRange.symm.map_eq_zero_iff).mp
      (show C.l.equivRange.symm ⟨D.c (C.i t), hc t⟩ = 0 from ht)
    exact congrArg Subtype.val h₁

omit [FiniteDimensional ℝ T] in
theorem l_model_c (D : NormalModel τ ρ) (hc : ∀ t, ∃ w, C.l w = D.c (C.i t)) (t : T') :
    C.l ((C.model D hc).c t) = D.c (C.i t) :=
  congrArg Subtype.val (C.l.equivRange.apply_symm_apply ⟨D.c (C.i t), hc t⟩)

omit [FiniteDimensional ℝ T] in
theorem l_model_A (D : NormalModel τ ρ) (hc : ∀ t, ∃ w, C.l w = D.c (C.i t)) (u : τ'.fix) (s : ℝ) :
    C.l ((C.model D hc).A (u, s) : W) = D.A (⟨C.i u, (C.mem_fix u).mp u.2⟩, s) :=
  congrArg Subtype.val ((isoSub C.l (fixedVec σ L) (fixedVec ρ K) C.mem_fixedVec
    C.exists_fixedVec).apply_symm_apply (D.A (⟨C.i u, (C.mem_fix u).mp u.2⟩, s)))

variable [FiniteDimensional ℝ T']

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] in
/-- Orthogonal projections to corresponding subspaces. -/
theorem _root_.TopComb.OrbitDegreeCompact.map_orthogonalProjection {f : T' →ₗᵢ[ℝ] T}
    {p : Submodule ℝ T'} {q : Submodule ℝ T} (h : ∀ a, a ∈ p ↔ f a ∈ q)
    (hs : ∀ b ∈ q, ∃ a, f a = b) (t : T') :
    f (p.starProjection t) = q.starProjection (f t) := by
  refine (q.eq_starProjection_of_mem_of_inner_eq_zero ((h _).mp (p.starProjection_apply_mem t))
    fun w hw => ?_).symm
  obtain ⟨w, rfl⟩ := hs w hw
  rw [← map_sub, f.inner_map_map]
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (p.sub_starProjection_mem_orthogonal t) w ((h w).mpr hw)

variable [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [T2Space X] [CompactSpace X]
  [ContinuousConstSMul Γ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **The coefficients of a restricted model.** Let the points of `X` fixed by `L'` correspond to
the points of `M` fixed by `H`, and similarly for the vectors. The coefficient of the restricted
model for `L'` is the coefficient of the given model for `H`. -/
theorem coeff_model (D : NormalModel τ ρ) (hc : ∀ t, ∃ w, C.l w = D.c (C.i t)) {H : Subgroup G}
    {L' : Subgroup Γ} (r : FixedRow ρ M H)
    (h : fixedSubMulAction L' X ≃ₜ fixedSubMulAction H M) (l : fixedVec σ L' ≃ₗᵢ[ℝ] fixedVec ρ H)
    (hh : ∀ x, (h x : M) = C.j x) (hl : ∀ w, (l w : V) = C.l w)
    (hg : ∀ x ∈ H, (1 : G)⁻¹ * x * 1 ∈ K) (hγ : ∀ x ∈ L', (1 : Γ)⁻¹ * x * 1 ∈ L)
    (hi : ∀ t, t ∈ τ'.fixAt L' 1 ↔ C.i t ∈ τ.fixAt H 1)
    (hi' : ∀ t ∈ τ.fixAt H 1, ∃ t', C.i t' = t) :
    (rowTransfer r h l).coeff (C.model D hc) hγ = r.coeff D hg := by
  refine rowTransfer_coeff r h l D (C.model D hc) hg hγ
    (isoSub C.i (τ'.fixAt L' 1) (τ.fixAt H 1) hi hi').toHomeomorph (fun t => ?_) fun t s => ?_
  · exact (hh _).trans ((congrArg C.j (one_smul Γ _)).trans ((C.j_e t).trans
      (one_smul G _).symm))
  · refine Subtype.ext ?_
    rw [hl]
    change C.l (σ 1 (((C.model D hc).A (τ'.proj t, s) : W) + (C.model D hc).c t)) =
      ρ 1 ((D.A (τ.proj (C.i t), s) : V) + D.c (C.i t))
    rw [map_one, map_one]
    change C.l (((C.model D hc).A (τ'.proj t, s) : W) + (C.model D hc).c t) =
      (D.A (τ.proj (C.i t), s) : V) + D.c (C.i t)
    rw [map_add, C.l_model_c, C.l_model_A]
    congr 4
    exact Subtype.ext (map_orthogonalProjection C.mem_fix C.exists_fix t)

end ChartRestriction

end TopComb.OrbitDegreeCompact
