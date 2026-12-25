module

public import TopComb.LeraySchauder.IsotropyModel
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TopComb.LeraySchauder.SubspaceReduction
import TopComb.Obstruction.DegreeCalculus

/-!
# Isotropy models of products with a representation

Let a group act by linear isometries on the Euclidean spaces `V` and `W` and on a further Euclidean
space `F`. An isotropy model `D` for `V → W` gives the model `(v, y) ↦ (D v, y)` for
`V × F → W × F`. The coefficients of the two models are equal
(`TopComb.LeraySchauder.IsotropyModel.orbitCoeff_prodModel`), so that coefficients do not change if
an equivariant map is stabilized by the identity of a representation.

* `TopComb.LeraySchauder.prodRep`: the action on the orthogonal sum;
* `TopComb.LeraySchauder.fixedVecProd`: the fixed vectors of the orthogonal sum;
* `TopComb.LeraySchauder.rowDegree_prod_eq`: the degree on the fixed vectors in terms of the pair of
  components;
* `TopComb.LeraySchauder.IsotropyModel.dvd_orbitCoeff_bot`: the coefficient in the row of the
  trivial group is divisible by the index of the subgroup.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti TopComb.OrbitDegree

namespace TopComb.LeraySchauder

section Pairs

variable {V F : Type*}

theorem withLp_prod_ext {x y : WithLp 2 (V × F)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ofLp_injective 2) (Prod.ext h1 h2)

variable [NormedAddCommGroup V] [NormedAddCommGroup F]

theorem continuous_toLp_prod {X : Type*} [TopologicalSpace X] {f : X → V} {g : X → F}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => WithLp.toLp 2 (f x, g x) :=
  (WithLp.prod_continuous_toLp 2 V F).comp (hf.prodMk hg)

theorem continuousOn_toLp_prod {X : Type*} [TopologicalSpace X] {f : X → V} {g : X → F} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => WithLp.toLp 2 (f x, g x)) s :=
  (WithLp.prod_continuous_toLp 2 V F).comp_continuousOn (hf.prodMk hg)

theorem continuous_withLp_fst : Continuous (WithLp.fst : WithLp 2 (V × F) → V) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 V F)

theorem continuous_withLp_snd : Continuous (WithLp.snd : WithLp 2 (V × F) → F) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 V F)

end Pairs

section Rep

variable {G V W F : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (σ : G →* (F ≃ₗᵢ[ℝ] F))

/-- The orthogonal sum of two representations. -/
def prodRep : G →* (WithLp 2 (V × F) ≃ₗᵢ[ℝ] WithLp 2 (V × F)) where
  toFun g := LinearIsometryEquiv.withLpProdCongr 2 (τ g) (σ g)
  map_one' := LinearIsometryEquiv.ext fun x => withLp_prod_ext (by simp) (by simp)
  map_mul' g h := LinearIsometryEquiv.ext fun x => withLp_prod_ext (by simp) (by simp)

@[simp] theorem prodRep_apply_fst (g : G) (x : WithLp 2 (V × F)) :
    (prodRep τ σ g x).fst = τ g x.fst := rfl

@[simp] theorem prodRep_apply_snd (g : G) (x : WithLp 2 (V × F)) :
    (prodRep τ σ g x).snd = σ g x.snd := rfl

variable {τ ρ σ}

theorem mem_fixedVec_prodRep {H : Subgroup G} {x : WithLp 2 (V × F)} :
    x ∈ fixedVec (prodRep τ σ) H ↔ x.fst ∈ fixedVec τ H ∧ x.snd ∈ fixedVec σ H :=
  ⟨fun h => ⟨fun g hg => congrArg WithLp.fst (h g hg), fun g hg => congrArg WithLp.snd (h g hg)⟩,
    fun h g hg => withLp_prod_ext (h.1 g hg) (h.2 g hg)⟩

theorem isotropyGroup_prodRep (x : WithLp 2 (V × F)) :
    isotropyGroup (prodRep τ σ) x = isotropyGroup τ x.fst ⊓ isotropyGroup σ x.snd :=
  Subgroup.ext fun _ => ⟨fun h => ⟨congrArg WithLp.fst h, congrArg WithLp.snd h⟩,
    fun h => withLp_prod_ext h.1 h.2⟩

variable (τ σ) in
/-- The fixed vectors of the orthogonal sum are the pairs of fixed vectors. -/
def fixedVecProd (H : Subgroup G) :
    fixedVec (prodRep τ σ) H ≃L[ℝ] fixedVec τ H × fixedVec σ H where
  toFun x := (⟨(x : WithLp 2 (V × F)).fst, (mem_fixedVec_prodRep.1 x.2).1⟩,
    ⟨(x : WithLp 2 (V × F)).snd, (mem_fixedVec_prodRep.1 x.2).2⟩)
  invFun p := ⟨WithLp.toLp 2 ((p.1 : V), (p.2 : F)), mem_fixedVec_prodRep.2 ⟨p.1.2, p.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_withLp_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_withLp_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_toLp_prod (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable (σ) in
/-- An isomorphism of the fixed vectors of `V` and `W` gives one for `V × F` and `W × F`. -/
def prodFixed {H : Subgroup G} (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) :
    fixedVec (prodRep τ σ) H ≃L[ℝ] fixedVec (prodRep ρ σ) H :=
  (fixedVecProd τ σ H).trans ((L.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
    (fixedVecProd ρ σ H).symm)

theorem finrank_fixedVec_prodRep [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    (H : Subgroup G) : finrank ℝ (fixedVec (prodRep τ σ) H) =
      finrank ℝ (fixedVec τ H) + finrank ℝ (fixedVec σ H) := by
  rw [(fixedVecProd τ σ H).toLinearEquiv.finrank_eq, finrank_prod]

end Rep

section Degree

/-- The degree on the whole space is the degree on an open set that contains all zeros. -/
theorem brouwerDegree_univ_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : Continuous f) {Ω : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact {x | f x = 0}) (h0 : ∀ x, f x = 0 → x ∈ Ω) :
    brouwerDegree f univ 0 = brouwerDegree f Ω 0 := by
  have h := TopComb.brouwerDegree_eq_add (f := f) isOpen_univ hΩ isOpen_empty (subset_univ _)
    (subset_univ _) hf.continuousOn (by simpa using hK) (fun x _ hx => Or.inl (h0 x hx))
    (fun x _ h => h.elim)
  rw [h, brouwerDegree_eq_zero_of_forall_ne (Ω := ∅) (by simp), add_zero]

variable {G V W F : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (F ≃ₗᵢ[ℝ] F)}
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ F] {H : Subgroup G}

/-- **The degree on the fixed vectors in components.** Let the map `Θ` on `V × F` take the vectors
of `U` fixed by `H` to vectors of `W × F` fixed by `H`, with the components `(L (θ p), κ p)`. The
degree of `Θ` on the vectors fixed by `H` is the degree of `(θ, κ)`. -/
theorem rowDegree_prod_eq (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H)
    {Θ : WithLp 2 (V × F) → WithLp 2 (W × F)} {U : Set (WithLp 2 (V × F))}
    {θ : fixedVec τ H × fixedVec σ H → fixedVec τ H × fixedVec σ H}
    (h : ∀ p : fixedVec τ H × fixedVec σ H, WithLp.toLp 2 ((p.1 : V), (p.2 : F)) ∈ U →
      Θ (WithLp.toLp 2 ((p.1 : V), (p.2 : F))) =
        WithLp.toLp 2 ((L (θ p).1 : W), ((θ p).2 : F))) :
    rowDegree (prodFixed σ L) Θ U =
      brouwerDegree θ {p | WithLp.toLp 2 ((p.1 : V), (p.2 : F)) ∈ U} 0 := by
  have h1 := brouwerDegree_conj_continuousLinearEquiv (fixedVecProd τ σ H).symm θ
    {p | WithLp.toLp 2 ((p.1 : V), (p.2 : F)) ∈ U} 0
  rw [map_zero] at h1
  have h2 : (fixedVecProd τ σ H).symm '' {p | WithLp.toLp 2 ((p.1 : V), (p.2 : F)) ∈ U} =
      ((↑) : fixedVec (prodRep τ σ) H → WithLp 2 (V × F)) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · exact fun hx => ⟨fixedVecProd τ σ H x, hx, (fixedVecProd τ σ H).symm_apply_apply x⟩
  rw [← h1, rowDegree, h2]
  refine brouwerDegree_congr_on fun x hx => ?_
  have h3 := h (fixedVecProd τ σ H x) hx
  have h4 : Θ x ∈ fixedVec (prodRep ρ σ) H := by
    change Θ x = _ at h3
    rw [h3]
    exact mem_fixedVec_prodRep.2 ⟨Subtype.property _, Subtype.property _⟩
  rw [rowMap_eq_of_mem _ h4, ContinuousLinearEquiv.symm_apply_eq]
  exact Subtype.ext h3

/-- Stabilization by the identity does not change the degree of a map on the fixed vectors that
vanishes only at zero. -/
theorem rowDegree_prod_id (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) {θ : V → W} (hθ : Continuous θ)
    (hm : ∀ x ∈ fixedVec τ H, θ x ∈ fixedVec ρ H) (h0 : ∀ x, θ x = 0 ↔ x = 0) :
    rowDegree (prodFixed σ L) (fun x : WithLp 2 (V × F) => WithLp.toLp 2 (θ x.fst, x.snd)) univ =
      rowDegree L θ univ := by
  have hr : Continuous (rowMap L θ) := by
    have := continuousOn_rowMap (U := univ) L hθ.continuousOn
    rwa [preimage_univ, continuousOn_univ] at this
  have hr0 (x : fixedVec τ H) : rowMap L θ x = 0 ↔ x = 0 := by
    rw [rowMap_eq_zero_iff L (hm x x.2), h0, Submodule.coe_eq_zero]
  rw [rowDegree_prod_eq L (θ := fun p => (rowMap L θ p.1, p.2)) fun p _ => by
    rw [rowMap_eq_of_mem L (hm p.1 p.1.2), ContinuousLinearEquiv.apply_symm_apply]
    rfl]
  have h1 (p : fixedVec τ H × fixedVec σ H) (hp : (rowMap L θ p.1, p.2) = 0) : p = 0 :=
    Prod.ext ((hr0 _).1 (Prod.ext_iff.1 hp).1) (Prod.ext_iff.1 hp).2
  have hz1 : {p : fixedVec τ H × fixedVec σ H | (rowMap L θ p.1, p.2) = 0} ⊆ {0} := h1
  have hz2 : {x : fixedVec τ H | rowMap L θ x = 0} ⊆ {0} := fun x hx => (hr0 x).1 hx
  let j : fixedVec τ H →ₗᵢ[ℝ] fixedVec τ H × fixedVec σ H :=
    { toLinearMap := LinearMap.inl ℝ _ _
      norm_map' := fun x => by simp [Prod.norm_def] }
  have h2 : j ⁻¹' ball 0 1 = ball 0 1 := by
    ext x
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, j.norm_map]
  change brouwerDegree _ univ 0 = brouwerDegree _ univ 0
  rw [brouwerDegree_univ_eq (Ω := ball 0 1)
      ((hr.comp continuous_fst).prodMk continuous_snd) isOpen_ball
      ((finite_singleton 0).subset hz1).isCompact fun p hp => h1 p hp ▸ mem_ball_self one_pos,
    brouwerDegree_univ_eq hr (Ω := ball 0 1) isOpen_ball
      ((finite_singleton 0).subset hz2).isCompact
      fun x hx => (hr0 x).1 hx ▸ mem_ball_self one_pos, ← h2]
  have h3 := brouwerDegree_id_sub_linearIsometry j (W := ball 0 1) isOpen_ball isBounded_ball
    (g := fun p => p.1 - rowMap L θ p.1) (by fun_prop) fun p hp h => ?_
  · refine (brouwerDegree_congr_on fun p _ => ?_).trans (h3.trans (brouwerDegree_congr_on
      fun x _ => ?_))
    · exact Prod.ext (sub_sub_cancel _ _).symm (sub_zero _).symm
    · exact sub_sub_cancel _ _
  · have h4 : p = 0 := h1 p (Prod.ext (by
      exact sub_eq_self.1 (Prod.ext_iff.1 h).1.symm) (Prod.ext_iff.1 h).2)
    rw [isOpen_ball.frontier_eq, h4] at hp
    exact hp.2 (mem_ball_self one_pos)

namespace IsotropyModel

variable {K : Subgroup G} (D : IsotropyModel τ ρ K)

variable (σ) in
/-- The model `(v, y) ↦ (D v, y)`. -/
def prodModel : IsotropyModel (prodRep τ σ) (prodRep ρ σ) K where
  A := prodFixed σ D.A
  c := ⟨fun x => WithLp.toLp 2 (D.c x.fst, x.snd),
    continuous_toLp_prod (D.c.continuous.comp continuous_withLp_fst) continuous_withLp_snd⟩
  c_zero := withLp_prod_ext D.c_zero rfl
  c_smul k hk x := withLp_prod_ext (D.c_smul k hk x.fst) rfl
  c_add u x := withLp_prod_ext (D.c_add ⟨_, (mem_fixedVec_prodRep.1 u.2).1⟩ x.fst) rfl
  eq_zero_of_c_eq_zero x hx := by
    have h1 : WithLp.toLp 2 (D.c x.fst, x.snd) = 0 := hx
    have h2 := Prod.ext_iff.1 (WithLp.toLp_injective 2 (h1.trans (WithLp.toLp_zero 2).symm))
    exact withLp_prod_ext (D.eq_zero_of_c_eq_zero _ h2.1) h2.2

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ F] in
theorem translate_prodModel (g : G) : (D.prodModel σ).translate g =
    fun x : WithLp 2 (V × F) => WithLp.toLp 2 (D.translate g x.fst, x.snd) := by
  funext x
  exact withLp_prod_ext rfl (rep_apply_inv_self g x.snd)

/-- **Stabilization does not change the coefficients.** -/
theorem orbitCoeff_prodModel (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) :
    (D.prodModel σ).orbitCoeff (prodFixed σ L) = D.orbitCoeff L := by
  classical
  rw [orbitCoeff, orbitCoeff]
  refine finsum_congr fun q => ?_
  split_ifs with hq
  · rw [translate_prodModel]
    exact rowDegree_prod_id L (D.continuous_translate _)
      (fun x hx => D.translate_mem_fixedVec hq hx) fun x => D.translate_eq_zero_iff _
  · rfl

omit [FiniteDimensional ℝ F] in
/-- **The coefficient in the row of the trivial group.** The degrees of the translates of the model
differ by signs that define a homomorphism from `G`. The sum over `G ⧸ K` is zero or the index of
`K` times the degree of the model. -/
theorem dvd_orbitCoeff_bot [Finite G] (L : fixedVec τ (⊥ : Subgroup G) ≃L[ℝ] fixedVec ρ ⊥) :
    (K.index : ℤ) ∣ D.orbitCoeff L := by
  classical
  have := Fintype.ofFinite (G ⧸ K)
  have hV (v : V) : v ∈ fixedVec τ (⊥ : Subgroup G) := fun g hg => by
    rw [Subgroup.mem_bot.1 hg, map_one]; rfl
  have hW (w : W) : w ∈ fixedVec ρ (⊥ : Subgroup G) := fun g hg => by
    rw [Subgroup.mem_bot.1 hg, map_one]; rfl
  let X := fixedVec τ (⊥ : Subgroup G)
  let a (g : G) (x : X) : X := ⟨τ g⁻¹ x, hV _⟩
  let b (g : G) (x : X) : X := L.symm ⟨ρ g (L x), hW _⟩
  let c : X → X := rowMap L D.c
  have ha (g : G) : Continuous (a g) :=
    ((τ g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _
  have hb (g : G) : Continuous (b g) := L.symm.continuous.comp
    (((ρ g).continuous.comp (continuous_subtype_val.comp L.continuous)).subtype_mk _)
  have hc : Continuous c := by
    have := continuousOn_rowMap (U := univ) L D.c.continuous.continuousOn
    rwa [preimage_univ, continuousOn_univ] at this
  have ha0 (g : G) (x : X) : a g x = 0 ↔ x = 0 := by
    rw [← Submodule.coe_eq_zero, ← Submodule.coe_eq_zero (x := x)]
    exact LinearIsometryEquiv.map_eq_zero_iff _
  have hb0 (g : G) (x : X) : b g x = 0 ↔ x = 0 := by
    rw [map_eq_zero_iff _ L.symm.injective, ← Submodule.coe_eq_zero]
    refine (LinearIsometryEquiv.map_eq_zero_iff (ρ g)).trans ?_
    rw [Submodule.coe_eq_zero, map_eq_zero_iff _ L.injective]
  have hc0 (x : X) : c x = 0 ↔ x = 0 := by
    rw [rowMap_eq_zero_iff L (hW _), D.c_eq_zero_iff, Submodule.coe_eq_zero]
  have comp {f h : X → X} (hf : Continuous f) (hh : Continuous h) (hf0 : ∀ x, f x = 0 ↔ x = 0)
      (hh0 : ∀ x, h x = 0 ↔ x = 0) : brouwerDegree (fun x => h (f x)) univ 0 =
        brouwerDegree f univ 0 * brouwerDegree h univ 0 :=
    have h1 : {x ∈ (univ : Set X) | f x = 0} ⊆ {0} := fun x hx => (hf0 x).1 hx.2
    brouwerDegree_comp_of_unique_zero hh hh0 isOpen_univ hf.continuousOn
      ((finite_singleton 0).subset h1).isCompact
  have hid : brouwerDegree (fun x : X => x) univ 0 = 1 := by
    simpa using brouwerDegree_id_sub_const (E := X) (c := 0) isOpen_univ (mem_univ _)
  have ha1 : a 1 = fun x => x := funext fun x => Subtype.ext (by
    change τ 1⁻¹ (x : V) = x
    rw [inv_one, map_one]; rfl)
  have hb1 : b 1 = fun x => x := funext fun x => by
    change L.symm ⟨ρ 1 (L x), _⟩ = x
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [map_one]; rfl)
  have ham (g h : G) : a (g * h) = fun x => a h (a g x) := funext fun x => Subtype.ext (by
    change τ (g * h)⁻¹ (x : V) = τ h⁻¹ (τ g⁻¹ x)
    rw [mul_inv_rev, rep_mul_apply])
  have hbm (g h : G) : b (g * h) = fun x => b g (b h x) := funext fun x => by
    refine congrArg L.symm (Subtype.ext ?_)
    change ρ (g * h) (L x) = ρ g (L (L.symm ⟨ρ h (L x), _⟩))
    rw [L.apply_symm_apply, rep_mul_apply]
  let χ : G →* ℤ :=
    { toFun := fun g => brouwerDegree (a g) univ 0 * brouwerDegree (b g) univ 0
      map_one' := by rw [ha1, hb1, hid, one_mul]
      map_mul' := fun g h => by
        rw [ham, hbm, comp (ha g) (ha h) (ha0 g) (ha0 h), comp (hb h) (hb g) (hb0 h) (hb0 g)]
        ring }
  have hdeg (g : G) : rowDegree L (D.translate g) univ = χ g * brouwerDegree c univ 0 := by
    have h1 : rowMap L (D.translate g) = fun x => b g (c (a g x)) := funext fun x => by
      rw [rowMap_eq_of_mem L (hW _)]
      refine congrArg L.symm (Subtype.ext ?_)
      change D.translate g x = ρ g (L (rowMap L D.c (a g x)))
      rw [rowMap_eq_of_mem L (hW _), L.apply_symm_apply]
      rfl
    change brouwerDegree _ univ 0 = _
    rw [h1, comp (h := b g) (f := fun x => c (a g x)) (hc.comp (ha g)) (hb g)
      (fun x => (hc0 _).trans (ha0 g x)) (hb0 g), comp (ha g) hc (ha0 g) hc0]
    change _ = brouwerDegree (a g) univ 0 * brouwerDegree (b g) univ 0 * _
    ring
  have hall (q : G ⧸ K) : ∀ x ∈ (⊥ : Subgroup G), q.out⁻¹ * x * q.out ∈ K := fun x hx => by
    rw [Subgroup.mem_bot.1 hx, mul_one, inv_mul_cancel]
    exact K.one_mem
  rw [orbitCoeff, finsum_eq_sum_of_fintype]
  simp only [ite_eq_left (hall _), hdeg]
  rw [← Finset.sum_mul]
  by_cases h0 : brouwerDegree c univ 0 = 0
  · rw [h0, mul_zero]; exact dvd_zero _
  refine Dvd.dvd.mul_right ?_ _
  have hχK (k : G) (hk : k ∈ K) : χ k = 1 := by
    have h1 := D.translate_mul 1 hk
    have h2 := hdeg (1 * k)
    rw [h1, hdeg 1, one_mul, map_one, one_mul] at h2
    exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact h2)).symm
  have hout (g : G) : χ (QuotientGroup.mk g : G ⧸ K).out = χ g := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    rw [hk, map_mul, hχK k k.2, mul_one]
  by_cases h1 : ∀ g, χ g = 1
  · simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  · push Not at h1
    obtain ⟨g, hg⟩ := h1
    have h2 : χ g * ∑ q : G ⧸ K, χ q.out = ∑ q : G ⧸ K, χ q.out := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (MulAction.toPerm g) fun q : G ⧸ K => χ q.out]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← map_mul, ← hout (g * q.out)]
      congr 2
      change (QuotientGroup.mk (g * q.out) : G ⧸ K) = g • q
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h3 : (χ g - 1) * ∑ q : G ⧸ K, χ q.out = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    rw [(mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hg)]
    exact dvd_zero _

end IsotropyModel

end Degree

end TopComb.LeraySchauder
