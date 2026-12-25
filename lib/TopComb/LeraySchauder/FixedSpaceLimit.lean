module

public import TopComb.LeraySchauder.OrbitTypeWinding
public import TopComb.LeraySchauder.PrimeOrderGroups
import TopComb.LeraySchauder.Degree
import TopComb.LeraySchauder.SubspaceReduction

/-!
# Winding numbers on a sequence of subspaces

Let `A` be a compact map on the closure of a bounded open set `Ω` in `V × E`, where `V` has finite
dimension, and consider the field `(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))`. If the subspaces `M n` of
`E` have the limit `F ≤ M n`, the winding number of the field on `V × M n` is that on `V × F` for
large `n`. The space `E` is an inner product space of arbitrary dimension, and completeness is not
needed, since the values of `A` lie in a compact set.

* `TopComb.LeraySchauder.IsSubmoduleLimit`: `F` is the limit of the subspaces `M n ≥ F`;
* `TopComb.LeraySchauder.IsApproximatedBy.isSubmoduleLimit_fixedVec`: if the subgroups `P n ≤ T`
  approximate `T`, the vectors fixed by `T` are the limit of the vectors fixed by `P n`;
* `TopComb.LeraySchauder.IsSubmoduleLimit.eventually_eq`: in a space of finite dimension the
  subspaces are eventually equal to the limit;
* `TopComb.LeraySchauder.subspaceWinding`: the winding number on `F₁ × Q` for subspaces `F₁` of `V`
  and `Q` of `E`;
* `TopComb.LeraySchauder.IsSubmoduleLimit.eventually_subspaceWinding_eq`: the limit theorem.
-/

@[expose] public section

noncomputable section

open Set Metric Module Filter TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

/-- The subspace `F` is contained in all subspaces `M n`, and it contains all accumulation points of
sequences `z n ∈ M n`. -/
structure IsSubmoduleLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Submodule ℝ E)
    (M : ℕ → Submodule ℝ E) : Prop where
  le : ∀ n, F ≤ M n
  mem : ∀ y, (∀ ε > 0, ∃ᶠ n in atTop, ∃ z ∈ M n, ‖z - y‖ < ε) → y ∈ F

section Limit

variable {E : Type*} [NormedAddCommGroup E]

/-- A sequence in a compact set, with infinitely many terms in the subspaces `M n`, has an
accumulation point in the limit. -/
theorem IsSubmoduleLimit.exists_mem [NormedSpace ℝ E] {F : Submodule ℝ E} {M : ℕ → Submodule ℝ E}
    (h : IsSubmoduleLimit F M) {C : Set E} (hC : IsCompact C)
    (hf : ∃ᶠ n in atTop, ∃ z ∈ M n, z ∈ C) : ∃ y ∈ C, y ∈ F := by
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hf
  choose z hz hzC using h1
  obtain ⟨y, hy, ψ, hψ, hlim⟩ := hC.tendsto_subseq hzC
  refine ⟨y, hy, h.mem y fun ε hε => ?_⟩
  have h2 : ∀ᶠ k in atTop, ‖z (ψ k) - y‖ < ε := by
    filter_upwards [hlim.eventually_mem (ball_mem_nhds y hε)] with k hk
    exact mem_ball_iff_norm.1 hk
  have h3 : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  exact h3.frequently (h2.mono fun k hk => ⟨_, hz (ψ k), hk⟩).frequently

/-- In a space of finite dimension the subspaces are eventually equal to their limit. -/
theorem IsSubmoduleLimit.eventually_eq [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Submodule ℝ E} {M : ℕ → Submodule ℝ E} (h : IsSubmoduleLimit F M) :
    ∀ᶠ n in atTop, M n = F := by
  by_contra hf
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hC : IsCompact (sphere (0 : E) 1 ∩ (Fᗮ : Submodule ℝ E)) :=
    (isCompact_sphere 0 1).inter_right (Submodule.isClosed_orthogonal F)
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := h.exists_mem hC ((not_eventually.1 hf).mono fun n hn => by
    obtain ⟨x, hx, hxF⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne (h.le n) fun h1 => hn h1.symm)
    let u : E := x - F.starProjection x
    have hu : u ≠ 0 := fun h1 => hxF (by
      rw [sub_eq_zero.1 h1]
      exact Submodule.starProjection_apply_mem _ _)
    have huM : u ∈ M n := (M n).sub_mem hx (h.le n (Submodule.starProjection_apply_mem _ _))
    refine ⟨‖u‖⁻¹ • u, (M n).smul_mem _ huM, ?_,
      Submodule.smul_mem _ _ (F.sub_starProjection_mem_orthogonal x)⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)])
  have h1 : y = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint F) y hy hy2
  rw [h1, mem_sphere_zero_iff_norm, norm_zero] at hy1
  exact zero_ne_one hy1

/-- If the subgroups `P n ≤ T` approximate `T`, the subspace of vectors fixed by `T` is the limit of
the subspaces of vectors fixed by `P n`. -/
theorem IsApproximatedBy.isSubmoduleLimit_fixedVec [InnerProductSpace ℝ E] {G : Type*} [Group G]
    [TopologicalSpace G] {T : Subgroup G} {P : ℕ → Subgroup G} (h : IsApproximatedBy T P)
    (hP : ∀ n, P n ≤ T) {σ : G →* (E ≃ₗᵢ[ℝ] E)} (hσ : ∀ x, Continuous fun g => σ g x) :
    IsSubmoduleLimit (fixedVec σ T) fun n => fixedVec σ (P n) := by
  refine ⟨fun n x hx g hg => hx g (hP n hg), fun y hy g hg => ?_⟩
  by_contra hne
  have hpos : 0 < ‖σ g y - y‖ / 3 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  obtain ⟨n, ⟨z, hz, hzy⟩, k, hk, hky⟩ := ((hy _ hpos).and_eventually (h g hg _
    ((hσ y).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hpos)))).exists
  have hky' : ‖σ k y - σ g y‖ < ‖σ g y - y‖ / 3 := mem_ball_iff_norm.1 hky
  have h1 : ‖σ k z - σ k y‖ < ‖σ g y - y‖ / 3 := by rwa [← map_sub, LinearIsometryEquiv.norm_map]
  rw [hz k hk] at h1
  have h2 : σ g y - y = -(σ k y - σ g y) - (z - σ k y) + (z - y) := by abel
  have h3 : ‖σ g y - y‖ ≤ ‖σ k y - σ g y‖ + ‖z - σ k y‖ + ‖z - y‖ := by
    conv_lhs => rw [h2]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
    rw [norm_neg]
  linarith

end Limit

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {Φ : E → E}
  {M : Submodule ℝ E}

/-- The restriction of a compact field to a closed subspace that it preserves. -/
theorem IsCompactField.toSubmodule (hΦ : IsCompactField Φ (closure Ω)) (hM : IsClosed (M : Set E))
    (h : ∀ x ∈ closure Ω, x ∈ M → Φ x ∈ M) :
    IsCompactField (fun x : M => LeraySchauder.toSubmodule M (Φ x)) (closure ((↑) ⁻¹' Ω)) := by
  have hcl : MapsTo ((↑) : M → E) (closure ((↑) ⁻¹' Ω)) (closure Ω) :=
    continuous_subtype_val.closure_preimage_subset Ω
  refine ((IsCompactMapOn.comp hΦ continuous_subtype_val.continuousOn hcl).toSubmodule
    (F := M) hM fun x hx => M.sub_mem x.2 (h _ (hcl hx) x.2)).congr fun x hx => Subtype.ext ?_
  rw [coe_toSubmodule_of_mem (M.sub_mem x.2 (h _ (hcl hx) x.2)), Submodule.coe_sub,
    coe_toSubmodule_of_mem (h _ (hcl hx) x.2)]

/-- **Limit theorem for the winding numbers on subspaces.** Let `F` be the limit of the closed
subspaces `M n`, and let the compact field `Φ` preserve these subspaces, with a positive lower bound
of its norm on the points of the frontier in the subspaces `M n`. For large `n` the winding numbers
of the restrictions to `M n` and to `F` agree. -/
theorem IsSubmoduleLimit.eventually_windingNumber_eq {F : Submodule ℝ E} {M : ℕ → Submodule ℝ E}
    (h : IsSubmoduleLimit F M) (hF : IsClosed (F : Set E))
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΦ : IsCompactField Φ (closure Ω))
    (hmF : ∀ x ∈ closure Ω, x ∈ F → Φ x ∈ F) (hmM : ∀ n, ∀ x ∈ closure Ω, x ∈ M n → Φ x ∈ M n)
    {m : ℝ} (hm : 0 < m) (hle : ∀ n, ∀ x ∈ frontier Ω, x ∈ M n → m ≤ ‖Φ x‖) :
    ∀ᶠ n in atTop, windingNumber (fun x : M n => toSubmodule (M n) (Φ x)) ((↑) ⁻¹' Ω) =
      windingNumber (fun x : F => toSubmodule F (Φ x)) ((↑) ⁻¹' Ω) := by
  classical
  let A : E → E := fun x => x - Φ x
  have hA : IsCompactMapOn A (closure Ω) := hΦ
  obtain ⟨C, hC, hmC⟩ := hA.2
  -- an approximation with values in a finite-dimensional subspace of the limit
  obtain ⟨Q, hQ, R, hR, hRm⟩ := exists_schauderProjection (E := F)
    (K := ((↑) : F → E) ⁻¹' C) (hF.isClosedEmbedding_subtypeVal.isCompact_preimage hC) (half_pos hm)
  have hRc : ContinuousOn (fun y => R (toSubmodule F y)) (C ∩ F) := by
    refine hR.comp (Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (continuousOn_id.congr fun y hy => coe_toSubmodule_of_mem hy.2)) fun y hy => ?_
    change (toSubmodule F y : E) ∈ C
    rw [coe_toSubmodule_of_mem hy.2]
    exact hy.1
  obtain ⟨S, hS⟩ := exists_continuous_eqOn (hC.isClosed.inter hF) hRc
  have hSm (y : E) (hyC : y ∈ C) (hyF : y ∈ F) : ‖((S y : F) : E) - y‖ < m := by
    rw [hS ⟨hyC, hyF⟩]
    have h1 := hRm (toSubmodule F y) (by
      change (toSubmodule F y : E) ∈ C
      rwa [coe_toSubmodule_of_mem hyF])
    have h2 : ‖((R (toSubmodule F y) : F) : E) - (toSubmodule F y : E)‖ ≤ m / 2 := h1
    rw [coe_toSubmodule_of_mem hyF] at h2
    exact h2.trans_lt (half_lt_self hm)
  -- the common value
  have key (M : Submodule ℝ E) (hFM : F ≤ M) (hmM : ∀ x ∈ closure Ω, x ∈ M → Φ x ∈ M)
      (hle : ∀ x ∈ frontier Ω, x ∈ M → m ≤ ‖Φ x‖)
      (hM : ∀ y ∈ C, y ∈ M → ‖((S y : F) : E) - y‖ < m) :
      windingNumber (fun x : M => toSubmodule M (Φ x)) ((↑) ⁻¹' Ω) =
        brouwerDegree (fun q : Q => q - S (A ((q : F) : E))) {q : Q | ((q : F) : E) ∈ Ω} 0 := by
    let j : Q →ₗᵢ[ℝ] M :=
      { toFun := fun q => ⟨((q : F) : E), hFM (q : F).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun _ => rfl }
    have hcl : MapsTo ((↑) : M → E) (closure ((↑) ⁻¹' Ω)) (closure Ω) :=
      continuous_subtype_val.closure_preimage_subset Ω
    refine windingNumber_eq_traceDegree (hΩ.preimage continuous_subtype_val)
      (isBounded_preimage_linearIsometry M.subtypeₗᵢ hb) j (G := fun x => S (A x))
      (S.continuous.comp_continuousOn (hA.1.comp continuous_subtype_val.continuousOn hcl))
      fun x hx => ?_
    have hx' := continuous_subtype_val.frontier_preimage_subset Ω hx
    have hxc := frontier_subset_closure hx'
    rw [toSubmodule_of_mem (hmM _ hxc x.2)]
    exact (hM (A x) (hmC hxc) (M.sub_mem x.2 (hmM _ hxc x.2))).trans_le (hle x hx' x.2)
  have hD : IsCompact (C ∩ {y | m ≤ ‖((S y : F) : E) - y‖}) :=
    hC.inter_right (isClosed_le continuous_const (by fun_prop))
  have hev : ∀ᶠ n in atTop, ∀ y ∈ C, y ∈ M n → ‖((S y : F) : E) - y‖ < m := by
    by_contra hf
    obtain ⟨y, hy, hyF⟩ := h.exists_mem hD ((not_eventually.1 hf).mono fun n hn => by
      push Not at hn
      obtain ⟨y, hyC, hyM, h1⟩ := hn
      exact ⟨y, hyM, hyC, h1⟩)
    exact (hSm y hy.1 hyF).not_ge hy.2
  filter_upwards [hev] with n hn
  exact (key (M n) (h.le n) (hmM n) (hle n) hn).trans
    (key F le_rfl hmF (fun x hx hxF => hle 0 x hx (h.le 0 hxF)) hSm).symm

end Field

section Rows

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F₁ : Submodule ℝ V} {F₂ : Submodule ℝ W}

/-- **The winding number on a product of subspaces.** The restriction of the field
`(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))` to `F₁ × Q`, with values in `F₂ × Q`, where `F₁` and `F₂` are
identified by `L`. For the spaces of vectors fixed by a subgroup this is `rowWinding`. -/
def subspaceWinding (L : F₁ ≃L[ℝ] F₂) (Q : Submodule ℝ E) (A : V × E → W × E) (Ω : Set (V × E)) :
    ℤ :=
  windingNumber (fun p : F₁ × Q => (L.symm (toSubmodule F₂ (A (p.1, p.2)).1),
    p.2 - toSubmodule Q (A (p.1, p.2)).2)) {p | ((p.1 : V), (p.2 : E)) ∈ Ω}

theorem rowWinding_eq_subspaceWinding {G : Type*} [Group G] {τ : G →* (V ≃ₗᵢ[ℝ] V)}
    {ρ : G →* (W ≃ₗᵢ[ℝ] W)} (σ : G →* (E ≃ₗᵢ[ℝ] E)) {H : Subgroup G}
    (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) (A : V × E → W × E) (Ω : Set (V × E)) :
    rowWinding σ L A Ω = subspaceWinding L (fixedVec σ H) A Ω := rfl

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The field on `F₁ × E`, defined with the orthogonal projection to `F₂`. -/
private def prodField (L : F₁ ≃L[ℝ] F₂) (A : V × E → W × E) (p : F₁ × E) : F₁ × E :=
  (L.symm (F₂.orthogonalProjectionOnto (A (p.1, p.2)).1), p.2 - (A (p.1, p.2)).2)

omit [FiniteDimensional ℝ V] in
private theorem subspaceWinding_eq (L : F₁ ≃L[ℝ] F₂) {Q : Submodule ℝ E}
    (hQ : IsClosed (Q : Set E)) {A : V × E → W × E} {Ω : Set (V × E)} (hΩ : IsOpen Ω)
    (hA0 : ∀ p ∈ frontier Ω, ((A p).1, p.2 - (A p).2) ≠ 0)
    (hm : ∀ p ∈ closure Ω, p.1 ∈ F₁ → p.2 ∈ Q → (A p).1 ∈ F₂ ∧ (A p).2 ∈ Q)
    (hc : IsCompactField (prodField L A) (closure {p : F₁ × E | ((p.1 : V), p.2) ∈ Ω}))
    (hbΩ : Bornology.IsBounded {p : F₁ × E | ((p.1 : V), p.2) ∈ Ω}) :
    subspaceWinding L Q A Ω = windingNumber
      (fun x : (⊤ : Submodule ℝ F₁).prod Q => toSubmodule _ (prodField L A x))
      ((↑) ⁻¹' {p : F₁ × E | ((p.1 : V), p.2) ∈ Ω}) := by
  have hκ : Continuous fun p : F₁ × E => ((p.1 : V), p.2) := by fun_prop
  set O : Set (F₁ × E) := {p : F₁ × E | ((p.1 : V), p.2) ∈ Ω} with hO
  have hOo : IsOpen O := hΩ.preimage hκ
  have hcl : MapsTo (fun p : F₁ × E => ((p.1 : V), p.2)) (closure O) (closure Ω) :=
    hκ.closure_preimage_subset Ω
  have hfr : MapsTo (fun p : F₁ × E => ((p.1 : V), p.2)) (frontier O) (frontier Ω) :=
    hκ.frontier_preimage_subset Ω
  let P := (⊤ : Submodule ℝ F₁).prod Q
  have hP : IsClosed (P : Set (F₁ × E)) := by
    rw [Submodule.prod_coe, Submodule.top_coe]
    exact isClosed_univ.prod hQ
  have hmem (x : F₁ × E) (hx : x ∈ closure O) (hxP : x ∈ P) : prodField L A x ∈ P :=
    ⟨Submodule.mem_top, Q.sub_mem hxP.2 (hm _ (hcl hx) x.1.2 hxP.2).2⟩
  let e : P ≃ₗᵢ[ℝ] F₁ × Q :=
    { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1, x.2), Submodule.mem_top, x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  have hfP (x : P) (hx : x ∈ frontier (((↑) : P → F₁ × E) ⁻¹' O)) : (x : F₁ × E) ∈ frontier O :=
    continuous_subtype_val.frontier_preimage_subset O hx
  have hv (x : P) (hx : x ∈ frontier (((↑) : P → F₁ × E) ⁻¹' O)) :
      e (toSubmodule P (prodField L A x)) =
        (L.symm (toSubmodule F₂ (A ((x.1.1 : V), x.1.2)).1),
          (⟨x.1.2, x.2.2⟩ : Q) - toSubmodule Q (A ((x.1.1 : V), x.1.2)).2) := by
    have hx1 := frontier_subset_closure (hfP x hx)
    obtain ⟨h1, h2⟩ := hm _ (hcl hx1) x.1.1.2 x.2.2
    rw [toSubmodule_of_mem (hmem _ hx1 x.2), toSubmodule_of_mem h1, toSubmodule_of_mem h2]
    refine Prod.ext ?_ rfl
    change L.symm (F₂.orthogonalProjectionOnto (A ((x.1.1 : V), x.1.2)).1) = _
    exact congrArg L.symm (F₂.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h1⟩)
  rw [← windingNumber_conj e (hOo.preimage continuous_subtype_val)
    (isBounded_preimage_linearIsometry P.subtypeₗᵢ hbΩ)
    ((hc.toSubmodule hP hmem).mono frontier_subset_closure) fun x hx h => ?_]
  · have hset : e '' ((↑) ⁻¹' O) = {p : F₁ × Q | ((p.1 : V), (p.2 : E)) ∈ Ω} :=
      e.toEquiv.image_eq_preimage_symm _
    rw [hset]
    refine windingNumber_congr fun p hp => (hv (e.symm p) ?_).symm
    rw [← hset] at hp
    have h1 := e.toHomeomorph.image_frontier (((↑) : P → F₁ × E) ⁻¹' O)
    replace h1 : e '' frontier (((↑) : P → F₁ × E) ⁻¹' O) = frontier (e '' ((↑) ⁻¹' O)) := h1
    rw [← h1] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rwa [e.symm_apply_apply]
  · have h1 := (hv x hx).symm.trans ((congrArg e h).trans (map_zero e))
    obtain ⟨h2, h3⟩ := hm _ (hcl (frontier_subset_closure (hfP x hx))) x.1.1.2 x.2.2
    rw [toSubmodule_of_mem h2, toSubmodule_of_mem h3] at h1
    refine hA0 _ (hfr (hfP x hx)) (Prod.ext ?_ ?_)
    · exact congrArg Subtype.val ((map_eq_zero_iff _ L.symm.injective).1 (Prod.ext_iff.1 h1).1)
    · exact congrArg Subtype.val (Prod.ext_iff.1 h1).2

/-- **Limit theorem for products.** Let the compact map `A` take the points of the closure of `Ω` in
`F₁ × M n` to `F₂ × M n`, for a sequence of closed subspaces `M n` of `E` with the limit `F`, and
let the field `(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))` have no zeros on the frontier. For large `n` the
winding numbers on `F₁ × M n` and on `F₁ × F` agree. -/
theorem IsSubmoduleLimit.eventually_subspaceWinding_eq {F : Submodule ℝ E} {M : ℕ → Submodule ℝ E}
    (h : IsSubmoduleLimit F M) (hF : IsClosed (F : Set E)) (hM : ∀ n, IsClosed (M n : Set E))
    (L : F₁ ≃L[ℝ] F₂) {A : V × E → W × E} {Ω : Set (V × E)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hA : IsCompactMapOn A (closure Ω))
    (hA0 : ∀ p ∈ frontier Ω, ((A p).1, p.2 - (A p).2) ≠ 0)
    (hmF : ∀ p ∈ closure Ω, p.1 ∈ F₁ → p.2 ∈ F → (A p).1 ∈ F₂ ∧ (A p).2 ∈ F)
    (hmM : ∀ n, ∀ p ∈ closure Ω, p.1 ∈ F₁ → p.2 ∈ M n → (A p).1 ∈ F₂ ∧ (A p).2 ∈ M n) :
    ∀ᶠ n in atTop, subspaceWinding L (M n) A Ω = subspaceWinding L F A Ω := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : ProperSpace F₁ := FiniteDimensional.proper ℝ F₁
  have hκ : Continuous fun p : F₁ × E => ((p.1 : V), p.2) := by fun_prop
  set O : Set (F₁ × E) := {p : F₁ × E | ((p.1 : V), p.2) ∈ Ω} with hO
  have hOo : IsOpen O := hΩ.preimage hκ
  have hOb : Bornology.IsBounded O := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    exact isBounded_iff_forall_norm_le.2 ⟨R, fun p hp => hR _ hp⟩
  have hcl : MapsTo (fun p : F₁ × E => ((p.1 : V), p.2)) (closure O) (closure Ω) :=
    hκ.closure_preimage_subset Ω
  have hfr : MapsTo (fun p : F₁ × E => ((p.1 : V), p.2)) (frontier O) (frontier Ω) :=
    hκ.frontier_preimage_subset Ω
  have hAκ : IsCompactMapOn (fun p : F₁ × E => A ((p.1 : V), p.2)) (closure O) :=
    hA.comp hκ.continuousOn hcl
  have hc : IsCompactField (prodField L A) (closure O) := by
    have h1 : IsCompactMapOn (Prod.fst : F₁ × E → F₁) (closure O) :=
      ⟨continuousOn_fst, _, (LipschitzWith.prod_fst.isBounded_image hOb.closure).isCompact_closure,
        fun p hp => subset_closure ⟨p, hp, rfl⟩⟩
    refine ((h1.sub (hAκ.continuous_comp (g := fun a : W × E =>
      L.symm (F₂.orthogonalProjectionOnto a.1)) (by fun_prop))).prodMk
        (hAκ.continuous_comp continuous_snd)).congr fun p _ => ?_
    exact Prod.ext rfl (sub_sub_cancel _ _)
  -- a lower bound
  obtain ⟨m, hm, hle⟩ := exists_pos_forall_le_norm_field (A := fun p => A p.2)
    (isClosed_Icc.prod isClosed_frontier) ((isBounded_Icc 0 1).prod
      (hb.closure.subset frontier_subset_closure)) (hA.comp continuousOn_snd
        fun p hp => frontier_subset_closure hp.2) fun p hp => hA0 _ hp.2
  obtain ⟨c, hc0, hcL⟩ : ∃ c > 0, ∀ w : F₂, c * ‖w‖ ≤ ‖L.symm w‖ := by
    refine ⟨(‖(L : F₁ →L[ℝ] F₂)‖ + 1)⁻¹, by positivity, fun w => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    have h1 := (L : F₁ →L[ℝ] F₂).le_opNorm (L.symm w)
    rw [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at h1
    nlinarith [norm_nonneg (L.symm w)]
  let N : Submodule ℝ E → Submodule ℝ (F₁ × E) := fun Q => (⊤ : Submodule ℝ F₁).prod Q
  have hN : IsSubmoduleLimit (N F) fun n => N (M n) := by
    refine ⟨fun n p hp => ⟨hp.1, h.le n hp.2⟩, fun y hy => ⟨Submodule.mem_top, h.mem _
      fun ε hε => (hy ε hε).mono ?_⟩⟩
    rintro n ⟨z, hz, hzy⟩
    exact ⟨z.2, hz.2, (norm_snd_le (z - y)).trans_lt hzy⟩
  have hNc : IsClosed (N F : Set (F₁ × E)) := by
    change IsClosed (((⊤ : Submodule ℝ F₁).prod F : Submodule ℝ (F₁ × E)) : Set (F₁ × E))
    rw [Submodule.prod_coe, Submodule.top_coe]
    exact isClosed_univ.prod hF
  have key := hN.eventually_windingNumber_eq hNc hOo hOb hc
    (fun x hx hxF => ⟨Submodule.mem_top, F.sub_mem hxF.2 (hmF _ (hcl hx) x.1.2 hxF.2).2⟩)
    (fun n x hx hxM => ⟨Submodule.mem_top,
      (M n).sub_mem hxM.2 (hmM n _ (hcl hx) x.1.2 hxM.2).2⟩)
    (m := min c 1 * m) (by positivity) fun n x hx hxM => by
      obtain ⟨h1, -⟩ := hmM n _ (hcl (frontier_subset_closure hx)) x.1.2 hxM.2
      have h2 := hle (0, ((x.1 : V), x.2)) ⟨⟨le_rfl, zero_le_one⟩, hfr hx⟩
      have h3 : prodField L A x = (L.symm ⟨_, h1⟩, x.2 - (A ((x.1 : V), x.2)).2) :=
        Prod.ext (congrArg L.symm (F₂.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h1⟩)) rfl
      rw [h3, Prod.norm_def]
      rw [Prod.norm_def] at h2
      rcases le_max_iff.1 h2 with h4 | h4
      · refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (hcL _)
        exact mul_le_mul (min_le_left _ _) h4 hm.le hc0.le
      · refine le_trans ?_ (le_max_right _ _)
        exact (mul_le_of_le_one_left hm.le (min_le_right _ _)).trans h4
  filter_upwards [key] with n hn
  rw [subspaceWinding_eq L (hM n) hΩ hA0 (hmM n) hc hOb,
    subspaceWinding_eq L hF hΩ hA0 hmF hc hOb]
  exact hn

end Rows

end TopComb.LeraySchauder
