module

public import TopComb.MassPartition.FreeMaps
public import TopComb.MassPartition.FreeHomology
public import TopComb.MassPartition.WkDeterminant
public import TopComb.Nerve.ComplementEval
public import TopComb.Smith.Singular
public import TopComb.Smith.TopVanishing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

@[expose] public section

/-!
# The top homology of the spine of `Z_{d,k}`, and `W_k`-maps for `dk ≤ (2^k − 1) j + 1`

Let `X` be the codimension-one spine of `N = Δ(T ∖ L)` (`exists_spine`), with faces of at most `dk`
vertices. Its realization is a retract of `Z_{d,k}`: the subdivision map `eval` sends `|X|` into
`|T| ∖ |L| ≅ Z_{d,k}`, and `freeMap` followed by the spine retraction `r` inverts it on `|X|`
(`ComplementDual.dual_eval`). So `H_{dk−1}(|X|) → H_{dk−1}(Z_{d,k})` is injective, and
`H_{dk−1}(Z_{d,k}) = 0` for `d ≥ 2`, `k ≥ 3` (`subsingleton_homology_freeOpens_ring`). Hence the top
homology of `X` vanishes with coefficients in every ring (`subsingleton_spine_homology`), through
the comparison of simplicial and singular homology (`Smith.relHomologyBotEquivSingular`).

* `exists_wkMap_of_le_succ`: for `d ≥ 2`, `k ≥ 3`, `j ≥ 1` and `dk ≤ (2^k − 1) j + 1` there is a
  continuous `W_k`-map `Z_{d,k} → S(U_k^{⊕j})`.

In the case `dk = (2^k − 1) j + 1 = dim U + 1`, `X` has dimension `dim U` and the obstruction lies in
`H^{dim U}(X/W_k; ℤ)`, which vanishes by Lemma 6.4 of arXiv:1502.02975 in its mod `p` form
(`Smith.quotient_subsingleton_homology_ge`, `Smith.subsingleton_cohomology_int_of_modP`) from the
vanishing of `H_{dk−1}(X; 𝔽_p)`; the action on `U_k^{⊕j}` has positive determinants
(`det_wkTest`). This is Theorem 6.1 of arXiv:1502.02975 in the cases `dk ≤ (2^k − 1) j + 1`.
-/

noncomputable section

open Finset TopComb.AKS TopComb.ComplementDual TopComb.Collapse TopComb.SphereDegree Classical
  CategoryTheory Pointwise

namespace TopComb.MassPartition

variable {d k : ℕ}

/-! ## Realizations of finite complexes in coordinates -/

section Coordinates

variable {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)

theorem support_equivFunOnFinite_symm (z : ι → ℝ) :
    (Finsupp.equivFunOnFinite.symm z).support = supp z := by
  ext v
  simp [supp]

theorem coe_mem_realization (x : K.Realization) :
    (⇑x.1 : ι → ℝ) ∈ Realization (TopObstruction.faceSet K) := by
  obtain ⟨h0, h1, h2⟩ := AbstractSimplicialComplex.mem_range_realization_coe_iff.1 ⟨x, rfl⟩
  exact ⟨h0, h1, by rw [← support_equivFunOnFinite_symm]; exact h2⟩

theorem mem_range_of_mem_realization {z : ι → ℝ} (hz : z ∈ Realization (TopObstruction.faceSet K)) :
    z ∈ Set.range (fun x : K.Realization => (⇑x.1 : ι → ℝ)) :=
  AbstractSimplicialComplex.mem_range_realization_coe_iff.2
    ⟨hz.1, hz.2.1, by rw [support_equivFunOnFinite_symm]; exact hz.2.2⟩

end Coordinates

/-! ## Homology of retracts -/

/-- A retract (up to the given maps) has injective, hence vanishing, homology where the ambient
space has none. -/
theorem subsingleton_homology_of_retract (R : Type) [Ring R] {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (ι : C(A, B)) (ρ : C(B, A)) (h : ∀ a, ρ (ι a) = a) (n : ℕ)
    (hB : Subsingleton (Smith.singularHomologyModule R B n)) :
    Subsingleton (Smith.singularHomologyModule R A n) := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)
  have hid : F.map (TopCat.ofHom ι) ≫ F.map (TopCat.ofHom ρ) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    congr 1
    ext a
    exact h a
  refine ⟨fun a b => ?_⟩
  have ha : (F.map (TopCat.ofHom ρ)) ((F.map (TopCat.ofHom ι)) a) = a := by
    rw [← ModuleCat.comp_apply, hid, ModuleCat.id_apply]
  have hb : (F.map (TopCat.ofHom ρ)) ((F.map (TopCat.ofHom ι)) b) = b := by
    rw [← ModuleCat.comp_apply, hid, ModuleCat.id_apply]
  rw [← ha, ← hb, Subsingleton.elim ((F.map (TopCat.ofHom ι)) a) ((F.map (TopCat.ofHom ι)) b)]

/-! ## The spine is a retract of `Z_{d,k}` -/

section Spine

variable {X : Set (Finset (Finset (Cell d k)))}
  (hXd : ∀ τ ∈ X, ∀ ρ : Finset (Finset (Cell d k)), ρ.Nonempty → ρ ⊆ τ → ρ ∈ X)

/-- A point on the vertices of `X`, extended by zero to all faces of `T`. -/
def ext0 (x : Vert X → ℝ) : Finset (Cell d k) → ℝ :=
  fun σ => if h : {σ} ∈ X then x ⟨σ, h⟩ else 0

theorem res_ext0 (x : Vert X → ℝ) : res X (ext0 x) = x := by
  funext v
  simp [res, ext0, v.2]

theorem continuous_ext0 : Continuous (ext0 (X := X)) := by
  refine continuous_pi fun σ => ?_
  unfold ext0
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

include hXd in
theorem ext0_mem {x : Vert X → ℝ} (hx : x ∈ Realization (TopObstruction.faceSet (toCx hXd))) :
    ext0 x ∈ Realization X := by
  obtain ⟨h0, h1, h2⟩ := hx
  have hsum : ∑ σ, ext0 x σ = ∑ v, x v := by
    rw [← sum_filter_of_ne (p := fun σ => {σ} ∈ X) (s := univ) (f := ext0 x) fun σ _ h => by
      by_contra h'
      exact h (by simp [ext0, h'])]
    rw [sum_subtype (p := fun σ => {σ} ∈ X) _ (by simp) (ext0 x)]
    exact sum_congr rfl fun v _ => by simp [ext0, v.2]
  have hsupp : supp (ext0 x) = (supp x).map (Function.Embedding.subtype _) := by
    ext σ
    simp only [mem_supp, mem_map, Function.Embedding.coe_subtype, ext0]
    constructor
    · intro h
      by_cases hσ : {σ} ∈ X
      · exact ⟨⟨σ, hσ⟩, by simpa [hσ] using h, rfl⟩
      · exact absurd (by simp [hσ]) h
    · rintro ⟨v, hv, rfl⟩
      simpa [v.2] using hv
  refine ⟨fun σ => ?_, hsum.trans h1, ?_⟩
  · unfold ext0
    split_ifs
    · exact h0 _
    · exact le_rfl
  · rw [hsupp]
    exact h2.2

theorem freeS_nonempty : ∀ σ ∈ freeS d k, σ.Nonempty := fun _ hσ => hσ.1.1.1

variable (hXK : X ⊆ chainCx (freeS d k))

include hXK in
theorem realization_subset {p : Finset (Cell d k) → ℝ} (hp : p ∈ Realization X) :
    p ∈ Realization (chainCx (freeS d k)) :=
  ⟨hp.1, hp.2.1, hXK hp.2.2⟩

include hXd hXK in
theorem eval_ext0_mem_tri (x : (toCx hXd).Realization) :
    eval (ext0 ⇑x.1) ∈ Realization (tri d k) := by
  have h := eval_mem_realization freeS_nonempty
    (realization_subset hXK (ext0_mem hXd (coe_mem_realization _ x)))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

variable [NeZero k]

include hXd hXK in
theorem triHomeo_eval_mem (x : (toCx hXd).Realization) :
    triHomeo d k ⟨_, eval_ext0_mem_tri hXd hXK x⟩ ∈ freeConfig d k := by
  rw [mem_freeConfig_triHomeo_iff]
  have h := eval_mem_realization freeS_nonempty
    (realization_subset hXK (ext0_mem hXd (coe_mem_realization _ x)))
  exact h.2.2.2

/-- The map `|X| → Z_{d,k}`: the subdivision map followed by the triangulation. -/
def spineIncl : C((toCx hXd).Realization, freeOpens d k) where
  toFun x := ⟨triHomeo d k ⟨_, eval_ext0_mem_tri hXd hXK x⟩, triHomeo_eval_mem hXd hXK x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((triHomeo d k).continuous.comp
      (Continuous.subtype_mk ?_ _)) _
    exact continuous_eval.comp (continuous_ext0.comp
      (AbstractSimplicialComplex.continuous_realization_coe _))

variable {r : (Finset (Cell d k) → ℝ) → (Finset (Cell d k) → ℝ)}
  (hrc : Continuous r) (hrm : Set.MapsTo r (Realization (chainCx (freeS d k))) (Realization X))
  (hre : ∀ p ∈ Realization X, r p = p)

include hrm in
theorem res_mem_range (y : freeOpens d k) :
    res X (r (freeMap d k y.1)) ∈ Set.range (fun x : (toCx hXd).Realization => (⇑x.1 : _ → ℝ)) :=
  mem_range_of_mem_realization _ (res_mem hXd (hrm (freeMap_mem y.2)))

/-- The map `Z_{d,k} → |X|`: `freeMap` followed by the spine retraction. -/
def spineRetr : C(freeOpens d k, (toCx hXd).Realization) where
  toFun y := ((toCx hXd).realizationHomeomorphRange (Set.toFinite _)).symm
    ⟨_, res_mem_range hXd hrm y⟩
  continuous_toFun := by
    refine ((toCx hXd).realizationHomeomorphRange (Set.toFinite _)).symm.continuous.comp
      (Continuous.subtype_mk ?_ _)
    exact continuous_res.comp (hrc.comp (continuousOn_freeMap.comp_continuous
      continuous_subtype_val fun y => y.2))

theorem spineIncl_apply (x : (toCx hXd).Realization) :
    (spineIncl hXd hXK x).1 = triHomeo d k ⟨_, eval_ext0_mem_tri hXd hXK x⟩ := rfl

theorem spineRetr_apply (y : freeOpens d k) :
    spineRetr hXd hrc hrm y = ((toCx hXd).realizationHomeomorphRange (Set.toFinite _)).symm
      ⟨_, res_mem_range hXd hrm y⟩ := rfl

include hre in
theorem spineRetr_spineIncl (x : (toCx hXd).Realization) :
    spineRetr hXd hrc hrm (spineIncl hXd hXK x) = x := by
  have hq := realization_subset hXK (ext0_mem hXd (coe_mem_realization _ x))
  have hfm : freeMap d k (spineIncl hXd hXK x).1 = ext0 ⇑x.1 := by
    rw [spineIncl_apply, freeMap, Homeomorph.symm_apply_apply]
    exact dual_eval freeS_nonempty hq
  rw [spineRetr_apply, Homeomorph.symm_apply_eq]
  apply Subtype.ext
  rw [AbstractSimplicialComplex.coe_realizationHomeomorphRange_apply]
  change res X (r (freeMap d k (spineIncl hXd hXK x).1)) = _
  rw [hfm, hre _ (ext0_mem hXd (coe_mem_realization _ x)), res_ext0]

end Spine

/-! ## The top homology of the spine, and `W_k`-maps -/

/-- **The top homology of the spine vanishes**: for a codimension-one spine `X` of
`N = Δ(T ∖ L)` as given by `exists_spine` (faces of at most `dk` vertices), `d ≥ 2` and `k ≥ 3`,
`H_i(X; R) = 0` for `i ≥ dk − 1` and every ring `R`, for every vertex order. -/
theorem subsingleton_spine_homology (hd : 2 ≤ d) (hk : 3 ≤ k) {X : Set (Finset (Finset (Cell d k)))}
    (hXK : X ⊆ chainCx (freeS d k))
    (hXd : ∀ τ ∈ X, ∀ ρ : Finset (Finset (Cell d k)), ρ.Nonempty → ρ ⊆ τ → ρ ∈ X)
    (hXc : ∀ τ ∈ X, τ.card ≤ d * k) {r : (Finset (Cell d k) → ℝ) → (Finset (Cell d k) → ℝ)}
    (hrc : Continuous r) (hrm : Set.MapsTo r (Realization (chainCx (freeS d k))) (Realization X))
    (hre : ∀ p ∈ Realization X, r p = p) [LinearOrder (Vert X)] (R : Type) [Ring R] (i : ℕ)
    (hi : d * k - 1 ≤ i) : Subsingleton ((Smith.relChainComplex (toCx hXd) ⊥ R).homology i) := by
  have : NeZero k := ⟨by omega⟩
  have hcard : ∀ s ∈ toCx hXd, s.card ≤ d * k := fun s hs => by
    have := hXc _ hs.2
    rwa [card_map] at this
  rcases Nat.lt_or_ge i (d * k) with h | h
  · obtain rfl : i = d * k - 1 := by omega
    have := subsingleton_homology_of_retract R (spineIncl hXd hXK) (spineRetr hXd hrc hrm)
      (spineRetr_spineIncl hXd hXK hrc hrm hre) (d * k - 1)
      (subsingleton_homology_freeOpens_ring hd hk R)
    exact (Smith.relHomologyBotEquivSingular R (toCx hXd) (d * k - 1)).toEquiv.subsingleton
  · exact Smith.subsingleton_relHomology R hcard h

/-- **`W_k`-maps `Z_{d,k} → S(U_k^{⊕j})` for `dk ≤ (2^k − 1) j + 1`**: for `d ≥ 2`, `k ≥ 3` and
`j ≥ 1` with `dk ≤ (2^k − 1) j + 1`, there is a continuous `W_k`-equivariant map from the free
configuration space `Z_{d,k}` to the unit sphere of `U_k^{⊕j}`. -/
theorem exists_wkMap_of_le_succ (hd : 2 ≤ d) (hk : 3 ≤ k) {j : ℕ} (hj : 1 ≤ j)
    (hw : d * k ≤ (2 ^ k - 1) * j + 1) :
    ∃ f : (Fin k → Examples.Sphere d) → testSpace j k, ContinuousOn f (freeConfig d k) ∧
      Set.MapsTo f (freeConfig d k) (Metric.sphere 0 1) ∧
      ∀ (g : Wk k), ∀ x ∈ freeConfig d k, f (wkAct g x) = wkTest j k g (f x) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero j := ⟨by omega⟩
  obtain ⟨X, hXK, hXd, hXi, hXc, r, hrc, hrm, hre, hreq⟩ :=
    exists_spine (d := d) (k := k) (by omega) (by omega)
  let _ := vertAction hXi
  have := isSimplicialAction_toCx hXd hXi
  have : Smith.IsRegularAction (toCx hXd) (Wk k) :=
    Smith.isRegularAction_of_edgeCondition (edgeCondition_toCx hXK hXd hXi)
  let o₁ : LinearOrder (Vert X) := Smith.orbitLinearOrder (Wk k) (Vert X)
  let o₂ := Smith.orbitQuotientLinearOrder (Wk k) (Vert X)
  have := Smith.isOrbitOrder_orbitLinearOrder (Wk k) (Vert X)
  have h3 : 3 ≤ 2 ^ k - 1 := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hw1 : 3 ≤ (2 ^ k - 1) * j := le_trans (by omega) (Nat.mul_le_mul h3 hj)
  have hfin : Module.finrank ℝ (testSpace j k) = (2 ^ k - 1) * j := by
    rw [(fact_finrank_testSpace j k).out]
    omega
  have hfree : ∀ (g : Wk k) (v : Vert X), g • v = v → g = 1 := fun g v h =>
    eq_one_of_smul_eq ((hXK v.2).2 v.1 (mem_singleton_self _)) (congrArg Subtype.val h)
  have hcard : ∀ s ∈ toCx hXd, s.card ≤ d * k := fun s hs => by
    have := hXc _ hs.2
    rwa [card_map] at this
  have hdk : 6 ≤ d * k := le_trans (by norm_num) (Nat.mul_le_mul hd hk)
  -- `H_i(X/W_k; 𝔽_p) = 0` for `i ≥ dk − 1`, then `H^i(X/W_k; ℤ) = 0` for `i > dk − 2`
  have hQ : ∀ p : ℕ, p.Prime → ∀ i, d * k - 2 < i →
      Subsingleton ((Smith.relChainComplex ((toCx hXd).quotient (Wk k)) ⊥ (ZMod p)).homology i) :=
    fun p hp i hi => by
      have : Fact p.Prime := ⟨hp⟩
      have h := Smith.quotient_subsingleton_homology_ge (K := toCx hXd)
        (L := (⊥ : PreAbstractSimplicialComplex (Vert X))) (G := Wk k) (fun _ h => h.elim) p
        ⟨d * k, hcard⟩ (d * k - 1) fun i hi =>
          subsingleton_spine_homology hd hk hXK hXd hXc hrc hrm hre (ZMod p) i hi
      rw [Smith.preQuotient_bot] at h
      exact h i (by omega)
  have hcoh := Smith.subsingleton_cohomology_int_of_modP ((toCx hXd).quotient (Wk k)) ⊥
    (d * k - 2) hQ ((2 ^ k - 1) * j) (by omega)
  obtain ⟨F, hFc, hF0, hFe⟩ := TopObstruction.exists_equivariant_ne_zero_of_subsingleton
    (toCx hXd) hfree (V := testSpace j k) (by omega) (wkTest j k)
    (fun s hs => (hcard s hs).trans (by omega))
    (fun _ g => by rw [det_wkTest hk]; exact one_pos) (hfin ▸ hcoh)
  let Φ : (Fin k → Examples.Sphere d) → testSpace j k := fun x => F (res X (r (freeMap d k x)))
  have hmem : ∀ x ∈ freeConfig d k,
      res X (r (freeMap d k x)) ∈ Realization (TopObstruction.faceSet (toCx hXd)) :=
    fun x hx => res_mem hXd (hrm (freeMap_mem hx))
  have hΦc : ContinuousOn Φ (freeConfig d k) :=
    hFc.comp ((continuous_res.comp hrc).comp_continuousOn continuousOn_freeMap) hmem
  have hΦ0 : ∀ x ∈ freeConfig d k, ‖Φ x‖ ≠ 0 := fun x hx => norm_ne_zero_iff.2 (hF0 _ (hmem x hx))
  have hΦe : ∀ (g : Wk k), ∀ x ∈ freeConfig d k, Φ (wkAct g x) = wkTest j k g (Φ x) := by
    intro g x hx
    simp only [Φ]
    rw [freeMap_wkAct, hreq, res_pAct hXi]
    exact hFe g _ (hmem x hx)
  refine ⟨fun x => ‖Φ x‖⁻¹ • Φ x, (hΦc.norm.inv₀ hΦ0).smul hΦc, fun x hx => ?_,
    fun g x hx => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hΦ0 x hx)]
  · change ‖Φ (wkAct g x)‖⁻¹ • Φ (wkAct g x) = wkTest j k g (‖Φ x‖⁻¹ • Φ x)
    rw [hΦe g x hx, norm_wkTest, map_smul]

end TopComb.MassPartition
