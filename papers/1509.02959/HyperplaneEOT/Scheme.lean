module

public import TopComb.Index.Hyperoctahedral.Join

@[expose] public section

/-!
# arXiv:1509.02959, Section 2: the product and the join scheme

The product configuration space `Y_{d,k} = (S^d)^k` is `Fin k → Examples.Sphere d`; the join
`X_{d,k} = (S^d)^{*k}` is the unit sphere `joinSphere d k` of `(ℝ^{d+1})^k`, a point `z` being
the formal convex combination `λ₁v₁ + ⋯ + λ_kv_k` with `λᵢ = |zᵢ|²`, `vᵢ = zᵢ/|zᵢ|`. The product
test map `φ_M` of `j` masses `μ` is `TopComb.MassPartition.testMap μ`, the join test map
`ψ_M = (λᵢ − 1/k)ᵢ ⊕ (λ₁ ⋯ λ_k) · φ_M(v₁, …, v_k)` is `joinMapK (testMap μ)`. `W_k`-maps
`Y_{d,k} → U_k^{⊕j}` are `IsWkMapOn univ`, `W_k`-maps `X_{d,k} → W_k ⊕ U_k^{⊕j}` are
`IsJoinMap`; the unit spheres are `tgtNormSq = 1` and `jtNormSq = 1`. The non-free parts are the
complement of `freeConfig d k` (`x_r = ±x_s`) and `joinNonFree d k` (`λᵢ = 0`, or `z_r = ±z_s`).

* Proposition 2.1: `proposition_2_1_i`, `proposition_2_1_ii`.
* Proposition 2.2: `proposition_2_2_i`, `proposition_2_2_ii`, `proposition_2_2_iii`, for `j ≥ 1`
  probability masses as in the paper.
* Theorem 2.3: `theorem_2_3_i`, `theorem_2_3_ii`, with "a `W_k`-map into the unit sphere whose
  restriction to the non-free part is `W_k`-homotopic to that of `ν ∘ ψ_M`" read as "a `W_k`-map
  without zeros whose restriction is `W_k`-homotopic, without zeros, to that of `ψ_M`" (the two
  are equivalent by radial projection, as `proposition_2_1_ii` shows for the non-relative
  statement).
-/

namespace HyperplaneEOT

open MeasureTheory Set TopComb.MassPartition TopComb.Hyperoctahedral

variable {d k j : ℕ}

/-- Proposition 2.1(i) of arXiv:1509.02959: a zero of the product test map `φ_M` or of the join
test map `ψ_M` gives an arrangement of `k` affine hyperplanes that equiparts the masses. -/
theorem proposition_2_1_i (hd : 1 ≤ d) (hk : k ≠ 0) {μ : Fin j → Measure (E d)}
    (hμ : ∀ l, IsMass (μ l))
    (h : (∃ x, testMap (k := k) μ x = 0) ∨ ∃ z ∈ joinSphere d k, joinMapK (testMap μ) z = 0) :
    ∃ (u : Fin k → E d) (a : Fin k → ℝ), ∀ l, IsEquipartitionK (μ l) u a := by
  rcases h with ⟨x, hx⟩ | ⟨z, -, hz⟩
  · exact exists_isEquipartitionK_of_testMap_eq_zero hd hμ hx
  · exact exists_isEquipartitionK_of_testMap_eq_zero hd hμ ((joinMapK_eq_zero_iff hk).1 hz).2

/-- Proposition 2.1(ii) of arXiv:1509.02959: if there is no `W_k`-map
`Y_{d,k} → S(U_k^{⊕j})`, or no `W_k`-map `X_{d,k} → S(W_k ⊕ U_k^{⊕j})`, then `Δ(j, k) ≤ d`. -/
theorem proposition_2_1_ii (hd : 1 ≤ d) (hk : k ≠ 0)
    (h : (¬ ∃ F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k,
        IsWkMapOn univ F ∧ ∀ x, tgtNormSq (F x) = 1) ∨
      ¬ ∃ G : Amb d k → JTgt j k, IsJoinMap G ∧ ∀ z ∈ joinSphere d k, jtNormSq (G z) = 1) :
    massDelta j k ≤ d := by
  refine Nat.sInf_le (show MassEquipartPropK j k d from ?_)
  rcases h with h | h
  · refine massEquipartPropK_of_forall_exists_zero (S := univ) hd fun F hF => ?_
    have := (forall_exists_zero_iff_not_exists_sphere (S := univ) (⊤ : Submodule ℝ _)).2
      (fun ⟨F, hF, _, h1⟩ => h ⟨F, hF, fun x => h1 x (mem_univ x)⟩) F hF
      (fun _ _ => Submodule.mem_top)
    exact this
  · exact massEquipartPropK_of_forall_exists_zero_join hd hk
      (forall_exists_zero_iff_not_exists_sphere_join.2 h)

/-- Proposition 2.2(i) of arXiv:1509.02959: for masses not all zero, `φ_M` has no zeros on
`Y_{d,k}^{>1}` and `ψ_M` has none on `X_{d,k}^{>1}`. -/
theorem proposition_2_2_i (hk : k ≠ 0) {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    (hne : ∃ l, μ l univ ≠ 0) :
    (∀ x ∉ freeConfig d k, testMap μ x ≠ 0) ∧
      ∀ z ∈ joinSphere d k ∩ joinNonFree d k, joinMapK (testMap μ) z ≠ 0 :=
  ⟨fun _ hx h0 => hx (mem_freeConfig_of_testMap_eq_zero hμ hne h0),
    fun _ hz => joinMapK_testMap_ne_zero hμ hne hk hz.2⟩

/-- Proposition 2.2(ii) of arXiv:1509.02959: for collections `μ`, `μ'` of `j ≥ 1` probability
masses, the linear homotopy between `φ_μ` and `φ_μ'` is `W_k`-equivariant and has no zeros on
`Y_{d,k}^{>1}`. -/
theorem proposition_2_2_ii (hj : 1 ≤ j) {μ μ' : Fin j → Measure (E d)}
    (hμ : ∀ l, IsMass (μ l)) (hμ' : ∀ l, IsMass (μ' l)) (h1 : ∀ l, (μ l).real univ = 1)
    (h1' : ∀ l, (μ' l).real univ = 1) :
    IsWkHomotopyOn (freeConfig d k)ᶜ (fun p => (1 - p.1) • testMap μ p.2 + p.1 • testMap μ' p.2)
      (testMap μ) (testMap μ') := by
  have e₀ := isWkMapOn_testMap (k := k) hμ
  have e₁ := isWkMapOn_testMap (k := k) hμ'
  refine ⟨?_, fun t _ x _ l => ?_, fun t _ g x _ => ?_, fun x _ => by simp, fun x _ => by simp,
    fun t _ x hx => testMap_lineMap_ne_zero hj hμ hμ' h1 h1' hx⟩
  · exact (((continuous_const.sub continuous_fst).smul
      ((continuous_testMap hμ).comp continuous_snd)).add
      (continuous_fst.smul ((continuous_testMap hμ').comp continuous_snd))).continuousOn
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, e₀.sum_eq_zero x (mem_univ x), e₁.sum_eq_zero x (mem_univ x)]
    ring
  · simp only [e₀.equivariant g x (mem_univ x), e₁.equivariant g x (mem_univ x), map_add,
      map_smul]

/-- Proposition 2.2(iii) of arXiv:1509.02959: for collections `μ`, `μ'` of `j ≥ 1` probability
masses, the linear homotopy between `ψ_μ` and `ψ_μ'` is `W_k`-equivariant, takes values in
`W_k ⊕ U_k^{⊕j}` and has no zeros on `X_{d,k}^{>1}`. -/
theorem proposition_2_2_iii (hj : 1 ≤ j) (hk : k ≠ 0) {μ μ' : Fin j → Measure (E d)}
    (hμ : ∀ l, IsMass (μ l)) (hμ' : ∀ l, IsMass (μ' l)) (h1 : ∀ l, (μ l).real univ = 1)
    (h1' : ∀ l, (μ' l).real univ = 1) :
    IsJoinHomotopyOn (joinSphere d k ∩ joinNonFree d k)
      (fun p => (1 - p.1) • joinMapK (testMap μ) p.2 + p.1 • joinMapK (testMap μ') p.2)
      (joinMapK (testMap μ)) (joinMapK (testMap μ')) := by
  have e₀ := isJoinMap_joinMapK (isWkMapOn_testMap (k := k) hμ) hk
  have e₁ := isJoinMap_joinMapK (isWkMapOn_testMap (k := k) hμ') hk
  refine ⟨?_, fun t _ z hz => ?_, fun t _ g z hz => ?_, fun z _ => by simp, fun z _ => by simp,
    fun t _ z hz => joinMapK_lineMap_ne_zero hj hk hμ hμ' h1 h1' hz.2⟩
  · exact (((continuous_const.sub continuous_fst).smul
      ((continuous_joinMapK (continuous_testMap hμ)).comp continuous_snd)).add
      (continuous_fst.smul
        ((continuous_joinMapK (continuous_testMap hμ')).comp continuous_snd))).continuousOn
  · exact (joinTgtSub j k).add_mem ((joinTgtSub j k).smul_mem _ (e₀.mem z hz.1))
      ((joinTgtSub j k).smul_mem _ (e₁.mem z hz.1))
  · simp only [e₀.equivariant g z hz.1, e₁.equivariant g z hz.1, map_add, map_smul]

/-- Theorem 2.3(i) of arXiv:1509.02959: let `μ₀` be `j ≥ 1` probability masses on `ℝ^d`, `d ≥ 1`.
If there is no `W_k`-map `Y_{d,k} → U_k^{⊕j}` without zeros whose restriction to `Y_{d,k}^{>1}`
is `W_k`-homotopic, without zeros, to that of `φ_{μ₀}`, then `Δ(j, k) ≤ d`. -/
theorem theorem_2_3_i (hd : 1 ≤ d) (hj : 1 ≤ j) {μ₀ : Fin j → Measure (E d)}
    (hμ₀ : ∀ l, IsMass (μ₀ l)) (h₀ : ∀ l, (μ₀ l).real univ = 1)
    (h : ¬ ∃ (G : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k)
      (H : ℝ × (Fin k → TopComb.Examples.Sphere d) → WkTarget j k),
      IsWkMapOn univ G ∧ (∀ x, G x ≠ 0) ∧ IsWkHomotopyOn (freeConfig d k)ᶜ H (testMap μ₀) G) :
    massDelta j k ≤ d :=
  Nat.sInf_le (show MassEquipartPropK j k d from
    massEquipartPropK_of_not_exists_homotopy hd hj hμ₀ h₀ h)

/-- Theorem 2.3(ii) of arXiv:1509.02959: let `μ₀` be `j ≥ 1` probability masses on `ℝ^d`,
`d ≥ 1`, and `k ≥ 1`. If there is no `W_k`-map `X_{d,k} → W_k ⊕ U_k^{⊕j}` without zeros whose
restriction to `X_{d,k}^{>1}` is `W_k`-homotopic, without zeros, to that of `ψ_{μ₀}`, then
`Δ(j, k) ≤ d`. -/
theorem theorem_2_3_ii (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : k ≠ 0) {μ₀ : Fin j → Measure (E d)}
    (hμ₀ : ∀ l, IsMass (μ₀ l)) (h₀ : ∀ l, (μ₀ l).real univ = 1)
    (h : ¬ ∃ (G : Amb d k → JTgt j k) (H : ℝ × Amb d k → JTgt j k),
      IsJoinMap G ∧ (∀ z ∈ joinSphere d k, G z ≠ 0) ∧
        IsJoinHomotopyOn (joinSphere d k ∩ joinNonFree d k) H (joinMapK (testMap μ₀)) G) :
    massDelta j k ≤ d :=
  Nat.sInf_le (show MassEquipartPropK j k d from
    massEquipartPropK_of_not_exists_homotopy_join hd hj hk hμ₀ h₀ h)

end HyperplaneEOT
