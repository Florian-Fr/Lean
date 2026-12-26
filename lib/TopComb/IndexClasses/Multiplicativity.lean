module

public import TopComb.IndexClasses.ProductCycles

@[expose] public section

/-!
# The class of a sum

Let `ξ` and `ξ'` be normalized bundles over path connected spaces `K` and `K'`, and let the groups
`H^q(K'; ℝ)` be finite dimensional.

* `TopComb.IndexClasses.OrBundle.L_prod`: the class `L_D(ξ × ξ')` is the sum of the products
  `L_d(ξ) × L_d'(ξ')`, `d + d' = D`;
* `TopComb.IndexClasses.OrBundle.L_sum`: for two bundles over `K` the class `L_D(ξ ⊕ ξ')` is the sum
  of the products `L_d(ξ) ⌣ L_d'(ξ')`.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.IndexClasses

/-- Generators of the factors whose product is a unit class. They are unit classes if the dimensions
are even. -/
theorem exists_isGenerator_prod {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p q n : ℕ} (hV : finrank ℝ V = p) (hW : finrank ℝ W = q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : p + q = n) (hn : Even n) :
    ∃ (u : PairH ℝ V {0}ᶜ p) (v : PairH ℝ W {0}ᶜ q), IsGenerator u ∧ IsGenerator v ∧
      IsUnitClass (crossAt (V := V) (W := W) h u v) ∧
        (Even p → IsUnitClass u ∧ IsUnitClass v) := by
  by_cases he : Even p
  · have he' : Even q := (Nat.even_add.1 (h ▸ hn)).1 he
    obtain ⟨k, hk⟩ := he
    obtain ⟨k', hk'⟩ := he'
    obtain ⟨u, hu⟩ := exists_isUnitClass (V := V) (n := p) (k := k - 1) (by omega) hV
    obtain ⟨v, hv⟩ := exists_isUnitClass (V := W) (n := q) (k := k' - 1) (by omega) hW
    exact ⟨u, v, hu.gen, hv.gen, hu.crossAt hv h, fun _ ↦ ⟨hu, hv⟩⟩
  obtain ⟨u, hu⟩ := exists_isGenerator (V := V) hp hV
  obtain ⟨v, hv⟩ := exists_isGenerator (V := W) hq hW
  obtain ⟨k, hk⟩ := hn
  obtain ⟨w, hw⟩ := exists_isUnitClass (V := V × W) (n := n) (k := k - 1) (by omega)
    (by rw [finrank_prod, hV, hW, h])
  obtain ⟨t, ht⟩ := (hu.crossAt hv h).exists_smul_eq w
  have ht₀ : t ≠ 0 := by
    rintro rfl
    exact hw.ne_zero (ht.trans (zero_smul _ _))
  refine ⟨t • u, v, ⟨hu.1, hu.2, hu.3, smul_ne_zero ht₀ hu.4⟩, hv, ?_, fun h ↦ absurd h he⟩
  rwa [map_smul, LinearMap.smul_apply, ← ht]

namespace OrBundle

/-- **Index classes of products**: an index class of the product of two thickenings is the sum of
the products of the index classes. -/
theorem eq_sum_of_isIndexClass_prod {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']
    [Nonempty K] [Nonempty K'] (ξ : OrBundle K) (ξ' : OrBundle K')
    [∀ q, FiniteDimensional ℝ (AbsH ℝ (K' × OpBall ξ'.E) q)] {D : ℕ} (hD : Even D)
    (hr : D + 2 ≤ ξ.rk) (hr' : D + 2 ≤ ξ'.rk) {ℓ : ∀ d, AbsH ℝ (K × OpBall ξ.E) d}
    {ℓ' : ∀ d, AbsH ℝ (K' × OpBall ξ'.E) d} (hℓ : ∀ d ≤ D, Even d → ξ.thick.IsIndexClass (ℓ d))
    (hℓ' : ∀ d ≤ D, Even d → ξ'.thick.IsIndexClass (ℓ' d)) (h₀ : ∀ d, Odd d → ℓ d = 0)
    {m : AbsH ℝ ((K × OpBall ξ.E) × K' × OpBall ξ'.E) D}
    (hm : (ξ.thick.prod ξ'.thick).IsIndexClass m) :
    m = ∑ p : {p : ℕ × ℕ // p.1 + p.2 = D},
      crossCup ((add_comm _ _).trans p.2) (ℓ p.1.2) (ℓ' p.1.1) := by
  classical
  let b (q) : Basis (Fin (finrank ℝ (AbsH ℝ (K' × OpBall ξ'.E) q))) ℝ
    (AbsH ℝ (K' × OpBall ξ'.E) q) := finBasis ℝ _
  obtain ⟨a, ha⟩ := (bijective_sum_crossCup (X := K × OpBall ξ.E) b D).2 m
  replace ha : ∑ j : TopComb.LHIndex _ D, crossCup j.add_eq (a j) (b _ j.2) = m := ha
  have hre : Even ξ.rk := (ξ.unit (Classical.arbitrary K)).even
  have hre' : Even ξ'.rk := (ξ'.unit (Classical.arbitrary K')).even
  suffices H : ∀ j, a j = (b _).repr (ℓ' j.1.1.1) j.2 • ℓ j.1.1.2 by
    rw [← ha, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_rhs => rw [← (b p.1.1).sum_repr (ℓ' p.1.1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [H, map_smul, map_smul, LinearMap.smul_apply]
  rintro ⟨⟨⟨q, d⟩, hqd⟩, i₀⟩
  have hqd' : q + d = D := hqd
  obtain ⟨l, hl⟩ : ∃ l, d + ξ.thick.rk = l + 1 := ⟨d + ξ.rk - 1, by
    change d + ξ.rk = _
    omega⟩
  obtain ⟨l', hl'⟩ : ∃ l', q + ξ'.thick.rk = l' + 1 := ⟨q + ξ'.rk - 1, by
    change q + ξ'.rk = _
    omega⟩
  have e₁ : d + ξ.rk = l + 1 := hl
  have e₂ : q + ξ'.rk = l' + 1 := hl'
  obtain ⟨u, v, hu, hv, hw, hev⟩ := exists_isGenerator_prod (V := Fin (l + 1) → ℝ)
    (W := Fin (l' + 1) → ℝ) (finrank_fin_fun ℝ) (finrank_fin_fun ℝ) (by omega) (by omega) rfl
    (by
      rw [show l + 1 + (l' + 1) = D + (ξ.rk + ξ'.rk) by omega]
      exact hD.add (hre.add hre'))
  let f (i) : AbsH ℝ (K × OpBall ξ.E) d := a ⟨⟨⟨q, d⟩, hqd⟩, i⟩ - (b q).repr (ℓ' q) i • ℓ d
  suffices H : ∀ i, f i = 0 from sub_eq_zero.1 (H i₀)
  intro i
  refine ξ.eq_zero_of_lam (by omega) hl hu fun c hc ↦ ?_
  have H₁ : ∑ i, ξ.thick.lam hl u c (f i) • b q i = 0 := by
    refine ξ'.eq_zero_of_lam (by omega) hl' hv fun c' hc' ↦ ?_
    obtain ⟨c₂, H⟩ := exists_isSmash c c'
    have hN : D + (ξ.thick.prod ξ'.thick).rk = l + 1 + (l' + 1) := by
      change D + (ξ.rk + ξ'.rk) = _
      omega
    have h₁ := hm _ _ hN _ c₂ hw (H.isCycle hc.isCycle hc'.isCycle)
    have h₂ : ((ξ.thick.prod ξ'.thick).idx hN (crossAt (V := Fin (l + 1) → ℝ)
        (W := Fin (l' + 1) → ℝ) rfl u v) c₂ : ℝ) =
          ξ.thick.lam hl u c (ℓ d) * ξ'.thick.lam hl' v c' (ℓ' q) := by
      rw [idx_eq_mul H hc.isCycle hc'.isCycle hu hv hre hl hl' (by omega) rfl hN]
      push_cast
      rcases Nat.even_or_odd d with hd | hd
      · obtain ⟨hu', hv'⟩ := hev (e₁ ▸ hd.add hre)
        rw [hℓ d (by omega) hd _ _ hl u c hu' hc.isCycle, hℓ' q (by omega)
          ((Nat.even_add.1 (hqd' ▸ hD)).2 hd) _ _
          hl' v c' hv' hc'.isCycle]
      · rw [idx_eq_zero hl (fun h ↦ Nat.not_even_iff_odd.2 hd (even_iff_two_dvd.2
          ((by norm_num : 2 ∣ 4).trans h))), h₀ d hd, map_zero, Int.cast_zero, zero_mul, zero_mul]
    have h₃ : (ξ.thick.prod ξ'.thick).lam hN (crossAt (V := Fin (l + 1) → ℝ)
        (W := Fin (l' + 1) → ℝ) rfl u v) c₂ m = ∑ i, ξ.thick.lam hl u c (a ⟨⟨⟨q, d⟩, hqd⟩, i⟩) *
          ξ'.thick.lam hl' v c' (b q i) := by
      rw [← ha, map_sum, Fintype.sum_sigma, Finset.sum_eq_single ⟨(q, d), hqd⟩]
      · exact Finset.sum_congr rfl fun i _ ↦ lam_crossCup H hc.isCycle hc'.isCycle hu hv hre hl hl'
          _ rfl hN _ _
      · rintro ⟨⟨q', d'⟩, h⟩ - hne
        have h' : q' + d' = D := h
        refine Finset.sum_eq_zero fun i _ ↦ lam_crossCup_eq_zero H hc.isCycle hc'.isCycle hw.gen hre
          ?_ _ hN _ _
        rw [finrank_fin_fun]
        intro h₄
        have h₅ : d' + ξ.rk = l + 1 := h₄
        have h₆ : d' = d := by omega
        have h₇ : q' = q := by omega
        subst h₆ h₇
        exact hne rfl
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [map_sum]
    simp only [f, map_sub, map_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    rw [← h₃, ← h₁, h₂, sub_eq_zero]
    conv_lhs => rw [← (b q).sum_repr (ℓ' q)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  have H₂ := (Fintype.linearIndependent_iff.1 (b q).linearIndependent) _ H₁ i
  exact H₂

/-! ### The class of a product -/

theorem absPull_crossCup {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {p q n : ℕ} (f : C(X', X)) (g : C(Y', Y))
    (h : p + q = n) (a : AbsH ℝ X p) (b : AbsH ℝ Y q) :
    absPull (f.prodMap g) n (crossCup h a b) = crossCup h (absPull f p a) (absPull g q b) := by
  rw [crossCup_apply, crossCup_apply, absPull_cohomologyCup]
  simp only [absPull_absPull]
  rfl

variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']

/-- The restriction from the base of the thickening to the base is injective. -/
theorem injective_absPull_thickIncl (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    Injective (absPull (k := ℝ) (thickIncl K E) q) := by
  let H : ((thickIncl K E).comp ContinuousMap.fst).Homotopy (.id (K × OpBall E)) :=
    { toFun := fun z ↦ (z.2.1, OpBall.path (z.1, OpBall.one, z.2.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ Prod.ext rfl (OpBall.path_zero _ _)
      map_one_left := fun z ↦ Prod.ext rfl (OpBall.path_one _ _) }
  refine LeftInverse.injective (g := absPull (ContinuousMap.fst : C(K × OpBall E, K)) q) fun x ↦ ?_
  rw [absPull_absPull, absPull_eq_of_homotopy H, absPull_id]

/-- The product of two operators of the balls. -/
def OpBall.prod (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] : C(OpBall E × OpBall E', OpBall (E × E')) :=
  ⟨fun z ↦ ⟨(z.1 : E →L[ℝ] E).prodMap (z.2 : E' →L[ℝ] E'), by
    have h₁ := z.1.2
    have h₂ := z.2.2
    rw [Metric.mem_ball, dist_eq_norm] at h₁ h₂ ⊢
    have h₃ : (z.1 : E →L[ℝ] E).prodMap (z.2 : E' →L[ℝ] E') - 1 =
        ((z.1 : E →L[ℝ] E) - 1).prodMap ((z.2 : E' →L[ℝ] E') - 1) := rfl
    rw [h₃]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
      (le_max_of_le_left (norm_nonneg _)) fun v ↦ ?_) (max_lt h₁ h₂)
    refine max_le ?_ ?_
    · exact (((z.1 : E →L[ℝ] E) - 1).le_opNorm v.1).trans
        (mul_le_mul (le_max_left _ _) (norm_fst_le v) (norm_nonneg _)
          (le_max_of_le_left (norm_nonneg _)))
    · exact (((z.2 : E' →L[ℝ] E') - 1).le_opNorm v.2).trans
        (mul_le_mul (le_max_right _ _) (norm_snd_le v) (norm_nonneg _)
          (le_max_of_le_left (norm_nonneg _)))⟩,
    ((ContinuousLinearMap.prodMapL ℝ E E E' E').continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- **The class of a product**: `L_D(ξ × ξ') = ∑ L_d(ξ) × L_d'(ξ')`, `d + d' = D`. -/
theorem L_prod [PathConnectedSpace K] [PathConnectedSpace K'] (ξ : OrBundle K) (ξ' : OrBundle K')
    [∀ q, FiniteDimensional ℝ (AbsH ℝ K' q)] {D : ℕ} (hD : Even D) (hr : D + 2 ≤ ξ.rk)
    (hr' : D + 2 ≤ ξ'.rk) : (ξ.prod ξ').L D = ∑ p : {p : ℕ × ℕ // p.1 + p.2 = D},
      crossCup ((add_comm _ _).trans p.2) (ξ.L p.1.2) (ξ'.L p.1.1) := by
  classical
  have hfin : ∀ q, FiniteDimensional ℝ (AbsH ℝ (K' × OpBall ξ'.E) q) := fun q ↦
    FiniteDimensional.of_injective _ (injective_absPull_thickIncl ξ'.E q)
  have key {K : Type} [TopologicalSpace K] (ξ : OrBundle K) (hr : D + 2 ≤ ξ.rk) :
      ∃ ℓ : ∀ d, AbsH ℝ (K × OpBall ξ.E) d, (∀ d ≤ D, Even d → ξ.thick.IsIndexClass (ℓ d)) ∧
        ∀ d, Odd d → ℓ d = 0 := by
    refine ⟨fun d ↦ if h : d + 2 ≤ ξ.rk ∧ Even d then
      (exists_isIndexClass (d := d) ξ.thick h.1).choose else 0, fun d hd he ↦ ?_, fun d hd ↦ ?_⟩
    · have h : d + 2 ≤ ξ.rk ∧ Even d := ⟨by omega, he⟩
      simp only []
      rw [dite_eq_left h]
      exact (exists_isIndexClass (d := d) ξ.thick h.1).choose_spec
    · exact dite_eq_right fun h ↦ Nat.not_even_iff_odd.2 hd h.2
  obtain ⟨ℓ, hℓ, h₀⟩ := key ξ hr
  obtain ⟨ℓ', hℓ', h₀'⟩ := key ξ' hr'
  have hL {K : Type} [TopologicalSpace K] {ξ : OrBundle K} (hr : D + 2 ≤ ξ.rk)
      {ℓ : ∀ d, AbsH ℝ (K × OpBall ξ.E) d} (hℓ : ∀ d ≤ D, Even d → ξ.thick.IsIndexClass (ℓ d))
      (h₀ : ∀ d, Odd d → ℓ d = 0) (d) (hd : d ≤ D) :
      ξ.L d = absPull (thickIncl K ξ.E) d (ℓ d) := by
    rcases Nat.even_or_odd d with he | ho
    · exact L_eq (by omega) he (hℓ d hd he)
    · rw [h₀ d ho, map_zero, L_eq_zero ξ fun h ↦ Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2
        ((by norm_num : 2 ∣ 4).trans h))]
  have hrr : D + 2 ≤ (ξ.prod ξ').rk := by
    change D + 2 ≤ ξ.rk + ξ'.rk
    omega
  obtain ⟨m, hm⟩ := exists_isIndexClass (d := D) (ξ.prod ξ').thick hrr
  let F : C((K × OpBall ξ.E) × K' × OpBall ξ'.E, (K × K') × OpBall (ξ.E × ξ'.E)) :=
    ⟨fun z ↦ ((z.1.1, z.2.1), OpBall.prod ξ.E ξ'.E (z.1.2, z.2.2)), by fun_prop⟩
  have hinv (u : OpBall ξ.E) (v : OpBall ξ'.E) (w : ξ.E × ξ'.E) :
      OpBall.inv (OpBall.prod ξ.E ξ'.E (u, v)) w = (OpBall.inv u w.1, OpBall.inv v w.2) := by
    have h₁ : (OpBall.prod ξ.E ξ'.E (u, v) : ξ.E × ξ'.E →L[ℝ] ξ.E × ξ'.E)
        (OpBall.inv u w.1, OpBall.inv v w.2) = w :=
      Prod.ext (OpBall.apply_inv u w.1) (OpBall.apply_inv v w.2)
    conv_lhs => rw [← h₁]
    exact OpBall.inv_apply _ _
  have hF : (ξ.thick.prod ξ'.thick).IsIndexClass (absPull F D m) := by
    refine hm.pullBack (ξ := ξ.thick.prod ξ'.thick) F (.id ℝ _) (.id ℝ _) (fun _ ↦ rfl) fun z v ↦ ?_
    exact congrArg (fun w ↦ (OpBall.prod ξ.E ξ'.E (z.1.2, z.2.2) : ξ.E × ξ'.E →L[ℝ] ξ.E × ξ'.E)
      (prodProj ξ.P ξ'.P (z.1.1, z.2.1) w)) (hinv z.1.2 z.2.2 v)
  have h₁ := eq_sum_of_isIndexClass_prod ξ ξ' hD hr hr' hℓ hℓ' h₀ hF
  have h₂ : (thickIncl (K × K') (ξ.E × ξ'.E)) =
      F.comp ((thickIncl K ξ.E).prodMap (thickIncl K' ξ'.E)) := ContinuousMap.ext fun x ↦
    Prod.ext rfl (Subtype.ext rfl)
  rw [L_eq hrr hD hm]
  refine (congrArg (fun f ↦ absPull f D m) h₂).trans ?_
  refine (absPull_absPull ((thickIncl K ξ.E).prodMap (thickIncl K' ξ'.E)) F D m).symm.trans ?_
  rw [h₁, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := p.2
  rw [absPull_crossCup, hL hr hℓ h₀ _ (by omega), hL hr' hℓ' h₀' _ (by omega)]

/-! ### The class of a sum -/

/-- The class of a pull back. -/
theorem L_pull [PathConnectedSpace K'] (ξ : OrBundle K) (f : C(K', K)) {d : ℕ} (hd : Even d)
    (hr : d + 2 ≤ ξ.rk) : (ξ.pull f).L d = absPull f d (ξ.L d) :=
  (absPull_L (ξ := ξ.pull f) (η := ξ) hd hr hr f (.id ℝ _) (.id ℝ _)
    ContinuousLinearMap.norm_id_le ContinuousLinearMap.norm_id_le (fun _ ↦ rfl)
    fun _ _ ↦ rfl).symm

/-- **The sum** of two normalized bundles. -/
def sum (ξ ξ' : OrBundle K) : OrBundle K :=
  (ξ.prod ξ').pull ((ContinuousMap.id K).prodMk (ContinuousMap.id K))

/-- **The class of a sum**: `L_D(ξ ⊕ ξ') = ∑ L_d(ξ) ⌣ L_d'(ξ')`, `d + d' = D`. -/
theorem L_sum [PathConnectedSpace K] (ξ ξ' : OrBundle K) [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)]
    {D : ℕ} (hD : Even D) (hr : D + 2 ≤ ξ.rk) (hr' : D + 2 ≤ ξ'.rk) :
    (ξ.sum ξ').L D = ∑ p : {p : ℕ × ℕ // p.1 + p.2 = D},
      cohomologyCup ((add_comm _ _).trans p.2) (ξ.L p.1.2) (ξ'.L p.1.1) := by
  have hrr : D + 2 ≤ (ξ.prod ξ').rk := by
    change D + 2 ≤ ξ.rk + ξ'.rk
    omega
  rw [sum, L_pull _ _ hD hrr, L_prod ξ ξ' hD hr hr', map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [crossCup_apply, absPull_cohomologyCup, absPull_absPull, absPull_absPull]
  exact congrArg₂ (fun a b ↦ cohomologyCup _ a b) (absPull_id _ _) (absPull_id _ _)

end OrBundle

end TopComb.IndexClasses
