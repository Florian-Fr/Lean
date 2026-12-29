module

public import SymRestr.TheoremB
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Constancy on one torus

Remark 3.3 of the manuscript. Let `lam > 0`. A form `Q` of degree `2r` on `ℂ²` restricts to the
torus `{|z₁| = 1, |z₂| = lam}` as a trigonometric polynomial in two angles. Its coefficient at the
frequency `(u, v)` collects all monomials `z^α z̄^β` of `Q` with `α - β = (u, v)`, so every
frequency contributes one complex coefficient.

* `SymRestr.IsConstantOnTorus lam Q`: the form `Q` is constant on the torus;
* `SymRestr.torusCoeff lam w Q`: the coefficient at the frequency `w`;
* `SymRestr.isConstantOnTorus_iff`: `Q` is constant on the torus if and only if the coefficients at
  the nonzero frequencies vanish;
* `SymRestr.finrank_quotient_constantForms`: the codimension of the forms that are constant on the
  torus is `4r(r + 1)`;
* `SymRestr.remark_3_3_fields`: constancy of the restrictions of continuous fields of degrees
  `2r₁, …, 2rₘ` along some isometry for `n ≥ S₁ + 3` if `A₁` is odd, and for `n ≥ S₁ + 4`, where
  `S₁ = ∑ rᵢ(rᵢ + 1)` and `A₁ = ∑ rᵢ`;
* `SymRestr.remark_3_3_lower`: for `n ≤ S₁ + 2` the tuples without such an isometry form an open
  dense set;
* `SymRestr.remark_3_3_odd`: the threshold `S₁ + 3` for odd `A₁`; for one sextic form it is `15`
  (`SymRestr.remark_3_3_sextic`).
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial ComplexConjugate NormedSpace

namespace SymRestr

local notation "𝔬(" V ")" => skewAdjoint.submodule ℝ (V →L[ℝ] V)

variable {d : ℕ}

/-! ### Forms on a torus -/

/-- The form `Q` on `ℂ²` is constant on the torus `{(z₁, z₂) : |z₁| = 1, |z₂| = lam}`. -/
def IsConstantOnTorus (lam : ℝ) (Q : Form (CSpace 2) d) : Prop :=
  ∀ z w : CSpace 2, ‖z 0‖ = 1 → ‖z 1‖ = lam → ‖w 0‖ = 1 → ‖w 1‖ = lam → Q z = Q w

/-- The pairs `(α, β)` of exponents with `|α| + |β| = d`. -/
def degreePairs (d : ℕ) : Finset (ExpPair 2) := (finite_degree_eq 2 d).toFinset

theorem mem_degreePairs {m : ExpPair 2} : m ∈ degreePairs d ↔ m.degree = d :=
  (finite_degree_eq 2 d).mem_toFinset

/-- The coefficient of the trigonometric polynomial `(θ₁, θ₂) ↦ Q(e^{iθ₁}, lam e^{iθ₂})` at the
frequency `w`. -/
def torusCoeff (lam : ℝ) (w : Fin 2 → ℤ) : Form (CSpace 2) d →ₗ[ℝ] ℂ :=
  ∑ m ∈ degreePairs d with weight m = w, lam ^ (m (.inl 1) + m (.inr 1)) • coeffForm m

theorem torusCoeff_apply (lam : ℝ) (w : Fin 2 → ℤ) (Q : Form (CSpace 2) d) :
    torusCoeff lam w Q = ∑ m ∈ degreePairs d with weight m = w,
      (lam : ℂ) ^ (m (.inl 1) + m (.inr 1)) * coeffForm m Q := by
  simp [torusCoeff, LinearMap.sum_apply]

/-- The coefficients are equivariant. -/
theorem torusCoeff_comp_rotation (lam : ℝ) (w : Fin 2 → ℤ) (t : Fin 2 → Circle)
    (Q : Form (CSpace 2) d) :
    torusCoeff lam w (Q.comp (torusRotation 2 t).toLinearIsometry.toContinuousLinearMap) =
      (∏ j, (t j : ℂ) ^ w j) * torusCoeff lam w Q := by
  rw [torusCoeff_apply, torusCoeff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeffForm_comp_rotation, (Finset.mem_filter.1 hm).2]
  ring

theorem torusCoeff_neg (lam : ℝ) (w : Fin 2 → ℤ) (Q : Form (CSpace 2) d) :
    torusCoeff lam (-w) Q = conj (torusCoeff lam w Q) := by
  rw [torusCoeff_apply, torusCoeff_apply, map_sum]
  refine Finset.sum_nbij' swapPair swapPair (fun m hm => ?_) (fun m hm => ?_)
    (fun m _ => swapPair_swapPair m) (fun m _ => swapPair_swapPair m) fun m _ => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_filter.2 ⟨mem_degreePairs.2 ?_, ?_⟩
    · rw [degree_swapPair, mem_degreePairs.1 h1]
    · rw [weight_swapPair, h2, neg_neg]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_filter.2 ⟨mem_degreePairs.2 ?_, ?_⟩
    · rw [degree_swapPair, mem_degreePairs.1 h1]
    · rw [weight_swapPair, h2]
  · rw [map_mul, map_pow, Complex.conj_ofReal, coeffForm_swapPair, Complex.conj_conj,
      swapPair_inl, swapPair_inr, add_comm]

/-- The point `(1, lam)` of the torus. -/
def basePoint (lam : ℝ) : CSpace 2 := WithLp.toLp 2 ![1, (lam : ℂ)]

/-- The values of a form on the torus are the values of the trigonometric polynomial with the
coefficients `torusCoeff`. -/
theorem form_rotation_basePoint (lam : ℝ) (Q : Form (CSpace 2) d) (t : Fin 2 → Circle) :
    (Q (torusRotation 2 t (basePoint lam)) : ℂ) =
      ∑ w ∈ (degreePairs d).image weight, torusCoeff lam w Q * ∏ j, (t j : ℂ) ^ w j := by
  have h1 (R : Form (CSpace 2) d) : (R (basePoint lam) : ℂ) =
      ∑ m ∈ degreePairs d, (lam : ℂ) ^ (m (.inl 1) + m (.inr 1)) * coeffForm m R := by
    rw [← eval_poly, eval_eq']
    refine (Finset.sum_subset (fun m hm => ?_) fun m _ hm => ?_).trans
      (Finset.sum_congr rfl fun m _ => ?_)
    · exact mem_degreePairs.2 (by_contra fun h => mem_support_iff.1 hm (coeffForm_eq_zero h R))
    · rw [notMem_support_iff.1 hm, zero_mul]
    · rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two, coeffForm_apply]
      simp [basePoint]
      ring
  refine (h1 (Q.comp (torusRotation 2 t).toLinearIsometry.toContinuousLinearMap)).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    fun m hm => Finset.mem_image_of_mem (weight : ExpPair 2 → Fin 2 → ℤ) hm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [torusCoeff_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeffForm_comp_rotation, (Finset.mem_filter.1 hm).2]
  ring

/-- The character `t ↦ t^w` of the torus. -/
def character (w : Fin 2 → ℤ) : (Fin 2 → Circle) →* ℂ where
  toFun t := ∏ j, (t j : ℂ) ^ w j
  map_one' := by simp
  map_mul' t u := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [Pi.mul_apply, Circle.coe_mul, mul_zpow]

theorem character_injective : Function.Injective character := fun w w' h => by
  by_contra hne
  obtain ⟨t, ht⟩ := exists_character_ne_one (sub_ne_zero.2 hne)
  refine ht ?_
  have h1 : ∏ j, (t j : ℂ) ^ w j = ∏ j, (t j : ℂ) ^ w' j := DFunLike.congr_fun h t
  have h2 : ∏ j, (t j : ℂ) ^ w' j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (Circle.coe_ne_zero _)
  simp only [Pi.sub_apply, zpow_sub₀ (Circle.coe_ne_zero _), Finset.prod_div_distrib]
  rw [h1, div_self h2]

/-- A form is constant on the torus if and only if its coefficients at the nonzero frequencies
vanish. -/
theorem isConstantOnTorus_iff {lam : ℝ} (hl : 0 < lam) {Q : Form (CSpace 2) d} :
    IsConstantOnTorus lam Q ↔ ∀ w, w ≠ 0 → torusCoeff lam w Q = 0 := by
  constructor
  · intro h
    set c : ℂ := (Q (basePoint lam) : ℂ)
    have hc (t : Fin 2 → Circle) : (Q (torusRotation 2 t (basePoint lam)) : ℂ) = c := by
      refine congrArg _ (h _ _ ?_ ?_ ?_ ?_) <;> simp [basePoint, abs_of_pos hl]
    let W : Finset (Fin 2 → ℤ) := insert 0 ((degreePairs d).image weight)
    let g (w : Fin 2 → ℤ) : ℂ := torusCoeff lam w Q - if w = 0 then c else 0
    have h0 (w : Fin 2 → ℤ) (hw : w ∉ (degreePairs d).image weight) : torusCoeff lam w Q = 0 := by
      rw [torusCoeff_apply]
      refine Finset.sum_eq_zero fun m hm => absurd ?_ hw
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
      exact Finset.mem_image.2 ⟨m, h1, h2⟩
    have hg : ∑ w ∈ W, g w • (character w : (Fin 2 → Circle) → ℂ) = 0 := by
      funext t
      have h1 := form_rotation_basePoint lam Q t
      rw [hc, Finset.sum_subset (Finset.subset_insert 0 _) fun w _ hw => by
        rw [h0 w hw, zero_mul]] at h1
      rw [Finset.sum_apply]
      change ∑ w ∈ W, (torusCoeff lam w Q - if w = 0 then c else 0) * ∏ j, (t j : ℂ) ^ w j = 0
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← h1, Finset.sum_eq_single (0 : Fin 2 → ℤ) (fun w _ hw => by simp [hw])
        fun hw => absurd (Finset.mem_insert_self _ _) hw]
      simp
    have hli := (linearIndependent_monoidHom (Fin 2 → Circle) ℂ).comp _ character_injective
    intro w hw
    by_cases hwW : w ∈ W
    · have := linearIndependent_iff'.1 hli W g hg w hwW
      simpa [g, hw] using this
    · exact h0 w fun h' => hwW (Finset.mem_insert_of_mem h')
  · intro h
    have key (z : CSpace 2) (h0 : ‖z 0‖ = 1) (h1 : ‖z 1‖ = lam) :
        (Q z : ℂ) = torusCoeff lam 0 Q := by
      let t : Fin 2 → Circle := ![⟨z 0, mem_sphere_zero_iff_norm.2 h0⟩,
        ⟨z 1 / lam, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, h1, Complex.norm_real, Real.norm_of_nonneg hl.le, div_self hl.ne'])⟩]
      have ht : z = torusRotation 2 t (basePoint lam) := by
        have : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
        ext j
        fin_cases j <;> simp [t, basePoint]
        field_simp
      rw [ht, form_rotation_basePoint]
      by_cases hW : (0 : Fin 2 → ℤ) ∈ (degreePairs d).image weight
      · rw [Finset.sum_eq_single_of_mem 0 hW fun w _ hw => by rw [h w hw, zero_mul]]
        simp
      · rw [Finset.sum_eq_zero fun w hw => by
          rw [h w fun h0 => hW (h0 ▸ hw), zero_mul], torusCoeff_apply]
        refine (Finset.sum_eq_zero fun m hm => absurd ?_ hW).symm
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
        exact Finset.mem_image.2 ⟨m, h1, h2⟩
    intro z w hz0 hz1 hw0 hw1
    exact_mod_cast (key z hz0 hz1).trans (key w hw0 hw1).symm

/-- An invariant form is constant on every torus. -/
theorem IsInvariant.isConstantOnTorus {Q : Form (CSpace 2) d} (hQ : IsInvariant (torusGroup 2) Q)
    {lam : ℝ} (hl : 0 < lam) : IsConstantOnTorus lam Q := by
  refine (isConstantOnTorus_iff hl).2 fun w hw => ?_
  rw [torusCoeff_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [isInvariant_torus_iff.1 hQ m ((Finset.mem_filter.1 hm).2 ▸ hw), mul_zero]

/-! ### The frequencies -/

/-- The indices of the frequencies `(u, v) ≠ 0` with `|u| + |v| ≤ 2r` and `u + v` even, one of
`(u, v)` and `(-u, -v)` each: `(2i, 0)` and `(0, 2i)` for `1 ≤ i ≤ r`, and `(u, 2p - u)` and
`(u, u - 2p)` for `1 ≤ p ≤ r` and `1 ≤ u ≤ 2p - 1`. -/
abbrev Frequency (r : ℕ) : Type :=
  Fin r ⊕ Fin r ⊕ (Σ p : Fin r, Fin (2 * p + 1)) ⊕ Σ p : Fin r, Fin (2 * p + 1)

/-- The frequency with the given index. -/
def frequency {r : ℕ} : Frequency r → Fin 2 → ℤ
  | .inl i => ![2 * (i + 1), 0]
  | .inr (.inl i) => ![0, 2 * (i + 1)]
  | .inr (.inr (.inl p)) => ![p.2 + 1, 2 * p.1 + 1 - p.2]
  | .inr (.inr (.inr p)) => ![p.2 + 1, -(2 * p.1 + 1 - p.2)]

theorem frequency_injective {r : ℕ} : Function.Injective (frequency (r := r)) := by
  rintro (i | i | ⟨p, q⟩ | ⟨p, q⟩) (i' | i' | ⟨p', q'⟩ | ⟨p', q'⟩) h
  all_goals
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [frequency, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  all_goals try (exfalso; omega)
  · obtain rfl : i = i' := Fin.ext (by omega)
    rfl
  · obtain rfl : i = i' := Fin.ext (by omega)
    rfl
  all_goals
    obtain rfl : p = p' := Fin.ext (by omega)
    obtain rfl : q = q' := Fin.ext (by omega)
    rfl

theorem isPos_frequency {r : ℕ} (t : Frequency r) : IsPos (frequency t) := by
  rw [isPos_two_iff]
  rcases t with i | i | ⟨p, q⟩ | ⟨p, q⟩ <;> simp [frequency]

/-- Every positive weight of a form of degree `2r` is one of the frequencies. -/
theorem exists_frequency_eq {r : ℕ} {m : ExpPair 2} (hm : m.degree = 2 * r)
    (h : IsPos (weight m)) : ∃ t : Frequency r, frequency t = weight m := by
  rw [isPos_two_iff] at h
  rw [degree_expPair] at hm
  have hw (j : Fin 2) : weight m j = (m (.inl j) : ℤ) - m (.inr j) := rfl
  have h0 := hw 0
  have h1 := hw 1
  generalize weight m = w at h h0 h1
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = ![u, v] := ⟨w 0, w 1, by ext j; fin_cases j <;> rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h h0 h1
  rcases h with h | ⟨h, h'⟩
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · refine ⟨.inr (.inr (.inr ⟨⟨((u - v) / 2 - 1).toNat, by omega⟩,
        ⟨(u - 1).toNat, by simp only; omega⟩⟩)), ?_⟩
      ext j
      fin_cases j <;> simp [frequency] <;> omega
    · refine ⟨.inl ⟨(u / 2 - 1).toNat, by omega⟩, ?_⟩
      ext j
      fin_cases j <;> simp [frequency] <;> omega
    · refine ⟨.inr (.inr (.inl ⟨⟨((u + v) / 2 - 1).toNat, by omega⟩,
        ⟨(u - 1).toNat, by simp only; omega⟩⟩)), ?_⟩
      ext j
      fin_cases j <;> simp [frequency] <;> omega
  · refine ⟨.inr (.inl ⟨(v / 2 - 1).toNat, by omega⟩), ?_⟩
    ext j
    fin_cases j <;> simp [frequency] <;> omega

/-- Every frequency is a weight of a form of degree `2r`. -/
theorem exists_weight_eq_frequency {r : ℕ} (t : Frequency r) :
    ∃ m : ExpPair 2, m.degree = 2 * r ∧ weight m = frequency t := by
  let e (a b c d : ℕ) : ExpPair 2 := Finsupp.equivFunOnFinite.symm (Sum.elim ![a, b] ![c, d])
  have he (a b c d : ℕ) : (e a b c d).degree = a + b + (c + d) := degree_expPair _
  have hw (a b c d : ℕ) : weight (e a b c d) = ![(a : ℤ) - c, (b : ℤ) - d] := by
    ext j
    fin_cases j <;> rfl
  rcases t with i | i | ⟨p, q⟩ | ⟨p, q⟩
  · refine ⟨e (r + i + 1) 0 (r - i - 1) 0, by rw [he]; omega, ?_⟩
    rw [hw]
    ext j
    fin_cases j <;> simp [frequency]
    omega
  · refine ⟨e 0 (r + i + 1) 0 (r - i - 1), by rw [he]; omega, ?_⟩
    rw [hw]
    ext j
    fin_cases j <;> simp [frequency]
    omega
  · refine ⟨e (r - p - 1 + q + 1) (2 * p + 1 - q) (r - p - 1) 0, by rw [he]; omega, ?_⟩
    rw [hw]
    ext j
    fin_cases j <;> simp [frequency]
    omega
  · refine ⟨e (r - p - 1 + q + 1) 0 (r - p - 1) (2 * p + 1 - q), by rw [he]; omega, ?_⟩
    rw [hw]
    ext j
    fin_cases j <;> simp [frequency]
    omega

/-- A form of degree `2r` is constant on the torus if and only if its coefficients at the
frequencies vanish. -/
theorem isConstantOnTorus_iff_frequency {lam : ℝ} (hl : 0 < lam) {r : ℕ}
    {Q : Form (CSpace 2) (2 * r)} :
    IsConstantOnTorus lam Q ↔ ∀ t : Frequency r, torusCoeff lam (frequency t) Q = 0 := by
  rw [isConstantOnTorus_iff hl]
  refine ⟨fun h t => h _ (isPos_frequency t).ne_zero, fun h w hw => ?_⟩
  have key (w : Fin 2 → ℤ) (hw : IsPos w) : torusCoeff lam w Q = 0 := by
    by_cases he : ∃ m ∈ degreePairs (2 * r), weight m = w
    · obtain ⟨m, hm, rfl⟩ := he
      obtain ⟨t, ht⟩ := exists_frequency_eq (mem_degreePairs.1 hm) hw
      rw [← ht, h]
    · rw [torusCoeff_apply]
      refine Finset.sum_eq_zero fun m hm => absurd ?_ he
      exact ⟨m, Finset.mem_filter.1 hm⟩
  rcases isPos_or_neg hw with h' | h'
  · exact key w h'
  · have := key _ h'
    rw [torusCoeff_neg] at this
    exact (map_eq_zero (starRingEnd ℂ)).1 this

theorem sum_odd (r : ℕ) : ∑ p : Fin r, (2 * (p : ℕ) + 1) = r ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun p => 2 * p + 1)]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem card_subtype_frequency {r : ℕ} (P : Frequency r → Prop) [DecidablePred P] {a b c e : ℕ}
    (ha : ∀ i, (if P (.inl i) then 1 else 0) = a)
    (hb : ∀ i, (if P (.inr (.inl i)) then 1 else 0) = b)
    (hc : ∀ p, (if P (.inr (.inr (.inl p))) then 1 else 0) = c)
    (he : ∀ p, (if P (.inr (.inr (.inr p))) then 1 else 0) = e) :
    Fintype.card {t // P t} = r * a + (r * b + (r ^ 2 * c + r ^ 2 * e)) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [ha, hb, hc, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_sigma, sum_odd, smul_eq_mul]

/-- The numbers of the frequencies on the two axes and of the frequencies `(u, v)` with
`u ≠ 0 < v`. -/
theorem card_frequency (r : ℕ) :
    Fintype.card {t : Frequency r // frequency t 1 = 0} = r ∧
      Fintype.card {t : Frequency r // frequency t 0 = 0} = r ∧
      Fintype.card {t : Frequency r // frequency t 0 ≠ 0 ∧ 0 < frequency t 1} = r ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_subtype_frequency _ (a := 1) (b := 0) (c := 0) (e := 0)]
    · ring
    all_goals
      intro i
      simp [frequency]
    all_goals omega
  · rw [card_subtype_frequency _ (a := 0) (b := 1) (c := 0) (e := 0)]
    · ring
    · intro i
      simp [frequency]
      omega
    · intro i
      simp [frequency]
    all_goals
      intro p
      refine ite_eq_right ?_
      simp only [frequency, Matrix.cons_val_zero]
      omega
  · rw [card_subtype_frequency _ (a := 0) (b := 0) (c := 1) (e := 0)]
    · ring
    all_goals
      intro i
      simp [frequency]
    all_goals omega

/-- The frequencies `(u, v)` and `(u, -v)`. -/
def frequencyReflection {m : ℕ} (r : Fin m → ℕ) :
    WeightReflection fun l : Σ i, Frequency (r i) => frequency l.2 where
  map l := ⟨l.1, Sum.map id (Sum.map id Sum.swap) l.2⟩
  map_map := by rintro ⟨_, _ | _ | _ | _⟩ <;> rfl
  weight_zero := by rintro ⟨_, _ | _ | _ | _⟩ _ <;> rfl
  weight_one := by rintro ⟨_, _ | _ | _ | _⟩ h <;> simp_all [frequency]

/-! ### The upper bounds -/

variable {n m : ℕ}

/-- **Remark 3.3, upper bound for fields.** Let `S₁ = ∑ rᵢ(rᵢ + 1)`, `A₁ = ∑ rᵢ` and `lam > 0`. If
`A₁` is odd and `n ≥ S₁ + 3`, or if `n ≥ S₁ + 4`, then for any continuous fields of forms of degrees
`2r₁, …, 2rₘ` over the oriented 4-dimensional subspaces of `ℝⁿ` there is a linear isometry
`X : ℂ² → ℝⁿ` such that the restrictions of all fields along `X` are constant on the torus
`{|z₁| = 1, |z₂| = lam}`. -/
theorem remark_3_3_fields {r : Fin m → ℕ} {lam : ℝ} (hl : 0 < lam)
    (hn : Odd (∑ i, r i) ∧ ∑ i, r i * (r i + 1) + 3 ≤ n ∨ ∑ i, r i * (r i + 1) + 4 ≤ n)
    (o : Orientation ℝ (CSpace 2) (Fin (2 * 2)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * 2) (2 * r i)) :
    ∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i, IsConstantOnTorus lam ((P i).restrict (finrank_cspace 2) o X) := by
  classical
  have h1 : ({l : Σ i, Frequency (r i) | frequency l.2 1 = 0} : Finset _).card = ∑ i, r i :=
    (card_filter_sigma _).trans (Finset.sum_congr rfl fun i _ => (card_frequency (r i)).1)
  have h2 : ({l : Σ i, Frequency (r i) | frequency l.2 0 = 0} : Finset _).card = ∑ i, r i :=
    (card_filter_sigma _).trans (Finset.sum_congr rfl fun i _ => (card_frequency (r i)).2.1)
  have h3 : ({l : Σ i, Frequency (r i) | frequency l.2 0 ≠ 0 ∧ 0 < frequency l.2 1} :
      Finset _).card = ∑ i, r i ^ 2 :=
    (card_filter_sigma _).trans (Finset.sum_congr rfl fun i _ => (card_frequency (r i)).2.2)
  have hS : ∑ i, r i * (r i + 1) = ∑ i, r i + ∑ i, r i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hE : Even (∑ i, r i * (r i + 1)) :=
    Finset.even_sum _ fun i _ => Nat.even_mul_succ_self (r i)
  obtain ⟨X, hX⟩ := exists_zero_torus_isometries (fun l : Σ i, Frequency (r i) => frequency l.2)
    (two_planes_not_mem (n := n) (frequencyReflection r)
      (fun l => (isPos_frequency l.2).ne_zero) h1 h2 h3 (by
        rw [← hS]
        refine hn.imp_left (.imp_left fun h => ?_)
        rw [hS] at hE
        exact (Nat.even_add'.1 hE).1 h))
    (fun X l => torusCoeff lam (frequency l.2) ((P l.1).restrict (finrank_cspace 2) o X))
    (continuous_pi fun l => (LinearMap.continuous_of_finiteDimensional _).comp
      ((P l.1).continuous_restrict (finrank_cspace 2) o)) fun t X l => by
      rw [← torusCoeff_comp_rotation]
      congr 1
      exact Form.ext fun y => (P l.1).restrict_comp (finrank_cspace 2) o (finrank_cspace 2) o
        (torusRotation 2 t) (map_torusRotation t o) X y
  exact ⟨X, fun i => (isConstantOnTorus_iff_frequency hl).2 fun t => congrFun hX ⟨i, t⟩⟩

/-- **Remark 3.3, upper bound for forms.** -/
theorem remark_3_3_upper {r : Fin m → ℕ} {lam : ℝ} (hl : 0 < lam)
    (hn : Odd (∑ i, r i) ∧ ∑ i, r i * (r i + 1) + 3 ≤ n ∨ ∑ i, r i * (r i + 1) + 4 ≤ n)
    (P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i)) :
    ∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i, IsConstantOnTorus lam ((P i).comp X.toContinuousLinearMap) :=
  remark_3_3_fields hl hn (finBasisOfFinrankEq ℝ (CSpace 2) (finrank_cspace 2)).orientation
    fun i => FormField.ofForm (P i) (2 * 2)

/-! ### The lower bound -/

/-- The coefficients at the frequencies as a linear map. -/
def frequencyMap (lam : ℝ) (r : ℕ) : Form (CSpace 2) (2 * r) →ₗ[ℝ] (Frequency r → ℂ) :=
  LinearMap.pi fun t => torusCoeff lam (frequency t)

/-- The map to the coefficients at the frequencies is onto. -/
theorem frequencyMap_surjective {lam : ℝ} (hl : 0 < lam) (r : ℕ) :
    Function.Surjective (frequencyMap lam r) := by
  classical
  intro c
  choose e he hew using exists_weight_eq_frequency (r := r)
  have he' : Function.Injective e := fun t t' h => frequency_injective (by rw [← hew, h, hew])
  obtain ⟨Q, hQ⟩ := weightMap_surjective (s := 2) (d := 2 * r) fun l =>
    if h : ∃ t, e t = l.1 then
      c h.choose / (lam : ℂ) ^ (l.1 (.inl 1) + l.1 (.inr 1)) else 0
  refine ⟨Q, funext fun t => ?_⟩
  change torusCoeff lam (frequency t) Q = c t
  have hc (m : ExpPair 2) (hm : m ∈ {m ∈ degreePairs (2 * r) | weight m = frequency t}) :
      coeffForm m Q = if m = e t then c t / (lam : ℂ) ^ (m (.inl 1) + m (.inr 1)) else 0 := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    have h3 := congrFun hQ ⟨m, mem_degreePairs.1 h1, h2 ▸ isPos_frequency t⟩
    rw [weightMap_apply] at h3
    rw [h3]
    by_cases h4 : ∃ t', e t' = m
    · have h5 := h4.choose_spec
      have h6 : h4.choose = t := frequency_injective (by rw [← hew, h5, h2])
      have h7 : m = e t := by rw [← h6, h5]
      rw [dite_eq_left h4, ite_eq_left h7, h6]
    · rw [dite_eq_right h4, ite_eq_right fun h => h4 ⟨t, h.symm⟩]
  have ht : e t ∈ ({m ∈ degreePairs (2 * r) | weight m = frequency t} : Finset (ExpPair 2)) :=
    Finset.mem_filter.2 ⟨mem_degreePairs.2 (he t), hew t⟩
  rw [torusCoeff_apply, Finset.sum_eq_single_of_mem _ ht fun m hm hne => by
    rw [hc m hm, ite_eq_right hne, mul_zero], hc _ ht, ite_eq_left rfl]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hl.ne'))

/-- The forms that are constant on the torus. -/
def constantForms (lam : ℝ) (d : ℕ) : Submodule ℝ (Form (CSpace 2) d) where
  carrier := {Q | IsConstantOnTorus lam Q}
  add_mem' hQ hR z w h1 h2 h3 h4 := congrArg₂ (· + ·) (hQ z w h1 h2 h3 h4) (hR z w h1 h2 h3 h4)
  zero_mem' _ _ _ _ _ _ := rfl
  smul_mem' c _ hQ z w h1 h2 h3 h4 := congrArg (c * ·) (hQ z w h1 h2 h3 h4)

theorem mem_constantForms {lam : ℝ} {Q : Form (CSpace 2) d} :
    Q ∈ constantForms lam d ↔ IsConstantOnTorus lam Q := Iff.rfl

/-- The codimension of the forms that are constant on the torus is `4r(r + 1)`. -/
theorem finrank_quotient_constantForms {lam : ℝ} (hl : 0 < lam) (r : ℕ) :
    finrank ℝ (Form (CSpace 2) (2 * r) ⧸ constantForms lam (2 * r)) = 4 * (r * (r + 1)) := by
  classical
  have h1 : constantForms lam (2 * r) = LinearMap.ker (frequencyMap lam r) := by
    ext Q
    rw [mem_constantForms, isConstantOnTorus_iff_frequency hl, LinearMap.mem_ker, funext_iff]
    rfl
  obtain ⟨h2, h3, h4⟩ := card_frequency r
  have h5 := card_weight_eq (frequencyReflection fun _ : Fin 1 => r)
    fun l => (isPos_frequency l.2).ne_zero
  rw [card_filter_sigma, card_filter_sigma, card_filter_sigma] at h5
  simp only [Finset.univ_unique, Finset.sum_singleton, h2, h3, h4, Fintype.card_sigma] at h5
  rw [h1, ((frequencyMap lam r).quotKerEquivOfSurjective
    (frequencyMap_surjective hl r)).finrank_eq, finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, h5, smul_eq_mul]
  ring

/-- The exponentials of the Lie algebra of the torus preserve the absolute values of the
coordinates. -/
theorem norm_exp_torusLie {s : ℕ} (θ : Fin s → ℝ) (z : CSpace s) (j : Fin s) :
    ‖exp (torusLie s θ) z j‖ = ‖z j‖ := by
  have : NormedAlgebra ℚ (CSpace s →L[ℝ] CSpace s) := .restrictScalars ℚ ℝ _
  -- the projection onto the coordinate plane commutes with the operators
  let p : CSpace s →L[ℝ] CSpace s := LinearMap.toContinuousLinearMap
    { toFun := fun z => coordVec j (z j)
      map_add' := fun z w => by ext i; by_cases h : i = j <;> simp [h]
      map_smul' := fun c z => by ext i; by_cases h : i = j <;> simp [h] }
  have hp (z : CSpace s) : p z = coordVec j (z j) := rfl
  have h1 : Commute (torusLie s θ) p := by
    refine ContinuousLinearMap.ext fun z => ?_
    change torusLie s θ (p z) = p (torusLie s θ z)
    ext i
    rw [hp, hp, torusLie_apply, torusLie_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have h2 : exp (torusLie s θ) (p z) = p (exp (torusLie s θ) z) :=
    congrArg (fun B : CSpace s →L[ℝ] CSpace s => B z) h1.exp_left.eq
  rw [← norm_coordVec j, ← hp, ← h2, norm_exp_apply (torusLie_mem_skew θ), hp, norm_coordVec]

/-- **Remark 3.3, lower bound.** Let `S₁ = ∑ rᵢ(rᵢ + 1)`, `lam > 0` and `n ≤ S₁ + 2`. The tuples of
forms of degrees `2r₁, …, 2rₘ` on `ℝⁿ` whose restrictions are not all constant on the torus
`{|z₁| = 1, |z₂| = lam}`, for any linear isometry `ℂ² → ℝⁿ`, form an open dense set. -/
theorem remark_3_3_lower {r : Fin m → ℕ} {lam : ℝ} (hl : 0 < lam)
    (hn : n ≤ ∑ i, r i * (r i + 1) + 2) :
    IsOpen {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i) |
        ¬∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ i, IsConstantOnTorus lam ((P i).comp X.toContinuousLinearMap)} ∧
      Dense {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i) |
        ¬∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ i, IsConstantOnTorus lam ((P i).comp X.toContinuousLinearMap)} := by
  let K : Submodule ℝ (∀ i, Form (CSpace 2) (2 * r i)) :=
    Submodule.pi univ fun i => constantForms lam (2 * r i)
  have hK {Q : ∀ i, Form (CSpace 2) (2 * r i)} :
      Q ∈ K ↔ ∀ i, IsConstantOnTorus lam (Q i) := by
    simp [K, Submodule.mem_pi, mem_constantForms]
  have h1 := finrank_pi_add_sum_quotient fun i => constantForms lam (2 * r i)
  simp only [finrank_quotient_constantForms hl, ← Finset.mul_sum] at h1
  have h := isOpen_dense_no_restriction (E := EuclideanSpace ℝ (Fin n)) K
    (𝔥 := LinearMap.range (torusLie 2)) (by
      rintro _ ⟨θ, rfl⟩
      exact torusLie_mem_skew θ) (by
      rintro _ ⟨θ, rfl⟩ Q hQ
      refine hK.2 fun i z w h1 h2 h3 h4 => ?_
      exact hK.1 hQ i _ _ ((norm_exp_torusLie θ z 0).trans h1) ((norm_exp_torusLie θ z 1).trans h2)
        ((norm_exp_torusLie θ w 0).trans h3) ((norm_exp_torusLie θ w 1).trans h4)) (by
      rw [LinearMap.finrank_range_of_inj torusLie_injective, finrank_cspace,
        finrank_euclideanSpace_fin, finrank_fin_fun, ← h1]
      change finrank ℝ K + _ < finrank ℝ K + _ + _ + _
      omega)
  simp only [hK] at h
  exact h

/-- **Remark 3.3, the threshold for odd `A₁`.** Let `lam > 0`, `S₁ = ∑ rᵢ(rᵢ + 1)`, and let
`A₁ = ∑ rᵢ` be odd. Any forms of degrees `2r₁, …, 2rₘ` on `ℝⁿ` are constant on a common torus
`X({|z₁| = 1, |z₂| = lam})`, for a linear isometry `X`, if and only if `n ≥ S₁ + 3`. -/
theorem remark_3_3_odd {r : Fin m → ℕ} {lam : ℝ} (hl : 0 < lam) (hA : Odd (∑ i, r i)) :
    (∀ P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i),
      ∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ i, IsConstantOnTorus lam ((P i).comp X.toContinuousLinearMap)) ↔
      ∑ i, r i * (r i + 1) + 3 ≤ n := by
  refine ⟨fun h => ?_, fun hn => remark_3_3_upper hl (.inl ⟨hA, hn⟩)⟩
  by_contra hn
  obtain ⟨P, hP⟩ := (remark_3_3_lower (n := n) (r := r) hl (by omega)).2.nonempty
  exact hP (h P)

/-- **Remark 3.3 for one sextic form.** The threshold for constancy on one torus is `15`. -/
theorem remark_3_3_sextic {lam : ℝ} (hl : 0 < lam) :
    (∀ P : Form (EuclideanSpace ℝ (Fin n)) 6, ∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      IsConstantOnTorus lam (P.comp X.toContinuousLinearMap)) ↔ 15 ≤ n := by
  have h := remark_3_3_odd (n := n) (r := fun _ : Fin 1 => 3) hl (by decide)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  refine Iff.trans ⟨fun h' P => ?_, fun h' P => ?_⟩ h
  · obtain ⟨X, hX⟩ := h' (P 0)
    exact ⟨X, fun i => by rw [Subsingleton.elim i 0]; exact hX⟩
  · obtain ⟨X, hX⟩ := h' fun _ => P
    exact ⟨X, hX 0⟩

end SymRestr
