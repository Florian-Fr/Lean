import SphericalRips.RipsJoinDecCW
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Balanced approximation of an atom by points of `D` (proof of Lemma `lem:approx`)

Manuscript, proof of Lemma `lem:approx`: *for an atom `x`, choose `d` points of `D` near `x` whose
tangential projections positively span `x^⊥`; a positive probability vector on these points has
mean `t_x x` with `t_x > 0`.*

* `exists_cone`: for every `x ∈ S^n` and `ε > 0` there are finitely many points of the dense set
  `D` within `ε` of `x` and positive coefficients `c` with `∑ c_d d = x`. We take an orthonormal
  basis `e_j` of `x^⊥`, the `n + 1` vectors `x + δ e_j`, `x - δ ∑ e_j` (normalized), which together
  with `-x` form a positive basis; positive bases persist under perturbation
  (`Law.IsPosBasis.eventually`), so nearby points of `D` still have `x` in the interior of their
  cone.
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Rips Module
open scoped RealInnerProductSpace

namespace SphericalRips.JoinDec

open Law

variable {n : ℕ}

/-- Normalization moves a vector near a unit vector by at most twice the distance. -/
theorem norm_nrm_sub_le {v c : Eu (n + 1)} (hc : ‖c‖ = 1) (hv : v ≠ 0) :
    ‖nrm v - c‖ ≤ 2 * ‖v - c‖ := by
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : ‖nrm v - v‖ = |1 - ‖v‖| := by
    rw [nrm, show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_norm v, ← abs_mul, abs_norm, sub_mul, inv_mul_cancel₀ hvn,
      one_mul, abs_sub_comm]
  have h2 : |1 - ‖v‖| ≤ ‖v - c‖ := by
    have := abs_norm_sub_norm_le v c
    rw [hc, abs_sub_comm] at this
    exact this
  calc ‖nrm v - c‖ ≤ ‖nrm v - v‖ + ‖v - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖v - c‖ := by rw [h1]; linarith

/-- The tuple `(x + δ e_j, x - δ ∑ e_j, -x)` (the first `n + 1` entries normalized) is a positive
basis. -/
theorem isPosBasis_cone (X : Eu (n + 1)) (hX : ‖X‖ = 1) (e : Fin n → Eu (n + 1))
    (he : Orthonormal ℝ e) (heX : ∀ j, ⟪e j, X⟫ = 0) {δ : ℝ} (hδ : 0 < δ) :
    let z : Fin (n + 1) → Eu (n + 1) := Fin.cons (X - δ • ∑ j, e j) fun j => X + δ • e j
    IsPosBasis (fun i : Option (Fin (n + 1)) => i.elim (-X) fun i => nrm (z i)) Finset.univ := by
  intro z
  classical
  have hzX : ∀ i, ⟪z i, X⟫ = 1 := by
    have hXX : ⟪X, X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX, one_pow]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [z, Fin.cons_zero, inner_sub_left, inner_smul_left, sum_inner, heX,
        Finset.sum_const_zero, RCLike.conj_to_real, mul_zero, sub_zero, hXX]
    · simp only [z, Fin.cons_succ, inner_add_left, inner_smul_left, heX, RCLike.conj_to_real,
        mul_zero, add_zero, hXX]
  have hz0 : ∀ i, z i ≠ 0 := fun i h => by
    have := hzX i; rw [h, inner_zero_left] at this; exact zero_ne_one this
  have hρ : ∀ i, 0 < ‖z i‖ := fun i => norm_pos_iff.2 (hz0 i)
  have heX' : ∀ j, ⟪X, e j⟫ = 0 := fun j => by rw [real_inner_comm]; exact heX j
  have hze0 : ∀ k, ⟪z 0, e k⟫ = -δ := fun k => by
    simp only [z, Fin.cons_zero, inner_sub_left, inner_smul_left, sum_inner,
      RCLike.conj_to_real, heX']
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [he.2 hj]) (by simp),
      real_inner_self_eq_norm_sq, he.1 k]
    ring
  have hzes : ∀ j k, ⟪z j.succ, e k⟫ = if j = k then δ else 0 := fun j k => by
    simp only [z, Fin.cons_succ, inner_add_left, inner_smul_left, RCLike.conj_to_real, heX',
      zero_add]
    by_cases hjk : j = k
    · subst hjk; rw [real_inner_self_eq_norm_sq, he.1 j]; simp
    · rw [he.2 hjk]; simp [hjk]
  refine ⟨by simp, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro δ' ⟨-, hsum, hlin⟩
    rw [Submodule.mem_bot]
    set a : Fin (n + 1) → ℝ := fun i => δ' (some i) / ‖z i‖
    have hlin' : ∑ i, a i • z i = δ' none • X := by
      rw [Fintype.sum_option] at hlin
      simp only [Option.elim_none, Option.elim_some, smul_neg, nrm, smul_smul] at hlin
      have : ∑ i, a i • z i = ∑ i, (δ' (some i) * ‖z i‖⁻¹) • z i := rfl
      rw [this]
      linear_combination (norm := module) hlin
    have hk : ∀ k : Fin n, a k.succ = a 0 := fun k => by
      have h := congrArg (fun v => ⟪v, e k⟫) hlin'
      simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, heX', mul_zero] at h
      rw [Fin.sum_univ_succ, hze0] at h
      simp only [hzes, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      have : δ * (a k.succ - a 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hδ.ne'
      · linarith
    have hnone : δ' none = ∑ i, a i := by
      have h := congrArg (fun v => ⟪v, X⟫) hlin'
      simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, hzX, mul_one,
        real_inner_self_eq_norm_sq, hX, one_pow] at h
      exact h.symm
    have hall : ∀ i, a i = a 0 := fun i => Fin.cases rfl (fun k => hk k) i
    have hsum' : a 0 * (∑ i, ‖z i‖ + (n + 1)) = 0 := by
      rw [Fintype.sum_option, hnone] at hsum
      have : ∀ i, δ' (some i) = a i * ‖z i‖ := fun i => by
        simp only [a]; field_simp [(hρ i).ne']
      simp only [this, hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      rw [← Finset.mul_sum] at hsum
      push_cast at hsum ⊢
      linarith
    have hpos : 0 < ∑ i, ‖z i‖ + ((n : ℝ) + 1) := by
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hρ i).le
      positivity
    have ha0 : a 0 = 0 := (mul_eq_zero.1 hsum').resolve_right hpos.ne'
    funext i
    cases i with
    | none => rw [hnone]; simp [hall, ha0]
    | some i =>
      have : δ' (some i) = a i * ‖z i‖ := by simp only [a]; field_simp [(hρ i).ne']
      rw [this, hall, ha0, zero_mul]; rfl
  · set T := ∑ i, ‖z i‖ + ((n : ℝ) + 1) with hT
    have hTpos : 0 < T := by
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hρ i).le
      positivity
    refine ⟨fun i => i.elim ((n + 1 : ℝ) / T) fun i => ‖z i‖ / T, ⟨fun i => ?_,
      fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩, fun i _ => ?_⟩
    · cases i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, ← Finset.sum_div]
      rw [← add_div, add_comm, div_self hTpos.ne']
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, nrm, smul_smul]
      have hz : ∑ i, z i = (n + 1 : ℝ) • X := by
        rw [Fin.sum_univ_succ]
        simp only [z, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, ← Finset.smul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ n X]
        module
      have : ∀ i, ‖z i‖ / T * ‖z i‖⁻¹ = T⁻¹ := fun i => by field_simp [(hρ i).ne']
      simp only [this, ← Finset.smul_sum, hz, smul_smul, smul_neg]
      rw [div_eq_inv_mul, neg_add_cancel]
    · cases i with
      | none => exact div_pos (by positivity) hTpos
      | some i => exact div_pos (hρ i) hTpos


/-- An orthonormal family of `n` vectors orthogonal to a unit vector of `ℝ^{n+1}`. -/
theorem exists_orthonormal_perp (X : Eu (n + 1)) (hX : ‖X‖ = 1) :
    ∃ e : Fin n → Eu (n + 1), Orthonormal ℝ e ∧ ∀ j, ⟪e j, X⟫ = 0 := by
  have : Fact (finrank ℝ (Eu (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  set W := (ℝ ∙ X)ᗮ
  have hW : finrank ℝ W = n := Submodule.finrank_orthogonal_span_singleton hX0
  let b := stdOrthonormalBasis ℝ W
  refine ⟨fun j => (b (Fin.cast hW.symm j) : Eu (n + 1)), ?_, fun j => ?_⟩
  · exact (b.orthonormal.comp_linearIsometry W.subtypeₗᵢ).comp _ (Fin.cast_injective _)
  · have hmem := (b (Fin.cast hW.symm j)).2
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem

/-- **Cone lemma** (proof of Lemma `lem:approx`): every `x ∈ S^n` is a positive combination of
finitely many points of the dense set `D` within `ε` of `x`. -/
theorem exists_cone {D : Set (GeoSphere n)} (hD : Dense D) (x : GeoSphere n) {ε : ℝ}
    (hε : 0 < ε) : ∃ (S : Finset D) (c : D → ℝ), (∀ d ∈ S, dist (d : GeoSphere n) x < ε) ∧
      (∀ d ∈ S, 0 < c d) ∧ ∑ d ∈ S, c d • ED D d = Eg x := by
  classical
  set X := Eg x
  have hX : ‖X‖ = 1 := norm_Eg x
  obtain ⟨e, he, heX⟩ := exists_orthonormal_perp X hX
  set ε₁ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  set δ := ε₁ / (8 * ((n : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set z : Fin (n + 1) → Eu (n + 1) := Fin.cons (X - δ • ∑ j, e j) fun j => X + δ • e j
  have hpb := isPosBasis_cone X hX e he heX hδ
  set y : Option (Fin (n + 1)) → Eu (n + 1) := fun i => i.elim (-X) fun i => nrm (z i)
  have hzX : ∀ i, ‖z i - X‖ ≤ δ * ((n : ℝ) + 1) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [z, Fin.cons_zero, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hδ.le
      simp only [he.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      linarith
    · simp only [z, Fin.cons_succ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
        he.1, mul_one]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hz0 : ∀ i, z i ≠ 0 := fun i h => by
    have := hzX i
    rw [h, zero_sub, norm_neg, hX] at this
    have : δ * ((n : ℝ) + 1) = ε₁ / 8 := by rw [hδdef]; field_simp
    linarith
  have hyX : ∀ i, ‖nrm (z i) - X‖ ≤ ε / 4 := fun i => by
    have h1 := norm_nrm_sub_le hX (hz0 i)
    have h2 := hzX i
    have : δ * ((n : ℝ) + 1) = ε₁ / 8 := by rw [hδdef]; field_simp
    linarith
  have hyu : ∀ i, ‖nrm (z i)‖ = 1 := fun i => by
    rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz0 i))]
  obtain ⟨η, hη, hev⟩ := Metric.eventually_nhds_iff.1 hpb.eventually
  set η' := min η (ε / 2)
  have hη' : 0 < η' := lt_min hη (by linarith)
  have hex : ∀ i, ∃ d ∈ D, dist d (toGeo (nrm (z i)) (hyu i)) < η' := fun i => by
    obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.1 hD (toGeo (nrm (z i)) (hyu i)) η' hη'
    exact ⟨d, hdD, Metric.mem_ball.1 hd⟩
  choose d hdD hdη using hex
  set y' : Option (Fin (n + 1)) → Eu (n + 1) := fun i => i.elim (-X) fun i => Eg (d i)
  have hyy : dist y' y < η := by
    refine (dist_pi_lt_iff hη).2 fun i => ?_
    cases i with
    | none => simp [y', y, hη]
    | some i =>
      change dist (Eg (d i)) (nrm (z i)) < η
      rw [dist_eq_norm]
      have := norm_Eg_sub_le (d i) (toGeo (nrm (z i)) (hyu i))
      rw [show Eg (toGeo (nrm (z i)) (hyu i)) = nrm (z i) from toGeo_val _ _] at this
      exact this.trans_lt ((hdη i).trans_le (min_le_left _ _))
  obtain ⟨p, hp, hpos⟩ := (hev hyy).fullPosSpan.exists_isBal_pos
  have hbal := hp.2.2.2
  rw [Fintype.sum_option] at hbal
  simp only [y', Option.elim_none, Option.elim_some, smul_neg] at hbal
  have hX' : X = ∑ i, (p (some i) / p none) • Eg (d i) := by
    have hpn := (hpos none).ne'
    have h1 : ∑ i, p (some i) • Eg (d i) = p none • X := by
      linear_combination (norm := module) hbal
    have h2 : ∑ i, (p (some i) / p none) • Eg (d i) =
        (p none)⁻¹ • ∑ i, p (some i) • Eg (d i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    rw [h2, h1, smul_smul, inv_mul_cancel₀ hpn, one_smul]
  let dD : Fin (n + 1) → D := fun i => ⟨d i, hdD i⟩
  refine ⟨Finset.univ.image dD, fun a => ∑ i ∈ Finset.univ.filter fun i => dD i = a,
    p (some i) / p none, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    have h1 := hdη i
    have h2 : dist (toGeo (nrm (z i)) (hyu i)) x ≤ ε / 2 := by
      have hd := dist_le_norm_Eg_sub (toGeo (nrm (z i)) (hyu i)) x
      rw [show Eg (toGeo (nrm (z i)) (hyu i)) = nrm (z i) from toGeo_val _ _] at hd
      have h3 := hyX i
      have hpi := pi_le_four
      have hlt : π / 2 * (ε / 4) ≤ ε / 2 := by nlinarith
      calc dist (toGeo (nrm (z i)) (hyu i)) x ≤ π / 2 * ‖nrm (z i) - X‖ := hd
        _ ≤ π / 2 * (ε / 4) := by gcongr
        _ ≤ ε / 2 := hlt
    have := dist_triangle (d i) (toGeo (nrm (z i)) (hyu i)) x
    change dist (d i) x < ε
    have : η' ≤ ε / 2 := min_le_right _ _
    linarith
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.sum_pos (fun j _ => div_pos (hpos _) (hpos none))
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), dD i ∈ Finset.univ.image dD :=
      fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hX', ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.1 hi).2]
    rfl

end SphericalRips.JoinDec
