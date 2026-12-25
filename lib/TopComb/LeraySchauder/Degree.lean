module

public import TopComb.LeraySchauder.WindingNumber
import PaperLib.Analysis.BrouwerDegree.Borsuk
import TopComb.Obstruction.DegreeCalculus

/-!
# The Leray–Schauder degree

For a compact vector field `Φ = 1 - A` on the closure of a bounded open set `Ω` in a real normed
space, the **Leray–Schauder degree** `TopComb.LeraySchauder.degree Φ Ω p` at a point `p` that is not
a value of `Φ` on the frontier is the winding number of `Φ - p`. The degree at zero is the winding
number itself, and the theorems are stated for the winding number.

* `exists_mem_eq_of_degree_ne_zero`: a nonzero degree gives a solution of `Φ x = p` in `Ω`.
* `degree_id_of_mem`: normalization.
* `windingNumber_eq_add`, `windingNumber_eq_of_subset`: additivity and excision.
* `degree_eq_of_homotopy`: homotopy invariance.
* `windingNumber_id_sub_linearIsometry`: reduction to a subspace containing the values of `A`.
* `windingNumber_eq_brouwerDegree`, `degree_eq_brouwerDegree`: the finite-dimensional case.
* `odd_windingNumber`: Borsuk's theorem for odd compact fields.
* `windingNumber_eq_one_of_forall_ne_smul`: the Leray–Schauder boundary condition.

The source is J. Leray and J. Schauder, *Topologie et équations fonctionnelles*, Ann. Sci. École
Norm. Sup. (3) 51 (1934), 45–78, in the form of M. A. Krasnosel'skiĭ and P. P. Zabreĭko,
*Geometrical methods of nonlinear analysis* (1984), Chapter 2.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti

namespace TopComb.LeraySchauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Leray–Schauder degree** of the vector field `Φ` on `Ω` at the value `p`. It is
meaningful for a compact vector field on the closure of a bounded open set with
`p ∉ Φ '' frontier Ω`. -/
def degree (Φ : E → E) (Ω : Set E) (p : E) : ℤ := windingNumber (fun x => Φ x - p) Ω

theorem degree_zero (Φ : E → E) (Ω : Set E) : degree Φ Ω 0 = windingNumber Φ Ω := by
  simp only [degree, sub_zero]

theorem degree_sub_const (Φ : E → E) (Ω : Set E) (p : E) :
    degree (fun x => Φ x - p) Ω 0 = degree Φ Ω p := degree_zero _ Ω

variable {Φ Ψ : E → E} {Ω Ω₁ Ω₂ : Set E}

/-- The degree depends only on the values on the frontier. -/
theorem degree_congr (h : EqOn Φ Ψ (frontier Ω)) (p : E) : degree Φ Ω p = degree Ψ Ω p :=
  windingNumber_congr fun x hx => by simp only [h hx]

/-- **Existence of zeros.** A compact vector field without zeros on the closure of `Ω` has winding
number zero. -/
theorem windingNumber_eq_zero_of_forall_ne (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (closure Ω)) (h0 : ∀ x ∈ closure Ω, Φ x ≠ 0) :
    windingNumber Φ Ω = 0 := by
  obtain ⟨m, hm, hle⟩ := hΦ.exists_pos_forall_le_norm isClosed_closure h0
  obtain ⟨Q, hQ, G, -, hd⟩ := exists_trace_approx isClosed_closure hΦ ⊥ hm
  have hlt (x : E) (hx : x ∈ closure Ω) : ‖(G x : E) - (x - Φ x)‖ < ‖Φ x‖ :=
    (hd x hx).trans_le (hle x hx)
  rw [windingNumber_eq_traceDegree hΩ hb Q.subtypeₗᵢ G.continuous.continuousOn
    fun x hx => hlt x (frontier_subset_closure hx)]
  refine brouwerDegree_eq_zero_of_forall_ne fun q hq h => ?_
  have h1 := hlt q (subset_closure hq)
  rw [show (G (q : E) : E) = q from congrArg Subtype.val (sub_eq_zero.1 h).symm,
    sub_sub_cancel] at h1
  exact lt_irrefl _ h1

/-- A compact vector field on the closure of `Ω` with nonzero winding number has a zero in `Ω`. -/
theorem exists_mem_eq_zero_of_windingNumber_ne_zero (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (closure Ω)) (h0 : ∀ x ∈ frontier Ω, Φ x ≠ 0)
    (h : windingNumber Φ Ω ≠ 0) : ∃ x ∈ Ω, Φ x = 0 := by
  by_contra! h1
  refine h (windingNumber_eq_zero_of_forall_ne hΩ hb hΦ fun x hx => ?_)
  by_cases hxΩ : x ∈ Ω
  · exact h1 x hxΩ
  · exact h0 x (hΩ.frontier_eq ▸ ⟨hx, hxΩ⟩)

/-- **Existence.** If the degree at `p` is nonzero, the equation `Φ x = p` has a solution in
`Ω`. -/
theorem exists_mem_eq_of_degree_ne_zero (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (closure Ω)) {p : E} (hp : p ∉ Φ '' frontier Ω)
    (h : degree Φ Ω p ≠ 0) : ∃ x ∈ Ω, Φ x = p := by
  obtain ⟨x, hx, h1⟩ := exists_mem_eq_zero_of_windingNumber_ne_zero hΩ hb (hΦ.sub_const p)
    (fun x hx h => hp ⟨x, hx, sub_eq_zero.1 h⟩) h
  exact ⟨x, hx, sub_eq_zero.1 h1⟩

/-- **Homotopy invariance of the degree.** -/
theorem degree_eq_of_homotopy (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {Φ : ℝ × E → E}
    (hΦ : IsCompactMapOn (fun p => p.2 - Φ p) (Icc 0 1 ×ˢ frontier Ω)) {p : E}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, Φ (t, x) ≠ p) :
    degree (fun x => Φ (0, x)) Ω p = degree (fun x => Φ (1, x)) Ω p :=
  windingNumber_eq_of_homotopy hΩ hb (Φ := fun q => Φ q - p)
    ((hΦ.add (.const p)).congr fun q _ => by simp only; abel)
    fun t ht x hx => sub_ne_zero.2 (hp t ht x hx)

/-- The degree at `p` is constant along a path of values that avoids the image of the frontier. -/
theorem degree_eq_of_path (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (frontier Ω)) {γ : ℝ → E} (hγ : ContinuousOn γ (Icc 0 1))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ Φ '' frontier Ω) :
    degree Φ Ω (γ 0) = degree Φ Ω (γ 1) := by
  refine windingNumber_eq_of_homotopy hΩ hb (Φ := fun q => Φ q.2 - γ q.1) ?_
    fun t ht x hx h => hp t ht ⟨x, hx, sub_eq_zero.1 h⟩
  refine ((IsCompactMapOn.comp hΦ continuousOn_snd (u := Icc (0 : ℝ) 1 ×ˢ frontier Ω)
    fun p hp => hp.2).add ((IsCompactMapOn.of_isCompact isCompact_Icc hγ).comp continuousOn_fst
      fun p hp => hp.1)).congr fun q _ => by simp only; abel

/-- **Normalization.** The identity has degree one at every point of `Ω`. -/
theorem degree_id_of_mem (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {p : E} (hp : p ∈ Ω) :
    degree (fun x => x) Ω p = 1 := by
  let Q : Submodule ℝ E := Submodule.span ℝ {p}
  let p' : Q := ⟨p, Submodule.mem_span_singleton_self p⟩
  rw [degree, windingNumber_eq_traceDegree hΩ hb Q.subtypeₗᵢ (G := fun _ => p')
    continuousOn_const fun x hx => ?_]
  · exact brouwerDegree_id_sub_const (hΩ.preimage Q.subtypeₗᵢ.continuous) hp
  · have h : x ≠ p := fun h => (hΩ.frontier_eq ▸ hx).2 (h ▸ hp)
    simpa [p'] using h |> sub_ne_zero.2

/-- The identity has degree zero at every point outside the closure of `Ω`. -/
theorem degree_id_of_notMem (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {p : E}
    (hp : p ∉ closure Ω) : degree (fun x => x) Ω p = 0 :=
  windingNumber_eq_zero_of_forall_ne hΩ hb (IsCompactField.id.sub_const p) fun _ hx h =>
    hp (sub_eq_zero.1 h ▸ hx)

/-- **Additivity.** Let `Ω₁, Ω₂ ⊆ Ω` be disjoint and open. If the compact field `Φ` has no zero in
the closure of `Ω` outside `Ω₁ ∪ Ω₂`, its winding number is the sum of the winding numbers on the
two parts. -/
theorem windingNumber_eq_add (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (closure Ω)) (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (h₁ : Ω₁ ⊆ Ω)
    (h₂ : Ω₂ ⊆ Ω) (hd : Disjoint Ω₁ Ω₂) (h0 : ∀ x ∈ closure Ω, Φ x = 0 → x ∈ Ω₁ ∪ Ω₂) :
    windingNumber Φ Ω = windingNumber Φ Ω₁ + windingNumber Φ Ω₂ := by
  -- The field is bounded away from zero on the closed set `closure Ω \ (Ω₁ ∪ Ω₂)`, which
  -- contains the three frontiers.
  have hs : IsClosed (closure Ω \ (Ω₁ ∪ Ω₂)) := isClosed_closure.sdiff (hΩ₁.union hΩ₂)
  obtain ⟨m, hm, hle⟩ := (hΦ.mono sdiff_subset).exists_pos_forall_le_norm hs
    fun x hx h => hx.2 (h0 x hx.1 h)
  obtain ⟨Q, hQ, G, -, hdG⟩ := exists_trace_approx isClosed_closure hΦ ⊥ hm
  have hlt (x : E) (hx : x ∈ closure Ω \ (Ω₁ ∪ Ω₂)) : ‖(G x : E) - (x - Φ x)‖ < ‖Φ x‖ :=
    (hdG x hx.1).trans_le (hle x hx)
  have f : frontier Ω ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx =>
    ⟨frontier_subset_closure hx, fun h => (hΩ.frontier_eq ▸ hx).2 (h.elim (@h₁ x) (@h₂ x))⟩
  have f₁ : frontier Ω₁ ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx =>
    ⟨closure_mono h₁ (frontier_subset_closure hx), fun h => h.elim (hΩ₁.frontier_eq ▸ hx).2
      fun h => (hd.closure_left hΩ₂).notMem_of_mem_left (frontier_subset_closure hx) h⟩
  have f₂ : frontier Ω₂ ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx =>
    ⟨closure_mono h₂ (frontier_subset_closure hx), fun h => h.elim
      (fun h => (hd.symm.closure_left hΩ₁).notMem_of_mem_left (frontier_subset_closure hx) h)
        (hΩ₂.frontier_eq ▸ hx).2⟩
  rw [windingNumber_eq_traceDegree hΩ hb Q.subtypeₗᵢ G.continuous.continuousOn
      fun x hx => hlt x (f hx),
    windingNumber_eq_traceDegree hΩ₁ (hb.subset h₁) Q.subtypeₗᵢ G.continuous.continuousOn
      fun x hx => hlt x (f₁ hx),
    windingNumber_eq_traceDegree hΩ₂ (hb.subset h₂) Q.subtypeₗᵢ G.continuous.continuousOn
      fun x hx => hlt x (f₂ hx)]
  have hc : Continuous fun q : Q => q - G (Q.subtypeₗᵢ q) := by fun_prop
  have hz (q : Q) (hq : (q : E) ∈ closure Ω) (h : q - G (Q.subtypeₗᵢ q) = 0) :
      (q : E) ∈ Ω₁ ∪ Ω₂ := by
    by_contra h1
    have h2 := hlt q ⟨hq, h1⟩
    rw [show (G (q : E) : E) = q from congrArg Subtype.val (sub_eq_zero.1 h).symm,
      sub_sub_cancel] at h2
    exact lt_irrefl _ h2
  refine TopComb.brouwerDegree_eq_add (hΩ.preimage Q.subtypeₗᵢ.continuous)
    (hΩ₁.preimage Q.subtypeₗᵢ.continuous) (hΩ₂.preimage Q.subtypeₗᵢ.continuous)
    (preimage_mono h₁) (preimage_mono h₂) hc.continuousOn ?_
    (fun q hq h => hz q (subset_closure hq) h)
    fun q h h' => absurd h' (disjoint_left.1 hd h)
  refine isCompact_zeros_of_notMem_image_frontier (hΩ.preimage Q.subtypeₗᵢ.continuous)
    (isBounded_preimage_linearIsometry _ hb) hc.continuousOn ?_
  rintro ⟨q, hq, h⟩
  have hq' := Q.subtypeₗᵢ.continuous.frontier_preimage_subset Ω hq
  exact (f hq').2 (hz q (frontier_subset_closure hq') h)

/-- **Excision.** Removing a part of `Ω` without zeros of the field does not change the winding
number. -/
theorem windingNumber_eq_of_subset (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (closure Ω)) (hΩ₁ : IsOpen Ω₁) (h₁ : Ω₁ ⊆ Ω)
    (h0 : ∀ x ∈ closure Ω, Φ x = 0 → x ∈ Ω₁) : windingNumber Φ Ω = windingNumber Φ Ω₁ := by
  have h := windingNumber_eq_add hΩ hb hΦ hΩ₁ isOpen_empty h₁ (empty_subset _)
    (disjoint_empty _) fun x hx hz => Or.inl (h0 x hx hz)
  rw [h, windingNumber_eq_zero_of_forall_ne isOpen_empty Bornology.isBounded_empty
    (hΦ.mono (closure_mono (empty_subset _))) (by simp), add_zero]

/-- **Reduction to a subspace.** Let `j : L → E` be a linear isometry, for example the inclusion
of a subspace, and let the field have the form `x ↦ x - j (A x)` with `A` compact into `L`. Its
winding number is the winding number of `y ↦ y - A (j y)` on the preimage of `Ω` in `L`. -/
theorem windingNumber_id_sub_linearIsometry {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (j : L →ₗᵢ[ℝ] E) {A : E → L}
    (hA : IsCompactMapOn A (frontier Ω)) (h0 : ∀ x ∈ frontier Ω, x ≠ j (A x)) :
    windingNumber (fun x => x - j (A x)) Ω = windingNumber (fun y => y - A (j y)) (j ⁻¹' Ω) := by
  have hΦ : IsCompactField (fun x => x - j (A x)) (frontier Ω) :=
    (hA.continuous_comp j.continuous).congr fun x _ => by simp
  obtain ⟨m, hm, hle⟩ := hΦ.exists_pos_forall_le_norm isClosed_frontier
    fun x hx => sub_ne_zero.2 (h0 x hx)
  obtain ⟨Q, hQ, G, -, hd⟩ := exists_trace_approx isClosed_frontier hA ⊥ hm
  have hf : MapsTo j (frontier (j ⁻¹' Ω)) (frontier Ω) :=
    j.continuous.frontier_preimage_subset Ω
  rw [windingNumber_eq_traceDegree hΩ hb (j.comp Q.subtypeₗᵢ) (G := G) G.continuous.continuousOn
      fun x hx => ?_,
    windingNumber_eq_traceDegree (hΩ.preimage j.continuous)
      (isBounded_preimage_linearIsometry j hb) Q.subtypeₗᵢ (G := fun y => G (j y))
      (G.continuous.comp j.continuous).continuousOn fun y hy => ?_]
  · rfl
  · have h1 := hle (j y) (hf hy)
    rw [← map_sub, j.norm_map] at h1
    simpa using (hd (j y) (hf hy)).trans_le h1
  · have h1 := (hd x hx).trans_le (hle x hx)
    rw [← j.norm_map, map_sub] at h1
    simpa using h1

/-- The winding number is invariant under a change of coordinates by a linear isometry. -/
theorem windingNumber_conj {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ₗᵢ[ℝ] E') (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (frontier Ω)) (h0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) :
    windingNumber (fun y => e (Φ (e.symm y))) (e '' Ω) = windingNumber Φ Ω := by
  have h := windingNumber_id_sub_linearIsometry hΩ hb e.symm.toLinearIsometry
    (A := fun x => e (x - Φ x)) (IsCompactMapOn.continuous_comp e.continuous hΦ)
    fun x hx h => h0 x hx (by simpa using sub_eq_zero.2 h)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
    sub_sub_cancel, map_sub, LinearIsometryEquiv.apply_symm_apply] at h
  rw [h, show e '' Ω = e.symm ⁻¹' Ω from e.toEquiv.image_eq_preimage_symm Ω]

/-- In a finite-dimensional space the winding number is the Brouwer degree at zero. -/
theorem windingNumber_eq_brouwerDegree [FiniteDimensional ℝ E] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΦ : ContinuousOn Φ (closure Ω))
    (h0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) : windingNumber Φ Ω = brouwerDegree Φ Ω 0 := by
  rw [windingNumber_eq_traceDegree hΩ hb (LinearIsometry.id (R := ℝ) (E := E))
    (G := fun x => x - Φ x) (continuousOn_id.sub hΦ) fun x hx => by simpa using h0 x hx]
  exact brouwerDegree_congr_on fun x _ => by simp

/-- In a finite-dimensional space the Leray–Schauder degree is the Brouwer degree. -/
theorem degree_eq_brouwerDegree [FiniteDimensional ℝ E] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΦ : ContinuousOn Φ (closure Ω)) {p : E}
    (hp : p ∉ Φ '' frontier Ω) : degree Φ Ω p = brouwerDegree Φ Ω p := by
  rw [degree, windingNumber_eq_brouwerDegree (Φ := fun x => Φ x - p) hΩ hb
    (hΦ.sub continuousOn_const)
    fun x hx h => hp ⟨x, hx, sub_eq_zero.1 h⟩, brouwerDegree_sub_const]

/-- **Borsuk's theorem.** An odd compact vector field without zeros on the frontier of a symmetric
bounded open neighbourhood of zero has odd winding number. -/
theorem odd_windingNumber (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h0Ω : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hΦ : IsCompactField Φ (frontier Ω))
    (hodd : ∀ x ∈ frontier Ω, Φ (-x) = -Φ x) (h0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) :
    Odd (windingNumber Φ Ω) := by
  obtain ⟨m, hm, hle⟩ := hΦ.exists_pos_forall_le_norm isClosed_frontier h0
  obtain ⟨Q, hQ, G, -, hd⟩ := exists_trace_approx isClosed_frontier hΦ ⊥ hm
  have hneg : (Homeomorph.neg E) ⁻¹' Ω = Ω := by
    ext x; exact ⟨fun h => by simpa using hsym _ h, fun h => hsym x h⟩
  have hfr (x : E) (hx : x ∈ frontier Ω) : -x ∈ frontier Ω := by
    rw [← hneg, ← (Homeomorph.neg E).preimage_frontier] at hx
    exact hx
  let G' : E → Q := fun x => (1 / 2 : ℝ) • (G x - G (-x))
  have hG' : Continuous G' := by fun_prop
  have hlt (x : E) (hx : x ∈ frontier Ω) : ‖(G' x : E) - (x - Φ x)‖ < ‖Φ x‖ := by
    refine lt_of_lt_of_le ?_ (hle x hx)
    have h1 := hd x hx
    have h2 := hd (-x) (hfr x hx)
    have h3 : (G' x : E) - (x - Φ x) = (1 / 2 : ℝ) • (((G x : E) - (x - Φ x)) -
        ((G (-x) : E) - (-x - Φ (-x)))) := by
      rw [hodd x hx]
      simp only [G', Submodule.coe_smul, Submodule.coe_sub]
      module
    rw [h3, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_sub_le ((G x : E) - (x - Φ x)) ((G (-x) : E) - (-x - Φ (-x)))
    linarith
  rw [windingNumber_eq_traceDegree hΩ hb Q.subtypeₗᵢ hG'.continuousOn hlt]
  refine BrouwerDegree.brouwerDegree_odd_of_odd_on (hΩ.preimage Q.subtypeₗᵢ.continuous)
    (isBounded_preimage_linearIsometry _ hb) h0Ω (fun q hq => hsym _ hq)
    (continuous_id.sub (hG'.comp Q.subtypeₗᵢ.continuous)).continuousOn ?_ fun q _ => ?_
  · rintro ⟨q, hq, h⟩
    have h1 := hlt q (Q.subtypeₗᵢ.continuous.frontier_preimage_subset Ω hq)
    rw [show (G' (q : E) : E) = q from congrArg Subtype.val (sub_eq_zero.1 h).symm,
      sub_sub_cancel] at h1
    exact lt_irrefl _ h1
  · simp only [map_neg, G', neg_neg]
    module

/-- **Leray–Schauder boundary condition.** Let `A` be compact on the frontier of a neighbourhood
`Ω` of zero. If `x ≠ t • A x` for `0 ≤ t ≤ 1` on the frontier, the field `1 - A` has winding number
one. -/
theorem windingNumber_eq_one_of_forall_ne_smul (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h0Ω : (0 : E) ∈ Ω) {A : E → E} (hA : IsCompactMapOn A (frontier Ω))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x ≠ t • A x) :
    windingNumber (fun x => x - A x) Ω = 1 := by
  rw [← degree_id_of_mem hΩ hb h0Ω, degree_zero]
  refine (windingNumber_eq_of_segment hΩ hb .id (hA.congr fun x _ => by simp)
    fun t ht x hx h1 => h t ht x hx ?_).symm
  rw [← sub_eq_zero, ← h1]
  module

end TopComb.LeraySchauder
