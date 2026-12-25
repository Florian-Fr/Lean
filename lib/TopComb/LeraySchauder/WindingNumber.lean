module

public import TopComb.LeraySchauder.CompactMap
public import TopComb.LeraySchauder.SubspaceReduction

/-!
# Winding number of a compact vector field

Let `Ω` be a bounded open set in a real normed space `E` and let `Φ = 1 - A` be a compact vector
field on the frontier of `Ω` without zeros. Approximate `A` on the frontier by a continuous map
`G` into a finite-dimensional subspace `Q`, at distance less than `‖Φ x‖`. The **winding
number** `TopComb.LeraySchauder.windingNumber Φ Ω` is the Brouwer degree at zero of `q ↦ q - G q`
on `Ω ∩ Q`, computed in `Q`.

* `windingNumber_eq_traceDegree`: every such approximation gives the same integer.
* `exists_trace_approx`: approximations exist, with `Q` containing a given subspace.
* `windingNumber_eq_of_homotopy`: invariance under compact homotopies without zeros on the
  frontier.

Completeness of `E` is not needed. The source is M. A. Krasnosel'skiĭ and P. P. Zabreĭko,
*Geometrical methods of nonlinear analysis* (1984), Chapter 2; the winding number is the notion
used in Chapter 4 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (1996).
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti

namespace TopComb.LeraySchauder

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

/-- The Brouwer degree at zero of `q ↦ q - G q` on the trace of `Ω` on a finite-dimensional space
`F`, embedded in `E` by the linear isometry `j`. -/
def traceDegree (Ω : Set E) (j : F →ₗᵢ[ℝ] E) (G : E → F) : ℤ :=
  brouwerDegree (fun q : F => q - G (j q)) (j ⁻¹' Ω) 0

/-- The integer `d` is the degree `traceDegree Ω Q.subtypeₗᵢ G` for some finite-dimensional
subspace `Q` and some map `G : E → Q`, continuous on the closure of `Ω`, whose distance from
`x ↦ x - Φ x` is smaller than `‖Φ x‖` at every point of the frontier. -/
def IsTraceDegree (Φ : E → E) (Ω : Set E) (d : ℤ) : Prop :=
  ∃ (Q : Submodule ℝ E) (_ : FiniteDimensional ℝ Q) (G : E → Q),
    ContinuousOn G (closure Ω) ∧ (∀ x ∈ frontier Ω, ‖(G x : E) - (x - Φ x)‖ < ‖Φ x‖) ∧
      d = traceDegree Ω Q.subtypeₗᵢ G

open Classical in
/-- The **winding number** of the vector field `Φ` on the frontier of `Ω`: the degree of any
finite-dimensional approximation, in the sense of `IsTraceDegree`. If there is none the value is
zero. -/
def windingNumber (Φ : E → E) (Ω : Set E) : ℤ :=
  if h : ∃ d : ℤ, IsTraceDegree Φ Ω d then h.choose else 0

variable {Ω : Set E}

/-- The trace degree is invariant under homotopies without zeros on the frontier. -/
theorem traceDegree_eq_of_homotopy (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (j : F →ₗᵢ[ℝ] E)
    {K : ℝ × E → F} (hK : ContinuousOn K (Icc 0 1 ×ˢ closure Ω))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x ≠ j (K (t, x))) :
    traceDegree Ω j (fun x => K (0, x)) = traceDegree Ω j (fun x => K (1, x)) := by
  refine brouwerDegree_eq_of_homotopyOn (H := fun p : ℝ × F => p.2 - K (p.1, j p.2))
    (hΩ.preimage j.continuous) (isBounded_preimage_linearIsometry j hb) ?_ ?_
  · refine continuousOn_snd.sub (hK.comp (by fun_prop) fun p hp => ⟨hp.1, ?_⟩)
    exact j.continuous.closure_preimage_subset Ω hp.2
  · intro t ht q hq h
    exact h0 t ht (j q) (j.continuous.frontier_preimage_subset Ω hq)
      (congrArg j (sub_eq_zero.1 h))

/-- Enlarging the finite-dimensional space does not change the trace degree. -/
theorem traceDegree_comp (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (j : F' →ₗᵢ[ℝ] E)
    (ι : F →ₗᵢ[ℝ] F') {G : E → F} (hG : ContinuousOn G (closure Ω))
    (h0 : ∀ x ∈ frontier Ω, x ≠ j (ι (G x))) :
    traceDegree Ω j (fun x => ι (G x)) = traceDegree Ω (j.comp ι) G := by
  refine brouwerDegree_id_sub_linearIsometry ι (W := j ⁻¹' Ω) (g := fun q => G (j q))
    (hΩ.preimage j.continuous) (isBounded_preimage_linearIsometry j hb) ?_ ?_
  · exact hG.comp j.continuous.continuousOn fun q hq => j.continuous.closure_preimage_subset Ω hq
  · intro q hq h
    exact h0 (j q) (j.continuous.frontier_preimage_subset Ω hq) (congrArg j h)

private theorem fixed_ne_of_segment {x a b z : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : ‖a - (x - z)‖ < ‖z‖) (hb : ‖b - (x - z)‖ < ‖z‖) : x ≠ (1 - t) • a + t • b := by
  intro h
  have h1 : (1 - t) • (a - (x - z)) + t • (b - (x - z)) = z := by
    have h2 : (1 - t) • (a - (x - z)) + t • (b - (x - z)) = ((1 - t) • a + t • b) - x + z := by
      module
    rw [h2, ← h, sub_self, zero_add]
  have h2 : ‖z‖ ≤ (1 - t) * ‖a - (x - z)‖ + t * ‖b - (x - z)‖ := by
    calc ‖z‖ = ‖(1 - t) • (a - (x - z)) + t • (b - (x - z))‖ := by rw [h1]
      _ ≤ _ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
            Real.norm_of_nonneg (sub_nonneg.2 ht.2)])
  rcases ht.1.eq_or_lt with rfl | h3
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at h2; exact h2.not_gt ha
  · nlinarith [mul_lt_mul_of_pos_left hb h3, mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 ht.2)]

/-- **Independence of the approximation.** Two finite-dimensional approximations of a vector field
with errors smaller than its norm on the frontier have the same trace degree. -/
theorem traceDegree_eq_traceDegree (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {Φ : E → E}
    (j : F →ₗᵢ[ℝ] E) {G : E → F} (hG : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ frontier Ω, ‖j (G x) - (x - Φ x)‖ < ‖Φ x‖)
    (j' : F' →ₗᵢ[ℝ] E) {G' : E → F'} (hG' : ContinuousOn G' (closure Ω))
    (hd' : ∀ x ∈ frontier Ω, ‖j' (G' x) - (x - Φ x)‖ < ‖Φ x‖) :
    traceDegree Ω j G = traceDegree Ω j' G' := by
  let Q : Submodule ℝ E := LinearMap.range j.toLinearMap ⊔ LinearMap.range j'.toLinearMap
  have : FiniteDimensional ℝ Q := inferInstance
  let ι : F →ₗᵢ[ℝ] Q :=
    { toLinearMap := j.toLinearMap.codRestrict Q fun q =>
        (le_sup_left : LinearMap.range j.toLinearMap ≤ Q) ⟨q, rfl⟩
      norm_map' := fun q => j.norm_map q }
  let ι' : F' →ₗᵢ[ℝ] Q :=
    { toLinearMap := j'.toLinearMap.codRestrict Q fun q =>
        (le_sup_right : LinearMap.range j'.toLinearMap ≤ Q) ⟨q, rfl⟩
      norm_map' := fun q => j'.norm_map q }
  have hne (x : E) (hx : x ∈ frontier Ω) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      x ≠ (1 - t) • j (G x) + t • j' (G' x) := fixed_ne_of_segment ht (hd x hx) (hd' x hx)
  have h1 : traceDegree Ω Q.subtypeₗᵢ (fun x => ι (G x)) = traceDegree Ω j G :=
    traceDegree_comp hΩ hb Q.subtypeₗᵢ ι hG fun x hx => by
      have h := hne x hx 0 ⟨le_rfl, zero_le_one⟩
      rwa [sub_zero, one_smul, zero_smul, add_zero] at h
  have h2 : traceDegree Ω Q.subtypeₗᵢ (fun x => ι' (G' x)) = traceDegree Ω j' G' :=
    traceDegree_comp hΩ hb Q.subtypeₗᵢ ι' hG' fun x hx => by
      have h := hne x hx 1 ⟨zero_le_one, le_rfl⟩
      rwa [sub_self, one_smul, zero_smul, zero_add] at h
  rw [← h1, ← h2]
  have h3 := traceDegree_eq_of_homotopy hΩ hb Q.subtypeₗᵢ
    (K := fun p => (1 - p.1) • ι (G p.2) + p.1 • ι' (G' p.2)) ?_ fun t ht x hx => hne x hx t ht
  · simpa using h3
  · have hs : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ closure Ω) (closure Ω) := fun p hp => hp.2
    exact ((continuousOn_const.sub continuousOn_fst).smul (ι.continuous.comp_continuousOn
      (hG.comp continuousOn_snd hs))).add (continuousOn_fst.smul
        (ι'.continuous.comp_continuousOn (hG'.comp continuousOn_snd hs)))

/-- **Computation of the winding number.** Every finite-dimensional approximation whose distance on
the frontier is smaller than the norm of the field computes the winding number. -/
theorem windingNumber_eq_traceDegree (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {Φ : E → E}
    (j : F →ₗᵢ[ℝ] E) {G : E → F} (hG : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ frontier Ω, ‖j (G x) - (x - Φ x)‖ < ‖Φ x‖) :
    windingNumber Φ Ω = traceDegree Ω j G := by
  classical
  let Q : Submodule ℝ E := LinearMap.range j.toLinearMap
  let ι : F →ₗᵢ[ℝ] Q := { toLinearMap := j.toLinearMap.rangeRestrict, norm_map' := j.norm_map }
  have h : ∃ d : ℤ, IsTraceDegree Φ Ω d :=
    ⟨_, Q, inferInstance, fun x => ι (G x), ι.continuous.comp_continuousOn hG, hd, rfl⟩
  obtain ⟨Q', hQ', G', hG', hd', he⟩ := h.choose_spec
  rw [windingNumber, dite_eq_left h, he]
  exact traceDegree_eq_traceDegree hΩ hb Q'.subtypeₗᵢ hG' hd' j hG hd

omit [FiniteDimensional ℝ F] in
/-- **Existence of approximations.** A compact map on a closed set can be approximated uniformly
there by a continuous map on the whole space with values in a finite-dimensional subspace
containing a given one. -/
theorem exists_trace_approx {X : Type*} [TopologicalSpace X] [NormalSpace X] {s : Set X}
    (hs : IsClosed s) {A : X → E} (hA : IsCompactMapOn A s) (Q₀ : Submodule ℝ E)
    [FiniteDimensional ℝ Q₀] {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Submodule ℝ E) (_ : FiniteDimensional ℝ Q) (G : C(X, Q)), Q₀ ≤ Q ∧
      ∀ x ∈ s, ‖(G x : E) - A x‖ < ε := by
  obtain ⟨Q, hQ, G, hle, hG, hd⟩ := exists_finiteDimensional_approx hA Q₀ hε
  obtain ⟨G', hG'⟩ := exists_continuous_eqOn hs hG
  exact ⟨Q, hQ, G', hle, fun x hx => by rw [hG' hx]; exact hd x hx⟩

/-- The winding number depends only on the values of the field on the frontier. -/
theorem windingNumber_congr {Φ Ψ : E → E} (h : EqOn Φ Ψ (frontier Ω)) :
    windingNumber Φ Ω = windingNumber Ψ Ω := by
  have key (G : E → E) : (∀ x ∈ frontier Ω, ‖G x - (x - Φ x)‖ < ‖Φ x‖) ↔
      ∀ x ∈ frontier Ω, ‖G x - (x - Ψ x)‖ < ‖Ψ x‖ :=
    forall₂_congr fun x hx => by rw [h hx]
  have h1 : IsTraceDegree Φ Ω = IsTraceDegree Ψ Ω := by
    funext d
    simp only [IsTraceDegree, key]
  rw [windingNumber, windingNumber, h1]

/-- **Homotopy invariance.** Let `Φ (t, ·) = 1 - A (t, ·)`, `0 ≤ t ≤ 1`, with `A` compact on the
product of the unit interval and the frontier of `Ω`. If no `Φ (t, ·)` has a zero on the frontier,
the winding numbers of `Φ (0, ·)` and `Φ (1, ·)` agree. -/
theorem windingNumber_eq_of_homotopy (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {Φ : ℝ × E → E} (hΦ : IsCompactMapOn (fun p => p.2 - Φ p) (Icc 0 1 ×ˢ frontier Ω))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, Φ (t, x) ≠ 0) :
    windingNumber (fun x => Φ (0, x)) Ω = windingNumber (fun x => Φ (1, x)) Ω := by
  obtain ⟨m, hm, hle⟩ := exists_pos_forall_le_norm_sub (A := fun p : ℝ × E => p.2 - Φ p)
    isCompact_Icc isClosed_frontier hΦ fun t ht x hx h =>
      h0 t ht x hx (by simpa using sub_eq_zero.2 h)
  simp only [sub_sub_cancel] at hle
  obtain ⟨Q, hQ, G, -, hd⟩ := exists_trace_approx (isClosed_Icc.prod isClosed_frontier) hΦ ⊥ hm
  have hlt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier Ω) :
      ‖(G (t, x) : E) - (x - Φ (t, x))‖ < ‖Φ (t, x)‖ :=
    (hd (t, x) ⟨ht, hx⟩).trans_le (hle t ht x hx)
  have hc (t : ℝ) : ContinuousOn (fun x => G (t, x)) (closure Ω) := by fun_prop
  rw [windingNumber_eq_traceDegree hΩ hb Q.subtypeₗᵢ (hc 0) (hlt 0 ⟨le_rfl, zero_le_one⟩),
    windingNumber_eq_traceDegree hΩ hb Q.subtypeₗᵢ (hc 1) (hlt 1 ⟨zero_le_one, le_rfl⟩)]
  refine traceDegree_eq_of_homotopy hΩ hb Q.subtypeₗᵢ G.continuous.continuousOn
    fun t ht x hx h => ?_
  have h1 := hlt t ht x hx
  rw [show (G (t, x) : E) = x from h.symm, sub_sub_cancel] at h1
  exact lt_irrefl _ h1

/-- **Linear homotopy.** If the segment between `Φ x` and `Ψ x` avoids zero at every point of the
frontier, the compact fields `Φ` and `Ψ` have the same winding number. -/
theorem windingNumber_eq_of_segment (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {Φ Ψ : E → E}
    (hΦ : IsCompactField Φ (frontier Ω)) (hΨ : IsCompactField Ψ (frontier Ω))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, (1 - t) • Φ x + t • Ψ x ≠ 0) :
    windingNumber Φ Ω = windingNumber Ψ Ω := by
  have hs : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ frontier Ω) (frontier Ω) := fun p hp => hp.2
  have ht : IsCompactMapOn (Prod.fst : ℝ × E → ℝ) (Icc (0 : ℝ) 1 ×ˢ frontier Ω) :=
    ⟨continuousOn_fst, _, isCompact_Icc, fun p hp => hp.1⟩
  have h := windingNumber_eq_of_homotopy hΩ hb
    (Φ := fun p : ℝ × E => (1 - p.1) • Φ p.2 + p.1 • Ψ p.2) ?_ h0
  · simpa using h
  · refine (((IsCompactMapOn.const (1 : ℝ)).sub ht).smul
      (IsCompactMapOn.comp hΦ continuousOn_snd hs) |>.add
      (ht.smul (IsCompactMapOn.comp hΨ continuousOn_snd hs))).congr fun p _ => ?_
    simp only
    module

/-- **Rouché's theorem.** A compact perturbation smaller than the norm of the field on the
frontier does not change the winding number. -/
theorem windingNumber_eq_of_norm_sub_lt (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {Φ Ψ : E → E}
    (hΦ : IsCompactField Φ (frontier Ω)) (hΨ : IsCompactField Ψ (frontier Ω))
    (hlt : ∀ x ∈ frontier Ω, ‖Ψ x - Φ x‖ < ‖Φ x‖) :
    windingNumber Φ Ω = windingNumber Ψ Ω := by
  refine windingNumber_eq_of_segment hΩ hb hΦ hΨ fun t ht x hx h => ?_
  have h1 : Φ x = -(t • (Ψ x - Φ x)) := by
    rw [← sub_eq_zero, ← h]; module
  have h2 : ‖Φ x‖ ≤ ‖Ψ x - Φ x‖ := by
    conv_lhs => rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact h2.not_gt (hlt x hx)

end TopComb.LeraySchauder
