module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import TopComb.Manifold.StrongWhitney.DimLE

@[expose] public section

/-!
# Parameter counts for affine perturbations

Let `h : N → R` and `a : N → V` be maps to finite-dimensional real vector spaces. The perturbation
of `h` with the parameter `p = (A, c)`, `A : V → R` linear, `c ∈ R`, is
`h_p(x) = h(x) + A(a(x)) + c` (`TopComb.FramedSurgery.perturb`). Let `ρ : R → F` be a map with
surjective derivative on an open set. For `N` open in a vector space `Q` of dimension `i` and
`dim F = m`, this file bounds the dimension of

* the triples `(u, v, p)` with `ρ(h_p(u)) = ρ(h_p(v))` and `a(u) ≠ a(v)`:
  `2 i + dim p - m` (`TopComb.FramedSurgery.smoothDimLE_double`);
* the triples `(u, ξ, p)` with `ξ ≠ 0` and `d(ρ ∘ h_p)(u) ξ = 0`, where `a` is an immersion:
  `2 i + dim p - m` (`TopComb.FramedSurgery.smoothDimLE_critical`);
* the pairs `(u, p)` with `ρ(h_p(u))` a given point: `i + dim p - m`
  (`TopComb.FramedSurgery.smoothDimLE_point`).
-/

noncomputable section

open Set Function Module Topology TopComb.StrongWhitney

open scoped ContDiff

namespace TopComb.FramedSurgery

variable {Q V R F H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Affine perturbations**: `h_p(x) = h(x) + A(a(x)) + c` for `p = (A, c)`. -/
def perturb {N V R : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R]
    [NormedSpace ℝ R] (h : N → R) (a : N → V) (p : (V →L[ℝ] R) × R) (x : N) : R :=
  h x + p.1 (a x) + p.2

/-- **Level sets with parameters.** If `Φ : Q × H → F` is `C¹` on the open set `T` and, at the
zeros of `Φ`, every vector of `F` is the derivative of `Φ` along a line in the direction of `H`,
then the zeros of `Φ` in `T` have dimension at most `dim Q + dim H - dim F`. -/
theorem smoothDimLE_of_lines {T : Set (Q × H)} (hT : IsOpen T) {Φ : Q × H → F}
    (hΦ : ContDiffOn ℝ 1 Φ T)
    (hl : ∀ z ∈ T, Φ z = 0 → ∀ w, ∃ p, HasDerivAt (fun t : ℝ ↦ Φ (z.1, z.2 + t • p)) w 0) :
    SmoothDimLE {z ∈ T | Φ z = 0} (finrank ℝ Q + finrank ℝ H - finrank ℝ F) := by
  have h := smoothDimLE_levelSet hT hΦ (c := 0) fun z hz h0 w ↦ ?_
  · rwa [finrank_prod] at h
  obtain ⟨p, hp⟩ := hl z hz h0 w
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) (z.1, z.2 + (0 : ℝ) • p) := by
    rw [zero_smul, add_zero]
    exact ((hΦ.contDiffAt (hT.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ (z.1, z.2 + t • p)) ((0 : Q), p) 0 := by
    have h3 : HasDerivAt (fun t : ℝ ↦ z.2 + t • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add z.2
    exact (hasDerivAt_const (0 : ℝ) z.1).prodMk h3
  exact ⟨(0, p), (h1.comp_hasDerivAt (0 : ℝ) h2).unique hp⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] in
theorem exists_clm_apply_eq {v : V} (hv : v ≠ 0) (w : R) : ∃ B : V →L[ℝ] R, B v = w := by
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  exact ⟨f.smulRight w, by rw [ContinuousLinearMap.smulRight_apply, hf, one_smul]⟩


omit [FiniteDimensional ℝ Q] [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] in
theorem contDiffOn_perturb {Q' : Type} [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {n : WithTop ℕ∞}
    {U : Set Q} {h : Q → R} {a : Q → V} (hh : ContDiffOn ℝ n h U) (ha : ContDiffOn ℝ n a U)
    {g : Q' → Q} (hg : ContDiff ℝ n g) :
    ContDiffOn ℝ n (fun z : Q' × ((V →L[ℝ] R) × R) ↦ perturb h a z.2 (g z.1))
      {z | g z.1 ∈ U} := by
  have h1 : ContDiffOn ℝ n (fun z : Q' × ((V →L[ℝ] R) × R) ↦ g z.1) {z | g z.1 ∈ U} :=
    (hg.comp contDiff_fst).contDiffOn
  exact ((hh.comp h1 fun _ hz ↦ hz).add (contDiff_snd.fst.contDiffOn.clm_apply
    (ha.comp h1 fun _ hz ↦ hz))).add contDiff_snd.snd.contDiffOn

omit [FiniteDimensional ℝ Q] [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] in
theorem perturb_add_smul {N : Type} (h : N → R) (a : N → V) (p q : (V →L[ℝ] R) × R) (t : ℝ)
    (x : N) : perturb h a (p + t • q) x = perturb h a p x + t • (q.1 (a x) + q.2) := by
  change h x + (p.1 (a x) + t • q.1 (a x)) + (p.2 + t • q.2) = h x + p.1 (a x) + p.2 + _
  rw [smul_add]
  abel

variable {ρ : R → F} {O : Set R}

omit [FiniteDimensional ℝ R] [FiniteDimensional ℝ F] in
theorem hasDerivAt_comp_line (hO : IsOpen O) (hρ : ContDiffOn ℝ 1 ρ O) {z : R} (hz : z ∈ O)
    (w : R) : HasDerivAt (fun t : ℝ ↦ ρ (z + t • w)) (fderiv ℝ ρ z w) 0 := by
  have h1 : HasFDerivAt ρ (fderiv ℝ ρ z) (z + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((hρ.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  exact h1.comp_hasDerivAt (0 : ℝ) h2

/-- **Double points.** -/
theorem smoothDimLE_double {U₁ U₂ : Set Q} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {h₁ h₂ : Q → R}
    {a₁ a₂ : Q → V} (hh₁ : ContDiffOn ℝ 1 h₁ U₁) (hh₂ : ContDiffOn ℝ 1 h₂ U₂)
    (ha₁ : ContDiffOn ℝ 1 a₁ U₁) (ha₂ : ContDiffOn ℝ 1 a₂ U₂) (hO : IsOpen O)
    (hρ : ContDiffOn ℝ 1 ρ O) (hs : ∀ z ∈ O, Surjective (fderiv ℝ ρ z)) :
    SmoothDimLE {z : (Q × Q) × ((V →L[ℝ] R) × R) | ((z.1.1 ∈ U₁ ∧ z.1.2 ∈ U₂) ∧
        perturb h₁ a₁ z.2 z.1.1 ∈ O ∧ perturb h₂ a₂ z.2 z.1.2 ∈ O ∧ a₁ z.1.1 ≠ a₂ z.1.2) ∧
        ρ (perturb h₁ a₁ z.2 z.1.1) = ρ (perturb h₂ a₂ z.2 z.1.2)}
      (finrank ℝ Q + finrank ℝ Q + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ F) := by
  let T₀ : Set ((Q × Q) × ((V →L[ℝ] R) × R)) := {z | z.1.1 ∈ U₁ ∧ z.1.2 ∈ U₂}
  have hT₀ : IsOpen T₀ := (hU₁.preimage (by fun_prop)).inter (hU₂.preimage (by fun_prop))
  have c₁ := (contDiffOn_perturb hh₁ ha₁ (contDiff_fst (𝕜 := ℝ) (E := Q) (F := Q))).mono
    (fun _ hz ↦ hz.1 : T₀ ⊆ _)
  have c₂ := (contDiffOn_perturb hh₂ ha₂ (contDiff_snd (𝕜 := ℝ) (E := Q) (F := Q))).mono
    (fun _ hz ↦ hz.2 : T₀ ⊆ _)
  have ca : ContinuousOn (fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦ a₁ z.1.1 - a₂ z.1.2) T₀ :=
    (ha₁.continuousOn.comp (by fun_prop) fun z (hz : z ∈ T₀) ↦ hz.1).sub
      (ha₂.continuousOn.comp (by fun_prop) fun z (hz : z ∈ T₀) ↦ hz.2)
  let T : Set ((Q × Q) × ((V →L[ℝ] R) × R)) := {z | (z.1.1 ∈ U₁ ∧ z.1.2 ∈ U₂) ∧
        perturb h₁ a₁ z.2 z.1.1 ∈ O ∧ perturb h₂ a₂ z.2 z.1.2 ∈ O ∧ a₁ z.1.1 ≠ a₂ z.1.2}
  have hT : IsOpen T := by
    convert ((c₁.continuousOn.isOpen_inter_preimage hT₀ hO).inter
      (c₂.continuousOn.isOpen_inter_preimage hT₀ hO)).inter
      (ca.isOpen_inter_preimage hT₀ (isOpen_compl_singleton (x := (0 : V)))) using 1
    ext z
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨⟨h0, h1⟩, h0, h2⟩, h0, sub_ne_zero.2 h3⟩,
      fun ⟨⟨⟨h0, h1⟩, _, h2⟩, _, h3⟩ ↦ ⟨h0, h1, h2, sub_ne_zero.1 h3⟩⟩
  have hΦ : ContDiffOn ℝ 1 (fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦
      ρ (perturb h₁ a₁ z.2 z.1.1) - ρ (perturb h₂ a₂ z.2 z.1.2)) T :=
    (hρ.comp (c₁.mono fun z (hz : z ∈ T) ↦ hz.1) fun z (hz : z ∈ T) ↦ hz.2.1).sub
      (hρ.comp (c₂.mono fun z (hz : z ∈ T) ↦ hz.1) fun z (hz : z ∈ T) ↦ hz.2.2.1)
  have key := smoothDimLE_of_lines hT hΦ fun z hz _ w ↦ ?_
  · rw [finrank_prod] at key
    exact key.mono fun z hz ↦ ⟨hz.1, sub_eq_zero.2 hz.2⟩
  obtain ⟨w', hw'⟩ := hs _ hz.2.1 w
  obtain ⟨B, hB⟩ := exists_clm_apply_eq (sub_ne_zero.2 hz.2.2.2) w'
  refine ⟨(B, -B (a₂ z.1.2)), ?_⟩
  have e₁ : B (a₁ z.1.1) + -B (a₂ z.1.2) = w' := by rw [← hB, map_sub, sub_eq_add_neg]
  have h1 := hasDerivAt_comp_line hO hρ hz.2.1 w'
  rw [hw'] at h1
  refine (h1.sub_const (ρ (perturb h₂ a₂ z.2 z.1.2))).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  change ρ (perturb h₁ a₁ (z.2 + _) z.1.1) - ρ (perturb h₂ a₂ (z.2 + _) z.1.2) = _
  rw [perturb_add_smul, perturb_add_smul]
  change ρ (_ + t • (B (a₁ z.1.1) + -B (a₂ z.1.2))) - ρ (_ + t • (B _ + -B _)) = _
  rw [e₁, add_neg_cancel, smul_zero, add_zero]

/-- **Critical points.** -/
theorem smoothDimLE_critical {U : Set Q} (hU : IsOpen U) {h : Q → R} {a : Q → V}
    (hh : ContDiffOn ℝ 2 h U) (ha : ContDiffOn ℝ 2 a U)
    (ha' : ∀ u ∈ U, Injective (fderiv ℝ a u)) (hO : IsOpen O) (hρ : ContDiffOn ℝ 2 ρ O)
    (hs : ∀ z ∈ O, Surjective (fderiv ℝ ρ z)) :
    SmoothDimLE {z : (Q × Q) × ((V →L[ℝ] R) × R) | (z.1.1 ∈ U ∧
        perturb h a z.2 z.1.1 ∈ O ∧ z.1.2 ≠ 0) ∧ fderiv ℝ ρ (perturb h a z.2 z.1.1)
          (perturb (fun ξ ↦ fderiv ℝ h z.1.1 ξ) (fun ξ ↦ fderiv ℝ a z.1.1 ξ) (z.2.1, 0) z.1.2)
            = 0}
      (finrank ℝ Q + finrank ℝ Q + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ F) := by
  let T₀ : Set ((Q × Q) × ((V →L[ℝ] R) × R)) := {z | z.1.1 ∈ U}
  have hT₀ : IsOpen T₀ := hU.preimage (by fun_prop)
  have hf : ContDiff ℝ 2 fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦ z.1.1 := contDiff_fst.fst
  have c₁ : ContDiffOn ℝ 1 (fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦ perturb h a z.2 z.1.1) T₀ :=
    contDiffOn_perturb (hh.of_le one_le_two) (ha.of_le one_le_two)
      (contDiff_fst (𝕜 := ℝ) (E := Q) (F := Q))
  let T : Set ((Q × Q) × ((V →L[ℝ] R) × R)) :=
    {z | z.1.1 ∈ U ∧ perturb h a z.2 z.1.1 ∈ O ∧ z.1.2 ≠ 0}
  have hT : IsOpen T := by
    convert (c₁.continuousOn.isOpen_inter_preimage hT₀ hO).inter
      (isOpen_ne.preimage (by fun_prop : Continuous
        fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦ z.1.2)) using 1
    ext z
    exact and_assoc.symm
  have d₁ : ContDiffOn ℝ 1 (fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦ fderiv ℝ h z.1.1 z.1.2) T :=
    ((hh.fderiv_of_isOpen hU (m := 1) le_rfl).comp (hf.of_le one_le_two).contDiffOn
      fun z (hz : z ∈ T) ↦ hz.1).clm_apply contDiff_fst.snd.contDiffOn
  have d₂ : ContDiffOn ℝ 1 (fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦ fderiv ℝ a z.1.1 z.1.2) T :=
    ((ha.fderiv_of_isOpen hU (m := 1) le_rfl).comp (hf.of_le one_le_two).contDiffOn
      fun z (hz : z ∈ T) ↦ hz.1).clm_apply contDiff_fst.snd.contDiffOn
  have hΦ : ContDiffOn ℝ 1 (fun z : (Q × Q) × ((V →L[ℝ] R) × R) ↦
      fderiv ℝ ρ (perturb h a z.2 z.1.1) (perturb (fun ξ ↦ fderiv ℝ h z.1.1 ξ)
        (fun ξ ↦ fderiv ℝ a z.1.1 ξ) (z.2.1, 0) z.1.2)) T :=
    ((hρ.fderiv_of_isOpen hO (m := 1) le_rfl).comp (c₁.mono fun z (hz : z ∈ T) ↦ hz.1)
      fun z (hz : z ∈ T) ↦ hz.2.1).clm_apply
        ((d₁.add (contDiff_snd.fst.contDiffOn.clm_apply d₂)).add contDiffOn_const)
  have key := smoothDimLE_of_lines hT hΦ fun z hz _ w ↦ ?_
  · rwa [finrank_prod] at key
  obtain ⟨w', hw'⟩ := hs _ hz.2.1 w
  obtain ⟨B, hB⟩ := exists_clm_apply_eq (v := fderiv ℝ a z.1.1 z.1.2)
    (fun h0 ↦ hz.2.2 (ha' _ hz.1 (h0.trans (map_zero _).symm))) w'
  refine ⟨(B, -B (a z.1.1)), ?_⟩
  have h1 : ∀ c : F, HasDerivAt (fun t : ℝ ↦ c + t • w) w 0 := fun c ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add c
  refine (h1 (fderiv ℝ ρ (perturb h a z.2 z.1.1) (perturb (fun ξ ↦ fderiv ℝ h z.1.1 ξ)
    (fun ξ ↦ fderiv ℝ a z.1.1 ξ) (z.2.1, 0) z.1.2))).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)
  have h2 : perturb h a (z.2 + t • (B, -B (a z.1.1))) z.1.1 = perturb h a z.2 z.1.1 := by
    rw [perturb_add_smul]
    change _ + t • (B _ + -B _) = _
    rw [add_neg_cancel, smul_zero, add_zero]
  have h3 := perturb_add_smul (fun ξ ↦ fderiv ℝ h z.1.1 ξ) (fun ξ ↦ fderiv ℝ a z.1.1 ξ)
    (z.2.1, 0) (B, 0) t z.1.2
  have h4 : ((z.2.1, 0) + t • (B, 0) : (V →L[ℝ] R) × R) = (z.2.1 + t • B, 0) :=
    Prod.ext rfl (by simp)
  rw [h4] at h3
  change fderiv ℝ ρ (perturb h a (z.2 + t • (B, -B (a z.1.1))) z.1.1)
    (perturb _ _ (z.2.1 + t • B, 0) z.1.2) = _
  rw [h2, h3, map_add, map_smul]
  change _ + t • fderiv ℝ ρ _ (B _ + 0) = _
  rw [add_zero, hB, hw']

/-- **Hitting a point.** -/
theorem smoothDimLE_point {U : Set Q} (hU : IsOpen U) {h : Q → R} {a : Q → V}
    (hh : ContDiffOn ℝ 1 h U) (ha : ContDiffOn ℝ 1 a U) (hO : IsOpen O)
    (hρ : ContDiffOn ℝ 1 ρ O) (hs : ∀ z ∈ O, Surjective (fderiv ℝ ρ z)) (c : F) :
    SmoothDimLE {z : Q × ((V →L[ℝ] R) × R) | (z.1 ∈ U ∧ perturb h a z.2 z.1 ∈ O) ∧
        ρ (perturb h a z.2 z.1) = c}
      (finrank ℝ Q + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ F) := by
  let T₀ : Set (Q × ((V →L[ℝ] R) × R)) := {z | z.1 ∈ U}
  have c₁ : ContDiffOn ℝ 1 (fun z : Q × ((V →L[ℝ] R) × R) ↦ perturb h a z.2 z.1) T₀ :=
    contDiffOn_perturb hh ha (g := id) contDiff_id
  let T : Set (Q × ((V →L[ℝ] R) × R)) := {z | z.1 ∈ U ∧ perturb h a z.2 z.1 ∈ O}
  have hT : IsOpen T :=
    c₁.continuousOn.isOpen_inter_preimage (hU.preimage continuous_fst) hO
  have hΦ : ContDiffOn ℝ 1 (fun z : Q × ((V →L[ℝ] R) × R) ↦ ρ (perturb h a z.2 z.1) - c)
      T :=
    (hρ.comp (c₁.mono fun z (hz : z ∈ T) ↦ hz.1) fun z (hz : z ∈ T) ↦ hz.2).sub contDiffOn_const
  refine (smoothDimLE_of_lines hT hΦ fun z hz _ w ↦ ?_).mono
    fun z hz ↦ ⟨hz.1, sub_eq_zero.2 hz.2⟩
  obtain ⟨w', hw'⟩ := hs _ hz.2 w
  refine ⟨(0, w'), ?_⟩
  have h1 := hasDerivAt_comp_line hO hρ hz.2 w'
  rw [hw'] at h1
  refine (h1.sub_const c).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  change ρ (perturb h a (z.2 + _) z.1) - c = _
  rw [perturb_add_smul]
  change ρ (_ + t • (0 + w')) - c = _
  rw [zero_add]

end TopComb.FramedSurgery
