module

public import TopComb.LeraySchauder.RelatedFields
import TopComb.Index.OrbitDegree.NormalModelExists
import TopComb.LeraySchauder.OrbitTypeZeros
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Winding numbers of equivariant fields with many fixed vectors in the source

Let a group `G` of prime order `p` act by linear isometries on the Euclidean spaces `V` and `W` of
the same dimension and on an inner product space `E` of arbitrary dimension, and let
`dim V^G > dim W^G`. The winding number of an equivariant field from `V × E` to `W × E` is divisible
by `p`.

* `TopComb.LeraySchauder.RelatedFields.of_near`: fields that are near each other on the frontier are
  related;
* `TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_of_finrank_gt`: the divisibility.

The field is compared with the sum of a field on the fixed vectors and a map `c` of the orthogonal
complements of `V^G` and `W^G`. The dimension of the complement in `V` is smaller than that in `W`.
For this reason a small change of `c` has no zeros, and the winding number of the sum is zero.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

namespace RelatedFields

variable {G V W E : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)}
  {Ω N : Set (V × E)} {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')

include h

/-- The norm of the field is bounded from below on the frontier. -/
theorem exists_pos_le_norm [FiniteDimensional ℝ V] :
    ∃ m > 0, ∀ p ∈ frontier Ω, m ≤ ‖((A p).1, p.2 - (A p).2)‖ := by
  have := FiniteDimensional.proper ℝ V
  obtain ⟨m, hm, h1⟩ := exists_pos_forall_le_norm_field (S := {(0 : ℝ)} ×ˢ frontier Ω)
    (isClosed_singleton.prod isClosed_frontier)
    (Bornology.isBounded_singleton.prod (h.isBounded.closure.subset frontier_subset_closure))
    (A := fun q => A q.2)
    ((h.compact.mono frontier_subset_closure).comp continuousOn_snd fun q hq => hq.2)
    fun q hq => h.ne_zero q.2 hq.2
  exact ⟨m, hm, fun p hp => h1 (0, p) ⟨rfl, hp⟩⟩

/-- **Fields that are near each other are related.** If the compact maps `A` and `B` differ on
`N ∩ ∂Ω` by less than the norm of the field of `A`, the segment between them is a homotopy. -/
theorem of_near {N' : Set (V × E)} (hN : IsClosed N')
    (hNi : ∀ g, ∀ p ∈ N', (τ g p.1, σ g p.2) ∈ N') {B : V × E → W × E}
    (hB : IsCompactMapOn B (closure Ω))
    (hBe : ∀ g, ∀ p ∈ closure Ω, B (τ g p.1, σ g p.2) = (ρ g (B p).1, σ g (B p).2))
    (hB0 : ∀ p ∈ frontier Ω, ((B p).1, p.2 - (B p).2) ≠ 0) {m : ℝ}
    (hm : ∀ p ∈ frontier Ω, m ≤ ‖((A p).1, p.2 - (A p).2)‖)
    (hd : ∀ p ∈ N' ∩ frontier Ω, ‖B p - A p‖ < m) : RelatedFields τ ρ σ Ω N' A B := by
  have hs : MapsTo (Prod.snd : ℝ × (V × E) → V × E) (Icc (0 : ℝ) 1 ×ˢ (N' ∩ frontier Ω))
      (closure Ω) := fun q hq => frontier_subset_closure hq.2.2
  have hA' := h.compact.comp continuousOn_snd hs
  have hB' := hB.comp continuousOn_snd hs
  have ht : IsCompactMapOn (Prod.fst : ℝ × (V × E) → ℝ) (Icc (0 : ℝ) 1 ×ˢ (N' ∩ frontier Ω)) :=
    ⟨continuousOn_fst, _, isCompact_Icc, fun q hq => hq.1⟩
  refine ⟨h.isOpen, h.isBounded, h.smul_mem, hN, hNi, h.compact, hB, h.equivariant, hBe, h.ne_zero,
    hB0, fun q => A q.2 + q.1 • (B q.2 - A q.2), hA'.add (ht.smul (hB'.sub hA')), ?_, ?_, ?_, ?_⟩
  · intro g t _ p hp
    have hp' := frontier_subset_closure hp.2
    simp only [h.equivariant g p hp', hBe g p hp']
    refine Prod.ext ?_ ?_ <;> simp
  · intro t ht p hp h0
    have h1 : ((A p).1, p.2 - (A p).2) = t • (-(B p - A p).1, (B p - A p).2) := by
      refine Prod.ext ?_ ?_
      · have := congrArg Prod.fst h0
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at this
        simp only [Prod.smul_fst, smul_neg]
        exact eq_neg_of_add_eq_zero_left this
      · have := congrArg Prod.snd h0
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at this
        simp only [Prod.smul_snd]
        rw [← sub_eq_zero, ← this]
        abel
    have h2 : ‖((A p).1, p.2 - (A p).2)‖ ≤ ‖B p - A p‖ := by
      rw [h1, norm_smul, Real.norm_of_nonneg ht.1, Prod.norm_def, norm_neg, ← Prod.norm_def]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact ((hm p hp.2).trans h2).not_gt (hd p hp)
  · intro p _
    simp
  · intro p _
    simp

end RelatedFields

section Finite

/-- A continuous map from a closed set to a finite-dimensional space with bounded image has a
bounded continuous extension. -/
private theorem exists_bounded_extension {X F : Type*} [TopologicalSpace X] [NormalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {s : Set X} (hs : IsClosed s)
    {f : X → F} (hf : ContinuousOn f s) {R : ℝ} (hR : ∀ x ∈ s, ‖f x‖ ≤ R) :
    ∃ g : C(X, F), EqOn g f s ∧ ∀ x, ‖g x‖ ≤ max R 1 := by
  obtain ⟨g, hg⟩ := exists_continuous_eqOn hs hf
  set M := max R 1 with hM
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  have hpos (x : X) : 0 < max M ‖g x‖ := lt_max_of_lt_left hM0
  refine ⟨⟨fun x => (M / max M ‖g x‖) • g x, ?_⟩, fun x hx => ?_, fun x => ?_⟩
  · exact (continuous_const.div (by fun_prop) fun x => (hpos x).ne').smul g.continuous
  · have h1 : ‖g x‖ ≤ M := by
      rw [hg hx]
      exact (hR x hx).trans (le_max_left _ _)
    change (M / max M ‖g x‖) • g x = f x
    rw [max_eq_left h1, div_self hM0.ne', one_smul, hg hx]
  · change ‖(M / max M ‖g x‖) • g x‖ ≤ M
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM0.le (hpos x).le), div_mul_eq_mul_div,
      div_le_iff₀ (hpos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM0.le

private theorem isCompactMapOn_of_norm_le {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {s : Set X} {f : X → F}
    (hf : Continuous f) {R : ℝ} (hR : ∀ x, ‖f x‖ ≤ R) : IsCompactMapOn f s :=
  have := FiniteDimensional.proper ℝ F
  ⟨hf.continuousOn, closedBall 0 R, isCompact_closedBall _ _, fun x _ =>
    mem_closedBall_zero_iff.2 (hR x)⟩

private theorem exists_norm_le_of_isCompactMapOn {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] {s : Set X} {f : X → F} (hf : IsCompactMapOn f s) :
    ∃ R : ℝ, ∀ x ∈ s, ‖f x‖ ≤ R := by
  obtain ⟨M, hM, hfM⟩ := hf.2
  obtain ⟨R, hR⟩ := hM.isBounded.exists_norm_le
  exact ⟨R, fun x hx => hR _ (hfM hx)⟩

variable {G E : Type*} {V W : Type} [Group G] [Finite G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)}

variable (σ) in
/-- The average over the finite group `G`. -/
private def groupMean (y : E) : E := (Nat.card G : ℝ)⁻¹ • ∑ᶠ g, σ g y

omit [Finite G] in
private theorem groupMean_smul (g : G) (y : E) : groupMean σ (σ g y) = groupMean σ y := by
  rw [groupMean, groupMean]
  congr 1
  refine finsum_eq_of_bijective _ (Group.mulRight_bijective g) fun a => ?_
  rw [map_mul]
  rfl

private theorem groupMean_mem (y : E) : groupMean σ y ∈ fixedVec σ (⊤ : Subgroup G) := by
  intro g _
  rw [groupMean, map_smul]
  congr 1
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, map_sum]
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ fun a => ?_
  rw [map_mul]
  rfl

private theorem groupMean_of_mem {y : E} (hy : y ∈ fixedVec σ (⊤ : Subgroup G)) :
    groupMean σ y = y := by
  have := Fintype.ofFinite G
  rw [groupMean, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun g _ =>
    hy g (Subgroup.mem_top g), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'),
    one_smul]

private theorem continuous_groupMean : Continuous (groupMean σ) := by
  have := Fintype.ofFinite G
  have h1 : groupMean σ = fun y => (Nat.card G : ℝ)⁻¹ • ∑ g, σ g y :=
    funext fun y => by rw [groupMean, finsum_eq_sum_of_fintype]
  rw [h1]
  fun_prop

/-- The component in the orthogonal complement of the fixed vectors. -/
private def normalPart (v : V) : (fixedVec τ (⊤ : Subgroup G))ᗮ :=
  ⟨v - (fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto v,
    (fixedVec τ (⊤ : Subgroup G)).sub_starProjection_mem_orthogonal v⟩

omit [Finite G] in
private theorem continuous_normalPart : Continuous (normalPart (τ := τ)) :=
  Continuous.subtype_mk (continuous_id.sub (continuous_subtype_val.comp
    (fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto.continuous)) _

omit [Finite G] in
private theorem proj_smul (g : G) (v : V) :
    (fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto (τ g v) =
      (fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto v :=
  Subtype.ext (starProjection_rep (ρ := τ) (Subgroup.mem_top g) v)

omit [Finite G] in
private theorem normalPart_smul (g : G) (v : V) :
    normalPart (τ := τ) (τ g v) = restrictOrthogonal τ g (normalPart v) := Subtype.ext (by
  change τ g v - ((fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto (τ g v) : V) =
    τ g (v - (fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto v)
  rw [proj_smul, map_sub, ((fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto v).2 g
    (Subgroup.mem_top g)])

omit [Finite G] [FiniteDimensional ℝ W] in
private theorem eq_zero_of_add_eq_zero (a : fixedVec ρ (⊤ : Subgroup G))
    (b : (fixedVec ρ (⊤ : Subgroup G))ᗮ) (hab : (a : W) + b = 0) : a = 0 ∧ b = 0 := by
  have h1 : (a : W) = -b := eq_neg_of_add_eq_zero_left hab
  have h2 : (a : W) = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ a.2
    (h1 ▸ Submodule.neg_mem _ b.2)
  refine ⟨Subtype.ext h2, Subtype.ext ?_⟩
  rw [h2, zero_add] at hab
  exact hab

/-- **More fixed vectors in the source than in the target.** Let `G` be a finite group without
subgroups other than the trivial group and `G`, and let `p` divide its order. If
`dim V^G > dim W^G`, the winding number of each equivariant field from `V × E` to `W × E` is
divisible by `p`, where `V` and `W` are identified by a linear isomorphism. -/
theorem RelatedFields.dvd_windingNumber_of_finrank_gt {Ω N : Set (V × E)} {A A' : V × E → W × E}
    (h : RelatedFields τ ρ σ Ω N A A') (hG : ∀ K : Subgroup G, K = ⊥ ∨ K = ⊤) {p : ℕ}
    (hp : p ∣ Nat.card G) (hd : finrank ℝ (fixedVec ρ (⊤ : Subgroup G)) <
      finrank ℝ (fixedVec τ (⊤ : Subgroup G))) (S : V ≃L[ℝ] W) :
    (p : ℤ) ∣ windingNumber (fun q => (S.symm (A q).1, q.2 - (A q).2)) Ω := by
  classical
  have hVW : finrank ℝ (fixedVec τ (⊥ : Subgroup G)) = finrank ℝ (fixedVec ρ (⊥ : Subgroup G)) :=
    (botEquiv τ ρ S).toLinearEquiv.finrank_eq
  -- the map of the orthogonal complements
  have e1 := finrank_fixedVec_restrictOrthogonal τ
  have e2 := finrank_fixedVec_restrictOrthogonal ρ
  have : Finite (⊤ : Subgroup G) := inferInstance
  obtain ⟨D⟩ := exists_isotropyModel (restrictOrthogonal τ) (restrictOrthogonal ρ) ⊤
    (by have := e1 ⊤; have := e2 ⊤; omega) fun t => by
      have h1 := e1 (⊤ ⊓ isotropyGroup (restrictOrthogonal τ) t)
      have h2 := e2 (⊤ ⊓ isotropyGroup (restrictOrthogonal τ) t)
      have h3 := e1 ⊤
      rcases hG (⊤ ⊓ isotropyGroup (restrictOrthogonal τ) t) with h4 | h4 <;> rw [h4] at h1 h2 ⊢ <;>
        omega
  have hdim : finrank ℝ (fixedVec τ (⊤ : Subgroup G))ᗮ <
      finrank ℝ (fixedVec ρ (⊤ : Subgroup G))ᗮ := by
    have h1 := (fixedVec τ (⊤ : Subgroup G)).finrank_add_finrank_orthogonal
    have h2 := (fixedVec ρ (⊤ : Subgroup G)).finrank_add_finrank_orthogonal
    have h3 := S.toLinearEquiv.finrank_eq
    omega
  -- the fixed vectors
  let F : Set (V × E) := {q | q.1 ∈ fixedVec τ (⊤ : Subgroup G) ∧ q.2 ∈ fixedVec σ (⊤ : Subgroup G)}
  have hFc : IsClosed F := ((isClosed_fixedVec ⊤).preimage continuous_fst).inter
    ((isClosed_fixedVec ⊤).preimage continuous_snd)
  have hFi (g : G) (q : V × E) (hq : q ∈ F) : (τ g q.1, σ g q.2) = q :=
    Prod.ext (hq.1 g (Subgroup.mem_top g)) (hq.2 g (Subgroup.mem_top g))
  let κ (q : V × E) : V × E :=
    ((fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto q.1, groupMean σ q.2)
  have hκ : Continuous κ := (continuous_subtype_val.comp
    ((fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto.continuous.comp continuous_fst)).prodMk
      (continuous_groupMean.comp continuous_snd)
  have hκg (g : G) (q : V × E) : κ (τ g q.1, σ g q.2) = κ q :=
    Prod.ext (congrArg Subtype.val (proj_smul g q.1)) (groupMean_smul g q.2)
  have hκF (q : V × E) (hq : q ∈ F) : κ q = q :=
    Prod.ext ((fixedVec τ (⊤ : Subgroup G)).starProjection_eq_self_iff.2 hq.1)
      (groupMean_of_mem hq.2)
  have hnF (q : V × E) (hq : q ∈ F) : normalPart (τ := τ) q.1 = 0 := Subtype.ext
    (sub_eq_zero.2 (congrArg Prod.fst (hκF q hq)).symm)
  -- the field on the fixed vectors
  obtain ⟨m, hm, hmA⟩ := h.exists_pos_le_norm
  let C : Set (V × E) := closure Ω ∩ F
  have hC : IsClosed C := isClosed_closure.inter hFc
  have hAC (q : V × E) (hq : q ∈ C) := h.map_mem hq.1 hq.2.1 hq.2.2
  have hA1 : IsCompactMapOn (fun q => toSubmodule (fixedVec ρ (⊤ : Subgroup G)) (A q).1) C :=
    ((h.compact.continuous_comp continuous_fst).mono inter_subset_left).toSubmodule
      (isClosed_fixedVec ⊤) fun q hq => (hAC q hq).1
  have hA2 : IsCompactMapOn (fun q => toSubmodule (fixedVec σ (⊤ : Subgroup G)) (A q).2) C :=
    ((h.compact.continuous_comp continuous_snd).mono inter_subset_left).toSubmodule
      (isClosed_fixedVec ⊤) fun q hq => (hAC q hq).2
  obtain ⟨R₁, hR₁⟩ := exists_norm_le_of_isCompactMapOn hA1
  obtain ⟨R₂, hR₂⟩ := exists_norm_le_of_isCompactMapOn hA2
  obtain ⟨a, ha, haR⟩ := exists_bounded_extension hC hA1.1 hR₁
  obtain ⟨Q, hQ, b₀, -, hb₀, hbA⟩ := exists_finiteDimensional_approx hA2 ⊥ hm
  obtain ⟨b, hb, hbR⟩ := exists_bounded_extension hC hb₀ (R := R₂ + m) fun q hq => by
    have h1 := norm_le_norm_add_norm_sub' (b₀ q : fixedVec σ (⊤ : Subgroup G))
      (toSubmodule (fixedVec σ (⊤ : Subgroup G)) (A q).2)
    exact h1.trans (add_le_add (hR₂ q hq) (hbA q hq).le)
  -- the comparison fields
  let B (c : (fixedVec τ (⊤ : Subgroup G))ᗮ → (fixedVec ρ (⊤ : Subgroup G))ᗮ) (q : V × E) : W × E :=
    ((a (κ q) : W) + (c (normalPart q.1) : W), ((b (κ q) : fixedVec σ (⊤ : Subgroup G)) : E))
  have hBc (c) (hc : Continuous c) : IsCompactMapOn (B c) (closure Ω) := by
    have h1 : IsCompactMapOn (Prod.fst : V × E → V) (closure Ω) :=
      ⟨continuousOn_fst, _, (LipschitzWith.prod_fst.isBounded_image
        h.isBounded.closure).isCompact_closure, fun q hq => subset_closure ⟨q, hq, rfl⟩⟩
    have h2 : Continuous fun v : V => ((c (normalPart (τ := τ) v) : _) : W) :=
      continuous_subtype_val.comp (hc.comp continuous_normalPart)
    exact (((isCompactMapOn_of_norm_le (a.continuous.comp hκ) fun q => haR _).continuous_comp
      continuous_subtype_val).add (h1.continuous_comp h2)).prodMk
        (((isCompactMapOn_of_norm_le (b.continuous.comp hκ) fun q => hbR _).continuous_comp
          continuous_subtype_val).continuous_comp continuous_subtype_val)
  have hB1 (c) (q : V × E) (hq : ((B c q).1, q.2 - (B c q).2) = 0) :
      c (normalPart q.1) = 0 := (eq_zero_of_add_eq_zero _ _ (congrArg Prod.fst hq)).2
  have hB0 (q : V × E) (hq : q ∈ frontier Ω) : ((B D.c q).1, q.2 - (B D.c q).2) ≠ 0 := by
    intro h0
    have h1 := D.eq_zero_of_c_eq_zero _ (hB1 _ q h0)
    have h2 : q.2 = ((b (κ q) : fixedVec σ (⊤ : Subgroup G)) : E) :=
      sub_eq_zero.1 (congrArg Prod.snd h0)
    have h3 : q.1 = (fixedVec τ (⊤ : Subgroup G)).orthogonalProjectionOnto q.1 :=
      sub_eq_zero.1 (congrArg Subtype.val h1)
    have hqF : q ∈ F := by
      constructor
      · rw [h3]
        exact Subtype.prop _
      · rw [h2]
        exact Subtype.prop _
    have hqC : q ∈ C := ⟨frontier_subset_closure hq, hqF⟩
    have h4 : (A q).1 = 0 := by
      have h5 := (eq_zero_of_add_eq_zero _ _ (congrArg Prod.fst h0)).1
      rw [hκF q hqF, ha hqC] at h5
      rw [← coe_toSubmodule_of_mem (hAC q hqC).1]
      exact congrArg Subtype.val h5
    have h6 := hmA q hq
    rw [h4, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), h2, hκF q hqF, hb hqC,
      ← coe_toSubmodule_of_mem (hAC q hqC).2] at h6
    exact h6.not_gt (hbA q hqC)
  have hBe (g : G) (q : V × E) :
      B D.c (τ g q.1, σ g q.2) = (ρ g (B D.c q).1, σ g (B D.c q).2) := by
    refine Prod.ext ?_ ?_
    · change (a (κ (τ g q.1, σ g q.2)) : W) + (D.c (normalPart (τ g q.1)) : W) =
        ρ g ((a (κ q) : W) + (D.c (normalPart q.1) : W))
      rw [hκg, normalPart_smul, D.c_smul g (Subgroup.mem_top g), map_add,
        (a (κ q)).2 g (Subgroup.mem_top g)]
      rfl
    · change ((b (κ (τ g q.1, σ g q.2)) : fixedVec σ (⊤ : Subgroup G)) : E) =
        σ g ((b (κ q) : fixedVec σ (⊤ : Subgroup G)) : E)
      rw [hκg]
      exact ((b (κ q) : fixedVec σ (⊤ : Subgroup G)).2 g (Subgroup.mem_top g)).symm
  -- the comparison off the fixed vectors
  have hAB : RelatedFields τ ρ σ Ω F A (B D.c) := by
    refine h.of_near hFc (fun g q hq => (hFi g q hq).symm ▸ hq) (hBc _ D.c.continuous)
      (fun g q _ => hBe g q) hB0 hmA fun q hq => ?_
    have hqC : q ∈ C := ⟨frontier_subset_closure hq.2, hq.1⟩
    have h1 : B D.c q - A q =
        (0, ((b₀ q : fixedVec σ (⊤ : Subgroup G)) : E) - (A q).2) := by
      refine Prod.ext ?_ ?_
      · change (a (κ q) : W) + (D.c (normalPart q.1) : W) - (A q).1 = 0
        rw [hκF q hq.1, ha hqC, hnF q hq.1, D.c_zero, coe_toSubmodule_of_mem (hAC q hqC).1]
        simp
      · change ((b (κ q) : fixedVec σ (⊤ : Subgroup G)) : E) - (A q).2 = _
        rw [hκF q hq.1, hb hqC]
    rw [h1, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    conv_lhs => rw [← coe_toSubmodule_of_mem (hAC q hqC).2]
    exact hbA q hqC
  have hbot (q : V × E) (hq : q ∉ F) : isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2 = ⊥ :=
    (hG _).resolve_right fun h1 =>
      hq ⟨fun g hg => (h1.ge hg).1, fun g hg => (h1.ge hg).2⟩
  obtain ⟨β, hβ⟩ := hAB.exists_sub_eq_sum (ι := Unit) (K := fun _ => ⊥)
    (fun _ => (exists_isotropyModel τ ρ ⊥ hVW fun t => by rw [bot_inf_eq]; exact hVW.le).some)
    (fun q _ hq => by rw [hbot q hq]; exact hVW.le)
    fun q _ hq _ => ⟨(), 1, by rw [map_conj_one, hbot q hq]⟩
  have h1 := hβ ⊥ (botEquiv τ ρ S)
  have h2 : (p : ℤ) ∣ rowWinding σ (botEquiv τ ρ S) A Ω -
      rowWinding σ (botEquiv τ ρ S) (B D.c) Ω := by
    rw [h1]
    refine Finset.dvd_sum fun K _ => Dvd.dvd.mul_left (dvd_trans ?_
      (IsotropyModel.dvd_orbitCoeff_bot _ _)) _
    rw [Subgroup.index_bot]
    exact_mod_cast hp
  -- a field without zeros near the comparison field
  obtain ⟨μ, hμ, hμB⟩ := hAB.symm.exists_pos_le_norm
  obtain ⟨c, hc, hcD, -⟩ := D.c.continuous.exists_contDiff_approx (n := 1)
    (ε := fun _ => μ / 2) continuous_const fun _ => half_pos hμ
  obtain ⟨w, hw, hwμ⟩ := ((hc.differentiable one_ne_zero).dense_compl_range_of_finrank_lt_finrank
    hdim).exists_mem_open
    isOpen_ball (nonempty_ball.2 (half_pos hμ) : (ball (0 : (fixedVec ρ (⊤ : Subgroup G))ᗮ)
      (μ / 2)).Nonempty)
  have hc0 (q : V × E) :
      ((B (fun v => c v - w) q).1, q.2 - (B (fun v => c v - w) q).2) ≠ 0 := fun h0 =>
    hw ⟨normalPart q.1, sub_eq_zero.1 (hB1 (fun v => c v - w) q h0)⟩
  have h3 := (hAB.symm.comp (1 : Unit →* G)).of_near (N' := univ) (B := B fun v => c v - w)
    isClosed_univ
    (fun _ _ _ => mem_univ _) (hBc _ (hc.continuous.sub continuous_const))
    (fun g q _ => by simp) (fun q _ => hc0 q) hμB fun q _ => by
      have h4 : B (fun v => c v - w) q - B D.c q =
          (((c (normalPart q.1) - w - D.c (normalPart q.1) :
            (fixedVec ρ (⊤ : Subgroup G))ᗮ) : W), 0) := by
        refine Prod.ext ?_ (sub_self _)
        change (a (κ q) : W) + ((c (normalPart q.1) - w : (fixedVec ρ (⊤ : Subgroup G))ᗮ) : W) -
          ((a (κ q) : W) + (D.c (normalPart q.1) : W)) = _
        rw [add_sub_add_left_eq_sub, ← Submodule.coe_sub]
      rw [h4, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      change ‖c (normalPart q.1) - w - D.c (normalPart q.1)‖ < μ
      rw [sub_right_comm]
      have h5 := hcD (normalPart q.1)
      rw [dist_eq_norm] at h5
      exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.1 hwμ])
  have h5 := h3.rowWinding_eq_of_subset (H := ⊥) (fun _ _ _ _ => mem_univ _) (botEquiv _ _ S)
  rw [h3.rowWinding_botEquiv S, h3.symm.rowWinding_botEquiv S,
    h3.symm.windingNumber_eq_zero S fun q _ => hc0 q] at h5
  rwa [hAB.rowWinding_botEquiv S, hAB.symm.rowWinding_botEquiv S, h5, sub_zero] at h2

end Finite

end TopComb.LeraySchauder
