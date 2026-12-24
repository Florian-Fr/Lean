module

public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.TransformationGroups.HomogeneousRetract

/-!
# Homotopic homomorphisms of compact Lie groups are conjugate

Let `H` and `K` be compact Lie groups and let `h_t : H → K` be a family of homomorphisms that
depends continuously on a parameter `t` in a connected space. Then `h_s` and `h_t` differ by an
inner automorphism of `K`, for all `s` and `t` (T. tom Dieck, *Transformation Groups*,
Exercise I.(5.18) 1, p. 45). The proof applies the theorem on subgroups near a closed subgroup to
the graphs of the homomorphisms, closed subgroups of `H × K`.

* `isClosed_graph_monoidHom`: the graph of a continuous homomorphism is closed;
* `eventually_exists_forall_eq_conj`: `h_s` is conjugate to `h_t` for `s` near `t`;
* `exists_forall_eq_conj_of_preconnectedSpace`: the theorem;
* `not_exists_conj_smul_real`: the homomorphisms `x ↦ t x` of the non-compact group `ℝ` are
  homotopic, but no two of them are conjugate.
-/

public section

open Set Topology Filter Pointwise

open TopologicalGroup (IsFiniteDimRealLieGroup)

namespace TopComb

variable {H K : Type*} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]

/-- The graph of a continuous homomorphism into a Hausdorff group is closed. -/
theorem isClosed_graph_monoidHom [T2Space K] {f : H →* K} (hf : Continuous f) :
    IsClosed (f.graph : Set (H × K)) := by
  have h : (f.graph : Set (H × K)) = {p | f p.1 = p.2} := Set.ext fun _ ↦ MonoidHom.mem_graph
  rw [h]
  exact isClosed_eq (hf.comp continuous_fst) continuous_snd

variable [CompactSpace H] [CompactSpace K] (hH : IsFiniteDimRealLieGroup H)
  (hK : IsFiniteDimRealLieGroup K) {P : Type*} [TopologicalSpace P] {h : P → H →* K}
  (hh : Continuous fun p : P × H ↦ h p.1 p.2)

include hH hK hh

/-- If the homomorphisms `h_t : H → K` of compact Lie groups depend continuously on `t`, then
`h_s` is conjugate to `h_t` for all `s` near `t`. -/
theorem eventually_exists_forall_eq_conj (t : P) :
    ∀ᶠ s in 𝓝 t, ∃ k : K, ∀ x, h s x = k * h t x * k⁻¹ := by
  have : IsTopologicalGroup K := hK.isTopologicalGroup
  have : T2Space K := hK.t2Space
  have ht : Continuous (h t) := hh.comp (Continuous.prodMk_right t)
  obtain ⟨W, hW, -, hWK⟩ := subconjugateNear_of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_prod hH hK) (h t).graph (isClosed_graph_monoidHom ht) univ univ_mem
  -- The graph of `h_s` is contained in `W Graph(h_t)` for `s` near `t`.
  have h1 : ∀ᶠ s in 𝓝 t, ∀ x ∈ (univ : Set H), ((1 : H), h s x * (h t x)⁻¹) ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have h2 : Continuous fun p : P × H ↦ ((1 : H), h p.1 p.2 * (h t p.2)⁻¹) :=
      continuous_const.prodMk (hh.mul (ht.comp continuous_snd).inv)
    have h3 := h2.tendsto (t, x)
    simp only [mul_inv_cancel] at h3
    exact h3.eventually hW
  filter_upwards [h1] with s hs
  obtain ⟨⟨a, b⟩, -, hu⟩ := hWK (h s).graph fun p hp ↦ by
    have hp' : h s p.1 = p.2 := MonoidHom.mem_graph.1 hp
    refine Set.mem_mul.2 ⟨_, hs p.1 (mem_univ _), (p.1, h t p.1), MonoidHom.mem_graph.2 rfl, ?_⟩
    ext
    · exact one_mul _
    · simp [hp']
  refine ⟨b * (h t a)⁻¹, fun x ↦ ?_⟩
  have h2 := MonoidHom.mem_graph.1 (hu ⟨(x, h s x), MonoidHom.mem_graph.2 rfl, rfl⟩)
  have h3 : h t (a⁻¹ * x * a) = b⁻¹ * h s x * b := by simpa using h2
  have h4 : h s x = b * h t (a⁻¹ * x * a) * b⁻¹ := by rw [h3]; group
  rw [h4, map_mul, map_mul, map_inv]
  group

/-- **Homotopic homomorphisms are conjugate** (T. tom Dieck, *Transformation Groups*,
Exercise I.(5.18) 1, p. 45). Let `H` and `K` be compact Lie groups and `h_t : H → K` homomorphisms
that depend continuously on `t` in a connected space. For all `s` and `t` there is a `k ∈ K` with
`h_s(x) = k h_t(x) k⁻¹` for all `x`. -/
theorem exists_forall_eq_conj_of_preconnectedSpace [PreconnectedSpace P] (s t : P) :
    ∃ k : K, ∀ x, h s x = k * h t x * k⁻¹ := by
  have : IsTrans P fun s t ↦ ∃ k : K, ∀ x, h s x = k * h t x * k⁻¹ := by
    refine ⟨fun r s t ↦ ?_⟩
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k * l, fun x ↦ by rw [hk, hl]; group⟩
  have : Std.Symm fun s t : P ↦ ∃ k : K, ∀ x, h s x = k * h t x * k⁻¹ := by
    refine ⟨fun s t ↦ ?_⟩
    rintro ⟨k, hk⟩
    exact ⟨k⁻¹, fun x ↦ by rw [hk]; group⟩
  refine PreconnectedSpace.induction₂ (fun s t ↦ ∃ k : K, ∀ x, h s x = k * h t x * k⁻¹)
    (fun t ↦ ?_) inferInstance s t
  filter_upwards [eventually_exists_forall_eq_conj hH hK hh t] with s ⟨k, hk⟩
  exact ⟨k⁻¹, fun x ↦ by rw [hk]; group⟩

omit hH hK hh in
/-- **Non-compact groups** (T. tom Dieck, *Transformation Groups*, Exercise I.(5.18) 2, p. 45). The
endomorphisms `h_t : x ↦ t x` of the Lie group `ℝ` (written multiplicatively) depend continuously on
`t`, but for `s ≠ t` the homomorphisms `h_s` and `h_t` are not conjugate. -/
theorem not_exists_conj_smul_real :
    ∃ h : ℝ → Multiplicative ℝ →* Multiplicative ℝ,
      (Continuous fun p : ℝ × Multiplicative ℝ ↦ h p.1 p.2) ∧
      (∀ t x, h t (Multiplicative.ofAdd x) = Multiplicative.ofAdd (t * x)) ∧
      ∀ s t, s ≠ t → ¬ ∃ k, ∀ x, h s x = k * h t x * k⁻¹ := by
  refine ⟨fun t ↦ (AddMonoidHom.mulLeft t).toMultiplicative, ?_, fun _ _ ↦ rfl, ?_⟩
  · exact continuous_ofAdd.comp (continuous_fst.mul (continuous_toAdd.comp continuous_snd))
  · rintro s t hst ⟨k, hk⟩
    have h1 := hk (Multiplicative.ofAdd 1)
    rw [mul_inv_cancel_comm] at h1
    have h2 : s * 1 = t * 1 := congrArg Multiplicative.toAdd h1
    exact hst (by simpa using h2)

end TopComb
