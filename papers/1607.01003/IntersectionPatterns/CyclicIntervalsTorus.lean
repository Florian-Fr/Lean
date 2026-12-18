module

public import IntersectionPatterns.SolidTorus
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Example 4.9: the complex of cyclic intervals is a solid torus

Example 4.9 of arXiv:1607.01003 for `t ≥ 2` and odd `N ≥ 2t + 1`: the complex `K` of cyclic
`t`-intervals on the vertices of `Δ_N` is homeomorphic to `B^{t-2} × S¹`
(`example_4_9_homeomorph`), so for `t ≥ 3` it embeds into `ℝ^{t-1}` (`example_4_9_embedding`),
and Corollary 4.7 gives `χ(KG²(K, Δ_N)) ≥ N + 1 - t` (`example_4_9_ge_of_odd`). With the greedy
upper bound, `χ(KG²(K, Δ_N)) = N + 1 - t` for every `t ≥ 2` (`example_4_9_of_odd`).

The homeomorphism is built in `IntersectionPatterns.SolidTorus`; here the model
`B × ℝ/(N+1)ℤ`, with `B` the closed unit ball of `ℂ^p × ℝ^e`, is identified with the closed unit
ball of `ℝ^{t-2}` times Mathlib's unit circle `Circle`.
-/

@[expose] public section

noncomputable section

open Set Metric TopComb

namespace IntersectionPatterns

/-- The closed unit balls of two real normed spaces of the same finite dimension are
homeomorphic. -/
theorem nonempty_homeomorph_closedBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ E = Module.finrank ℝ F) :
    Nonempty (closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1) := by
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq h
  set S := L.toHomeomorph '' closedBall (0 : E) 1 with hSdef
  have hScpt : IsCompact S := (isCompact_closedBall 0 1).image L.toHomeomorph.continuous
  have hSc : Convex ℝ S := (convex_closedBall (0 : E) 1).linear_image L.toLinearMap
  have hSi : (interior S).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hSdef, ← L.toHomeomorph.image_interior]
    refine ⟨0, ?_, map_zero L⟩
    rw [interior_closedBall (0 : E) one_ne_zero]
    exact mem_ball_self one_pos
  obtain ⟨g, -, hg, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hSc hSi hScpt.isBounded
  rw [hScpt.isClosed.closure_eq] at hg
  exact ⟨(L.toHomeomorph.image _).trans ((g.image S).trans (Homeomorph.setCongr hg))⟩

/-- The standard solid torus in `ℝ^{e+2}`: `(w, u) ↦ ((2 + w₀) u, w₁, …, w_e)`. -/
def torusEmb {e : ℕ} (z : closedBall (0 : EuclideanSpace ℝ (Fin (e + 1))) 1 × Circle) :
    Fin (e + 2) → ℝ :=
  Fin.cons ((2 + z.1.1 0) * (z.2 : ℂ).re)
    (Fin.cons ((2 + z.1.1 0) * (z.2 : ℂ).im) fun i : Fin e => z.1.1 i.succ)

theorem continuous_torusEmb {e : ℕ} : Continuous (torusEmb (e := e)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp only [torusEmb, Fin.cons_zero]
    fun_prop
  · simp only [torusEmb, Fin.cons_succ, Fin.cons_zero]
    fun_prop
  · simp only [torusEmb, Fin.cons_succ]
    fun_prop

theorem injective_torusEmb {e : ℕ} : Function.Injective (torusEmb (e := e)) := by
  rintro ⟨⟨w, hw⟩, u⟩ ⟨⟨w', hw'⟩, u'⟩ h
  simp only [torusEmb, Fin.cons_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hpos : ∀ v : EuclideanSpace ℝ (Fin (e + 1)), v ∈ closedBall (0 : _) 1 → 0 < 2 + v 0 := by
    intro v hv
    have := (PiLp.norm_apply_le v 0).trans (mem_closedBall_zero_iff.mp hv)
    have := neg_abs_le (v 0)
    rw [Real.norm_eq_abs] at *
    linarith
  have hc : ((2 + w 0 : ℝ) : ℂ) * (u : ℂ) = ((2 + w' 0 : ℝ) : ℂ) * (u' : ℂ) := by
    apply Complex.ext <;> simp [h1, h2]
  have hn := congrArg norm hc
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
    abs_of_pos (hpos w hw), abs_of_pos (hpos w' hw')] at hn
  have hw0 : w 0 = w' 0 := by linarith
  have huu : (u : ℂ) = u' := by
    rw [hw0] at hc
    have : ((2 + w' 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos w' hw').ne'
    exact mul_left_cancel₀ this hc
  refine Prod.ext (Subtype.ext ?_) (Circle.ext huu)
  show w = w'
  ext i
  exact Fin.cases hw0 (fun i => congrFun h3 i) i

/-- The solid torus `B^{d} × S¹` embeds into `ℝ^{d+1}` for `d ≥ 1`. -/
theorem exists_embedding_solidTorus {d : ℕ} (hd : 1 ≤ d) :
    ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 × Circle → Fin (d + 1) → ℝ,
      Continuous g ∧ Function.Injective g := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact ⟨torusEmb, continuous_torusEmb, injective_torusEmb⟩

/-- The parameters of the solid torus model for `t ≥ 2` and odd `N ≥ 2t + 1`. -/
theorem torus_setup {N t : ℕ} (ht : 2 ≤ t) (hN : 2 * t + 1 ≤ N) (hNodd : Odd N) :
    ∃ p e, e ≤ 1 ∧ t = 2 * p + e + 2 ∧ (e = 0 ∨ Even (N + 1)) ∧ 2 * (2 * p + e + 1) < N + 1 :=
  ⟨(t - 2) / 2, (t - 2) % 2, by omega, by omega, Or.inr hNodd.add_one, by omega⟩

/-- **Example 4.9 of arXiv:1607.01003, homeomorphism type.** For `t ≥ 2` and odd `N ≥ 2t + 1`, the
complex `K` of cyclic `t`-intervals on the vertices of `Δ_N` is homeomorphic to `B^{t-2} × S¹`. -/
theorem example_4_9_homeomorph {N t : ℕ} (ht : 2 ≤ t) (hN : 2 * t + 1 ≤ N) (hNodd : Odd N) :
    Nonempty ((cycIntervals N t).space ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin (t - 2))) 1 × Circle) := by
  obtain ⟨p, e, he, rfl, hn, hpN⟩ := torus_setup ht hN hNodd
  have : Fact (e ≤ 1) := ⟨he⟩
  obtain ⟨h⟩ := SolidTorus.nonempty_homeomorph_fib hn hpN
  obtain ⟨b⟩ := nonempty_homeomorph_closedBall (E := SolidTorus.Fib p e)
    (F := EuclideanSpace ℝ (Fin (2 * p + e + 2 - 2)))
    (by rw [SolidTorus.finrank_fib, finrank_euclideanSpace_fin]; omega)
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let c : AddCircle ((N + 1 : ℕ) : ℝ) ≃ₜ Circle :=
    (AddCircle.homeomorphAddCircle _ (2 * Real.pi) hN0 (by positivity)).trans
      AddCircle.homeomorphCircle'
  exact ⟨h.trans (b.prodCongr c)⟩

/-- **Example 4.9 of arXiv:1607.01003, embedding.** For `t ≥ 3` and odd `N ≥ 2t + 1`, the complex
`K` of cyclic `t`-intervals embeds into `ℝ^{t-1}`. -/
theorem example_4_9_embedding {N t : ℕ} (ht : 3 ≤ t) (hN : 2 * t + 1 ≤ N) (hNodd : Odd N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (t - 1) → ℝ,
      ContinuousOn f (cycIntervals N t).space ∧ InjOn f (cycIntervals N t).space := by
  obtain ⟨h⟩ := example_4_9_homeomorph (by omega) hN hNodd
  obtain ⟨g, hgc, hgi⟩ := exists_embedding_solidTorus (d := t - 2) (by omega)
  have ht1 : t - 2 + 1 = t - 1 := by omega
  classical
  let f : (Fin (N + 1) → ℝ) → Fin (t - 1) → ℝ := fun x =>
    if hx : x ∈ (cycIntervals N t).space then fun i => g (h ⟨x, hx⟩) (Fin.cast ht1.symm i)
    else 0
  refine ⟨f, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (cycIntervals N t).space.domRestrict f =
        fun x => fun i => g (h x) (Fin.cast ht1.symm i) := by
      funext x
      simp only [Set.domRestrict_apply, f, x.2, ↓reduceDIte]
    rw [this]
    exact continuous_pi fun i => (continuous_apply _).comp (hgc.comp h.continuous)
  · intro x hx x' hx' hxx
    simp only [f, hx, hx', ↓reduceDIte] at hxx
    have : g (h ⟨x, hx⟩) = g (h ⟨x', hx'⟩) := by
      funext i
      have := congrFun hxx (Fin.cast ht1 i)
      simpa using this
    exact congrArg Subtype.val (h.injective (hgi this))

/-- **Example 4.9 of arXiv:1607.01003, lower bound**, from Corollary 4.7 and the embedding into
`ℝ^{t-1}`: for `t ≥ 3` and odd `N ≥ 2t + 1`, `χ(KG²(K, Δ_N)) ≥ N + 1 - t`. -/
theorem example_4_9_ge_of_odd {N t : ℕ} (ht : 3 ≤ t) (hN : 2 * t + 1 ≤ N) (hNodd : Odd N) :
    N + 1 - t ≤ familyChromatic 2 ((cycIntervals N t).minNonfaces (Cx.full N)) := by
  obtain ⟨f, hf, hfi⟩ := example_4_9_embedding ht hN hNodd
  have := corollary_4_7 (r := 2) (d := t - 1) Nat.prime_two.isPrimePow (by omega) _ f hf
    (fun σ hσ hd => not_imagesMeet_of_injOn hfi le_rfl σ hσ hd)
  simp only [Nat.add_one_sub_one, Nat.div_one] at this
  omega

/-- **Example 4.9 of arXiv:1607.01003**, chromatic part, as printed: for `t ≥ 2` and odd
`N ≥ 2t + 1`, the complex `K` of cyclic `t`-intervals has `χ(KG²(K, Δ_N)) = N + 1 - t`. For odd
`t` this is the bound from the embedding into `ℝ^{t-1}`; for even `t`, `example_4_9` needs no
parity condition on `N`. -/
theorem example_4_9_of_odd {N t : ℕ} (ht : 2 ≤ t) (hN : 2 * t + 1 ≤ N) (hNodd : Odd N) :
    familyChromatic 2 ((cycIntervals N t).minNonfaces (Cx.full N)) = N + 1 - t := by
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | hto
  · rw [← two_mul]
    exact example_4_9 (by omega) (by omega)
  · refine le_antisymm (example_4_9_le (by omega) (by omega)) (example_4_9_ge_of_odd ?_ hN hNodd)
    obtain ⟨k, rfl⟩ := hto
    omega

end IntersectionPatterns
