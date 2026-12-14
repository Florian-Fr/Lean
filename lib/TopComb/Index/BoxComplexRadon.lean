module

public import TopComb.Index.BoxComplex
public import TopComb.BorsukUlam

@[expose] public section

/-!
# A topological Radon theorem for box complexes

A point of `B₀(G)` has barycentric coordinates `p (v, ±1)` on `V × {±1}`. If these depend
continuously and equivariantly on a point of `S^{e+1}`, the Borsuk–Ulam theorem applied to
`x ↦ (∑ (p(v, +1) − p(v, −1)) (f v, 1))` gives a point whose two halves `V × {+1}` and
`V × {−1}` carry half of the weight each, with the same center of mass under `f : V → ℝᵉ`
(`exists_convexHull_meet_of_odd`). For the box complex, the supports of the two halves span a
complete bipartite subgraph (`BoxComplex.exists_complete_convexHull_meet`): an equivariant map
`S^{e+1} → B₀(G)` gives, for every `f : V → ℝᵉ`, vertex sets `σ, τ` with every vertex of `σ`
adjacent to every vertex of `τ` and `conv f(σ) ∩ conv f(τ) ≠ ∅`.

This is the argument of Lemma 2.4 and Corollary 4.6(ii) of arXiv:2509.07247.
-/

noncomputable section

open Set TopComb.Examples

namespace TopComb

/-- A convex combination with weights `wᵢ / ∑ w` lies in the convex hull of the points of nonzero
weight. -/
theorem inv_sum_smul_sum_mem_convexHull_ne_zero {ι E : Type*} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hws : 0 < ∑ i, w i) (z : ι → E) :
    (∑ i, w i)⁻¹ • ∑ i, w i • z i ∈ convexHull ℝ (z '' {i | w i ≠ 0}) := by
  classical
  have h := Finset.centerMass_mem_convexHull (s := z '' {i | w i ≠ 0})
    (Finset.univ.filter fun i => w i ≠ 0) (fun i _ => hw0 i)
    (by rwa [Finset.sum_filter_ne_zero]) fun i hi => ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
  rwa [Finset.centerMass, Finset.sum_filter_ne_zero,
    Finset.sum_filter_of_ne (p := fun i => w i ≠ 0) fun i _ h hw => h (by simp [hw])] at h

/-- Let `p x` be probability weights on `V ⊕ V` (`inl v` for `(v, +1)`, `inr v` for `(v, −1)`)
depending continuously on `x ∈ S^{e+1}`, with `p (−x) (v, ±1) = p x (v, ∓1)`. Then for every
`f : V → ℝᵉ` some `x` has `conv f{v | p x (v, +1) ≠ 0} ∩ conv f{v | p x (v, −1) ≠ 0} ≠ ∅`. -/
theorem exists_convexHull_meet_of_odd {V : Type*} [Fintype V] {e : ℕ}
    (p : Sphere (e + 1) → V ⊕ V → ℝ) (hp : Continuous p) (hnn : ∀ x l, 0 ≤ p x l)
    (hsum : ∀ x, ∑ l, p x l = 1) (hodd : ∀ x v, p (-x) (.inl v) = p x (.inr v))
    (f : V → Fin e → ℝ) :
    ∃ x, (convexHull ℝ (f '' {v | p x (.inl v) ≠ 0}) ∩
      convexHull ℝ (f '' {v | p x (.inr v) ≠ 0})).Nonempty := by
  have hodd' : ∀ x v, p (-x) (.inr v) = p x (.inl v) := fun x v => by
    simpa using (hodd (-x) v).symm
  -- the odd map `x ↦ (∑ (p⁺ᵥ − p⁻ᵥ) f v, ∑ (p⁺ᵥ − p⁻ᵥ))`
  let H : Sphere (e + 1) → Fin (e + 1) → ℝ := fun x => Fin.snoc (α := fun _ => ℝ)
    (∑ v, (p x (.inl v) - p x (.inr v)) • f v) (∑ v, (p x (.inl v) - p x (.inr v)))
  have hH : Continuous H := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [H, Fin.snoc_last]; fun_prop
    · simp only [H, Fin.snoc_castSucc]; fun_prop
  have hHodd : ∀ x, H (-x) = -H x := fun x => by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [H, Fin.snoc_last, hodd, hodd', Pi.neg_apply, ← Finset.sum_neg_distrib, neg_sub]
    · simp only [H, Fin.snoc_castSucc, hodd, hodd', Pi.neg_apply, Finset.sum_apply,
        Pi.smul_apply, ← Finset.sum_neg_distrib, ← neg_smul, neg_sub]
  obtain ⟨x, hx0⟩ := BorsukUlam.exists_zero_of_odd le_rfl hH hHodd
  have hl := congrFun hx0 (Fin.last e)
  simp only [H, Fin.snoc_last, Pi.zero_apply, Finset.sum_sub_distrib, sub_eq_zero] at hl
  have hc : ∑ v, (p x (.inl v) - p x (.inr v)) • f v = 0 := funext fun j => by
    simpa [H] using congrFun hx0 (Fin.castSucc j)
  simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at hc
  have htot := hsum x
  rw [Fintype.sum_sum_type] at htot
  have hpos : 0 < ∑ v, p x (.inl v) := by linarith
  refine ⟨x, _, inv_sum_smul_sum_mem_convexHull_ne_zero (fun v => hnn x _) hpos f, ?_⟩
  rw [hl, hc]
  exact inv_sum_smul_sum_mem_convexHull_ne_zero (fun v => hnn x _) (hl ▸ hpos) f

namespace BoxComplex

/-- **Topological Radon theorem for the box complex.** If there is an equivariant map
`S^{e+1} → B₀(G)`, then for every `f : V → ℝᵉ` there are vertex sets `σ, τ` such that every
vertex of `σ` is adjacent to every vertex of `τ` and `conv f(σ) ∩ conv f(τ) ≠ ∅`. This is the
argument of Corollary 4.6(ii) of arXiv:2509.07247. -/
theorem exists_complete_convexHull_meet {V : Type*} [Fintype V] {e : ℕ} (G : SimpleGraph V)
    (hG : CoindexGE (involution G) (e + 1)) (f : V → Fin e → ℝ) :
    ∃ σ τ : Finset V, (∀ u ∈ σ, ∀ w ∈ τ, G.Adj u w) ∧
      (convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ)).Nonempty := by
  classical
  obtain ⟨g, hg⟩ := hG
  obtain ⟨y, hy⟩ := exists_convexHull_meet_of_odd (fun y => (g y).val)
    (continuous_subtype_val.comp g.continuous) (fun y l => (g y).property.1.1 l)
    (fun y => (g y).property.1.2) (fun y v => by rw [hg]; exact flip_inl G _ v) f
  refine ⟨Finset.univ.filter fun v => (g y).val (.inl v) ≠ 0,
    Finset.univ.filter fun v => (g y).val (.inr v) ≠ 0, fun u hu w hw =>
    (g y).property.2 (.inl u) (.inr w) (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hw).2, ?_⟩
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using hy

end BoxComplex

end TopComb
