module

public import FanCovering.Defs
public import TopComb.Index.BoxComplexRadon
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

@[expose] public section

/-!
# Labeled faces of `ℤ/2`-complexes: Lemma 2.4 and Corollary 4.6(ii)

A point of a simplicial complex on `V × {±1}` has barycentric coordinates `p (v, ±1)`. If these
depend continuously and equivariantly on a point of `S^{e+1}`, the Borsuk–Ulam theorem applied
to `p ↦ (∑ (p(v, +1) − p(v, −1)) (f v, 1))` gives a point whose two halves `V × {+1}` and
`V × {−1}` carry half of the weight each, with the same center of mass under `f : V → ℝᵉ`
(`TopComb.exists_convexHull_meet_of_odd`, the argument of Lemma 2.1, in the library's
`TopComb.Index.BoxComplexRadon`). Lemma 2.4 of arXiv:2509.07247 is this for the realization of a
complex `Λ`, and Corollary 4.6(ii) for the box complex `B₀(G)`
(`TopComb.BoxComplex.exists_complete_convexHull_meet`).
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace FanCovering

/- The former local copies of the library's topological Radon argument
(`TopComb.Index.BoxComplexRadon`). -/
@[deprecated (since := "2026-12-13")]
alias inv_sum_smul_sum_mem_convexHull := TopComb.inv_sum_smul_sum_mem_convexHull_ne_zero

@[deprecated (since := "2026-12-13")]
alias exists_convexHull_meet_of_odd := TopComb.exists_convexHull_meet_of_odd

open AbstractSimplicialComplex in
/-- **Lemma 2.4.** Let `Λ` be a simplicial complex on `V × {±1}` (here `V ⊕ V`, with `inl v` for
`(v, +1)` and `inr v` for `(v, −1)`), and let `g : S^{e+1} → |Λ|` be a continuous map that is
equivariant for the exchange `(v, +1) ↔ (v, −1)`, in barycentric coordinates. Let
`f : V × {±1} → ℝᵉ` satisfy `f(v, −1) = f(v, +1)`. Then some face `σ` of `Λ` has
`conv f(σ ∩ V × {+1}) ∩ conv f(σ ∩ V × {−1}) ≠ ∅`. Lemma 2.4 of arXiv:2509.07247. -/
theorem lemma_2_4 {V : Type*} [Fintype V] {e : ℕ} (Λ : AbstractSimplicialComplex (V ⊕ V))
    (g : C(Sphere (e + 1), Realization Λ)) (hg : ∀ x l, (g (-x)).1 l = (g x).1 l.swap)
    (f : V ⊕ V → Fin e → ℝ) (hf : ∀ v, f (.inr v) = f (.inl v)) :
    ∃ σ ∈ Λ, (convexHull ℝ (f '' {l | l ∈ σ ∧ l.isLeft}) ∩
      convexHull ℝ (f '' {l | l ∈ σ ∧ l.isRight})).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := TopComb.exists_convexHull_meet_of_odd (fun x l => (g x).1 l)
    ((continuous_realization_coe Λ).comp g.continuous) (fun x l => Realization.nonneg Λ _ l)
    (fun x => by
      have h := Realization.sum_eq_one Λ (g x)
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h)
    (fun x v => hg x (.inl v)) (fun v => f (.inl v))
  refine ⟨(g x).1.support, support_mem Λ (g x), ?_⟩
  have himg : ∀ (P : V ⊕ V → Prop) (k : V → V ⊕ V), (∀ v, f (k v) = f (.inl v)) →
      (∀ v, P (k v)) → (∀ l, P l → ∃ v, k v = l) →
      f '' {l | l ∈ (g x).1.support ∧ P l} = (fun v => f (.inl v)) '' {v | (g x).1 (k v) ≠ 0} := by
    intro P k hk hP hsurj
    ext y
    constructor
    · rintro ⟨l, ⟨hl, hlP⟩, rfl⟩
      obtain ⟨v, rfl⟩ := hsurj l hlP
      exact ⟨v, Finsupp.mem_support_iff.1 hl, (hk v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨k v, ⟨Finsupp.mem_support_iff.2 hv, hP v⟩, hk v⟩
  rw [himg (fun l => l.isLeft = true) Sum.inl (fun _ => rfl) (fun _ => rfl) fun l hl => by
      rcases l with v | v
      exacts [⟨v, rfl⟩, absurd hl (by simp)],
    himg (fun l => l.isRight = true) Sum.inr hf (fun _ => rfl) fun l hl => by
      rcases l with v | v
      exacts [absurd hl (by simp), ⟨v, rfl⟩]]
  exact hx

/-- The labeled box-complex statement for any labeling `f`: if there is an equivariant map
`S^{e+1} → B₀(G)`, then for every `f : V → [M + 1]` and points `x₀, …, x_M ∈ ℝᵉ` there are
disjoint `σ, τ ⊆ V` spanning a complete bipartite subgraph of `G`, with
`conv{xᵢ | i ∈ f(σ)} ∩ conv{xᵢ | i ∈ f(τ)} ≠ ∅`. -/
theorem corollary_4_6_ii_of_map {V : Type*} [Fintype V] {e M : ℕ} (G : SimpleGraph V)
    (hG : CoindexGE (BoxComplex.involution G) (e + 1)) (x : Fin (M + 1) → Fin e → ℝ)
    (f : V → Fin (M + 1)) :
    ∃ S T : Finset (Fin (M + 1)), ∃ σ τ : Finset V, Disjoint σ τ ∧
      (∀ u ∈ σ, ∀ w ∈ τ, G.Adj u w) ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      σ.image f = S ∧ τ.image f = T := by
  classical
  obtain ⟨σ, τ, hadj, hmeet⟩ := BoxComplex.exists_complete_convexHull_meet G hG fun v => x (f v)
  refine ⟨σ.image f, τ.image f, σ, τ, Finset.disjoint_left.2 fun v hv hv' =>
    G.loopless.irrefl v (hadj v hv v hv'), hadj, ?_, rfl, rfl⟩
  simpa only [Finset.coe_image, Set.image_image] using hmeet

/-- **Corollary 4.6(ii).** Let `G` be a graph on `V` with an equivariant map `S^{e+1} → B₀(G)`
(`d = e + 1`), let `f : V → [M + 1]` be a proper coloring of `G`, and let `x₀, …, x_M ∈ ℝᵉ`. Then
there are disjoint `S, T ⊆ [M + 1]` and disjoint `σ, τ ⊆ V` such that `(u, w)` is an edge of `G`
for all `u ∈ σ`, `w ∈ τ`, `conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`, `f(σ) = S` and `f(τ) = T`.
Corollary 4.6(ii) of arXiv:2509.07247. -/
theorem corollary_4_6_ii {V : Type*} [Fintype V] {e M : ℕ} (G : SimpleGraph V)
    (hG : CoindexGE (BoxComplex.involution G) (e + 1)) (x : Fin (M + 1) → Fin e → ℝ)
    (f : G.Coloring (Fin (M + 1))) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧ ∃ σ τ : Finset V, Disjoint σ τ ∧
      (∀ u ∈ σ, ∀ w ∈ τ, G.Adj u w) ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      σ.image f = S ∧ τ.image f = T := by
  classical
  obtain ⟨S, T, σ, τ, hστ, hadj, hmeet, rfl, rfl⟩ := corollary_4_6_ii_of_map G hG x f
  refine ⟨_, _, Finset.disjoint_left.2 fun i hi hi' => ?_, σ, τ, hστ, hadj, hmeet, rfl, rfl⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨w, hw, hfw⟩ := Finset.mem_image.1 hi'
  exact f.valid (hadj u hu w hw) hfw.symm

end FanCovering
