module

public import FanCovering.Defs
public import TopComb.Index.BoxComplex
public import TopComb.Index.Products.Hopf
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

@[expose] public section

/-!
# Labeled faces of `ℤ/2`-complexes: Lemma 2.4 and Corollary 4.6(ii)

A point of a simplicial complex on `V × {±1}` has barycentric coordinates `p (v, ±1)`. If these
depend continuously and equivariantly on a point of `S^{e+1}`, the Borsuk–Ulam theorem applied
to `p ↦ (∑ (p(v, +1) − p(v, −1)) (f v, 1))` gives a point whose two halves `V × {+1}` and
`V × {−1}` carry half of the weight each, with the same center of mass under `f : V → ℝᵉ`
(`exists_convexHull_meet_of_odd`, the argument of Lemma 2.1). Lemma 2.4 of arXiv:2509.07247 is
this for the realization of a complex `Λ`, and Corollary 4.6(ii) for the box complex `B₀(G)`.
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace FanCovering

/-- A convex combination with weights `wᵢ / ∑ w` lies in the convex hull of the points of nonzero
weight. -/
theorem inv_sum_smul_sum_mem_convexHull {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hws : 0 < ∑ i, w i) (z : ι → E) :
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
  let F : C(Sphere (e + 1), EuclideanSpace ℝ (Fin (e + 1))) :=
    ⟨fun x => (EuclideanSpace.equiv (Fin (e + 1)) ℝ).symm (H x),
      (EuclideanSpace.equiv (Fin (e + 1)) ℝ).symm.continuous.comp hH⟩
  obtain ⟨x, hx⟩ := oddSphere_zero F fun x => by
    change (EuclideanSpace.equiv (Fin (e + 1)) ℝ).symm (H (-x)) =
      -(EuclideanSpace.equiv (Fin (e + 1)) ℝ).symm (H x)
    rw [hHodd, map_neg]
  have hx0 : H x = 0 := (EuclideanSpace.equiv (Fin (e + 1)) ℝ).symm.map_eq_zero_iff.1 hx
  have hl := congrFun hx0 (Fin.last e)
  simp only [H, Fin.snoc_last, Pi.zero_apply, Finset.sum_sub_distrib, sub_eq_zero] at hl
  have hc : ∑ v, (p x (.inl v) - p x (.inr v)) • f v = 0 := funext fun j => by
    simpa [H] using congrFun hx0 (Fin.castSucc j)
  simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at hc
  have htot := hsum x
  rw [Fintype.sum_sum_type] at htot
  have hpos : 0 < ∑ v, p x (.inl v) := by linarith
  refine ⟨x, _, inv_sum_smul_sum_mem_convexHull (fun v => hnn x _) hpos f, ?_⟩
  rw [hl, hc]
  exact inv_sum_smul_sum_mem_convexHull (fun v => hnn x _) (hl ▸ hpos) f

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
  obtain ⟨x, hx⟩ := exists_convexHull_meet_of_odd (fun x l => (g x).1 l)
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
  obtain ⟨g, hg⟩ := hG
  obtain ⟨y, hy⟩ := exists_convexHull_meet_of_odd (fun y => (g y).val)
    (continuous_subtype_val.comp g.continuous) (fun y l => (g y).property.1.1 l)
    (fun y => (g y).property.1.2) (fun y v => by rw [hg]; exact BoxComplex.flip_inl G _ v)
    (fun v => x (f v))
  set σ := Finset.univ.filter fun v => (g y).val (.inl v) ≠ 0
  set τ := Finset.univ.filter fun v => (g y).val (.inr v) ≠ 0
  have hadj : ∀ u ∈ σ, ∀ w ∈ τ, G.Adj u w := fun u hu w hw =>
    (g y).property.2 (.inl u) (.inr w) (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hw).2
  refine ⟨σ.image f, τ.image f, σ, τ, Finset.disjoint_left.2 fun v hv hv' =>
    G.loopless.irrefl v (hadj v hv v hv'), hadj, ?_, rfl, rfl⟩
  simpa only [Finset.coe_image, Set.image_image, σ, τ, Finset.coe_filter, Finset.mem_univ,
    true_and] using hy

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
