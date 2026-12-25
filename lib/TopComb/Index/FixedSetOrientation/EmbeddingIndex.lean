module

public import TopComb.Index.OrbitDegree.Transport
public import TopComb.Index.SphereDegree

/-!
# Local indices of open embeddings

Let `j` be an open embedding between oriented manifolds of the same dimension. Its local index at
each point is `1` or `-1`, according to whether `j` respects the orientations near the point. The
local index is constant if the source is connected, it is multiplicative for compositions, and it
determines the image of the local orientations.

* `TopComb.EmbeddingIndex.localIndex_comp`: compositions;
* `TopComb.EmbeddingIndex.localIndex_eq`: the local index is constant on a connected manifold;
* `TopComb.EmbeddingIndex.localOrientationEquiv_apply`: the image of the local orientations under an
  embedding of a manifold into itself;
* `TopComb.EmbeddingIndex.localIndex_eq_degree_mul_degree`: the local index of an embedding of a
  chart into itself in terms of the degrees of two maps to a manifold.
-/

@[expose] public section

noncomputable section

open Set Topology Module TauCeti TauCeti.HomologicalOrientation

namespace TopComb.EmbeddingIndex

variable {P N Q E F B : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace N] [T2Space N]
  [TopologicalSpace Q] [T2Space Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [ChartedSpace B Q] {n : ℕ}
  (oP : HomologicalOrientation P E n) (oN : HomologicalOrientation N F n)
  (oQ : HomologicalOrientation Q B n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
  (hB : finrank ℝ B = n)

include hE hF hB in
/-- **The local index of a composition** at a point which is alone in its fibre. -/
theorem localIndex_comp {j : C(P, N)} (k : C(N, Q)) {x : P} (hj : j ⁻¹' {j x} = {x})
    (hk : k ⁻¹' {k (j x)} = {j x}) :
    oP.localIndex oQ (k.comp j) x = oP.localIndex oN j x * oN.localIndex oQ k (j x) := by
  have h : (k.comp j) ⁻¹' {k (j x)} = {x} := by
    rw [ContinuousMap.coe_comp, preimage_comp, hk, hj]
  have h₁ := OrientationCalculus.localDegree_comp_of_fiber oP oN oQ hE hF hB j k hk
    (hj ▸ isCompact_singleton)
  rwa [oP.localDegree_eq_localIndex oQ hE hB _ h, oP.localDegree_eq_localIndex oN hE hF _ hj,
    oN.localDegree_eq_localIndex oQ hF hB _ hk] at h₁

omit [T2Space P] [T2Space N] in
/-- The fibres of an open embedding. -/
theorem preimage_singleton {j : C(P, N)} (hj : IsOpenEmbedding j) (x : P) :
    j ⁻¹' {j x} = {x} := by
  ext y
  exact hj.injective.eq_iff

include hF in
/-- The local index of an open embedding is `1` or `-1`. -/
theorem localIndex_eq_one_or {j : C(P, N)} (hj : IsOpenEmbedding j) (x : P) :
    oP.localIndex oN j x = 1 ∨ oP.localIndex oN j x = -1 :=
  oP.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oN hF
    (hj.isLocalHomeomorph.isLocalHomeomorphOn (s := univ)) (mem_univ x)

include hE hF in
/-- **The local index of an open embedding of a connected manifold is constant.** -/
theorem localIndex_eq [ConnectedSpace P] {j : C(P, N)} (hj : IsOpenEmbedding j) (x y : P) :
    oP.localIndex oN j x = oP.localIndex oN j y := by
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (hE.trans hF.symm)
  let _ : ChartedSpace F E := e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace F P := ChartedSpace.comp F E P
  let o := EquivHopf.changeOrientationModel F oP (hE.trans hF.symm)
  have h (z : P) : oP.localIndex oN j z = o.localDegree oN hF j (j z) := by
    rw [← oP.localDegree_eq_localIndex oN hE hF j (preimage_singleton hj z)]
    exact (OrbitDegree.localDegree_changeOrientationModel oP oN (hE.trans hF.symm) rfl hE hF hF j
      (j z)).symm
  have h₁ (z : P) := SphereDegree.localDegree_openEmbedding hj oN hF z
  rw [h, h]
  rcases eq_or_eq_neg hF (oN.comap hj) o with h₂ | h₂
  · rw [h₂, h₁, h₁]
  · rw [h₂, localDegree_neg_left _ _ _ hF, localDegree_neg_left _ _ _ hF, h₁, h₁]

include hE in
/-- **The image of the local orientations** under an open embedding of a connected manifold into
itself. -/
theorem localOrientationEquiv_apply [ConnectedSpace P] {h : C(P, P)} (hh : IsOpenEmbedding h)
    (x : P) : hh.localOrientationEquiv x n (oP x) =
      if oP.localIndex oP h x = 1 then oP (h x) else -oP (h x) := by
  have h₁ := oP.localOrientationEquiv_comap_apply hh x
  split_ifs with hx
  · rwa [OrientationCalculus.comap_eq_self_of_localIndex oP hE hh x hx] at h₁
  · rw [OrientationCalculus.comap_eq_neg_of_localIndex oP hE hh x
      ((localIndex_eq_one_or oP oP hE hh x).resolve_left hx),
      HomologicalOrientation.neg_apply,
      IsOpenEmbedding.localOrientationEquiv_neg] at h₁
    rw [← h₁, neg_neg]

include hE hF hB in
/-- **The local index of an embedding of a chart into itself.** Let `b : P → N` and `a : P → Q` be
open embeddings, let `h : P → P` be an open embedding, and let `φ₀` and `φ` be maps from the compact
connected manifold `N` to the connected manifold `Q` with `φ₀ ∘ b = a` and `φ ∘ b ∘ h = a`, whose
fibres over `a u` are single points. The local index of `h` at `u` is the product of the degrees of
`φ₀` and `φ`. -/
theorem localIndex_eq_degree_mul_degree [ConnectedSpace P] [CompactSpace N] [ConnectedSpace Q]
    {b : C(P, N)} (hb : IsOpenEmbedding b) {a : C(P, Q)} (ha : IsOpenEmbedding a)
    {h : C(P, P)} (hh : IsOpenEmbedding h) {φ₀ φ : C(N, Q)}
    (h₀ : φ₀.comp b = a) (h₁ : φ.comp (b.comp h) = a)
    {u : P} (hf₀ : φ₀ ⁻¹' {a u} = {b u}) (hf₁ : φ ⁻¹' {a u} = {b (h u)}) :
    oP.localIndex oP h u = oN.degree oQ hF φ₀ * oN.degree oQ hF φ := by
  have hd {ψ : C(N, Q)} {z : N} (hz : ψ ⁻¹' {a u} = {z}) :
      oN.degree oQ hF ψ = oN.localIndex oQ ψ z := by
    rw [← oN.localDegree_eq_degree oQ hF hB ψ.continuous.isProperMap (a u),
      oN.localDegree_eq_localIndex oQ hF hB ψ hz]
  have e₀ : φ₀ (b u) = a u := DFunLike.congr_fun h₀ u
  have e₁ : φ (b (h u)) = a u := DFunLike.congr_fun h₁ u
  have g₀ := localIndex_comp oP oN oQ hE hF hB φ₀ (preimage_singleton hb u)
    (by rw [e₀, hf₀])
  have g₁ := localIndex_comp oP oN oQ hE hF hB φ (j := b.comp h)
    (preimage_singleton (hb.comp hh : IsOpenEmbedding (b.comp h)) u) (by
      change φ ⁻¹' {φ (b (h u))} = _
      rw [e₁, hf₁]
      rfl)
  have g₂ := localIndex_comp oP oP oN hE hE hF b (preimage_singleton hh u)
    (preimage_singleton hb _)
  rw [h₀, ← hd hf₀] at g₀
  rw [h₁, g₂, show (b.comp h) u = b (h u) from rfl, ← hd hf₁,
    localIndex_eq oP oN hE hF hb (h u) u, g₀] at g₁
  have s₁ := localIndex_eq_one_or oP oN hF hb u
  have s₂ := localIndex_eq_one_or oP oP hE hh u
  have s₃ := localIndex_eq_one_or oP oQ hB ha u
  rw [g₀] at s₃
  rcases s₁ with s₁ | s₁ <;> rcases s₂ with s₂ | s₂ <;> rw [s₁] at g₁ s₃ <;> rw [s₂] at g₁ ⊢ <;>
    rcases s₃ with s₃ | s₃ <;> rw [s₃] at g₁
  all_goals
    simp only [one_mul, neg_mul, neg_neg, mul_one, neg_eq_iff_eq_neg] at s₃ g₁
    rw [s₃]
    omega

end TopComb.EmbeddingIndex
