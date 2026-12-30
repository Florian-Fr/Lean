module

public import TopComb.EquivariantDiagonal.AlmostEmbedding
public import TopComb.Heawood.RadonChains
public import TopComb.CW.MaximalTree
public import TopComb.Nerve.Generalized

/-!
# Continuous almost embeddings induce homological almost embeddings

Let `K` be a simplicial complex of dimension at most `N`, and let `g` be a continuous map from the
polyhedron of `K` to a space `M` such that the images of disjoint faces are disjoint. This is an
almost embedding of `K`; in particular, every injective continuous map has this property. Then there
is a homological almost embedding of `K` in `M` such that the image of every face `σ` is a singular
chain in `g(σ)` (`TopComb.Heawood.VanKampen.exists_isHomologicalAlmostEmbedding`).

If `M` is a manifold of dimension `2k`, then this chain map is a homological `ℤ/2`-embedding
(`TopComb.EquivariantDiagonal.IsHomologicalAlmostEmbedding.isHomologicalEmbedding`).
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree TopComb.Nerve TopComb.EquivariantDiagonal

namespace TopComb.Heawood.VanKampen

set_option backward.isDefEq.respectTransparency false

variable {V M : Type} [TopologicalSpace M] [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- **An almost embedding** of a simplicial complex: a continuous map from the polyhedron that maps
any two points in disjoint faces to different points. -/
def IsAlmostEmbedding (g : C(Poly K, M)) : Prop :=
  ∀ x y : Poly K, Disjoint x.1.1.support y.1.1.support → g x ≠ g y

omit [DecidableEq V] in
/-- An injective continuous map is an almost embedding. -/
theorem isAlmostEmbedding_of_injective {g : C(Poly K, M)} (hg : Function.Injective g) :
    IsAlmostEmbedding g := by
  intro x y h hxy
  obtain rfl := hg hxy
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces x.2).1
  exact Finset.disjoint_left.1 h hv hv

/-- The points of the polyhedron of `K` in the closed face `s`. -/
def closedFace (K : PreAbstractSimplicialComplex V) (s : Finset V) : Set (Poly K) :=
  {x | x.1.1.support ⊆ s}

/-- **Continuous almost embeddings induce homological almost embeddings.** The image of a face `s`
is a singular chain in the image of the closed face. -/
theorem exists_isHomologicalAlmostEmbedding {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {g : C(Poly K, M)} (hg : IsAlmostEmbedding g) :
    ∃ a : ∀ q, Finset V → Chain M q, IsHomologicalAlmostEmbedding K a ∧
      ∀ q, ∀ s ∈ K.faces, s.card = q + 1 → chainSupport (a q s) ⊆ g '' closedFace K s := by
  classical
  let R := (⊤ : AbstractSimplicialComplex V).Realization
  let U : Finset V → Set R := fun s ↦ poly ⊤ (simplexOn (s : Set V))
  have hU : ∀ s : Finset V, s.Nonempty → ContractibleSpace (U s) := fun s hs ↦
    contractibleSpace_poly_simplexOn (Finset.coe_nonempty.2 hs)
  have hmono : ∀ s t : Finset V, s ⊆ t → U s ⊆ U t := fun s t h y hy ↦
    ⟨hy.1, hy.2.trans (Finset.coe_subset.2 h)⟩
  have hx : ∀ v, ∃ x : R, x ∈ U {v} := fun v ↦ by
    have := hU {v} (Finset.singleton_nonempty v)
    exact ⟨_, (Classical.arbitrary (U {v})).2⟩
  choose x hx using hx
  obtain ⟨b, h0, h1, h2⟩ := exists_chain_family (k := N) U hmono x hx fun s hs _ ↦ by
    have := hU s hs
    exact (homologyConnGE_of_connGE (d := N) (connGE_of_contractibleSpace _)).mono (by omega)
  have hK : ∀ s ∈ K.faces, U s ⊆ poly ⊤ K := fun s hs y hy ↦
    (K.isRelLowerSet_faces hs).2 (Finset.coe_subset.1 hy.2) hy.1
  have h3 : ∀ q (s : Finset V), ∃ c : Chain (Poly K) q, s ∈ K.faces → s.card = q + 1 →
      push (incl (poly ⊤ K)) q c = b q s ∧ c ∈ InvolutionDegree.supp (closedFace K s) q := by
    intro q s
    by_cases h : s ∈ K.faces ∧ s.card = q + 1
    swap
    · exact ⟨0, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
    have h4 := hN s h.1
    obtain ⟨c, hc⟩ := mem_supp_iff_exists.1 (h1 q (by omega) s h.2)
    let i : C(U s, Poly K) := ⟨inclusion (hK s h.1), continuous_inclusion _⟩
    refine ⟨push i q c, fun _ _ ↦ ⟨?_, ?_⟩⟩
    · rw [push_push, ← hc]
      rfl
    · exact push_mem_supp (A := univ) (fun y _ ↦ Finset.coe_subset.1 y.2.2) (mem_supp_univ c)
  choose c hc using h3
  have hbd : ∀ q, ∀ s ∈ K.faces, s.card = q + 2 →
      bd (Poly K) q (c (q + 1) s) = ∑ y ∈ s, c q (s.erase y) := by
    intro q s hs hsc
    have h4 := hN s hs
    refine push_incl_injective (poly ⊤ K) q ?_
    rw [← bd_push, (hc (q + 1) s hs hsc).1, h2 q (by omega) s hsc, map_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have h5 : (s.erase y).card = q + 1 := by
      rw [Finset.card_erase_of_mem hy, hsc]
      rfl
    exact ((hc q _ ((K.isRelLowerSet_faces hs).2 (Finset.erase_subset y s)
      (Finset.card_pos.1 (by omega))) h5).1).symm
  have hsupp : ∀ q, ∀ s ∈ K.faces, s.card = q + 1 →
      chainSupport (push g q (c q s)) ⊆ g '' closedFace K s := fun q s hs hsc ↦
    (chainSupport_push_subset g _).trans
      (image_mono (chainSupport_subset_iff.2 (hc q s hs hsc).2))
  refine ⟨fun q s ↦ push g q (c q s), ⟨fun q s hs hsc ↦ ?_, fun v hv ↦ ?_,
    fun p q s hs t ht hp hq h ↦ ?_⟩, hsupp⟩
  · rw [bd_push, hbd q s hs hsc, map_sum]
  · have h4 : augm (push (incl (poly ⊤ K)) 0 (c 0 {v})) = 1 := by
      rw [(hc 0 {v} hv (Finset.card_singleton v)).1, h0, augm, ev_simplexChain]
    rw [ev_push] at h4 ⊢
    exact h4
  · refine Disjoint.mono (hsupp p s hs hp) (hsupp q t ht hq) (disjoint_left.2 ?_)
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
    exact hg z y (h.symm.mono hz hy) hyz

end TopComb.Heawood.VanKampen
