module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TopComb.Rigidity.Manifolds
public import TopComb.ShellabilityObstructions.Families

/-!
# Obstructions to shellability

An *obstruction to shellability* is a simplicial complex that is not shellable, although all its
proper induced subcomplexes are (`TopComb.ShellabilityObstructions.IsObstruction`). Shellings need
not be pure.

* `TopComb.ShellabilityObstructions.exists_isObstruction`: every finite complex that is not
  shellable has an induced subcomplex that is an obstruction.
* `TopComb.ShellabilityObstructions.isObstruction_stanleyComplex`: **in each dimension `d ≥ 1` there
  is an obstruction** (R. P. Stanley), with `d + 3` vertices. Two simplices of dimension `d` with
  `d - 1` common vertices are added to the skeleton of dimension `d - 1` of a simplex.
* `TopComb.ShellabilityObstructions.not_isObstruction_of_two_facets`: **a complex in which each face
  that is not a facet lies in at least two facets is not an obstruction**. In particular
  pseudomanifolds and triangulations of closed manifolds are not obstructions.
* `TopComb.ShellabilityObstructions.isNonpureShellable_of_isPure_restrict`: **a complex is shellable
  if all its proper induced subcomplexes are pure**. For instance this holds for the complexes of
  independent sets of matroids.
* `TopComb.ShellabilityObstructions.IsPurityObstruction.ncard_vertices`: **obstructions to purity of
  dimension `d` have `d + 2` vertices**, and they exist for each `d ≥ 1`
  (`TopComb.ShellabilityObstructions.isPurityObstruction_skeletonWithFace`).

## References

* M. L. Wachs, *Obstructions to shellability*, arXiv:math/9707216.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.ShellabilityObstructions

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- An **obstruction to shellability** (M. L. Wachs) is a complex that is not shellable, in the
sense of not necessarily pure shellings, although its induced subcomplexes on all proper subsets of
the set of vertices are shellable. -/
structure IsObstruction (K : PreAbstractSimplicialComplex V) : Prop where
  not_shellable : ¬ IsNonpureShellable K
  shellable_restrict : ∀ S ⊂ K.vertices, IsNonpureShellable (K.restrict S)

/-- For induced subcomplexes on the same type of vertices, and for arbitrary sets that do not
contain all vertices. -/
theorem isObstruction_iff : IsObstruction K ↔ ¬ IsNonpureShellable K ∧
    ∀ S : Set V, ¬ K.vertices ⊆ S → IsNonpureShellable (subcomplexOn K S) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun S hS => ?_⟩
    rw [← subcomplexOn_inter_vertices, ← isNonpureShellable_restrict_iff_subcomplexOn]
    refine h2 _ ⟨Set.inter_subset_right, fun h => hS (h.trans Set.inter_subset_left)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun S hS => isNonpureShellable_restrict_iff_subcomplexOn.mpr (h2 S hS.2)⟩

theorem IsObstruction.subcomplexOn (hK : IsObstruction K) {S : Set V} (hS : ¬ K.vertices ⊆ S) :
    IsNonpureShellable (subcomplexOn K S) := (isObstruction_iff.mp hK).2 S hS

/-- The set of vertices of an obstruction is finite. -/
theorem IsObstruction.finite_vertices (hK : IsObstruction K) : K.vertices.Finite := by
  classical
  rcases K.vertices.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exact h ▸ Set.finite_empty
  · have h := (hK.subcomplexOn (S := {v}ᶜ) fun h => h hv rfl).finite_faces
    have h' := finite_vertices_of_finite_faces h
    rw [vertices_subcomplexOn] at h'
    refine (h'.insert v).subset fun x hx => ?_
    by_cases hxv : x = v
    · exact .inl hxv
    · exact .inr ⟨hx, hxv⟩

/-- **Every finite complex that is not shellable contains an obstruction** as an induced
subcomplex. -/
theorem exists_isObstruction (hK : K.vertices.Finite) (h : ¬ IsNonpureShellable K) :
    ∃ S ⊆ K.vertices, IsObstruction (subcomplexOn K S) ∧ (subcomplexOn K S).vertices = S := by
  have hf : {S : Set V | S ⊆ K.vertices ∧ ¬ IsNonpureShellable (subcomplexOn K S)}.Finite :=
    hK.finite_subsets.subset fun S hS => hS.1
  obtain ⟨S, hS, hmin⟩ := hf.exists_minimal
    ⟨K.vertices, Set.Subset.rfl, by rwa [subcomplexOn_eq_self Set.Subset.rfl]⟩
  have hv : (subcomplexOn K S).vertices = S := by
    rw [vertices_subcomplexOn, Set.inter_eq_right.mpr hS.1]
  refine ⟨S, hS.1, isObstruction_iff.mpr ⟨hS.2, fun U hU => ?_⟩, hv⟩
  rw [hv] at hU
  rw [subcomplexOn_subcomplexOn]
  by_contra hn
  exact hU ((hmin ⟨Set.inter_subset_left.trans hS.1, hn⟩ Set.inter_subset_left).trans
    Set.inter_subset_right)

section

variable [DecidableEq V]

/-- The union of a face of the link and the vertex `v`. -/
theorem mem_link_singleton {v : V} {σ : Finset V} :
    σ ∈ link K {v} ↔ σ.Nonempty ∧ v ∉ σ ∧ insert v σ ∈ K := by
  rw [mem_link_nonempty, disjoint_singleton_right, union_comm, ← insert_eq]

/-- If each face that is not a facet lies in two facets, no facet of a link is a facet of the
complex without the vertex. -/
theorem not_maximal_of_two_facets (h : ∀ σ ∈ K, ¬ Maximal (· ∈ K) σ →
      ∃ F G, F ≠ G ∧ Maximal (· ∈ K) F ∧ Maximal (· ∈ K) G ∧ σ ⊆ F ∧ σ ⊆ G) {v : V} {σ : Finset V}
    (hσ : Maximal (· ∈ link K {v}) σ) : ¬ Maximal (· ∈ subcomplexOn K {v}ᶜ) σ := by
  intro hmax
  obtain ⟨hne, hv, hK⟩ := mem_link_singleton.mp hσ.1
  have hnm : ¬ Maximal (· ∈ K) σ := fun hm =>
    hv (hm.2 hK (subset_insert _ _) (mem_insert_self _ _))
  -- facets of `K` that contain `σ` are equal to `insert v σ`
  have key : ∀ F, Maximal (· ∈ K) F → σ ⊆ F → F = insert v σ := by
    intro F hF hsub
    by_cases hvF : v ∈ F
    · have hl : F.erase v ∈ link K {v} := mem_link_singleton.mpr
        ⟨hne.mono (subset_erase.mpr ⟨hsub, hv⟩), notMem_erase _ _, by
          rw [insert_erase hvF]; exact hF.1⟩
      have := hσ.2 hl (subset_erase.mpr ⟨hsub, hv⟩)
      refine Subset.antisymm ?_ (insert_subset hvF hsub)
      rw [← insert_erase hvF]
      exact insert_subset_insert v this
    · have : F ⊆ σ := hmax.2 ⟨hF.1, fun x hx e => hvF (Set.mem_singleton_iff.mp e ▸ hx)⟩ hsub
      exact absurd (Subset.antisymm hsub this ▸ hF) hnm
  obtain ⟨F, G, hne', hF, hG, h1, h2⟩ := h σ hmax.1.1 hnm
  exact hne' ((key F hF h1).trans (key G hG h2).symm)

/-- **Theorem 7 of arXiv:math/9707216** (M. L. Wachs), as a criterion for shellability. Let `K` be
finite, and let each face that is not a facet lie in at least two facets. If all proper induced
subcomplexes of `K` are shellable, then `K` is shellable. -/
theorem isNonpureShellable_of_two_facets (hfin : K.vertices.Finite)
    (h : ∀ σ ∈ K, ¬ Maximal (· ∈ K) σ →
      ∃ F G, F ≠ G ∧ Maximal (· ∈ K) F ∧ Maximal (· ∈ K) G ∧ σ ⊆ F ∧ σ ⊆ G)
    (hS : ∀ S : Set V, ¬ K.vertices ⊆ S → IsNonpureShellable (subcomplexOn K S)) :
    IsNonpureShellable K := by
  induction hn : K.vertices.ncard using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    rcases K.vertices.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · convert isNonpureShellable_bot (V := V)
      refine eq_bot_iff.mpr fun σ hσ => ?_
      obtain ⟨x, hx⟩ := face_nonempty hσ
      exact (he ▸ subset_vertices hσ hx : x ∈ (∅ : Set V)).elim
    have hsub := vertices_link_subset (K := K) v
    refine isNonpureShellable_of_link (v := v)
      (isNonpureShellable_restrict_iff_subcomplexOn.mpr (hS _ fun h => h hv rfl))
      (ih _ ?_ (hfin.subset (hsub.trans Set.sdiff_subset)) ?_ ?_ rfl)
      fun σ hσ => not_maximal_of_two_facets h hσ
    · rw [← hn]
      exact Set.ncard_lt_ncard ⟨hsub.trans Set.sdiff_subset, fun h => (hsub (h hv)).2 rfl⟩ hfin
    · -- facets of the link and facets of `K` that contain `v`
      have key : ∀ F, Maximal (· ∈ K) F → v ∈ F → (F.erase v).Nonempty →
          Maximal (· ∈ link K {v}) (F.erase v) := by
        intro F hF hvF hne
        refine ⟨mem_link_singleton.mpr ⟨hne, notMem_erase _ _, by
          rw [insert_erase hvF]; exact hF.1⟩, fun τ hτ hle => ?_⟩
        obtain ⟨-, hvτ, hτK⟩ := mem_link_singleton.mp hτ
        refine subset_erase.mpr ⟨(subset_insert v τ).trans (hF.2 hτK ?_), hvτ⟩
        rw [← insert_erase hvF]
        exact insert_subset_insert v hle
      intro σ hσ hnm
      obtain ⟨hne, hvσ, hσK⟩ := mem_link_singleton.mp hσ
      have hnm' : ¬ Maximal (· ∈ K) (insert v σ) := fun hm => hnm (by
        have := key _ hm (mem_insert_self _ _)
        rw [erase_insert hvσ] at this
        exact this hne)
      obtain ⟨F, G, hne', hF, hG, h1, h2⟩ := h _ hσK hnm'
      obtain ⟨hvF, hσF⟩ := insert_subset_iff.mp h1
      obtain ⟨hvG, hσG⟩ := insert_subset_iff.mp h2
      have hσF' := subset_erase.mpr ⟨hσF, hvσ⟩
      have hσG' := subset_erase.mpr ⟨hσG, hvσ⟩
      refine ⟨F.erase v, G.erase v, fun e => hne' ?_, key F hF hvF (hne.mono hσF'),
        key G hG hvG (hne.mono hσG'), hσF', hσG'⟩
      rw [← insert_erase hvF, ← insert_erase hvG, e]
    · intro S hS'
      rw [subcomplexOn_link]
      refine IsNonpureShellable.link_singleton (hS _ fun h => hS' fun x hx => ?_) v
      exact (h (hsub hx).1).resolve_left (hsub hx).2

/-- **Theorem 7 of arXiv:math/9707216** (M. L. Wachs). A simplicial complex in which each face that
is not a facet lies in at least two facets is not an obstruction to shellability. -/
theorem not_isObstruction_of_two_facets (h : ∀ σ ∈ K, ¬ Maximal (· ∈ K) σ →
      ∃ F G, F ≠ G ∧ Maximal (· ∈ K) F ∧ Maximal (· ∈ K) G ∧ σ ⊆ F ∧ σ ⊆ G) :
    ¬ IsObstruction K := fun hK =>
  hK.not_shellable (isNonpureShellable_of_two_facets hK.finite_vertices h
    (isObstruction_iff.mp hK).2)

/-! ### Complexes with pure induced subcomplexes -/

omit [DecidableEq V] in
theorem isPure_restrict_iff_subcomplexOn {S : Set V} {n : ℕ} :
    (K.restrict S).IsPure n ↔ (subcomplexOn K S).IsPure n := by
  classical
  rw [isPure_iff, isPure_iff]
  constructor
  · intro h σ hσ
    obtain ⟨σ', rfl⟩ : ∃ σ' : Finset S, σ'.map (Function.Embedding.subtype (· ∈ S)) = σ :=
      ⟨σ.subtype (· ∈ S), subtype_map_of_mem fun x hx => hσ.2 hx⟩
    obtain ⟨τ, hτ, hle, hc⟩ := h σ' ((mem_restrict_iff_map K S σ').mpr hσ.1)
    refine ⟨τ.map (Function.Embedding.subtype (· ∈ S)), ⟨(mem_restrict_iff_map K S τ).mp hτ, ?_⟩,
      map_subset_map.mpr hle, by rw [card_map, hc]⟩
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp (mem_coe.mp hx)
    exact y.2
  · intro h σ hσ
    have hσS : ((σ.map (Function.Embedding.subtype (· ∈ S)) : Finset V) : Set V) ⊆ S := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      exact y.2
    obtain ⟨τ, hτ, hle, hc⟩ := h (σ.map (Function.Embedding.subtype (· ∈ S)))
      ⟨(mem_restrict_iff_map K S σ).mp hσ, hσS⟩
    have he : (τ.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = τ :=
      subtype_map_of_mem fun x hx => hτ.2 hx
    refine ⟨τ.subtype (· ∈ S), (mem_restrict_iff_map _ _ _).mpr (by rw [he]; exact hτ.1), ?_, ?_⟩
    · rw [← map_subset_map (f := Function.Embedding.subtype (· ∈ S)), he]
      exact hle
    · rw [← card_map (Function.Embedding.subtype (· ∈ S)), he, hc]

/-- **Proposition 8 of arXiv:math/9707216** (M. L. Wachs). A finite simplicial complex is shellable
if each proper induced subcomplex is pure, of a dimension that may depend on the subcomplex. -/
theorem isNonpureShellable_of_isPure_restrict (hfin : K.vertices.Finite)
    (h : ∀ S ⊂ K.vertices, ∃ n, (K.restrict S).IsPure n) : IsNonpureShellable K := by
  have h' : ∀ S : Set V, ¬ K.vertices ⊆ S → ∃ n, (subcomplexOn K S).IsPure n := fun S hS => by
    obtain ⟨n, hn⟩ := h (S ∩ K.vertices)
      ⟨Set.inter_subset_right, fun h => hS (h.trans Set.inter_subset_left)⟩
    exact ⟨n, by rwa [isPure_restrict_iff_subcomplexOn, subcomplexOn_inter_vertices] at hn⟩
  clear h
  induction hn : K.vertices.ncard using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    rcases eq_or_ne K ⊥ with rfl | hne
    · exact isNonpureShellable_bot
    have hff := finite_faces_of_finite_vertices hfin
    obtain ⟨F, hF, hmax⟩ := Set.exists_max_image K.faces Finset.card hff (by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      exact hne (eq_bot_iff.mpr fun σ hσ => (hc ▸ hσ : σ ∈ (∅ : Set (Finset V))).elim))
    by_cases hFv : K.vertices ⊆ F
    · exact isNonpureShellable_of_simplex hF fun σ hσ => coe_subset.mp
        ((subset_vertices hσ).trans hFv)
    obtain ⟨v, hv, hvF⟩ := Set.not_subset.mp hFv
    have hvF' : v ∉ F := hvF
    have hlt : ∀ L : PreAbstractSimplicialComplex V, L.vertices ⊆ K.vertices \ {v} →
        L.vertices.ncard < n := fun L hL => hn ▸ Set.ncard_lt_ncard
      ⟨hL.trans Set.sdiff_subset, fun h => (hL (h hv)).2 rfl⟩ hfin
    have hdel : (subcomplexOn K {v}ᶜ).vertices ⊆ K.vertices \ {v} := by
      rw [vertices_subcomplexOn]
      exact fun x hx => hx
    have hsub := vertices_link_subset (K := K) v
    refine isNonpureShellable_of_link (v := v) (isNonpureShellable_restrict_iff_subcomplexOn.mpr
      (ih _ (hlt _ hdel) (hfin.subset (hdel.trans Set.sdiff_subset)) (fun S _ => ?_) rfl))
      (ih _ (hlt _ hsub) (hfin.subset (hsub.trans Set.sdiff_subset)) (fun S hS => ?_) rfl) ?_
    · rw [subcomplexOn_subcomplexOn]
      exact h' _ fun h => (h hv).1 rfl
    · rw [subcomplexOn_link]
      obtain ⟨m, hm⟩ := h' (insert v S) fun h => hS fun x hx =>
        (h (hsub hx).1).resolve_left (hsub hx).2
      exact ⟨_, hm.link⟩
    · intro σ hσ hm
      obtain ⟨m, hpure⟩ := h' {v}ᶜ fun h => h hv rfl
      have hF' : F ∈ subcomplexOn K {v}ᶜ :=
        ⟨hF, fun x hx e => hvF (Set.mem_singleton_iff.mp e ▸ hx)⟩
      have h1 := hpure.card_le hF'
      have h2 := hpure.card_eq_of_maximal hm
      obtain ⟨-, hvσ, hσK⟩ := mem_link_singleton.mp hσ.1
      have h3 := hmax _ hσK
      rw [card_insert_of_notMem hvσ] at h3
      omega

/-- An **obstruction to purity** (M. L. Wachs) is a complex that is not pure although all its proper
induced subcomplexes are pure. -/
structure IsPurityObstruction (K : PreAbstractSimplicialComplex V) : Prop where
  not_pure : ¬ ∃ n, K.IsPure n
  pure_restrict : ∀ S ⊂ K.vertices, ∃ n, (K.restrict S).IsPure n

omit [DecidableEq V] in
theorem dimension_eq_iff {d : ℕ} : dimension K = d ↔
    (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∃ σ ∈ K, σ.card = d + 1 := by
  constructor
  · intro h
    refine ⟨fun σ hσ => ?_, exists_face_card_eq_of_dimension_eq h⟩
    have := le_dimension hσ
    rw [h] at this
    have : σ.card - 1 ≤ d := by exact_mod_cast this
    omega
  · rintro ⟨h1, σ, hσ, hc⟩
    refine le_antisymm (dimension_le_iff.mpr fun τ hτ => ?_) ?_
    · have := h1 τ hτ
      exact_mod_cast (by omega : τ.card - 1 ≤ d)
    · simpa [hc] using le_dimension hσ

/-- **Proposition 9 of arXiv:math/9707216** (M. L. Wachs), first part. An obstruction to purity of
dimension `d` with finitely many vertices has exactly `d + 2` vertices. -/
theorem IsPurityObstruction.ncard_vertices (hK : IsPurityObstruction K)
    (hfin : K.vertices.Finite) {d : ℕ} (hd : dimension K = d) : K.vertices.ncard = d + 2 := by
  obtain ⟨hle, F, hF, hFc⟩ := dimension_eq_iff.mp hd
  have hFv := subset_vertices hF
  have hFn : ((F : Set V)).ncard = d + 1 := by rw [Set.ncard_coe_finset, hFc]
  have hpure : ∀ S : Set V, ¬ K.vertices ⊆ S → (∃ G ∈ subcomplexOn K S, G.card = d + 1) →
      (subcomplexOn K S).IsPure d := by
    intro S hS ⟨G, hG, hGc⟩
    obtain ⟨n, hn⟩ := hK.pure_restrict (S ∩ K.vertices)
      ⟨Set.inter_subset_right, fun h => hS (h.trans Set.inter_subset_left)⟩
    rw [isPure_restrict_iff_subcomplexOn, subcomplexOn_inter_vertices] at hn
    obtain ⟨τ, hτ, hsub, hc⟩ := hn.exists_coface hG
    have := hle τ hτ.1
    have := card_le_card hsub
    rwa [show n = d by omega] at hn
  have hne : ¬ K.vertices ⊆ F := fun h => hK.not_pure ⟨d, isPure_iff.mpr fun σ hσ =>
    ⟨F, hF, coe_subset.mp ((subset_vertices hσ).trans h), hFc⟩⟩
  have hge : d + 1 < K.vertices.ncard := hFn ▸ Set.ncard_lt_ncard ⟨hFv, hne⟩ hfin
  by_contra hn
  refine hK.not_pure ⟨d, isPure_iff.mpr fun σ hσ => ?_⟩
  obtain ⟨v, hv, hvF⟩ := Set.not_subset.mp hne
  have hcompl : ∀ τ ∈ K, v ∉ τ → τ ∈ subcomplexOn K {v}ᶜ := fun τ hτ hvτ =>
    ⟨hτ, fun x hx e => hvτ (Set.mem_singleton_iff.mp e ▸ hx)⟩
  have hdel := hpure {v}ᶜ (fun h => h hv rfl) ⟨F, hcompl F hF hvF, hFc⟩
  by_cases hvσ : v ∈ σ
  swap
  · obtain ⟨τ, hτ, hsub, hc⟩ := hdel.exists_coface (hcompl σ hσ hvσ)
    exact ⟨τ, hτ.1, hsub, hc⟩
  -- a face with `d + 1` elements that contains `σ \ {v}` and not `v`
  obtain ⟨H, hH, hsub, hHc⟩ : ∃ H ∈ K, σ.erase v ⊆ H ∧ H.card = d + 1 := by
    rcases (σ.erase v).eq_empty_or_nonempty with he | hne'
    · exact ⟨F, hF, he ▸ empty_subset _, hFc⟩
    · obtain ⟨τ, hτ, hsub, hc⟩ := hdel.exists_coface (hcompl _
        (mem_of_subset hσ (erase_subset _ _) hne') (notMem_erase _ _))
      exact ⟨τ, hτ.1, hsub, hc⟩
  have hnot : ¬ K.vertices ⊆ ((insert v H : Finset V) : Set V) := fun h => by
    have h1 := Set.ncard_le_ncard h (finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have := card_insert_le v H
    omega
  obtain ⟨τ, hτ, hsub', hc⟩ := (hpure _ hnot ⟨H, ⟨hH, coe_subset.mpr (subset_insert _ _)⟩,
    hHc⟩).exists_coface (σ := σ) ⟨hσ, coe_subset.mpr ((insert_erase hvσ).symm.subset.trans
      (insert_subset_insert v hsub))⟩
  exact ⟨τ, hτ.1, hsub', hc⟩

end

/-! ### Skeleta of simplices with additional faces -/

/-- The nonempty subsets of `U` that have at most `d` elements or are contained in a set of the
family `𝒜`. -/
def skeletonWith (U : Set V) (d : ℕ) (𝒜 : Set (Finset V)) : PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ (σ : Set V) ⊆ U ∧ (σ.card ≤ d ∨ ∃ A ∈ 𝒜, σ ⊆ A)}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, (coe_subset.mpr hτσ).trans hσ.2.1,
    hσ.2.2.imp (card_le_card hτσ).trans fun ⟨A, hA, h⟩ => ⟨A, hA, hτσ.trans h⟩⟩⟩

theorem mem_skeletonWith {U : Set V} {d : ℕ} {𝒜 : Set (Finset V)} {σ : Finset V} :
    σ ∈ skeletonWith U d 𝒜 ↔ σ.Nonempty ∧ (σ : Set V) ⊆ U ∧ (σ.card ≤ d ∨ ∃ A ∈ 𝒜, σ ⊆ A) :=
  Iff.rfl

theorem vertices_skeletonWith {U : Set V} {d : ℕ} (hd : 1 ≤ d) (𝒜 : Set (Finset V)) :
    (skeletonWith U d 𝒜).vertices = U := by
  ext v
  rw [mem_vertices, mem_skeletonWith]
  simp [hd]

/-- Induced subcomplexes of skeleta with additional faces. Additional faces that are not contained
in the set `S` may be omitted if they have at most `d + 1` elements. -/
theorem subcomplexOn_skeletonWith {U S : Set V} {d : ℕ} {𝒜 : Set (Finset V)}
    (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ d + 1) : subcomplexOn (skeletonWith U d 𝒜) S =
      skeletonWith (U ∩ S) d {A ∈ 𝒜 | (A : Set V) ⊆ S} := by
  refine SetLike.ext fun σ => ?_
  rw [mem_subcomplexOn, mem_skeletonWith, mem_skeletonWith, Set.subset_inter_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, ⟨h2, h4⟩, ?_⟩
    rcases le_or_gt σ.card d with hc | hc
    · exact .inl hc
    · obtain ⟨A, hA, hsub⟩ := h3.resolve_left (by omega)
      have := eq_of_subset_of_card_le hsub (by have := h𝒜 A hA; omega)
      exact .inr ⟨A, ⟨hA, this ▸ h4⟩, hsub⟩
  · rintro ⟨h1, ⟨h2, h4⟩, h3⟩
    exact ⟨⟨h1, h2, h3.imp_right fun ⟨A, hA, h⟩ => ⟨A, hA.1, h⟩⟩, h4⟩

/-- The induced subcomplexes of a skeleton of a simplex are pure. -/
theorem exists_isPure_skeletonWith_empty {U : Set V} (hU : U.Finite) (d : ℕ) :
    ∃ n, (skeletonWith U d (∅ : Set (Finset V))).IsPure n := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, isPure_iff.mpr fun σ hσ => ?_⟩
    have h1 := hσ.1.card_pos
    have h2 := hσ.2.2.resolve_right (by simp)
    omega
  rcases U.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, isPure_iff.mpr fun σ hσ => ?_⟩
    obtain ⟨x, hx⟩ := hσ.1
    exact (hσ.2.1 hx).elim
  have hpos : 0 < hU.toFinset.card := card_pos.mpr (hU.toFinset_nonempty.mpr hne)
  refine ⟨min d hU.toFinset.card - 1, isPure_iff.mpr fun σ hσ => ?_⟩
  have h2 := hσ.2.2.resolve_right (by simp)
  have hsub : σ ⊆ hU.toFinset := fun x hx => hU.mem_toFinset.mpr (hσ.2.1 hx)
  obtain ⟨τ, h3, h4, h5⟩ := exists_subsuperset_card_eq hsub (le_min h2 (card_le_card hsub))
    (min_le_right d _)
  refine ⟨τ, ⟨hσ.1.mono h3, fun x hx => hU.mem_toFinset.mp (h4 hx), .inl ?_⟩, h3, by omega⟩
  exact h5.le.trans (min_le_left _ _)

/-- Skeleta of simplices are shellable. -/
theorem isNonpureShellable_skeletonWith_empty {U : Set V} (hU : U.Finite) (d : ℕ) :
    IsNonpureShellable (skeletonWith U d (∅ : Set (Finset V))) := by
  classical
  have hv : (skeletonWith U d (∅ : Set (Finset V))).vertices ⊆ U := fun x hx =>
    (mem_skeletonWith.mp hx).2.1 (by simp)
  refine isNonpureShellable_of_isPure_restrict (hU.subset hv) fun S _ => ?_
  obtain ⟨n, hn⟩ := exists_isPure_skeletonWith_empty (hU.inter_of_left S) d
  refine ⟨n, isPure_restrict_iff_subcomplexOn.mpr ?_⟩
  rw [subcomplexOn_skeletonWith (by simp)]
  simpa using hn

/-- The `(d - 1)`-dimensional skeleton of a simplex with at most `d + 2` vertices together with one
face of dimension `d` is shellable. -/
theorem isNonpureShellable_skeletonWith_singleton {U : Set V} (hU : U.Finite) {d : ℕ}
    (hUc : U.ncard ≤ d + 2) {A : Finset V} (hA : (A : Set V) ⊆ U) (hAc : A.card = d + 1) :
    IsNonpureShellable (skeletonWith U d {A}) := by
  classical
  have hAK : A ∈ skeletonWith U d {A} :=
    ⟨card_pos.mp (by omega), hA, .inr ⟨A, rfl, Subset.rfl⟩⟩
  by_cases hUA : U ⊆ A
  · exact isNonpureShellable_of_simplex hAK fun σ hσ => coe_subset.mp (hσ.2.1.trans hUA)
  obtain ⟨u, hu, huA⟩ := Set.not_subset.mp hUA
  have huA' : u ∉ A := huA
  have hUeq : U = insert u (A : Set V) := by
    refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hu hA) ?_ hU).symm
    rw [← coe_insert, Set.ncard_coe_finset, card_insert_of_notMem huA']
    omega
  have hdel : ∀ σ ∈ subcomplexOn (skeletonWith U d {A}) {u}ᶜ, σ ⊆ A := fun σ hσ x hx => by
    have h1 := hσ.1.2.1 hx
    rw [hUeq] at h1
    exact h1.resolve_left (hσ.2 hx)
  have hAdel : A ∈ subcomplexOn (skeletonWith U d {A}) {u}ᶜ :=
    ⟨hAK, fun x hx e => huA (Set.mem_singleton_iff.mp e ▸ hx)⟩
  have hlink : link (skeletonWith U d {A}) {u} =
      skeletonWith (A : Set V) (d - 1) (∅ : Set (Finset V)) := by
    refine SetLike.ext fun σ => ?_
    rw [mem_link_singleton, mem_skeletonWith, mem_skeletonWith]
    constructor
    · rintro ⟨h1, h2, -, h3, h4⟩
      refine ⟨h1, fun x hx => ?_, .inl ?_⟩
      · have := h3 (mem_coe.mpr (mem_insert_of_mem hx))
        rw [hUeq] at this
        exact this.resolve_left fun e => h2 (e ▸ hx)
      · rcases h4 with h4 | ⟨B, hB, h4⟩
        · rw [card_insert_of_notMem h2] at h4
          omega
        · exact (huA' (Set.mem_singleton_iff.mp hB ▸ h4 (mem_insert_self _ _))).elim
    · rintro ⟨h1, h2, h3⟩
      have hc := h3.resolve_right (by simp)
      have hpos := h1.card_pos
      have huσ : u ∉ σ := fun h => huA (h2 h)
      refine ⟨h1, huσ, insert_nonempty _ _, ?_, .inl ?_⟩
      · rw [coe_insert]
        exact Set.insert_subset hu (h2.trans hA)
      · rw [card_insert_of_notMem huσ]
        omega
  refine isNonpureShellable_of_link (v := u) (isNonpureShellable_restrict_iff_subcomplexOn.mpr
    (isNonpureShellable_of_simplex hAdel hdel)) ?_ fun σ hσ hm => ?_
  · rw [hlink]
    exact isNonpureShellable_skeletonWith_empty A.finite_toSet _
  · have h1 := hm.2 hAdel (hdel σ hm.1)
    have h2 := hσ.1
    rw [hlink, mem_skeletonWith] at h2
    have h3 := h2.2.2.resolve_right (by simp)
    have h4 := card_le_card h1
    omega

/-- **The example of R. P. Stanley** (Proposition 1 of arXiv:math/9707216): the skeleton of
dimension `d - 1` of the simplex with the `d + 3` vertices `0, …, d + 2`, together with the two
faces `{0, …, d}` and `{2, …, d + 2}` of dimension `d`. -/
def stanleyComplex (d : ℕ) : PreAbstractSimplicialComplex (Fin (d + 3)) :=
  skeletonWith Set.univ d {univ.filter fun i => i.1 ≤ d, univ.filter fun i => 2 ≤ i.1}

theorem card_filter_le_fin (d : ℕ) : (univ.filter fun i : Fin (d + 3) => i.1 ≤ d).card = d + 1 := by
  have := Fin.card_filter_val_lt (n := d + 3) (m := d + 1)
  simp only [Nat.lt_succ_iff] at this
  omega

theorem card_filter_ge_fin (d : ℕ) : (univ.filter fun i : Fin (d + 3) => 2 ≤ i.1).card = d + 1 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (d + 3))))
    (fun i => i.1 < 2)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  simp only [not_lt] at h
  omega

theorem dimension_stanleyComplex (d : ℕ) : dimension (stanleyComplex d) = d := by
  refine dimension_eq_iff.mpr ⟨?_, univ.filter fun i => i.1 ≤ d, ⟨⟨0, by simp⟩, Set.subset_univ _,
    .inr ⟨_, .inl rfl, Subset.rfl⟩⟩, card_filter_le_fin d⟩
  rintro σ ⟨-, -, h | ⟨A, rfl | rfl, h⟩⟩
  · omega
  · exact (card_le_card h).trans (card_filter_le_fin d).le
  · exact (card_le_card h).trans (card_filter_ge_fin d).le

theorem vertices_stanleyComplex {d : ℕ} (hd : 1 ≤ d) : (stanleyComplex d).vertices = Set.univ :=
  vertices_skeletonWith hd _

/-- **There are obstructions to shellability in each dimension** `d ≥ 1` (R. P. Stanley, see
Proposition 1 of M. L. Wachs, arXiv:math/9707216). -/
theorem isObstruction_stanleyComplex {d : ℕ} (hd : 1 ≤ d) : IsObstruction (stanleyComplex d) := by
  set A : Finset (Fin (d + 3)) := univ.filter fun i => i.1 ≤ d with hA
  set B : Finset (Fin (d + 3)) := univ.filter fun i => 2 ≤ i.1 with hB
  have hAc : A.card = d + 1 := card_filter_le_fin d
  have hBc : B.card = d + 1 := card_filter_ge_fin d
  have hdim := (dimension_eq_iff.mp (dimension_stanleyComplex d)).1
  have hAB : (A ∩ B).card ≤ d - 1 := by
    have h1 : (A \ B).card ≥ 2 := by
      have : ({0, 1} : Finset (Fin (d + 3))) ⊆ A \ B := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        simp only [hA, hB, mem_sdiff, mem_filter, mem_univ, true_and]
        rcases hx with rfl | rfl
        · simp
        · simpa using hd
      calc 2 = ({0, 1} : Finset (Fin (d + 3))).card := by
            rw [card_pair]
            simp
        _ ≤ _ := card_le_card this
    have h2 := card_sdiff_add_card_inter A B
    omega
  refine isObstruction_iff.mpr ⟨fun h => ?_, fun S hS => ?_⟩
  · obtain ⟨T, hT, hTK⟩ := isNonpureShellable_iff_exists_family.mp h
    have hmax : ∀ F ∈ stanleyComplex d, F.card = d + 1 → F ∈ T := fun F hF hc =>
      (hT.mem_iff_maximal hTK).mpr ⟨hF, fun σ hσ hle =>
        (eq_of_subset_of_card_le hle (by rw [hc]; exact hdim σ hσ)).symm.subset⟩
    have hmem : ∀ F ∈ T, F ∈ stanleyComplex d := fun F hF => ((hT.mem_iff_maximal hTK).mp hF).1
    have hAT : A ∈ T := hmax A ⟨card_pos.mp (by omega), Set.subset_univ _,
      .inr ⟨A, .inl rfl, Subset.rfl⟩⟩ hAc
    have hBT : B ∈ T := hmax B ⟨card_pos.mp (by omega), Set.subset_univ _,
      .inr ⟨B, .inr rfl, Subset.rfl⟩⟩ hBc
    have htop : ∀ F ∈ T.filter (fun F => F.card = d + 1), F = A ∨ F = B := by
      intro F hF
      obtain ⟨hF, hc⟩ := mem_filter.mp hF
      rcases (hmem F hF).2.2 with h | ⟨C, rfl | rfl, h⟩
      · omega
      · exact .inl (eq_of_subset_of_card_le h (by omega))
      · exact .inr (eq_of_subset_of_card_le h (by omega))
    obtain ⟨F, hF, H, hH, hne, x, hx, hs⟩ :=
      (hT.filter_card (n := d + 1) fun F hF => hdim F (hmem F hF)).exists_adjacent
        (mem_filter.mpr ⟨hAT, hAc⟩) (mem_filter.mpr ⟨hBT, hBc⟩) fun e => by
          rw [e, inter_self] at hAB
          omega
    have h1 : F.erase x ⊆ F ∩ H := fun y hy =>
      mem_inter.mpr ⟨mem_of_mem_erase hy, hs y (mem_of_mem_erase hy) (ne_of_mem_erase hy)⟩
    have h2 := card_le_card h1
    rw [card_erase_of_mem hx, (mem_filter.mp hF).2] at h2
    have h3 : (F ∩ H).card ≤ d - 1 := by
      rcases htop F hF with rfl | rfl <;> rcases htop H hH with rfl | rfl
      · exact absurd rfl hne
      · exact hAB
      · rwa [inter_comm]
      · exact absurd rfl hne
    omega
  · rw [vertices_stanleyComplex hd, Set.univ_subset_iff] at hS
    have hSc : S.ncard ≤ d + 2 := by
      have := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hS) Set.finite_univ
      rw [Set.ncard_univ, Nat.card_fin] at this
      omega
    rw [stanleyComplex, subcomplexOn_skeletonWith, Set.univ_inter]
    swap
    · rintro C (rfl | rfl)
      · exact hAc.le
      · exact hBc.le
    by_cases h1 : (A : Set (Fin (d + 3))) ⊆ S
    · have h2 : ¬ (B : Set (Fin (d + 3))) ⊆ S := fun h2 => hS (Set.eq_univ_of_forall fun i => by
        rcases le_or_gt 2 i.1 with hi | hi
        · exact h2 (by simpa [hB] using hi)
        · exact h1 (by simp only [hA, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]; omega))
      rw [show {C ∈ ({A, B} : Set (Finset (Fin (d + 3)))) | (C : Set (Fin (d + 3))) ⊆ S} = {A} by
        ext C
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · exact (h2 h).elim
        · rintro rfl
          exact ⟨.inl rfl, h1⟩]
      exact isNonpureShellable_skeletonWith_singleton (Set.toFinite S) hSc h1 hAc
    by_cases h2 : (B : Set (Fin (d + 3))) ⊆ S
    · rw [show {C ∈ ({A, B} : Set (Finset (Fin (d + 3)))) | (C : Set (Fin (d + 3))) ⊆ S} = {B} by
        ext C
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact (h1 h).elim
          · rfl
        · rintro rfl
          exact ⟨.inr rfl, h2⟩]
      exact isNonpureShellable_skeletonWith_singleton (Set.toFinite S) hSc h2 hBc
    · rw [show {C ∈ ({A, B} : Set (Finset (Fin (d + 3)))) | (C : Set (Fin (d + 3))) ⊆ S} = ∅ by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro C ⟨rfl | rfl, h⟩
        · exact h1 h
        · exact h2 h]
      exact isNonpureShellable_skeletonWith_empty (Set.toFinite S) d

/-- **Proposition 1 of arXiv:math/9707216**: for every `d ≥ 1` there is an obstruction to
shellability of dimension `d`. -/
theorem exists_isObstruction_dimension_eq {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : PreAbstractSimplicialComplex (Fin (d + 3)), IsObstruction K ∧ dimension K = d :=
  ⟨stanleyComplex d, isObstruction_stanleyComplex hd, dimension_stanleyComplex d⟩

/-- **Proposition 9 of arXiv:math/9707216** (M. L. Wachs), second part. For `d ≥ 1` the skeleton of
dimension `d - 1` of a simplex with the `d + 2` vertices `0, …, d + 1`, together with the face
`{0, …, d}`, is an obstruction to purity of dimension `d`. -/
theorem isPurityObstruction_skeletonWithFace {d : ℕ} (hd : 1 ≤ d) :
    IsPurityObstruction (skeletonWith (Set.univ : Set (Fin (d + 2))) d
        {univ.filter fun i => i.1 ≤ d}) ∧
      dimension (skeletonWith (Set.univ : Set (Fin (d + 2))) d {univ.filter fun i => i.1 ≤ d}) =
        d := by
  set A : Finset (Fin (d + 2)) := univ.filter fun i => i.1 ≤ d with hA
  have hAc : A.card = d + 1 := by
    have := Fin.card_filter_val_lt (n := d + 2) (m := d + 1)
    simp only [Nat.lt_succ_iff] at this
    rw [hA]
    omega
  have hAK : A ∈ skeletonWith (Set.univ : Set (Fin (d + 2))) d {A} :=
    ⟨card_pos.mp (by omega), Set.subset_univ _, .inr ⟨A, rfl, Subset.rfl⟩⟩
  have hle : ∀ σ ∈ skeletonWith (Set.univ : Set (Fin (d + 2))) d {A}, σ.card ≤ d + 1 := by
    rintro σ ⟨-, -, h | ⟨B, rfl, h⟩⟩
    · omega
    · exact (card_le_card h).trans hAc.le
  have hv := vertices_skeletonWith (U := (Set.univ : Set (Fin (d + 2)))) hd {A}
  refine ⟨⟨?_, fun S hS => ?_⟩, dimension_eq_iff.mpr ⟨hle, A, hAK, hAc⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨τ, hτ, hsub, hc⟩ := hn.exists_coface hAK
    have h1 := hle τ hτ
    have h2 := card_le_card hsub
    have hlast : ({Fin.last (d + 1)} : Finset (Fin (d + 2))) ∈
        skeletonWith (Set.univ : Set (Fin (d + 2))) d {A} :=
      ⟨singleton_nonempty _, Set.subset_univ _, .inl (by simpa using hd)⟩
    obtain ⟨ρ, hρ, hsub', hc'⟩ := hn.exists_coface hlast
    obtain ⟨B, rfl, hB⟩ := hρ.2.2.resolve_left (by omega)
    have := hB (singleton_subset_iff.mp hsub')
    simp [hA] at this
  · rw [hv] at hS
    simp only [isPure_restrict_iff_subcomplexOn]
    rw [subcomplexOn_skeletonWith (by rintro B rfl; exact hAc.le), Set.univ_inter]
    by_cases h1 : (A : Set (Fin (d + 2))) ⊆ S
    · have hSc : S.ncard < d + 2 := by
        have := Set.ncard_lt_ncard hS Set.finite_univ
        rwa [Set.ncard_univ, Nat.card_fin] at this
      have hSA : (A : Set (Fin (d + 2))) = S := Set.eq_of_subset_of_ncard_le h1 (by
        rw [Set.ncard_coe_finset]
        omega) (Set.toFinite S)
      refine ⟨d, isPure_iff.mpr fun σ hσ =>
        ⟨A, ⟨card_pos.mp (by omega), h1, .inr ⟨A, ⟨rfl, h1⟩, Subset.rfl⟩⟩, ?_, hAc⟩⟩
      rw [← coe_subset, hSA]
      exact hσ.2.1
    · rw [show {C ∈ ({A} : Set (Finset (Fin (d + 2)))) | (C : Set (Fin (d + 2))) ⊆ S} = ∅ by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro C ⟨rfl, h⟩
        exact h1 h]
      exact exists_isPure_skeletonWith_empty (Set.toFinite S) d

/-! ### Pseudomanifolds and manifolds -/

section Manifolds

variable [DecidableEq V]

/-- A pure complex in which each face of codimension one lies in at least two facets is not an
obstruction to shellability. -/
theorem not_isObstruction_of_isPure {n : ℕ} (hK : K.IsPure n)
    (h : ∀ ρ, K.IsRidge n ρ → 2 ≤ (K.incidentFacets n ρ).encard) : ¬ IsObstruction K := by
  have hmax : ∀ F ∈ K, F.card = n + 1 → Maximal (· ∈ K) F := fun F hF hc => ⟨hF, fun τ hτ hle =>
    (eq_of_subset_of_card_le hle (by rw [hc]; exact hK.card_le hτ)).symm.subset⟩
  refine not_isObstruction_of_two_facets fun σ hσ hnm => ?_
  obtain ⟨F, hF, hsub, hc⟩ := hK.exists_coface hσ
  have hlt : σ.card < n + 1 := by
    by_contra hge
    exact hnm (eq_of_subset_of_card_le hsub (by omega) ▸ hmax F hF hc)
  obtain ⟨ρ, h1, h2, h3⟩ := exists_subsuperset_card_eq hsub (Nat.lt_succ_iff.mp hlt)
    (by omega : n ≤ F.card)
  obtain ⟨G, H, hG, hH, hne⟩ := Set.one_lt_encard_iff.mp (lt_of_lt_of_le (by decide)
    (h ρ (isRidge_iff.mpr ⟨mem_of_subset hF h2 ((face_nonempty hσ).mono h1), h3⟩)))
  rw [mem_incidentFacets_iff] at hG hH
  exact ⟨G, H, hne, hmax G hG.1 hG.2.2, hmax H hH.1 hH.2.2, h1.trans hG.2.1, h1.trans hH.2.1⟩

/-- **Pseudomanifolds without boundary are not obstructions** to shellability (Theorem 7 of
arXiv:math/9707216). The dual graph need not be connected. -/
theorem not_isObstruction_of_isClosedWeakPseudomanifold {n : ℕ}
    (hK : K.IsClosedWeakPseudomanifold n) : ¬ IsObstruction K := by
  obtain ⟨h1, h2⟩ := isClosedWeakPseudomanifold_iff.mp hK
  refine not_isObstruction_of_isPure h1.isPure fun ρ hρ => ?_
  have h3 := pseudomanifoldBoundary_eq_bot_iff.mp h2 ρ
  rw [isBoundaryRidge_iff, not_and] at h3
  exact Order.add_one_le_of_lt ((h1.encard_incidentFacets_bounds hρ).1.lt_of_ne' (h3 hρ))

/-- **Triangulations of closed manifolds are not obstructions** to shellability (Theorem 7 of
arXiv:math/9707216): here `K` is a complex on a finite set of vertices whose realization is
homeomorphic to a topological manifold without boundary of dimension `n`, not necessarily
connected. -/
theorem not_isObstruction_of_chartedSpace [Finite V] {n : ℕ} {X : Type} [TopologicalSpace X]
    [T1Space X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (e : Nerve.Poly K ≃ₜ X) :
    ¬ IsObstruction K := by
  have hH := ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace (k := ZMod 2) (d := n) e
  refine not_isObstruction_of_isPure hH.isPure fun ρ hρ => ?_
  have hn := hρ.one_le
  rw [← (Set.toFinite _).cast_ncard_eq]
  rw [isRidge_iff] at hρ
  rw [incidentFacets_def]
  exact (congrArg ((↑) : ℕ → ℕ∞) (hH.ncard_facets (by omega) (.inr hρ.1) hρ.2)).ge

end Manifolds

end TopComb.ShellabilityObstructions
