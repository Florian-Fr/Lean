module

public import TopComb.InjectiveWords.Derangements
public import TopComb.InjectiveWords.SuspensionWedges
public import TopComb.CohenMacaulay.Basic
import TopComb.InjectiveWords.Realization
import TopComb.PosetFibers.Connected
import TopComb.ConnectedMaps.Fibers
import TopComb.Nerve.Connectivity

/-!
# The homotopy type of the complex of injective words of a simplicial complex

Let `K` be a finite simplicial complex, and let `Γ(K)` be the complex of the injective words whose
letters form a face of `K` (`TopComb.InjectiveWords.injectiveWordComplex K`).

* `TopComb.InjectiveWords.nonempty_homotopyEquiv_wedge_iterSuspension_link`: if `K` is connected,
  then `Γ(K)` is homotopy equivalent to the wedge of the spaces `Σ^{|σ|} lk(K, σ)`, where `σ` runs
  through the faces of `K`, including the empty face, and `Σ^{|σ|} lk(K, σ)` occurs `D(|σ|)` times.
  Here `D(n)` is the number of derangements of `n` elements, so that `K` occurs once and the
  vertices of `K` do not occur.
* `TopComb.InjectiveWords.connGE_injectiveWordComplex`: if all links `lk(K, σ)` are
  `(n - dim σ - 2)`-connected, then `Γ(K)` is `(n - 1)`-connected.

The map that sends a word to the set of its letters is a monotone map from the poset of words to
the face poset of `K`, whose fibers are the complexes of all injective words on a face. These are
wedges of spheres (`TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_letters_subset`), so
that the poset fiber theorem of Björner, Wachs and Welker applies.

## References

* W. Chachólski, R. Levi, R. Meshulam, *On the topology of complexes of injective words*,
  arXiv:1908.03394, Theorem 1.8 and Proposition 4.5.
* A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*, Trans. Amer. Math. Soc. 357 (2005),
  1877–1899.
* O. Randal-Williams, N. Wahl, *Homological stability for automorphism groups*, Adv. Math. 318
  (2017), 534–626.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopologicalSpace
open TauCeti.SetLike (Face)
open TopComb.Nerve TopComb.LatticeComplements
open scoped ContinuousMap

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

namespace TopComb.InjectiveWords

/-! ### Links and the face poset -/

section Links

variable {V : Type*} [DecidableEq V]

/-- The faces of the link of `σ` correspond to the faces that contain `σ` properly. -/
def linkFaceOrderIso {K : PreAbstractSimplicialComplex V} (σ : Face K) :
    Face (link K σ.1) ≃o Set.Ioi σ where
  toFun ρ := ⟨⟨ρ.1 ∪ σ.1, (mem_link_nonempty.1 ρ.2).2.2⟩, by
    obtain ⟨⟨v, hv⟩, hdis, -⟩ := mem_link_nonempty.1 ρ.2
    exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h =>
      Finset.disjoint_left.1 hdis hv ((show σ.1 = ρ.1 ∪ σ.1 from h) ▸
        Finset.mem_union_left _ hv)⟩⟩
  invFun τ := ⟨τ.1.1 \ σ.1, mem_link_nonempty.2 ⟨Finset.sdiff_nonempty.2 fun h => τ.2.not_ge h,
    Finset.sdiff_disjoint, by
      rw [Finset.sdiff_union_of_subset (show σ.1 ⊆ τ.1.1 from τ.2.le)]
      exact τ.1.2⟩⟩
  left_inv ρ := Subtype.ext (Finset.union_sdiff_cancel_right (mem_link_nonempty.1 ρ.2).2.1)
  right_inv τ := Subtype.ext (Subtype.ext
    (Finset.sdiff_union_of_subset (show σ.1 ⊆ τ.1.1 from τ.2.le)))
  map_rel_iff' {ρ ρ'} := by
    refine ⟨fun h v hv => ?_, fun h => Finset.union_subset_union_left h⟩
    exact (Finset.mem_union.1 (h (Finset.mem_union_left _ hv))).resolve_right
      (Finset.disjoint_left.1 (mem_link_nonempty.1 ρ.2).2.1 hv)

/-- The order complex of the faces that contain `σ` properly is homeomorphic to the link of `σ`. -/
theorem nonempty_homeomorph_orderComplex_Ioi {K : PreAbstractSimplicialComplex V} (σ : Face K) :
    Nonempty (Poly Δ[Set.Ioi σ] ≃ₜ Poly (link K σ.1)) := by
  classical
  have h := orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ Set.Ioi σ))
  rw [show Set.range (OrderEmbedding.subtype (· ∈ Set.Ioi σ)) = Set.Ioi σ from
    Subtype.range_coe] at h
  exact ⟨(h.symm.trans (orderComplexHomeomorphOfOrderIso (linkFaceOrderIso σ).symm)).trans
    (orderComplexFaceHomeomorph _)⟩

/-- The link of the empty face is the complex. -/
theorem link_empty (K : PreAbstractSimplicialComplex V) : link K ∅ = K := by
  refine SetLike.ext fun s => ?_
  rw [mem_link_nonempty, Finset.union_empty]
  exact ⟨fun h => h.2.2, fun h => ⟨(K.isRelLowerSet_faces h).1, Finset.disjoint_empty_right _, h⟩⟩

end Links

/-! ### The fibers of the map to the face poset -/

section Fibers

/-- The words in `M(K)` with letters in a face `σ` are all injective words on `σ`. -/
theorem nonempty_homeomorph_fiber {V : Type*} {K : PreAbstractSimplicialComplex V} (σ : Face K) :
    Nonempty (Poly Δ[{w | lettersHom K w ≤ σ}] ≃ₜ
      Realization (orderComplex {u : InjWord V // u.letters ⊆ σ.1})) := by
  classical
  let e : {u : InjWord V // u.letters ⊆ σ.1} ↪o complexWords K :=
    { toFun := fun u => ⟨u.1, (K.isRelLowerSet_faces σ.2).2 u.2 u.1.letters_nonempty⟩
      inj' := fun u v h => Subtype.ext (congrArg (fun w : complexWords K => w.1) h)
      map_rel_iff' := Iff.rfl }
  have h := orderComplexHomeomorph e
  have hr : Set.range e = {w | lettersHom K w ≤ σ} := by
    ext w
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hw => ⟨⟨w.1, hw⟩, rfl⟩⟩
  rw [hr] at h
  exact ⟨h.symm⟩

/-- The complex of the words with letters in a face `σ` is `(|σ| - 2)`-connected. -/
theorem isConnBelow_fiber {V : Type*} {K : PreAbstractSimplicialComplex V} (σ : Face K) :
    IsConnBelow (σ.1.card - 1) (Poly Δ[{w | lettersHom K w ≤ σ}]) := by
  obtain ⟨e⟩ := nonempty_homeomorph_fiber σ
  exact (IsConnBelow.homeomorph_iff e _).2 (ConnectedMaps.isConnBelow_poly_fullSub_iff.1
    (isConnBelow_orderComplex_letters_subset σ.1 (K.isRelLowerSet_faces σ.2).1))

/-- A chain of words whose letters form a proper subset of `σ` has at most `|σ| - 1` elements. -/
theorem card_le_of_mem_fiber_lt {V : Type*} {K : PreAbstractSimplicialComplex V} (σ : Face K)
    (τ : Finset (complexWords K)) (hτ : τ ∈ Δ[{w | lettersHom K w < σ}]) :
    τ.card ≤ σ.1.card - 1 := by
  classical
  obtain ⟨hne, hch, hlt⟩ := mem_fullSub_orderComplex.1 hτ
  have hinj : Set.InjOn (fun w : complexWords K => w.1.letters.card) τ := by
    intro a ha b hb hab
    by_contra hne'
    have h : a.1 ≠ b.1 := fun h => hne' (Subtype.ext h)
    rcases hch a ha b hb with h' | h'
    · exact (Finset.card_lt_card (InjWord.letters_strictMono (lt_of_le_of_ne h' h))).ne hab
    · exact (Finset.card_lt_card (InjWord.letters_strictMono
        (lt_of_le_of_ne h' (Ne.symm h)))).ne' hab
  have himg : τ.image (fun w => w.1.letters.card) ⊆ Finset.Icc 1 (σ.1.card - 1) := fun k hk => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hk
    have h₁ : w.1.letters.card < σ.1.card := Finset.card_lt_card (hlt w hw)
    exact Finset.mem_Icc.2 ⟨w.1.letters_nonempty.card_pos, by omega⟩
  have h := Finset.card_le_card himg
  rwa [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at h

/-- There are no derangements of one element. -/
theorem two_le_of_fin_numDerangements {n : ℕ} (hn : 0 < n) (j : Fin (numDerangements n)) :
    2 ≤ n := by
  rcases n with - | - | n
  · exact absurd hn (lt_irrefl 0)
  · exact j.elim0
  · omega

variable {V : Type} [DecidableEq V]

theorem finite_link {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite) (σ : Finset V) :
    (link K σ).faces.Finite :=
  hK.subset fun _ hs => (K.isRelLowerSet_faces (mem_link_nonempty.1 hs).2.2).2
    Finset.subset_union_left (mem_link_nonempty.1 hs).1

/-- For a face `σ` with `n` vertices the join of the complex of the words on `σ` with the order
complex of the faces above `σ` is homotopy equivalent to the join of `D(n) + 1` points with the
`(n - 1)`-fold suspension of the link of `σ`. -/
theorem nonempty_homotopyEquiv_fiberJoin_points_join {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (σ : Face K) :
    Nonempty (Poly (fiberJoin (lettersHom K) σ) ≃ₕ
      Poly ((points (numDerangements σ.1.card + 1)).join
        (iterSuspension (link K σ.1) (σ.1.card - 1)))) := by
  classical
  have hσ := (K.isRelLowerSet_faces σ.2).1
  have : Finite (Face K) := hK
  have hT : (Δ[Set.Ioi σ] : PreAbstractSimplicialComplex (Face K)).faces.Finite := Set.toFinite _
  -- the fiber as a join of points and a sphere
  obtain ⟨e₁⟩ := nonempty_homeomorph_fiber σ
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_sphereBouquet_letters_subset σ.1 hσ
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_pointsJoinCross
    (Nat.le_add_left 1 (numDerangements σ.1.card)) (σ.1.card - 1)
  rw [Nat.add_sub_cancel] at e₃
  obtain ⟨e₄⟩ := nonempty_homotopyEquiv_join_of_homotopyEquiv
    ((e₁.toHomotopyEquiv.trans e₂).trans e₃.symm) hT
  set M := (crossBoundary (σ.1.card - 1)).join
    (Δ[Set.Ioi σ] : PreAbstractSimplicialComplex (Face K)) with hM
  have e₅ := (relabelHomeomorph ((pointsJoinCross (numDerangements σ.1.card + 1)
    (σ.1.card - 1)).join (Δ[Set.Ioi σ] : PreAbstractSimplicialComplex (Face K)))
      (Equiv.sumAssoc _ _ _).toEmbedding).trans
        (congrHomeomorph (map_join_assoc _ _ _))
  -- the join of the sphere and the faces above `σ`
  obtain ⟨a₁⟩ := nonempty_homeomorph_orderComplex_Ioi σ
  have a₂ := (relabelHomeomorph M (Equiv.sumComm _ _).toEmbedding).trans
    (congrHomeomorph (map_join_comm _ _))
  obtain ⟨a₃⟩ := nonempty_homotopyEquiv_join_crossBoundary
    (Δ[Set.Ioi σ] : PreAbstractSimplicialComplex (Face K)) (σ.1.card - 1)
  obtain ⟨a₄⟩ := nonempty_homotopyEquiv_iterSuspension a₁.toHomotopyEquiv (σ.1.card - 1)
  obtain ⟨a₅⟩ := nonempty_homotopyEquiv_join_of_homotopyEquiv
    ((a₂.toHomotopyEquiv.trans a₃).trans a₄)
    (L := points (numDerangements σ.1.card + 1)) (Set.toFinite _)
  have c₁ := (relabelHomeomorph ((points (numDerangements σ.1.card + 1)).join M)
    (Equiv.sumComm _ _).toEmbedding).trans (congrHomeomorph (map_join_comm _ _))
  have c₂ := (relabelHomeomorph ((iterSuspension (link K σ.1) (σ.1.card - 1)).join
    (points (numDerangements σ.1.card + 1))) (Equiv.sumComm _ _).toEmbedding).trans
      (congrHomeomorph (map_join_comm _ _))
  exact ⟨(e₄.trans (e₅.trans c₁).toHomotopyEquiv).trans (a₅.trans c₂.toHomotopyEquiv)⟩

/-- **The pieces of the decomposition.** For a face `σ` with `n` vertices the join of the complex of
the words on `σ` with the order complex of the faces above `σ` is homotopy equivalent to the wedge
of `D(n)` copies of the `n`-fold suspension of the link of `σ`. -/
theorem nonempty_homotopyEquiv_fiberJoin {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (σ : Face K)
    (v : Fin (numDerangements σ.1.card) → SuspVertex V σ.1.card)
    (hv : ∀ j, {v j} ∈ iterSuspension (link K σ.1) σ.1.card) :
    Nonempty (Poly (fiberJoin (lettersHom K) σ) ≃ₕ
      Wedge (fun _ : Fin (numDerangements σ.1.card) => Poly (iterSuspension (link K σ.1) σ.1.card))
        fun j => polyVertex (hv j)) := by
  have hσ := (K.isRelLowerSet_faces σ.2).1.card_pos
  have h : Nonempty (Poly (suspension (iterSuspension (link K σ.1) (σ.1.card - 1))) ≃ₕ
      Poly (iterSuspension (link K σ.1) σ.1.card)) := by
    have h : Nonempty (Poly (suspension (iterSuspension (link K σ.1) (σ.1.card - 1))) ≃ₕ
        Poly (iterSuspension (link K σ.1) (σ.1.card - 1 + 1))) := ⟨.refl _⟩
    rwa [Nat.sub_add_cancel hσ] at h
  obtain ⟨a⟩ := h
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_fiberJoin_points_join hK σ
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_points_join
    (finite_iterSuspension (finite_link hK σ.1) (σ.1.card - 1))
    (fun j => pathConnectedSpace_iterSuspension _ (two_le_of_fin_numDerangements hσ j))
    (fun j => polyVertex (hv j)) (fun j => hasHomotopyExtensionProperty_polyVertex (hv j))
    fun _ => a
  exact ⟨e₁.trans e₂⟩

end Fibers

/-! ### The decomposition -/

section Decomposition

variable {V : Type} [DecidableEq V]

/-- **The homotopy type of the complex of injective words.** Let `K` be a finite connected
simplicial complex, and let `D(n)` be the number of derangements of `n` elements. Then
`Γ(K) ≃ ⋁_{σ ∈ K} ⋁_{D(|σ|)} Σ^{|σ|} lk(K, σ)`, where `σ` runs through the faces of `K`, including
the empty face. Any vertex of `Σ^{|σ|} lk(K, σ)` can be the base point; the summands are
path-connected. For `σ = ∅` the summand is `K`, and for the vertices of `K` there is no summand.
Theorem 1.8 of arXiv:1908.03394. -/
theorem nonempty_homotopyEquiv_wedge_iterSuspension_link {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) [PathConnectedSpace (Poly K)]
    (v : ∀ p : Σ σ : augFaces K, Fin (numDerangements σ.1.card), SuspVertex V p.1.1.card)
    (hv : ∀ p, {v p} ∈ iterSuspension (link K p.1.1) p.1.1.card) :
    Nonempty (Poly (injectiveWordComplex K) ≃ₕ
      Wedge (fun p : Σ σ : augFaces K, Fin (numDerangements σ.1.card) =>
        Poly (iterSuspension (link K p.1.1) p.1.1.card)) fun p => polyVertex (hv p)) := by
  classical
  have : Finite (Face K) := hK
  have : Finite (complexWords K) := finite_complexWords hK
  have : Finite (augFaces K) := (hK.insert ∅).subset fun σ hσ => (mem_augFaces.1 hσ)
  have hsd := orderComplexFaceHomeomorph K
  have : PathConnectedSpace (Realization (orderComplex (Face K))) :=
    hsd.symm.surjective.pathConnectedSpace hsd.symm.continuous
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := Poly K)
  let q₀ : Face K := ⟨_, x₀.2⟩
  choose k hk using lettersHom_surjective K
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_wedge_fiberJoin (lettersHom K) (fun σ => σ.1.card - 1)
    card_le_of_mem_fiber_lt isConnBelow_fiber k (fun σ => (hk σ).le) q₀
  set Y := (orderComplex (Face K)).toPreAbstractSimplicialComplex with hY
  set N := attachComplex Y (fiberJoin (lettersHom K)) (fun _ => q₀) fun σ => Sum.inl (k σ) with hN
  -- the subcomplexes of the wedge
  let B (σ : augFaces K) : PreAbstractSimplicialComplex _ :=
    if h : σ.1 ∈ K then (fiberJoin (lettersHom K) ⟨σ.1, h⟩).map
      (attachVertex (fun _ => q₀) (fun σ => Sum.inl (k σ)) ⟨σ.1, h⟩)
    else Y.map (Function.Embedding.inl : Face K ↪ Face K ⊕ Face K × (complexWords K ⊕ Face K))
  have hB₁ (σ : augFaces K) (h : σ.1 ∈ K) : B σ = (fiberJoin (lettersHom K) ⟨σ.1, h⟩).map
      (attachVertex (fun _ => q₀) (fun σ => Sum.inl (k σ)) ⟨σ.1, h⟩) := dite_eq_left h
  have hB₀ (σ : augFaces K) (h : σ.1 ∉ K) : B σ = Y.map Function.Embedding.inl :=
    dite_eq_right h
  have hq₀ : ({Sum.inl q₀} : Finset (Face K ⊕ Face K × (complexWords K ⊕ Face K))) ∈
      Y.map Function.Embedding.inl :=
    mem_map_iff.2 ⟨{q₀}, (orderComplex (Face K)).singleton_mem q₀, rfl⟩
  have hb (σ : augFaces K) : {Sum.inl q₀} ∈ B σ := by
    by_cases h : σ.1 ∈ K
    · rw [hB₁ σ h]
      refine mem_map_iff.2 ⟨{Sum.inl (k ⟨σ.1, h⟩)}, ?_, ?_⟩
      · refine PreAbstractSimplicialComplex.mem_join_iff.2
          ⟨Finset.singleton_nonempty _, Or.inr ?_, Or.inl (by ext; simp)⟩
        rw [show ({Sum.inl (k ⟨σ.1, h⟩)} : Finset (complexWords K ⊕ Face K)).toLeft =
          {k ⟨σ.1, h⟩} by ext; simp]
        exact singleton_mem_fullSub_orderComplex.2 (hk _).le
      · rw [Finset.image_singleton]
        exact congrArg _ (attachVertex_self (y := fun _ => q₀)
          (k := fun σ : Face K => (Sum.inl (k σ) : complexWords K ⊕ Face K)) ⟨σ.1, h⟩)
    · rw [hB₀ σ h]
      exact hq₀
  have hBN (σ : augFaces K) : B σ ≤ N := by
    by_cases h : σ.1 ∈ K
    · rw [hB₁ σ h]
      exact map_attachVertex_le_attachComplex (K := fiberJoin (lettersHom K)) ⟨σ.1, h⟩
    · rw [hB₀ σ h]
      exact map_inl_le_attachComplex
  -- the index of a vertex that is not in the base
  have hidx (σ : augFaces K) {s} (hs : s ∈ B σ) {τ : Face K} {x : complexWords K ⊕ Face K}
      (hx : Sum.inr (τ, x) ∈ s) : σ.1 = τ.1 := by
    by_cases h : σ.1 ∈ K
    · rw [hB₁ σ h] at hs
      obtain ⟨t, -, rfl⟩ := mem_map_iff.1 hs
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hx
      exact congrArg Subtype.val (attachVertex_eq_inr_iff.1 hw).2.1
    · rw [hB₀ σ h] at hs
      obtain ⟨t, -, rfl⟩ := mem_map_iff.1 hs
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hx
      exact (Sum.inl_ne_inr hw).elim
  have hbase (σ : augFaces K) (h : σ.1 ∈ K) {s} (hs : s ∈ B σ) {τ : Face K}
      (hx : Sum.inl τ ∈ s) : τ = q₀ := by
    rw [hB₁ σ h] at hs
    obtain ⟨t, -, rfl⟩ := mem_map_iff.1 hs
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hx
    exact (attachVertex_eq_inl_iff.1 hw).2
  obtain ⟨e₂⟩ := nonempty_homeomorph_wedge_poly (N := N) (Set.toFinite _) (B := B)
    (hBN ⟨∅, empty_mem_augFaces⟩ (hb _)) hBN hb (by
      rintro s (hs | ⟨τ, hs⟩)
      · refine Or.inr ⟨⟨∅, empty_mem_augFaces⟩, ?_⟩
        rwa [hB₀ _ fun h => (K.isRelLowerSet_faces h).1.ne_empty rfl]
      · refine Or.inr ⟨⟨τ.1, mem_augFaces.2 (Or.inr τ.2)⟩, ?_⟩
        rwa [hB₁ _ τ.2]) (by
      intro σ τ hne s hs ht
      have hsne := ((B σ).isRelLowerSet_faces hs).1
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hsne, fun x hx => ?_⟩
      rcases x with x | ⟨ρ, x⟩
      · refine congrArg Sum.inl ?_
        by_cases h : σ.1 ∈ K
        · exact hbase σ h hs hx
        · by_cases h' : τ.1 ∈ K
          · exact hbase τ h' ht hx
          · exact (hne (Subtype.ext (((mem_augFaces.1 σ.2).resolve_right h).trans
              ((mem_augFaces.1 τ.2).resolve_right h').symm))).elim
      · exact (hne (Subtype.ext ((hidx σ hs hx).trans (hidx τ ht hx).symm))).elim)
  -- the homotopy types of the subcomplexes
  have hpiece (σ : augFaces K) : Nonempty (Poly (B σ) ≃ₕ
      Wedge (fun _ : Fin (numDerangements σ.1.card) =>
        Poly (iterSuspension (link K σ.1) σ.1.card)) fun j => polyVertex (hv ⟨σ, j⟩)) := by
    by_cases h : σ.1 ∈ K
    · obtain ⟨e⟩ := nonempty_homotopyEquiv_fiberJoin hK ⟨σ.1, h⟩ (fun j => v ⟨σ, j⟩)
        fun j => hv ⟨σ, j⟩
      exact ⟨((congrHomeomorph (hB₁ σ h)).trans (relabelHomeomorph _ _).symm).toHomotopyEquiv.trans
        e⟩
    · obtain ⟨σ, hσ⟩ := σ
      obtain rfl : σ = ∅ := (mem_augFaces.1 hσ).resolve_right h
      let : Unique (Fin (numDerangements (∅ : Finset V).card)) := inferInstanceAs (Unique (Fin 1))
      have h₁ := (congrHomeomorph (hB₀ ⟨∅, hσ⟩ h)).trans (relabelHomeomorph _ _).symm
      have h₂ := (realizationHomeomorph (orderComplex (Face K))).symm.trans hsd
      have h₃ := congrHomeomorph (link_empty K).symm
      exact ⟨((h₁.trans h₂).trans (h₃.trans
        (Wedge.homeomorphOfUnique _).symm)).toHomotopyEquiv⟩
  have hconn (σ : augFaces K) (j : Fin (numDerangements σ.1.card)) :
      PathConnectedSpace (Poly (iterSuspension (link K σ.1) σ.1.card)) := by
    by_cases h : σ.1 ∈ K
    · exact pathConnectedSpace_iterSuspension _
        (two_le_of_fin_numDerangements (K.isRelLowerSet_faces h).1.card_pos j)
    · obtain ⟨σ, hσ⟩ := σ
      obtain rfl : σ = ∅ := (mem_augFaces.1 hσ).resolve_right h
      have h₃ := congrHomeomorph (link_empty K).symm
      exact h₃.surjective.pathConnectedSpace h₃.continuous
  obtain ⟨e₄⟩ := Wedge.nonempty_homotopyEquiv
    (y := fun σ => Wedge.pt fun j => polyVertex (hv ⟨σ, j⟩))
    (fun σ => hasHomotopyExtensionProperty_polyVertex (hb σ))
    (fun σ => Wedge.hasHomotopyExtensionProperty_pt fun j =>
      hasHomotopyExtensionProperty_polyVertex (hv ⟨σ, j⟩)) (fun σ => (hpiece σ).some) fun σ =>
        have := Wedge.pathConnectedSpace (x := fun j => polyVertex (hv ⟨σ, j⟩)) (hconn σ)
        PathConnectedSpace.joined _ _
  exact ⟨(((wordComplexHomeomorph _).symm.toHomotopyEquiv.trans e₁).trans
    e₂.symm.toHomotopyEquiv).trans (e₄.trans
      (Wedge.sigmaHomeomorph fun σ j => polyVertex (hv ⟨σ, j⟩)).toHomotopyEquiv)⟩

/-- The spaces `Σ^{|σ|} lk(K, σ)` of the decomposition have vertices, which can be the base
points. -/
theorem exists_vertex_iterSuspension_link {K : PreAbstractSimplicialComplex V} (hK : K ≠ ⊥) :
    ∃ v : ∀ p : Σ σ : augFaces K, Fin (numDerangements σ.1.card), SuspVertex V p.1.1.card,
      ∀ p, {v p} ∈ iterSuspension (link K p.1.1) p.1.1.card := by
  have key (σ : Finset V) : ∃ v : SuspVertex V σ.card, {v} ∈ iterSuspension (link K σ) σ.card := by
    rcases h : σ.card with - | m
    · obtain rfl := Finset.card_eq_zero.1 h
      obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
      obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hs).1
      refine ⟨x, ?_⟩
      change {x} ∈ link K ∅
      rw [link_empty]
      exact singleton_mem_of_mem hs hx
    · exact ⟨.inr true, singleton_mem_suspension _ true⟩
  choose v hv using key
  exact ⟨fun p => v p.1.1, fun p => hv p.1.1⟩

end Decomposition

/-! ### Weakly Cohen–Macaulay complexes -/

section WeaklyCohenMacaulay

variable {V : Type} [DecidableEq V]

/-- A simplicial complex `K` is **weakly Cohen–Macaulay** of dimension `n` if for every face `σ`,
including the empty face, the link of `σ` is `(n - dim σ - 2)`-connected. Here
`dim σ = |σ| - 1`, and `(-1)`-connected means nonempty. Definition 4.4 of arXiv:1908.03394. -/
def IsWeaklyCohenMacaulay (K : PreAbstractSimplicialComplex V) (n : ℕ) : Prop :=
  ∀ σ ∈ augFaces K, ConnGE (Poly (link K σ)) ((n : ℤ) - σ.card - 1)

/-- **A theorem of Randal-Williams and Wahl.** If the finite complex `K` is weakly Cohen–Macaulay of
dimension `n`, then the complex of injective words `Γ(K)` is `(n - 1)`-connected. Proposition 4.5
of arXiv:1908.03394. -/
theorem connGE_injectiveWordComplex {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {n : ℕ} (h : IsWeaklyCohenMacaulay K n) :
    ConnGE (Poly (injectiveWordComplex K)) ((n : ℤ) - 1) := by
  classical
  have : Finite (Face K) := hK
  have : Finite (complexWords K) := finite_complexWords hK
  have hlk (σ : Finset V) (hσ : σ ∈ augFaces K) (hn : σ.card ≤ n) :
      IsConnBelow (n - σ.card) (Poly (link K σ)) := by
    refine connGE_sub_one_iff.1 ?_
    rw [Nat.cast_sub hn]
    exact h σ hσ
  rw [connGE_sub_one_iff]
  refine (IsConnBelow.homeomorph_iff (wordComplexHomeomorph _) n).1
    (Nerve.isConnBelow_orderComplex_of_fibers (lettersHom K) ?_ fun σ => ?_)
  · have h₀ := hlk ∅ empty_mem_augFaces (Nat.zero_le _)
    rw [link_empty, Finset.card_empty, Nat.sub_zero] at h₀
    exact (IsConnBelow.homeomorph_iff (orderComplexFaceHomeomorph K) n).2 h₀
  · have hσ := (K.isRelLowerSet_faces σ.2).1.card_pos
    have hf : IsConnBelow (σ.1.card - 1)
        (Realization (orderComplex {w : complexWords K // lettersHom K w ≤ σ})) :=
      ConnectedMaps.isConnBelow_poly_fullSub_iff.1 (isConnBelow_fiber σ)
    rcases le_or_gt σ.1.card n with hn | hn
    · obtain ⟨e⟩ := nonempty_homeomorph_orderComplex_Ioi σ
      exact Or.inr ⟨_, n - σ.1.card, by omega, hf, ConnectedMaps.isConnBelow_poly_fullSub_iff.1
        ((IsConnBelow.homeomorph_iff e _).2 (hlk σ.1 (mem_augFaces.2 (Or.inr σ.2)) hn))⟩
    · rcases isEmpty_or_nonempty {τ : Face K // σ < τ} with hempty | ⟨⟨τ⟩⟩
      · exact Or.inl ⟨hempty, hf.mono (by omega)⟩
      · exact Or.inr ⟨_, 0, by omega, hf,
          (isConnBelow_zero _).2 ⟨(orderComplex {τ : Face K // σ < τ}).vertex τ⟩⟩

end WeaklyCohenMacaulay

end TopComb.InjectiveWords
