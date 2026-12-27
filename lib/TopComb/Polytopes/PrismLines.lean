module

public import TopComb.Polytopes.VertexFacetIncidence
public import TopComb.Polytopes.ProductFaces

/-!
# The lines of the parallel edges of a combinatorial prism

* `TopComb.Polytopes.IsPencil L`: the affine subspaces `L i` have a common point, or any two of them
  are parallel.
* `TopComb.Polytopes.mem_and_direction_of_prism`: **let `T` be a polytope with the face lattice of a
  prism `I × Δ` over a polytope `Δ` that has the vertices `a`, `b`, `c` and the edges `ab`, `ac`,
  `bc`.** The lines of the faces `I × a`, `I × b`, `I × c` of `T` lie in the planes of three
  different two-dimensional faces, any two of them in a common plane. So a common point of two lines
  lies on the third, two parallel lines are parallel to the third, and there is no other case.
* `TopComb.Polytopes.isPencil_of_fan`: a cyclic sequence of lines and a further line, such that any
  two neighbours in the sequence and the further line have this property, form a pencil.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 5.11.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A pencil of affine subspaces**: they have a common point, or any two of them are parallel. -/
def IsPencil {ι : Type*} (L : ι → AffineSubspace ℝ E) : Prop :=
  (∃ p, ∀ i, p ∈ L i) ∨ ∀ i j, (L i).Parallel (L j)

/-- A family whose image under an injective affine map is a pencil is a pencil. -/
theorem IsPencil.of_map {ι : Type*} {f : V →ᵃ[ℝ] E} (hf : Function.Injective f)
    {L : ι → AffineSubspace ℝ V} [Nonempty ι]
    (h : IsPencil fun i => (L i).map f) : IsPencil L := by
  rcases h with ⟨p, hp⟩ | h
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨q, -, rfl⟩ := AffineSubspace.mem_map.1 (hp i₀)
    refine .inl ⟨q, fun i => ?_⟩
    obtain ⟨q', hq', h'⟩ := AffineSubspace.mem_map.1 (hp i)
    rwa [← hf h']
  · refine .inr fun i j => ?_
    have h1 := AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.1 (h i j)
    rw [AffineSubspace.map_direction, AffineSubspace.map_direction, AffineSubspace.map_eq_bot_iff,
      AffineSubspace.map_eq_bot_iff] at h1
    exact AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.2
      ⟨Submodule.map_injective_of_injective (f.linear_injective_iff.2 hf) h1.1, h1.2⟩

/-- Two lines in a plane have a common point or the same direction. -/
theorem exists_mem_or_direction_eq [FiniteDimensional ℝ E] {A L M : AffineSubspace ℝ E}
    (hA : Module.finrank ℝ A.direction = 2) (hL : L ≤ A) (hM : M ≤ A)
    (hL1 : Module.finrank ℝ L.direction = 1) (hM1 : Module.finrank ℝ M.direction = 1)
    (hLne : (L : Set E).Nonempty) (hMne : (M : Set E).Nonempty) :
    (∃ p, p ∈ L ∧ p ∈ M) ∨ L.direction = M.direction := by
  by_cases h : L.direction = M.direction
  · exact .inr h
  left
  have hLA := AffineSubspace.direction_le hL
  have hMA := AffineSubspace.direction_le hM
  have hlt : Module.finrank ℝ ↥(L.direction ⊓ M.direction) < 1 := by
    by_contra! hge
    have h1 : L.direction ⊓ M.direction = L.direction :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (hL1.le.trans hge)
    have h2 : L.direction ⊓ M.direction = M.direction :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (hM1.le.trans hge)
    exact h (h1.symm.trans h2)
  have hsup : L.direction ⊔ M.direction = A.direction := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le hLA hMA) ?_
    have := Submodule.finrank_sup_add_finrank_inf_eq L.direction M.direction
    omega
  obtain ⟨p, hp⟩ := hLne
  obtain ⟨q, hq⟩ := hMne
  have h1 : q - p ∈ L.direction ⊔ M.direction :=
    hsup ▸ AffineSubspace.vsub_mem_direction (hM hq) (hL hp)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
  refine ⟨u + p, AffineSubspace.vadd_mem_of_mem_direction hu hp, ?_⟩
  have h2 : u + p = -v + q := by
    have h3 : q = u + v + p := by rw [huv, sub_add_cancel]
    rw [h3]
    abel
  rw [h2]
  exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hv) hq

/-- Two different two-dimensional faces with a common edge: their planes meet in the line of the
edge. -/
theorem affineSpan_inf_affineSpan_eq [FiniteDimensional ℝ E] {T A A' L : Set E} (hA : IsFace T A)
    (hA' : IsFace T A') (hne : A ≠ A') (hd : affineDim A = 2) (hd' : affineDim A' = 2)
    (hL : L ⊆ A) (hL' : L ⊆ A') (hLne : L.Nonempty) (hdL : affineDim L = 1) :
    affineSpan ℝ A ⊓ affineSpan ℝ A' = affineSpan ℝ L := by
  have hle : affineSpan ℝ L ≤ affineSpan ℝ A ⊓ affineSpan ℝ A' :=
    le_inf (affineSpan_mono ℝ hL) (affineSpan_mono ℝ hL')
  have hLne' : (affineSpan ℝ L : Set E).Nonempty := (affineSpan_nonempty ℝ).2 hLne
  rw [affineDim_eq_finrank_direction_affineSpan] at hd hd' hdL
  refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ hLne' hle).symm
  refine Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) ?_
  rw [hdL]
  by_contra! hcon
  have h1 := AffineSubspace.direction_le (inf_le_left (a := affineSpan ℝ A) (b := affineSpan ℝ A'))
  have h2 := AffineSubspace.direction_le (inf_le_right (a := affineSpan ℝ A) (b := affineSpan ℝ A'))
  have hne' : (↑(affineSpan ℝ A ⊓ affineSpan ℝ A') : Set E).Nonempty := hLne'.mono hle
  have h3 := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_le h1 (by omega)) hne' inf_le_left
  have h4 := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_le h2 (by omega)) hne' inf_le_right
  exact hne (eq_of_affineSpan_eq hA hA' (h3.symm.trans h4))

/-- **Three planes that meet in three lines.** Let `A`, `A'`, `B` be two-dimensional faces of a
polytope, any two with a common edge: `L` in `A` and `A'`, `M` in `A` and `B`, `N` in `A'` and `B`.
A common point of the lines of `L` and `M` lies on the line of `N`; if the lines of `L` and `M` have
the same direction, then it is the direction of the line of `N`; and one of the two cases holds. -/
theorem mem_and_direction_of_three_faces [FiniteDimensional ℝ E] {T A A' B L M N : Set E}
    (hA : IsFace T A) (hA' : IsFace T A') (hB : IsFace T B) (h₁ : A ≠ A') (h₂ : A ≠ B)
    (h₃ : A' ≠ B) (dA : affineDim A = 2) (dA' : affineDim A' = 2) (dB : affineDim B = 2)
    (hLA : L ⊆ A) (hLA' : L ⊆ A') (hMA : M ⊆ A) (hMB : M ⊆ B) (hNA' : N ⊆ A') (hNB : N ⊆ B)
    (hL : L.Nonempty) (hM : M.Nonempty) (hN : N.Nonempty) (dL : affineDim L = 1)
    (dM : affineDim M = 1) (dN : affineDim N = 1) :
    (∀ p, p ∈ affineSpan ℝ L → p ∈ affineSpan ℝ M → p ∈ affineSpan ℝ N) ∧
      ((affineSpan ℝ L).direction = (affineSpan ℝ M).direction →
        (affineSpan ℝ L).direction = (affineSpan ℝ N).direction) ∧
      ((∃ p, p ∈ affineSpan ℝ L ∧ p ∈ affineSpan ℝ M) ∨
        (affineSpan ℝ L).direction = (affineSpan ℝ M).direction) := by
  have e₁ := affineSpan_inf_affineSpan_eq hA hA' h₁ dA dA' hLA hLA' hL dL
  have e₂ := affineSpan_inf_affineSpan_eq hA hB h₂ dA dB hMA hMB hM dM
  have e₃ := affineSpan_inf_affineSpan_eq hA' hB h₃ dA' dB hNA' hNB hN dN
  have e₃' : (affineSpan ℝ N).direction =
      (affineSpan ℝ A').direction ⊓ (affineSpan ℝ B).direction := by
    obtain ⟨p, hp⟩ := hN
    rw [← e₃]
    exact AffineSubspace.direction_inf_of_mem (subset_affineSpan ℝ _ (hNA' hp))
      (subset_affineSpan ℝ _ (hNB hp))
  rw [affineDim_eq_finrank_direction_affineSpan] at dA dL dM dN
  refine ⟨fun p hp hp' => ?_, fun h => ?_, ?_⟩
  · rw [← e₁] at hp
    rw [← e₂] at hp'
    rw [← e₃]
    exact ⟨hp.2, hp'.2⟩
  · refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [dL, dN])
    rw [e₃']
    refine le_inf (AffineSubspace.direction_le (affineSpan_mono ℝ hLA')) ?_
    rw [h]
    exact AffineSubspace.direction_le (affineSpan_mono ℝ hMB)
  · exact exists_mem_or_direction_eq dA (affineSpan_mono ℝ hLA) (affineSpan_mono ℝ hMA) dL dM
      ((affineSpan_nonempty ℝ).2 hL) ((affineSpan_nonempty ℝ).2 hM)

/-- **A cyclic sequence of lines around an axis.** If each line `L i` and its successor have with
the axis `M` the property of three lines in the preceding theorem, then the lines form a pencil. -/
theorem isPencil_of_fan {n : ℕ} [NeZero n] {M : AffineSubspace ℝ E} {L : Fin n → AffineSubspace ℝ E}
    (hM : (M : Set E).Nonempty) (hL : ∀ i, (L i : Set E).Nonempty)
    (h₁ : ∀ i p, p ∈ M → p ∈ L i → p ∈ L (i + 1))
    (h₂ : ∀ i, M.direction = (L i).direction → M.direction = (L (i + 1)).direction)
    (h₃ : (∃ p, p ∈ M ∧ p ∈ L 0) ∨ M.direction = (L 0).direction) :
    IsPencil fun i : Option (Fin n) => i.elim M L := by
  have key : ∀ (q : Fin n → Prop), q 0 → (∀ i, q i → q (i + 1)) → ∀ i, q i := by
    intro q h0 hs i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have := hs _ ih
      rwa [Fin.coeSucc_eq_succ] at this
  rcases h₃ with ⟨p, hp, hp0⟩ | h
  · refine .inl ⟨p, fun i => ?_⟩
    cases i with
    | none => exact hp
    | some i => exact key (fun i => p ∈ L i) hp0 (fun i => h₁ i p hp) i
  · have h4 := key (fun i => M.direction = (L i).direction) h h₂
    have h5 : ∀ i : Option (Fin n), (i.elim M L).direction = M.direction ∧
        ((i.elim M L : AffineSubspace ℝ E) : Set E).Nonempty := by
      intro i
      cases i with
      | none => exact ⟨rfl, hM⟩
      | some i => exact ⟨(h4 i).symm, hL i⟩
    refine .inr fun i j => ?_
    obtain ⟨p, hp⟩ := (h5 i).2
    obtain ⟨q, hq⟩ := (h5 j).2
    exact (AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.2
      ⟨(h5 i).1.trans (h5 j).1.symm, iff_of_false
        (fun h => by simp only [h] at hp; exact hp) (fun h => by simp only [h] at hq; exact hq)⟩)

section Prism

variable {T : Set E} {Δ : Set V} {I : Set ℝ}

/-- The face of `T` that corresponds to the face `I × F` of a product. -/
def prismFace (ψ : FaceLattice (I ×ˢ Δ) ≃o FaceLattice T) {F : Set V} (hF : IsFace Δ F) : Set E :=
  (ψ ⟨I ×ˢ F, isFace_prod (isFace_self I) hF⟩).1

theorem isFace_prismFace (ψ : FaceLattice (I ×ˢ Δ) ≃o FaceLattice T) {F : Set V}
    (hF : IsFace Δ F) : IsFace T (prismFace ψ hF) := (ψ _).2

theorem prismFace_subset_iff (ψ : FaceLattice (I ×ˢ Δ) ≃o FaceLattice T) (hI : I.Nonempty)
    {F G : Set V} (hF : IsFace Δ F) (hG : IsFace Δ G) :
    prismFace ψ hF ⊆ prismFace ψ hG ↔ F ⊆ G := by
  refine (ψ.le_iff_le (x := ⟨I ×ˢ F, _⟩) (y := ⟨I ×ˢ G, _⟩)).trans ?_
  obtain ⟨t, ht⟩ := hI
  exact ⟨fun h x hx => (h (show (t, x) ∈ I ×ˢ F from ⟨ht, hx⟩)).2, fun h => prod_mono_right h⟩

/-- The images of faces over disjoint faces are disjoint. -/
theorem disjoint_prismFace (ψ : FaceLattice (I ×ˢ Δ) ≃o FaceLattice T) {F G : Set V}
    (hF : IsFace Δ F) (hG : IsFace Δ G) (h : Disjoint F G) :
    Disjoint (prismFace ψ hF) (prismFace ψ hG) := by
  let K : FaceLattice T :=
    ⟨prismFace ψ hF ∩ prismFace ψ hG, (isFace_prismFace ψ hF).inter (isFace_prismFace ψ hG)⟩
  have h1 : ψ.symm K ≤ ⟨I ×ˢ F, isFace_prod (isFace_self I) hF⟩ :=
    ψ.symm_apply_le.2 (inter_subset_left (s := prismFace ψ hF) (t := prismFace ψ hG))
  have h2 : ψ.symm K ≤ ⟨I ×ˢ G, isFace_prod (isFace_self I) hG⟩ :=
    ψ.symm_apply_le.2 (inter_subset_right (s := prismFace ψ hF) (t := prismFace ψ hG))
  have h3 : ψ.symm K = ⊥ := Subtype.ext <| eq_empty_of_forall_notMem fun x hx =>
    disjoint_left.1 h (h1 hx).2 (h2 hx).2
  have h4 : K = ⊥ := by rw [← ψ.apply_symm_apply K, h3, ψ.map_bot]
  exact disjoint_iff_inter_eq_empty.2 (congrArg Subtype.val h4)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem affineDim_prismFace (hT : IsPolytope T) (hI : IsPolytope I) (hIne : I.Nonempty)
    (hdI : affineDim I = 1) (hΔ : IsPolytope Δ) (ψ : FaceLattice (I ×ˢ Δ) ≃o FaceLattice T)
    {F : Set V} (hF : IsFace Δ F) (hne : F.Nonempty) :
    (prismFace ψ hF).Nonempty ∧ affineDim (prismFace ψ hF) = affineDim F + 1 := by
  have hK : IsPolytope (I ×ˢ Δ) := isPolytope_prod hI hΔ
  let K : FaceLattice (I ×ˢ Δ) := ⟨I ×ˢ F, isFace_prod (isFace_self I) hF⟩
  have h : faceRank (prismFace ψ hF) = faceRank K.1 := faceRank_orderIso hK hT ψ K
  have h0 : faceRank K.1 = 1 + affineDim F + 1 := by
    rw [faceRank_of_nonempty (F := I ×ˢ F) (hIne.prod hne), affineDim_prod hIne hne, hdI]
  rw [h0] at h
  have h1 : (prismFace ψ hF).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h'
    rw [h', faceRank_empty] at h
    omega
  rw [faceRank_of_nonempty h1] at h
  exact ⟨h1, by omega⟩

/-- The images of facets over facets are facets. -/
theorem isFacet_prismFace (hT : IsPolytope T) (hI : IsPolytope I) (hIne : I.Nonempty)
    (hΔ : IsPolytope Δ) (ψ : FaceLattice (I ×ˢ Δ) ≃o FaceLattice T) {F : Set V}
    (hF : IsFacet Δ F) : IsFacet T (prismFace ψ hF.1) := by
  have hne : Δ.Nonempty := hF.2.1.mono hF.1.subset
  have hK : IsFacet (I ×ˢ Δ) (I ×ˢ F) := by
    rw [isFacet_prod_iff hI hΔ hIne hne]
    exact .inr ⟨F, hF, rfl⟩
  have hP : IsPolytope (I ×ˢ Δ) := isPolytope_prod hI hΔ
  let K : FaceLattice (I ×ˢ Δ) := ⟨I ×ˢ F, isFace_prod (isFace_self I) hF.1⟩
  have h : IsFacet T (prismFace ψ hF.1) ↔ IsFacet (I ×ˢ Δ) K.1 := isFacet_orderIso_iff hP hT ψ K
  exact h.2 hK

/-- **The three lines of a combinatorial prism.** Let `Δ` have the vertices `a`, `b`, `c` and the
edges `ab`, `ac`, `bc`, and let `T` have the face lattice of `I × Δ`. The lines of the faces of `T`
that correspond to `I × a`, `I × b`, `I × c`: a common point of the first two lies on the third; if
the first two have the same direction, then it is the direction of the third; and one of the two
cases holds. -/
theorem mem_and_direction_of_prism (hT : IsPolytope T) (hI : IsPolytope I) (hIne : I.Nonempty)
    (hdI : affineDim I = 1) (hΔ : IsPolytope Δ) (ψ : FaceLattice (I ×ˢ Δ) ≃o FaceLattice T)
    {a b c : V} (ha : IsFace Δ {a}) (hb : IsFace Δ {b}) (hc : IsFace Δ {c})
    (hab : IsFace Δ (segment ℝ a b)) (hac : IsFace Δ (segment ℝ a c))
    (hbc : IsFace Δ (segment ℝ b c)) (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    (∀ p, p ∈ affineSpan ℝ (prismFace ψ ha) → p ∈ affineSpan ℝ (prismFace ψ hb) →
        p ∈ affineSpan ℝ (prismFace ψ hc)) ∧
      ((affineSpan ℝ (prismFace ψ ha)).direction = (affineSpan ℝ (prismFace ψ hb)).direction →
        (affineSpan ℝ (prismFace ψ ha)).direction = (affineSpan ℝ (prismFace ψ hc)).direction) ∧
      ((∃ p, p ∈ affineSpan ℝ (prismFace ψ ha) ∧ p ∈ affineSpan ℝ (prismFace ψ hb)) ∨
        (affineSpan ℝ (prismFace ψ ha)).direction = (affineSpan ℝ (prismFace ψ hb)).direction) := by
  have hd := fun {F : Set V} (hF : IsFace Δ F) hne =>
    affineDim_prismFace hT hI hIne hdI hΔ ψ hF hne
  have hsub := fun {F G : Set V} (hF : IsFace Δ F) (hG : IsFace Δ G) =>
    prismFace_subset_iff ψ hIne hF hG
  have hs : ∀ {x y : V}, x ≠ y → ∀ h : IsFace Δ (segment ℝ x y), affineDim (prismFace ψ h) = 2 :=
    fun hxy h => by rw [(hd h ⟨_, left_mem_segment ℝ _ _⟩).2, affineDim_segment hxy]
  have hv : ∀ {x : V} (h : IsFace Δ {x}),
      (prismFace ψ h).Nonempty ∧ affineDim (prismFace ψ h) = 1 :=
    fun h => by
      have := hd h (singleton_nonempty _)
      rwa [affineDim_singleton, zero_add] at this
  -- a vertex of the triangle does not lie on the opposite edge
  have hnot : ∀ {x y z : V}, x ≠ y → x ≠ z → IsFace Δ {x} → segment ℝ y z ⊆ Δ →
      x ∉ segment ℝ y z := by
    intro x y z hxy hxz hx hyz hmem
    have h4 := (isFace_singleton_iff hΔ).1 hx
    have h5 := h4.2 (hyz (left_mem_segment ℝ y z)) (hyz (right_mem_segment ℝ y z))
    rcases eq_or_ne y z with rfl | hne
    · rw [segment_same] at hmem
      exact hxy hmem
    · refine hxy (h5 ?_).symm
      rw [← insert_endpoints_openSegment] at hmem
      rcases hmem with h | h | h
      · exact absurd h hxy
      · exact absurd h hxz
      · exact h
  have hne : ∀ {F G : Set V} (hF : IsFace Δ F) (hG : IsFace Δ G), (∃ x ∈ F, x ∉ G) →
      prismFace ψ hF ≠ prismFace ψ hG := fun hF hG ⟨x, hx, hx'⟩ h =>
    hx' ((hsub hF hG).1 h.subset hx)
  have hl : ∀ x y : V, {x} ⊆ segment ℝ x y := fun x y =>
    singleton_subset_iff.2 (left_mem_segment ℝ x y)
  have hr : ∀ x y : V, {y} ⊆ segment ℝ x y := fun x y =>
    singleton_subset_iff.2 (right_mem_segment ℝ x y)
  exact mem_and_direction_of_three_faces (isFace_prismFace ψ hab) (isFace_prismFace ψ hac)
    (isFace_prismFace ψ hbc)
    (hne hab hac ⟨b, right_mem_segment ℝ _ _, hnot h₁.symm h₃ hb hac.subset⟩)
    (hne hab hbc ⟨a, left_mem_segment ℝ _ _, hnot h₁ h₂ ha hbc.subset⟩)
    (hne hac hbc ⟨a, left_mem_segment ℝ _ _, hnot h₁ h₂ ha hbc.subset⟩)
    (hs h₁ hab) (hs h₂ hac) (hs h₃ hbc) ((hsub ha hab).2 (hl _ _)) ((hsub ha hac).2 (hl _ _))
    ((hsub hb hab).2 (hr _ _)) ((hsub hb hbc).2 (hl _ _)) ((hsub hc hac).2 (hr _ _))
    ((hsub hc hbc).2 (hr _ _))
    (hv ha).1 (hv hb).1 (hv hc).1 (hv ha).2 (hv hb).2 (hv hc).2

end Prism

end TopComb.Polytopes
