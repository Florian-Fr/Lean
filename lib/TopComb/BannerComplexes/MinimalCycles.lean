module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TopComb.BannerComplexes.Chains
public import TopComb.Rigidity.Pseudomanifold

/-!
# The graphs of minimal cycles are highly connected

Let `K` be a simplicial complex of dimension `d - 1`. It is *banner* if each critical set of
vertices with at least `d` elements is a face, see `TopComb.BannerComplexes.Chains`. The *banner
number* `b(K)` is the smallest `b` such that the link of each face with `b` vertices that lies in a
face with `d` vertices is banner or the boundary of a triangle. Flag complexes are banner, and the
banner number of a banner complex is zero.

The complex `K` is a *minimal cycle* over a ring `R` if it is finite and pure and there is a cycle
`ζ` on the faces with `d` vertices such that the support of `ζ` consists of all these faces and
each cycle is a multiple of `ζ`.

* `TopComb.BannerComplexes.IsMinimalCycleComplex.not_acyc_of_not_reachable`: if the deletion of a
  set of vertices disconnects the graph of a minimal cycle, then the subcomplex on this set has a
  reduced homology class of dimension `d - 2`.
* `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected`: **the graph of a minimal cycle
  `K` of dimension `d - 1` over an integral domain is `(2 d - b(K) - 2)`-connected** (Theorem 12 of
  arXiv:1409.6657).
* `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isFlag`: the graph of a flag
  minimal cycle is `(2 d - 2)`-connected (Corollary 13 of arXiv:1409.6657).

## References

* K. A. Adiprasito, A. Goodarzi, M. Varbaro, *Connectivity of pseudomanifold graphs from an
  algebraic point of view*, arXiv:1409.6657.
-/

@[expose] public section

open Finset Finsupp PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain

namespace TopComb.BannerComplexes

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-! ### Banner complexes -/

/-- The complex `K` is **banner** for the number `d` if each set `W` with at least `d` elements is a
face, provided that any two elements of `W` form a face and that `W ∖ {v}` is a face or empty for
some `v ∈ W`. For a complex `K` of dimension `d - 1` this is the definition of a banner complex in
arXiv:1409.6657. -/
def IsBanner (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  IsBannerFamily (augFaces K) d

theorem isBanner_iff : IsBanner K d ↔ ∀ W : Finset ι, (∀ u ∈ W, ∀ v ∈ W, {u, v} ∈ K) →
    (∃ v ∈ W, W.erase v = ∅ ∨ W.erase v ∈ K) → d ≤ W.card → W ∈ K := by
  refine forall_congr' fun W => ⟨fun h h1 h2 h3 => ?_, fun h h1 h2 => ?_⟩
  · refine (h ⟨fun u hu v hv => .inr (h1 u hu v hv), h2⟩ h3).resolve_left ?_
    obtain ⟨v, hv, -⟩ := h2
    exact ne_empty_of_mem hv
  · exact .inr (h (fun u hu v hv => (h1.1 u hu v hv).resolve_left (insert_ne_empty u {v})) h1.2 h2)

/-- Flag complexes are banner. -/
theorem isBanner_of_isFlag (hK : K.IsFlag) (d : ℕ) : IsBanner K d := by
  refine isBanner_iff.mpr fun W h1 ⟨v, hv, _⟩ _ =>
    isFlag_iff.mp hK ⟨v, hv⟩ fun τ hτ hτW hc => ?_
  obtain ⟨a, ha⟩ := hτ
  have hcard : (τ.erase a).card ≤ 1 := by
    rw [card_erase_of_mem ha]
    omega
  rcases (τ.erase a).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
  · have : τ = {a, a} := by rw [← insert_erase ha, h0]; simp
    rw [this]
    exact h1 a (hτW ha) a (hτW ha)
  · have h2 : τ.erase a = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
      (by simpa using hcard)).symm
    rw [← insert_erase ha, h2]
    exact h1 a (hτW ha) b (hτW (mem_of_mem_erase hb))

/-- The faces of the link of a face, together with the empty set. -/
theorem augFaces_link {σ : Finset ι} (hσ : σ ∈ augFaces K) :
    augFaces (link K σ) = familyLink (augFaces K) σ := by
  ext s
  constructor
  · rintro (rfl | hs)
    · exact ⟨disjoint_empty_left σ, by rwa [empty_union]⟩
    · obtain ⟨-, h1, h2⟩ := mem_link_nonempty.mp hs
      exact ⟨h1, .inr h2⟩
  · rintro ⟨h1, h2⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact .inl rfl
    · exact .inr (mem_link_nonempty.mpr
        ⟨hs, h1, h2.resolve_left (hs.mono subset_union_left).ne_empty⟩)

/-- The links of the vertices of a banner complex are banner. -/
theorem IsBanner.link_singleton (hK : IsBanner K (d + 1)) {v : ι} (hv : {v} ∈ K) :
    IsBanner (link K {v}) d := by
  have h := IsBannerFamily.vertexLink augFaces_down hK v
  have h2 : augFaces (link K {v}) = vertexLink (augFaces K) v := by
    rw [augFaces_link (.inr hv)]
    ext s
    simp only [familyLink, vertexLink, Set.mem_ofPred_eq, disjoint_singleton_right,
      union_singleton]
  rwa [IsBanner, h2]

/-- The link of `σ` in a complex of dimension `d - 1` is banner or the boundary of a triangle. -/
def IsBannerOrTriangle (K : PreAbstractSimplicialComplex ι) (d : ℕ) (σ : Finset ι) : Prop :=
  IsBanner (link K σ) (d - σ.card) ∨ ∃ T : Finset ι, T.card = 3 ∧ link K σ = simplexBoundary T

/-- The **banner number** of a complex `K` of dimension `d - 1`: the smallest `b` such that the
link of each face with `b` vertices that lies in a face with `d` vertices is banner or the boundary
of a triangle. The empty face, whose link is `K`, is the face with no vertices. -/
noncomputable def bannerNumber (K : PreAbstractSimplicialComplex ι) (d : ℕ) : ℕ :=
  sInf {b | ∀ σ ∈ augFaces K, σ.card = b → (∃ τ ∈ augFaces K, σ ⊆ τ ∧ τ.card = d) →
    IsBannerOrTriangle K d σ}

theorem bannerNumber_spec : ∀ σ ∈ augFaces K, σ.card = bannerNumber K d →
    (∃ τ ∈ augFaces K, σ ⊆ τ ∧ τ.card = d) → IsBannerOrTriangle K d σ := by
  refine Nat.sInf_mem (s := {b | ∀ σ ∈ augFaces K, σ.card = b →
    (∃ τ ∈ augFaces K, σ ⊆ τ ∧ τ.card = d) → IsBannerOrTriangle K d σ}) ⟨d + 1, ?_⟩
  rintro σ - hσ ⟨τ, -, h1, h2⟩
  have := card_le_card h1
  omega

/-- The banner number of a banner complex is zero. -/
theorem bannerNumber_eq_zero (hK : IsBanner K d) : bannerNumber K d = 0 := by
  refine Nat.sInf_eq_zero.mpr (.inl ?_)
  rintro σ - hσ -
  rw [card_eq_zero.mp hσ]
  left
  rwa [link_empty, card_empty, Nat.sub_zero]

/-- The banner number of a complex of dimension at most `d - 1` is at most `d - 1`. -/
theorem bannerNumber_le (hd : 1 ≤ d) (hK : ∀ s ∈ K, s.card ≤ d) : bannerNumber K d ≤ d - 1 := by
  refine Nat.sInf_le fun σ hσ hc _ => .inl (isBanner_iff.mpr fun W h1 ⟨v, hv, _⟩ _ => ?_)
  have h2 : W = {v} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hv, fun u hu => ?_⟩
    by_contra huv
    obtain ⟨-, h3, h4⟩ := mem_link_nonempty.mp (h1 u hu v hv)
    have := hK _ h4
    rw [card_union_of_disjoint h3, card_pair huv, hc] at this
    omega
  rw [h2]
  simpa using h1 v hv v hv

/-- The complexes with banner number `b` have banner links in the sense of
`TopComb.BannerComplexes.HasBannerLinks`. -/
theorem hasBannerLinks_bannerNumber (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    HasBannerLinks (augFaces K) d (bannerNumber K d) := by
  intro σ hσ hb hτ
  rw [← augFaces_link hσ]
  rcases bannerNumber_spec σ hσ hb hτ with h | ⟨T, hT, h⟩
  · left
    rwa [← hb]
  · refine .inr ⟨T, hT, ?_⟩
    rw [h]
    ext s
    constructor
    · rintro (rfl | hs)
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset T, fun h => by
          rw [← h, card_empty] at hT; omega⟩
      · exact (mem_simplexBoundary.mp hs).2
    · intro hs
      exact s.eq_empty_or_nonempty.imp id fun hne => mem_simplexBoundary.mpr ⟨hne, hs⟩

/-! ### Minimal cycles -/

end TopComb.BannerComplexes

namespace TopComb.BannerComplexes

variable {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
  {R : Type*} [CommRing R]

/-- The complex `K` of dimension `d - 1` is a **minimal cycle** over the ring `R`: it is finite,
pure and not empty, and there is a cycle `ζ` on the faces with `d` vertices whose support consists
of all faces with `d` vertices, such that each cycle is a multiple of `ζ`. Since `K` has no faces
with more than `d` vertices, the cycles are the homology classes of dimension `d - 1`. The linear
order of the vertices gives the signs of the boundary map. -/
structure IsMinimalCycleComplex (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex ι)
    (d : ℕ) : Prop where
  finite : K.faces.Finite
  ne_bot : K ≠ ⊥
  isPure : ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ t.card = d
  exists_cycle : ∃ ζ : Finset ι →₀ R, bd R ζ = 0 ∧ (∀ s, ζ s ≠ 0 ↔ s ∈ K ∧ s.card = d) ∧
    ∀ z, supp R K.faces d z → bd R z = 0 → ∃ r : R, z = r • ζ

/-- The value of the boundary of a chain at a set `t` depends only on the values of the chain at the
sets that contain `t`. -/
theorem bd_apply_congr {c c' : Finset ι →₀ R} {t : Finset ι} (h : ∀ s, t ⊆ s → c s = c' s) :
    bd R c t = bd R c' t := by
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub]
  by_contra hne
  rw [bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨s, hs, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.smul_apply, bdFace_apply, smul_eq_mul] at h1
  obtain ⟨w, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
  have h3 : s.erase w = t := by
    by_contra h'
    exact h2 (ite_eq_right h')
  apply Finsupp.mem_support_iff.mp hs
  rw [Finsupp.sub_apply, h s (h3 ▸ erase_subset w s), sub_self]

theorem IsMinimalCycleComplex.card_le (hK : IsMinimalCycleComplex R K d) :
    ∀ s ∈ K, s.card ≤ d := fun s hs => by
  obtain ⟨t, -, hst, hc⟩ := hK.isPure s hs
  exact hc ▸ card_le_card hst

theorem IsMinimalCycleComplex.exists_facet (hK : IsMinimalCycleComplex R K d) :
    ∃ t ∈ K, t.card = d := by
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK.ne_bot
  obtain ⟨t, ht, -, hc⟩ := hK.isPure s hs
  exact ⟨t, ht, hc⟩

theorem IsMinimalCycleComplex.one_le (hK : IsMinimalCycleComplex R K d) : 1 ≤ d := by
  obtain ⟨t, ht, hc⟩ := hK.exists_facet
  rw [← hc]
  exact card_pos.mpr (K.isRelLowerSet_faces ht).1

/-- The graph of a complex on its vertices. -/
abbrev vertexGraph (K : PreAbstractSimplicialComplex ι) : SimpleGraph (Rigidity.vertices K) :=
  K.oneSkeleton.induce (Rigidity.vertices K)

theorem vertexGraph_adj {a b : Rigidity.vertices K} {s : Finset ι} (hs : s ∈ K) (ha : a.1 ∈ s)
    (hb : b.1 ∈ s) (hab : a ≠ b) : (vertexGraph K).Adj a b :=
  oneSkeleton_adj.mpr ⟨fun h => hab (Subtype.ext h), (K.isRelLowerSet_faces hs).2
    (insert_subset ha (singleton_subset_iff.mpr hb)) (insert_nonempty _ _)⟩

/-- **Cuts of the graph of a minimal cycle carry homology.** Let `K` be a minimal cycle of dimension
`d - 1` over an integral domain, and let `T` be a set of vertices whose deletion separates the
vertices `a` and `b` in the graph of `K`. Then there is a cycle on the faces with `d - 1` vertices
in `T` that is not a boundary in the subcomplex induced on `T`. This is the part of Lemma 8 of
arXiv:1409.6657 that is used for the theorem on connectivity. -/
theorem IsMinimalCycleComplex.not_acyc_of_not_reachable [IsDomain R]
    (hK : IsMinimalCycleComplex R K d) {T : Finset ι} {a b : Rigidity.vertices K} (ha : a.1 ∉ T)
    (hb : b.1 ∉ T)
    (hab : ¬ ((vertexGraph K).induce ({v | v.1 ∈ T}ᶜ : Set _)).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ¬ Acyc R (inducedFamily (augFaces K) T) (d - 1) := by
  classical
  intro hacyc
  obtain ⟨ζ, hζ, hζK, hmin⟩ := hK.exists_cycle
  have hd := hK.one_le
  -- the vertices that are reachable from `a`
  let A : Set ι := {x | ∃ (h : x ∈ Rigidity.vertices K) (hx : x ∉ T),
    ((vertexGraph K).induce ({v | v.1 ∈ T}ᶜ : Set _)).Reachable ⟨a, ha⟩ ⟨⟨x, h⟩, hx⟩}
  have hA : ∀ s ∈ K, ∀ x ∈ s, ∀ y ∈ s, y ∉ T → x ∈ A → y ∈ A := by
    intro s hs x hx y hy hyT ⟨h, hxT, hr⟩
    have hyK : y ∈ Rigidity.vertices K := (K.isRelLowerSet_faces hs).2
      (singleton_subset_iff.mpr hy) (singleton_nonempty y)
    refine ⟨hyK, hyT, hr.trans ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact .refl _
    · exact SimpleGraph.Adj.reachable (vertexGraph_adj (a := ⟨x, h⟩) (b := ⟨y, hyK⟩) hs hx hy
        fun h => hxy (congrArg Subtype.val h))
  have haA : a.1 ∈ A := ⟨a.2, ha, .refl _⟩
  have hbA : b.1 ∉ A := fun ⟨_, _, hr⟩ => hab hr
  let ζ' := ζ.filter fun s => ∃ x ∈ s, x ∈ A
  have hζ'1 : ∀ s, (∃ x ∈ s, x ∈ A) → ζ' s = ζ s := fun s hs => Finsupp.filter_apply_pos _ _ hs
  have hζ'2 : ∀ s, ¬ (∃ x ∈ s, x ∈ A) → ζ' s = 0 := fun s hs => Finsupp.filter_apply_neg _ _ hs
  have hζ'S : supp R (augFaces K) (d - 1 + 1) ζ' := (supp_iff R).mpr fun s hs => by
    by_cases h : ∃ x ∈ s, x ∈ A
    · rw [hζ'1 s h] at hs
      obtain ⟨h1, h2⟩ := (hζK s).mp hs
      exact ⟨.inr h1, by omega⟩
    · exact absurd (hζ'2 s h) hs
  have hbS := (supp_iff R).mp (supp_bd R augFaces_down hζ'S)
  -- the boundary of the part of the cycle that meets `A` lies in `T`
  have hbT : supp R (inducedFamily (augFaces K) T) (d - 1) (bd R ζ') := by
    refine (supp_iff R).mpr fun t ht => ⟨⟨(hbS t ht).1, fun x hx => ?_⟩, (hbS t ht).2⟩
    by_contra hxT
    apply ht
    by_cases hxA : x ∈ A
    · rw [bd_apply_congr (c' := ζ) fun s hts => hζ'1 s ⟨x, hts hx, hxA⟩, hζ]
      rfl
    · rw [bd_apply_congr (c' := 0) fun s hts => ?_, map_zero]
      · rfl
      · rw [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hs
        have hsA : ∃ y ∈ s, y ∈ A := by
          by_contra h
          exact hs (hζ'2 s h)
        obtain ⟨y, hy, hyA⟩ := hsA
        have hsK := ((hζK s).mp (by rwa [hζ'1 s ⟨y, hy, hyA⟩] at hs)).1
        exact hxA (hA s hsK y hy x (hts hx) hxT hyA)
  obtain ⟨η, hη, hbη⟩ := hacyc _ hbT (bd_bd R ζ')
  have hη0 : ∀ s, ∀ x ∈ s, x ∉ T → η s = 0 := fun s x hx hxT => by
    by_contra hs
    exact hxT (((supp_iff R).mp hη s hs).1.2 hx)
  obtain ⟨r, hr⟩ := hmin (ζ' - η) (Submodule.sub_mem _ ((supp_iff R).mpr fun s hs => by
      have := (supp_iff R).mp hζ'S s hs
      exact ⟨this.1.resolve_left (card_pos.mp (by omega)).ne_empty, by omega⟩)
    ((supp_iff R).mpr fun s hs => by
      have := (supp_iff R).mp hη s hs
      exact ⟨this.1.1.resolve_left (card_pos.mp (by omega)).ne_empty, by omega⟩))
    (by rw [map_sub, hbη, sub_self])
  -- the coefficient `r` is one at the faces that contain `a`, and zero at those that contain `b`
  obtain ⟨s, hs, has, hsc⟩ := hK.isPure _ a.2
  obtain ⟨t, ht, hbt, htc⟩ := hK.isPure _ b.2
  rw [singleton_subset_iff] at has hbt
  have h1 := DFunLike.congr_fun hr s
  rw [Finsupp.sub_apply, hη0 s a has ha, sub_zero, hζ'1 s ⟨a, has, haA⟩, Finsupp.smul_apply,
    smul_eq_mul] at h1
  have h2 := DFunLike.congr_fun hr t
  rw [Finsupp.sub_apply, hη0 t b hbt hb, sub_zero, hζ'2 t fun ⟨x, hx, hxA⟩ =>
    hbA (hA t ht x hx b hbt hb hxA), Finsupp.smul_apply, smul_eq_mul] at h2
  have hr0 : r = 0 := (mul_eq_zero.mp h2.symm).resolve_right ((hζK t).mpr ⟨ht, htc⟩)
  rw [hr0, zero_mul] at h1
  exact (hζK s).mpr ⟨hs, hsc⟩ h1

theorem IsMinimalCycleComplex.card_le_augFaces (hK : IsMinimalCycleComplex R K d) :
    ∀ s ∈ augFaces K, s.card ≤ d := by
  rintro s (rfl | hs)
  · exact Nat.zero_le _
  · exact hK.card_le s hs

theorem IsMinimalCycleComplex.exists_superset (hK : IsMinimalCycleComplex R K d) :
    ∀ s ∈ augFaces K, ∃ t ∈ augFaces K, s ⊆ t ∧ t.card = d := by
  rintro s (rfl | hs)
  · obtain ⟨t, ht, hc⟩ := hK.exists_facet
    exact ⟨t, .inr ht, empty_subset t, hc⟩
  · obtain ⟨t, ht, h⟩ := hK.isPure s hs
    exact ⟨t, .inr ht, h⟩

/-- A minimal cycle `K` of dimension `d - 1` has more than `2 d - b(K) - 2` vertices. -/
theorem IsMinimalCycleComplex.le_ncard_vertices (hK : IsMinimalCycleComplex R K d) :
    2 * d ≤ (Rigidity.vertices K).ncard + bannerNumber K d + 1 := by
  obtain ⟨ζ, hζ, hζK, -⟩ := hK.exists_cycle
  have hfin := Rigidity.finite_vertices hK.finite
  have h0 : ζ ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht, hc⟩ := hK.exists_facet
    exact (hζK t).mpr ⟨ht, hc⟩ rfl
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact le_card_of_cycle_of_links augFaces_down hK.card_le_augFaces
    (hasBannerLinks_bannerNumber K d) ((supp_iff R).mpr fun s hs =>
      ⟨.inr ((hζK s).mp hs).1, ((hζK s).mp hs).2⟩) hζ h0 fun s hs x hx =>
        hfin.mem_toFinset.mpr ((K.isRelLowerSet_faces ((hζK s).mp hs).1).2
          (singleton_subset_iff.mpr hx) (singleton_nonempty x))

/-- **The graphs of minimal cycles** (Theorem 12 of arXiv:1409.6657). Let `K` be a minimal cycle of
dimension `d - 1` over an integral domain. The graph of `K` is `(2 d - b(K) - 2)`-connected, where
`b(K)` is the banner number: it has more than `2 d - b(K) - 2` vertices, and it remains connected
if fewer than `2 d - b(K) - 2` vertices are removed. -/
theorem IsMinimalCycleComplex.isVertexConnected [IsDomain R] (hK : IsMinimalCycleComplex R K d) :
    (vertexGraph K).IsVertexConnected ((2 * d - bannerNumber K d - 2 : ℕ) : ℕ∞) := by
  have hfin := Rigidity.finite_vertices hK.finite
  have : Finite (Rigidity.vertices K) := hfin
  have hd := hK.one_le
  rw [SimpleGraph.isVertexConnected_iff]
  constructor
  · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    have h1 := hK.le_ncard_vertices
    have h2 : 0 < (Rigidity.vertices K).ncard := by
      obtain ⟨x, hx⟩ := Pseudomanifold.exists_singleton_mem_of_ne_bot hK.ne_bot
      exact (Set.ncard_pos hfin).mpr ⟨x, hx⟩
    exact_mod_cast (by omega : 2 * d - bannerNumber K d - 2 + 1 ≤ (Rigidity.vertices K).ncard)
  · intro S hS
    have hSfin : S.Finite := S.toFinite
    obtain ⟨T, hT, hTS⟩ : ∃ T : Finset ι, T.card = S.ncard ∧ {v | v.1 ∈ T} = S := by
      refine ⟨hSfin.toFinset.map (Function.Embedding.subtype _), ?_, ?_⟩
      · rw [card_map, Set.ncard_eq_toFinset_card _ hSfin]
      · ext v
        simp
    subst hTS
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    by_contra hab
    have h1 := hK.not_acyc_of_not_reachable ha hb hab
    have h2 := le_card_of_not_acyc_of_links (j := d - 1) (b := bannerNumber K d) augFaces_down
      (fun s hs => by have := hK.card_le_augFaces s hs; omega)
      (fun s hs => by rw [Nat.sub_add_cancel hd]; exact hK.exists_superset s hs)
      (by rw [Nat.sub_add_cancel hd]; exact hasBannerLinks_bannerNumber K d) h1
    rw [← hSfin.cast_ncard_eq] at hS
    have h4 : ({v | v.1 ∈ T} : Set (Rigidity.vertices K)).ncard < 2 * d - bannerNumber K d - 2 := by
      exact_mod_cast hS
    omega

/-- **The graphs of banner minimal cycles** (Corollary 13 of arXiv:1409.6657): the graph of a banner
minimal cycle of dimension `d - 1` over an integral domain is `(2 d - 2)`-connected. -/
theorem IsMinimalCycleComplex.isVertexConnected_of_isBanner [IsDomain R]
    (hK : IsMinimalCycleComplex R K d) (hb : IsBanner K d) :
    (vertexGraph K).IsVertexConnected ((2 * d - 2 : ℕ) : ℕ∞) := by
  have := hK.isVertexConnected
  rwa [bannerNumber_eq_zero hb, Nat.sub_zero] at this

/-- **The graphs of flag minimal cycles** (Corollary 13 of arXiv:1409.6657): the graph of a flag
minimal cycle of dimension `d - 1` over an integral domain is `(2 d - 2)`-connected. -/
theorem IsMinimalCycleComplex.isVertexConnected_of_isFlag [IsDomain R]
    (hK : IsMinimalCycleComplex R K d) (hf : K.IsFlag) :
    (vertexGraph K).IsVertexConnected ((2 * d - 2 : ℕ) : ℕ∞) :=
  hK.isVertexConnected_of_isBanner (isBanner_of_isFlag hf d)

end TopComb.BannerComplexes
