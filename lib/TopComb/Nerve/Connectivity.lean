module

public import TopComb.Nerve.NerveLemma
public import TopComb.Connectivity.GlueReverse
public import TopComb.Connectivity.Join
public import TopComb.Connectivity.GlueCover
public import TopComb.Index.Conn
public import TopComb.Connectivity.NerveConn

/-!
# Björner's connectivity nerve lemma

* `TopComb.Nerve.isConnBelow_orderComplex_of_fibers`: **a connectivity fiber lemma for finite
  posets** (after A. Björner, *Nerves, fibers and homotopy groups*, J. Combin. Theory Ser. A 102
  (2003), Theorem 1). Let `f : P →o Q` be a monotone map of finite posets with `Δ(Q)`
  `IsConnBelow c`, and suppose that for every `y ∈ Q` either `Q_{>y}` is empty and the fiber
  `f⁻¹(Q_{≤y})` is `IsConnBelow c`, or the fiber is `IsConnBelow a` and `Q_{>y}` is
  `IsConnBelow b` with `c ≤ a + b + 1`. Then `Δ(P)` is `IsConnBelow c`.
* `TopComb.Nerve.isConnBelow_poly_of_nerve`, `TopComb.Nerve.connGE_realization_of_nerve`:
  **Björner's connectivity nerve lemma** (Björner 2003, Theorem 6; *Topological methods*,
  Handbook of Combinatorics (1995), Theorem 10.6 (ii)) for a finite simplicial complex covered by
  finitely many subcomplexes: if the nerve of the cover is `k`-connected and every nonempty
  intersection of `s` members of the cover is `(k - s + 1)`-connected, then the complex is
  `k`-connected.

The fiber lemma follows Barmak's proof of Quillen's fiber lemma (arXiv:1005.0538, §3; lib's
`TopComb.Nerve.exists_homotopyEquiv_orderComplexMap`) in the non-Hausdorff mapping cylinder
`B(f)`. The inclusion `Δ(Q) ↪ Δ(B(f))` is a homotopy equivalence (removing the points of `P` from
the top down, `TopComb.Nerve.inclusionHomotopyEquiv_range_inr`), so `Δ(B(f))` is `IsConnBelow c`.
The points of `Q` are then removed from the bottom up, keeping an upper set of `Q`. The link of a
minimal point `y` is the join `Δ(f⁻¹(Q_{≤y})) ∗ Δ(Q_{>y})`
(`TopComb.Nerve.isConnBelow_orderComplex_union_of_lt`, from the connectivity of joins), which is
`IsConnBelow c`; deleting a vertex with such a link keeps `IsConnBelow c`
(`TopComb.isConnBelow_poly_deletion`). What is left is `Δ(P)`.

For the nerve lemma, `f` is lib's map `σ ↦ {i | σ ∈ U i}` from the face poset of the complex to
the opposite of the face poset of the nerve (`TopComb.Nerve.coverFaceOrderHom`). Its fiber over a
face `τ` of the nerve is the face poset of `⋂ i ∈ τ, U i`, and `Q_{>τ}` is the face poset of the
boundary of the simplex `τ`, a sphere of dimension `|τ| - 2`, which is `(|τ| - 3)`-connected
(`TopComb.Nerve.isConnBelow_simplexBoundary`).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike TopologicalSpace
open scoped ContinuousMap

namespace TopComb.Nerve

/-! ### Joins of order complexes -/

section Join

variable {X : Type} [PartialOrder X] [DecidableEq X]

/-- If every point of `S₁` lies below every point of `S₂`, the order complex of `S₁ ∪ S₂` is the
join of the order complexes of `S₁` and `S₂`. -/
theorem map_join_orderComplex {S₁ S₂ : Set X} (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    ((orderComplex S₁).join (orderComplex S₂)).toPreAbstractSimplicialComplex.map
        (Function.Embedding.sumSet
          (Set.disjoint_left.2 fun a h₁ h₂ => lt_irrefl a (h a h₁ a h₂))) =
      fullSub (orderComplex X).toPreAbstractSimplicialComplex (S₁ ∪ S₂) := by
  classical
  set e := Function.Embedding.sumSet
    (Set.disjoint_left.2 fun a h₁ h₂ => lt_irrefl a (h a h₁ a h₂))
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_fullSub_orderComplex]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_join_iff] at hσ
    obtain ⟨hne, hl, hr⟩ := hσ
    have hcl : ∀ a ∈ σ.toLeft, ∀ a' ∈ σ.toLeft, a ≤ a' ∨ a' ≤ a := by
      intro a ha a' ha'
      rcases hl with hl | hl
      · rw [hl] at ha
        exact absurd ha (Finset.notMem_empty a)
      · exact (mem_orderComplex_iff'.1 hl).2 a ha a' ha'
    have hcr : ∀ b ∈ σ.toRight, ∀ b' ∈ σ.toRight, b ≤ b' ∨ b' ≤ b := by
      intro b hb b' hb'
      rcases hr with hr | hr
      · rw [hr] at hb
        exact absurd hb (Finset.notMem_empty b)
      · exact (mem_orderComplex_iff'.1 hr).2 b hb b' hb'
    refine ⟨hne.image _, fun p hp q hq => ?_, fun p hp => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
      rcases u with u | u <;> rcases w with w | w
      · exact hcl u (Finset.mem_toLeft.2 hu) w (Finset.mem_toLeft.2 hw)
      · exact Or.inl (h _ u.2 _ w.2).le
      · exact Or.inr (h _ w.2 _ u.2).le
      · exact hcr u (Finset.mem_toRight.2 hu) w (Finset.mem_toRight.2 hw)
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hp
      rcases u with u | u
      · exact Or.inl u.2
      · exact Or.inr u.2
  · rintro ⟨hne, hch, hS⟩
    have hinj : Set.InjOn e (e ⁻¹' ↑τ) := e.injective.injOn
    have hrange : ∀ p ∈ τ, p ∈ Set.range e := by
      intro p hp
      rcases hS p hp with h₁ | h₂
      · exact ⟨Sum.inl ⟨p, h₁⟩, rfl⟩
      · exact ⟨Sum.inr ⟨p, h₂⟩, rfl⟩
    refine ⟨τ.preimage e hinj, ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        AbstractSimplicialComplex.mem_join_iff]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨u, hu⟩ := hrange p hp
        exact ⟨u, Finset.mem_preimage.2 (hu ▸ hp)⟩
      · rcases (τ.preimage e hinj).toLeft.eq_empty_or_nonempty with he | hne'
        · exact Or.inl he
        · refine Or.inr (mem_orderComplex_iff'.2 ⟨hne', fun a ha b hb => ?_⟩)
          rw [Finset.mem_toLeft, Finset.mem_preimage] at ha hb
          exact hch _ ha _ hb
      · rcases (τ.preimage e hinj).toRight.eq_empty_or_nonempty with he | hne'
        · exact Or.inl he
        · refine Or.inr (mem_orderComplex_iff'.2 ⟨hne', fun a ha b hb => ?_⟩)
          rw [Finset.mem_toRight, Finset.mem_preimage] at ha hb
          exact hch _ ha _ hb
    · rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem hrange

/-- **Connectivity of a join of order complexes.** If every point of `S₁` lies below every point
of `S₂`, the order complex of `S₁` is `IsConnBelow a` and that of `S₂` is `IsConnBelow b`, then
the order complex of `S₁ ∪ S₂` is `IsConnBelow (a + b + 1)`. -/
theorem isConnBelow_orderComplex_union_of_lt {S₁ S₂ : Set X} [Finite S₁] [Finite S₂]
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) {a b : ℕ}
    (h₁ : IsConnBelow a (Realization (orderComplex S₁)))
    (h₂ : IsConnBelow b (Realization (orderComplex S₂))) :
    IsConnBelow (a + b + 1)
      (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex (S₁ ∪ S₂))) :=
  (IsConnBelow.homeomorph_iff ((realizationHomeomorph _).trans
    ((relabelHomeomorph _ (Function.Embedding.sumSet
      (Set.disjoint_left.2 fun a h₁ h₂ => lt_irrefl a (h a h₁ a h₂)))).trans
      (congrHomeomorph (map_join_orderComplex h)))) _).1 (isConnBelow_join h₁ h₂)

end Join

/-! ### The boundary of a simplex -/

section Boundary

variable {ι : Type} [DecidableEq ι]

/-- **The boundary of a simplex is highly connected.** For `|J| ≥ 2`, the boundary of the simplex
on `J` (a sphere of dimension `|J| - 2`) is `IsConnBelow (|J| - 2)`, that is
`(|J| - 3)`-connected. -/
theorem isConnBelow_simplexBoundary {J : Finset ι} (hJ : 2 ≤ J.card) :
    IsConnBelow (J.card - 2) (Poly (simplexBoundary J)) := by
  have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
  have heq : simplexBoundary J = ⨆ i ∈ J, simplex (J.erase i) := by
    refine SetLike.ext fun σ => ?_
    rw [mem_biSup_iff, mem_simplexBoundary]
    constructor
    · rintro ⟨hne, hss⟩
      obtain ⟨i, hiJ, hiσ⟩ := Finset.exists_of_ssubset hss
      refine ⟨i, hiJ, mem_simplex.2 ⟨hne, fun x hx => Finset.mem_erase.2
        ⟨fun h => hiσ (h ▸ hx), hss.subset hx⟩⟩⟩
    · rintro ⟨i, hiJ, hσ⟩
      obtain ⟨hne, hsub⟩ := mem_simplex.1 hσ
      exact ⟨hne, Finset.ssubset_iff_subset_ne.2 ⟨hsub.trans (Finset.erase_subset i J),
        fun h => by
          have := hsub (h ▸ hiJ : i ∈ σ)
          exact (Finset.notMem_erase i J) this⟩⟩
  rw [heq]
  refine isConnBelow_poly_biSup ⊤ hJne fun T hT hTne hTc => ?_
  obtain ⟨v, hvJ, hvT⟩ : ∃ v ∈ J, v ∉ T := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show J ⊆ T from hcon)
    omega
  have hcone : IsCone (⨅ i ∈ T, simplex (J.erase i)) v := by
    have hv : ∀ i ∈ T, v ∈ J.erase i := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => hvT (h ▸ hi), hvJ⟩
    refine ⟨?_, fun σ hσ => ?_⟩
    · rw [mem_biInf_iff _ hTne]
      exact fun i hi => mem_simplex.2 ⟨Finset.singleton_nonempty v,
        Finset.singleton_subset_iff.2 (hv i hi)⟩
    · rw [mem_biInf_iff _ hTne] at hσ ⊢
      exact fun i hi => mem_simplex.2 ⟨Finset.insert_nonempty v σ,
        Finset.insert_subset (hv i hi) (mem_simplex.1 (hσ i hi)).2⟩
  exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) hcone _

/-- The faces of a precomplex `N` strictly inside a face `y`, in the opposite order, are the faces
of the boundary of the simplex on `y`. -/
def simplexBoundaryOrderIso (N : PreAbstractSimplicialComplex ι) (y : (Face N)ᵒᵈ) :
    {z : (Face N)ᵒᵈ // y < z} ≃o (Face (simplexBoundary (OrderDual.ofDual y).1))ᵒᵈ where
  toFun z := OrderDual.toDual ⟨(OrderDual.ofDual z.1).1, mem_simplexBoundary.2
    ⟨(N.isRelLowerSet_faces (OrderDual.ofDual z.1).2).1, z.2⟩⟩
  invFun w := ⟨OrderDual.toDual ⟨(OrderDual.ofDual w).1,
    (N.isRelLowerSet_faces (OrderDual.ofDual y).2).2
      (mem_simplexBoundary.1 (OrderDual.ofDual w).2).2.subset
      (mem_simplexBoundary.1 (OrderDual.ofDual w).2).1⟩,
    (mem_simplexBoundary.1 (OrderDual.ofDual w).2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The order complex of the faces strictly inside a face `y` of `N` has the polyhedron of the
boundary of the simplex `y`. -/
def simplexBoundaryHomeomorph (N : PreAbstractSimplicialComplex ι) (y : (Face N)ᵒᵈ) :
    Realization (orderComplex {z : (Face N)ᵒᵈ // y < z}) ≃ₜ
      Poly (simplexBoundary (OrderDual.ofDual y).1) :=
  (orderComplexHomeomorphOfOrderIso (simplexBoundaryOrderIso N y)).trans
    ((realizationHomeomorph _).trans
    ((orderComplexOrderDualHomeomorph _).trans ((realizationHomeomorph _).symm.trans
      (orderComplexFaceHomeomorph _))))

end Boundary

/-! ### The connectivity fiber lemma for finite posets -/

section Poset

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P →o Q}

set_option quotPrecheck false in
/-- The order complex of the mapping cylinder, as a precomplex. -/
local notation "𝒦" f:max => (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex

open MappingCylinder

/-- The inclusion of `Q_{>y}` into the mapping cylinder. -/
def strictUpperEmbedding (f : P →o Q) (y : Q) : {z : Q // y < z} ↪o MappingCylinder f :=
  (OrderEmbedding.subtype _).trans (inr f)

theorem range_upEmbedding (y : Q) :
    Set.range (strictUpperEmbedding f y) = inr f '' {z | y < z} := by
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.1, z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

/-- **Removing the points of an upper set of `Q` from the bottom up.** If the link of every point
`y` of `Q` in the mapping cylinder (the order complex of `f⁻¹(Q_{≤y}) ∪ Q_{>y}`) is
`IsConnBelow c`, and the order complex of `P ∪ A` is `IsConnBelow c` for an upper set `A` of `Q`,
then the order complex of `P` is `IsConnBelow c`. -/
theorem isConnBelow_range_inl_of_isUpperSet [DecidableEq P] [DecidableEq Q] {c : ℕ}
    (hlink : ∀ y : Q, IsConnBelow c (Poly (fullSub (𝒦 f)
      (Set.range (fiberEmbedding f y) ∪ Set.range (strictUpperEmbedding f y)))))
    (A : Finset Q) (hA : IsUpperSet (A : Set Q))
    (h : IsConnBelow c (Poly (fullSub (𝒦 f) (Set.range (inl f) ∪ inr f '' ↑A)))) :
    IsConnBelow c (Poly (fullSub (𝒦 f) (Set.range (inl f)))) := by
  induction A using Finset.strongInduction with
  | H A ih =>
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, Set.image_empty, Set.union_empty] at h
    exact h
  obtain ⟨y, hy⟩ := Finset.exists_minimal hne
  set S : Set (MappingCylinder f) := Set.range (inl f) ∪ inr f '' ↑A with hS
  have hyS : inr f y ∈ S := Or.inr ⟨y, hy.prop, rfl⟩
  have hmemS : ∀ y', inr f y' ∈ S → y' ∈ A := fun y' => mem_of_inr_mem_range_inl_union
  have hdel : S \ {inr f y} = Set.range (inl f) ∪ inr f '' ↑(A.erase y) :=
    range_inl_union_image_inr_diff A y
  -- The link of `y`: the fiber below, all of `Q_{>y}` above (`A` is an upper set).
  have hlinkS : {t | t ∈ S ∧ (t < inr f y ∨ inr f y < t)} =
      Set.range (fiberEmbedding f y) ∪ Set.range (strictUpperEmbedding f y) := by
    rw [range_fiberEmbedding, range_upEmbedding]
    ext t
    rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y', rfl⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image,
        (inl f).injective.eq_iff, exists_eq_right]
      constructor
      · rintro ⟨-, hlt | hlt⟩
        · exact Or.inl (inl_lt_inr.1 hlt)
        · exact absurd hlt.le not_inr_le_inl
      · rintro (h | ⟨y', -, hxy⟩)
        · exact ⟨Or.inl ⟨x, rfl⟩, Or.inl (inl_lt_inr.2 h)⟩
        · exact absurd hxy.symm inl_ne_inr
    · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image,
        (inr f).injective.eq_iff, exists_eq_right, (inr f).lt_iff_lt]
      constructor
      · rintro ⟨htS, hlt | hlt⟩
        · exact absurd (hy.2 (hmemS y' htS) hlt.le) (not_le_of_gt hlt)
        · exact Or.inr hlt
      · rintro (⟨x, -, hxy⟩ | hlt)
        · exact absurd hxy inl_ne_inr
        · exact ⟨Or.inr ⟨y', hA hlt.le hy.prop, rfl⟩, Or.inr hlt⟩
  have hA' : IsUpperSet ((A.erase y : Finset Q) : Set Q) := by
    intro a b hab ha
    rw [Finset.coe_erase] at ha ⊢
    refine ⟨hA hab ha.1, fun hb => ?_⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ha.2 (le_antisymm hab (hy.2 ha.1 hab))
  refine ih _ (Finset.erase_ssubset hy.prop) hA' ?_
  rw [← hdel, ← deletion_fullSub]
  refine isConnBelow_poly_deletion _ _ h ?_
  rw [link_fullSub_orderComplex hyS, hlinkS]
  exact hlink y

/-- **A connectivity fiber lemma for finite posets** (after A. Björner, *Nerves, fibers and
homotopy groups*, Theorem 1). Let `f : P →o Q` be a monotone map of finite posets whose target
has `IsConnBelow c` order complex. Suppose that for every `y ∈ Q`, either `Q_{>y}` is empty and
the order complex of the fiber `f⁻¹(Q_{≤y}) = {x | f x ≤ y}` is `IsConnBelow c`, or the order
complexes of the fiber and of `Q_{>y}` are `IsConnBelow a` and `IsConnBelow b` with
`c ≤ a + b + 1`. Then the order complex of `P` is `IsConnBelow c`. -/
theorem isConnBelow_orderComplex_of_fibers [Finite P] [Finite Q] [DecidableEq P] [DecidableEq Q]
    (f : P →o Q) {c : ℕ} (hQ : IsConnBelow c (Realization (orderComplex Q)))
    (hf : ∀ y : Q, (IsEmpty {z : Q // y < z} ∧
        IsConnBelow c (Realization (orderComplex {x : P // f x ≤ y}))) ∨
      ∃ a b : ℕ, c ≤ a + b + 1 ∧ IsConnBelow a (Realization (orderComplex {x : P // f x ≤ y})) ∧
        IsConnBelow b (Realization (orderComplex {z : Q // y < z}))) :
    IsConnBelow c (Realization (orderComplex P)) := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  have : Finite (MappingCylinder f) := inferInstanceAs (Finite (P ⊕ Q))
  -- the links of the points of `Q`
  have hlink : ∀ y : Q, IsConnBelow c (Poly (fullSub (𝒦 f)
      (Set.range (fiberEmbedding f y) ∪ Set.range (strictUpperEmbedding f y)))) := by
    intro y
    rcases hf y with ⟨hemp, hfib⟩ | ⟨a, b, hab, hfib, hup⟩
    · have he : Set.range (strictUpperEmbedding f y) = ∅ := Set.range_eq_empty _
      rw [he, Set.union_empty]
      exact (IsConnBelow.homeomorph_iff (orderComplexHomeomorph (fiberEmbedding f y)) c).1 hfib
    · have hlt : ∀ s ∈ Set.range (fiberEmbedding f y), ∀ t ∈ Set.range (strictUpperEmbedding f y),
          s < t := by
        rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
        exact inl_lt_inr.2 (x.2.trans z.2.le)
      have h₁ := (IsConnBelow.homeomorph_iff
        (orderComplexHomeomorphOfOrderIso (fiberEmbedding f y).orderIso) a).1 hfib
      have h₂ := (IsConnBelow.homeomorph_iff
        (orderComplexHomeomorphOfOrderIso (strictUpperEmbedding f y).orderIso) b).1 hup
      exact (isConnBelow_orderComplex_union_of_lt hlt h₁ h₂).mono hab
  -- `Δ(Q) ↪ Δ(B(f))` is a homotopy equivalence
  obtain ⟨eQ, -⟩ := inclusionHomotopyEquiv_range_inr (f := f) Finset.univ
  have hB : IsConnBelow c (Poly (fullSub (𝒦 f)
      (Set.range (inl f) ∪ inr f '' ((Finset.univ : Finset Q) : Set Q)))) := by
    have h1 := (IsConnBelow.homeomorph_iff (orderComplexHomeomorph (inr f)) c).1 hQ
    have h2 := (IsConnBelow.homotopyEquiv_iff eQ c).1 h1
    have hset : Set.range (inr f) ∪ inl f '' ↑(Finset.univ : Finset P) =
        Set.range (inl f) ∪ inr f '' ↑(Finset.univ : Finset Q) := by
      simp only [Finset.coe_univ, Set.image_univ]
      exact Set.union_comm _ _
    rw [hset] at h2
    exact h2
  have h := isConnBelow_range_inl_of_isUpperSet hlink Finset.univ
    (by rw [Finset.coe_univ]; exact isUpperSet_univ) hB
  exact (IsConnBelow.homeomorph_iff (orderComplexHomeomorph (inl f)) c).2 h

end Poset

/-! ### The connectivity nerve lemma -/

section NerveLemma

variable {α ι : Type} [DecidableEq α] {P : PreAbstractSimplicialComplex α}
  {U : ι → PreAbstractSimplicialComplex α}

/-- **Björner's connectivity nerve lemma** for finite covers by subcomplexes (A. Björner,
*Nerves, fibers and homotopy groups*, Theorem 6): let the finite precomplex `P` be the union of
subcomplexes `U i`, `i ∈ ι` finite. If the nerve of the cover is `IsConnBelow c` and for every
face `τ` of the nerve the intersection `⋂ i ∈ τ, U i` is `IsConnBelow (c + 1 - |τ|)`, then the
polyhedron of `P` is `IsConnBelow c`. In terms of `k = c - 1`: a `k`-connected nerve and
`(k - s + 1)`-connected nonempty `s`-fold intersections give a `k`-connected complex. -/
theorem isConnBelow_poly_of_nerve [Finite ι] (hP : P.faces.Finite) (hUP : ∀ i, U i ≤ P)
    (hcover : ∀ σ ∈ P, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty) {c : ℕ}
    (hN : IsConnBelow c (Realization (nerve (fun i => (U i).faces) hU)))
    (hint : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      IsConnBelow (c + 1 - τ.card) (Poly (⨅ i ∈ τ, U i))) :
    IsConnBelow c (Poly P) := by
  classical
  have := Fintype.ofFinite ι
  have := finite_face hP
  set N := nerve (fun i => (U i).faces) hU
  have : Finite (Face N.toPreAbstractSimplicialComplex) := finite_face (Set.toFinite _)
  have hQ : IsConnBelow c (Realization (orderComplex (Face N.toPreAbstractSimplicialComplex)ᵒᵈ)) :=
    (IsConnBelow.homeomorph_iff ((realizationHomeomorph _).trans
      ((orderComplexOrderDualHomeomorph _).trans ((realizationHomeomorph _).symm.trans
        ((orderComplexFaceHomeomorph _).trans (realizationHomeomorph N).symm)))) c).2 hN
  refine (IsConnBelow.homeomorph_iff (orderComplexFaceHomeomorph P) c).1
    (isConnBelow_orderComplex_of_fibers (coverFaceOrderHom hU hcover) hQ fun y => ?_)
  have hfib : Realization (orderComplex {σ // coverFaceOrderHom hU hcover σ ≤ y}) ≃ₜ
      Poly (⨅ i ∈ (OrderDual.ofDual y).1, U i) :=
    (orderComplexHomeomorphOfOrderIso (coverFiberOrderIso hUP hU hcover y)).trans
      (orderComplexFaceHomeomorph _)
  have hJ := hint _ (OrderDual.ofDual y).2
  have hJne : (OrderDual.ofDual y).1.Nonempty := (mem_nerve_iff.1 (OrderDual.ofDual y).2).1
  rcases Nat.lt_or_ge 1 (OrderDual.ofDual y).1.card with h2 | h1
  · refine Or.inr ⟨c + 1 - (OrderDual.ofDual y).1.card, (OrderDual.ofDual y).1.card - 2,
      by omega, (IsConnBelow.homeomorph_iff hfib _).2 hJ,
      (IsConnBelow.homeomorph_iff (simplexBoundaryHomeomorph _ y) _).2
        (isConnBelow_simplexBoundary (by omega))⟩
  · have hcard : (OrderDual.ofDual y).1.card = 1 := by
      have := Finset.card_pos.2 hJne
      omega
    refine Or.inl ⟨⟨fun z => ?_⟩, ?_⟩
    · have hlt : (OrderDual.ofDual z.1).1 ⊂ (OrderDual.ofDual y).1 := z.2
      have hne : (OrderDual.ofDual z.1).1.Nonempty :=
        (N.toPreAbstractSimplicialComplex.isRelLowerSet_faces (OrderDual.ofDual z.1).2).1
      have := Finset.card_lt_card hlt
      have := Finset.card_pos.2 hne
      omega
    · rw [hcard, Nat.add_sub_cancel] at hJ
      exact (IsConnBelow.homeomorph_iff hfib _).2 hJ

/-- **Björner's connectivity nerve lemma** (A. Björner, *Nerves, fibers and homotopy groups*,
Theorem 6; *Topological methods*, Theorem 10.6 (ii)) for a finite simplicial complex `K` covered
by subcomplexes `U i`, `i ∈ ι` finite: if the nerve of the cover is `k`-connected and every
nonempty intersection `⋂ i ∈ τ, U i` of `|τ| = s` members is `(k - s + 1)`-connected, then `|K|`
is `k`-connected. -/
theorem connGE_realization_of_nerve [Finite ι] {K : AbstractSimplicialComplex α}
    (hK : K.faces.Finite) (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty) {k : ℤ}
    (hN : ConnGE (Realization (nerve (fun i => (U i).faces) hU)) k)
    (hint : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      ConnGE (Poly (⨅ i ∈ τ, U i)) (k - τ.card + 1)) :
    ConnGE (Realization K) k := by
  intro m hm
  refine (IsConnBelow.homeomorph_iff (realizationHomeomorph K) m).2
    (isConnBelow_poly_of_nerve (P := K.toPreAbstractSimplicialComplex) hK hUK hcover hU
      (hN m hm) fun τ hτ => ?_)
  rcases le_or_gt τ.card (m + 1) with hle | hlt
  · exact hint τ hτ _ (by push_cast [Nat.cast_sub hle]; omega)
  · rw [show m + 1 - τ.card = 0 by omega, isConnBelow_zero]
    obtain ⟨hne, σ, hσ⟩ := mem_nerve_iff.1 hτ
    have hσ' : σ ∈ ⨅ i ∈ τ, U i :=
      mem_iInf_finset.2 ⟨((U _).isRelLowerSet_faces (Set.mem_iInter₂.1 hσ _ hne.choose_spec)).1,
        fun i hi => Set.mem_iInter₂.1 hσ i hi⟩
    exact NerveConn.nonempty_poly_of_mem hσ'

end NerveLemma

end TopComb.Nerve
