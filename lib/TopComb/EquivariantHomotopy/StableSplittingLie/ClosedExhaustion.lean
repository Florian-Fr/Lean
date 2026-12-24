module

public import TopComb.EquivariantHomotopy.StableSplittingLie.FamilySplitting

/-!
# Exhaustions by closed subspaces and stable homotopy groups

Let the `G`-space `E` be the union of an increasing sequence of closed `G`-subspaces `E_n` such that
every point of `E` belongs to the interior of some `E_n` (`TopComb.ClosedExhaustion`). Let `T` be a
compact pointed `G`-space, for example a sphere, and let `X` be a pointed Hausdorff `G`-space. Then
`ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` is the direct limit of the groups `ω₀ᴳ(T; Sᵇ ∧ (E_n⁺ ∧ X))`:

* `TopComb.ClosedExhaustion.exists_map_eq`: each element comes from some `E_n`;
* `TopComb.ClosedExhaustion.exists_map_eq_zero`: an element for `E_n` with image zero for `E` has
  image zero for some `E_m`, `m ≥ n`.

The reason is that a compact subset of `S^V ∧ (Sᵇ ∧ (E⁺ ∧ X))` is contained in some
`S^V ∧ (Sᵇ ∧ (E_n⁺ ∧ X))`; the space `E⁺ ∧ X` is not locally compact and does not have the colimit
topology in general. This is used for the passage to unions of families in the proof of the
splitting theorem of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(7.7).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

/-! ### Smash products of closed embeddings -/

section Smash

variable {G : Type*} [Group G] {S S' Y Y' : Type*} [TopologicalSpace S] [MulAction G S] {s₀ : S}
  {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace S'] [MulAction G S'] {s₀' : S'}
  {hs₀' : ∀ g : G, g • s₀' = s₀'} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- The base point of the smash product of spaces with closed base points is closed. -/
theorem Smash.isClosed_base (hs : IsClosed ({s₀} : Set S)) (hy : IsClosed ({y₀} : Set Y)) :
    IsClosed ({Smash.base} : Set (Smash hs₀ hy₀)) := by
  have h := Smash.isClosedMap_mk (hs₀ := hs₀) (hy₀ := hy₀) hs hy _ (hs.prod hy)
  rwa [singleton_prod_singleton, image_singleton, Smash.mk_left] at h

/-- **The smash product of closed embeddings** is a closed embedding, if the base points are
closed. -/
theorem Smash.isClosedEmbedding_smashFun (f : C(S, S')) (k : C(Y, Y')) (hf : IsClosedEmbedding f)
    (hk : IsClosedEmbedding k) (hf₀ : f s₀ = s₀') (hk₀ : k y₀ = y₀')
    (hs : IsClosed ({s₀'} : Set S')) (hy : IsClosed ({y₀'} : Set Y')) :
    IsClosedEmbedding (smashFun (hs₀ := hs₀) (hs₀' := hs₀') hy₀ hy₀' f k hf₀ hk₀) := by
  have hw : ∀ s y, (s, y) ∈ wedgeSubMulAction hs₀ hy₀ ↔ (f s, k y) ∈ wedgeSubMulAction hs₀' hy₀' :=
    fun s y ↦ or_congr
      ⟨fun h ↦ (congrArg f h).trans hf₀, fun h ↦ hf.injective (h.trans hf₀.symm)⟩
      ⟨fun h ↦ (congrArg k h).trans hk₀, fun h ↦ hk.injective (h.trans hk₀.symm)⟩
  refine .of_continuous_injective_isClosedMap (ContinuousMap.continuous _) ?_ fun C hC ↦ ?_
  · intro p q h
    induction p using Smash.mk_induction with
    | h s x =>
    induction q using Smash.mk_induction with
    | h s' x' =>
      by_cases h1 : (s, x) ∈ wedgeSubMulAction hs₀ hy₀
      · have h2 : (s', x') ∈ wedgeSubMulAction hs₀ hy₀ := (hw _ _).2
          (Collapse.mk_eq_pt_iff.1 (h.symm.trans (Collapse.mk_of_mem ((hw _ _).1 h1))))
        exact (Collapse.mk_of_mem h1).trans (Collapse.mk_of_mem h2).symm
      · have h3 := (Collapse.mk_eq_mk_iff fun h' ↦ h1 ((hw _ _).2 h')).1 h
        rw [hf.injective (congrArg Prod.fst h3), hk.injective (congrArg Prod.snd h3)]
  · have h1 : IsClosed ((fun p : S × Y ↦ (Smash.mk p.1 p.2 : Smash hs₀ hy₀)) ⁻¹' C) :=
      hC.preimage Collapse.continuous_mk
    have h3 := Smash.isClosedMap_mk (hs₀ := hs₀') (hy₀ := hy₀') hs hy _
      ((hf.prodMap hk).isClosedMap _ h1)
    convert h3 using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      induction p using Smash.mk_induction with
      | h s x => exact ⟨(f s, k x), ⟨(s, x), hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, hp, rfl⟩

/-- The suspension `S^V ∧ Y → S^V ∧ Y'` of a closed embedding of pointed `G`-spaces is a closed
embedding, if the base point of `Y'` is closed. -/
theorem isClosedEmbedding_repSmashMap (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]
    (k : PointedEquivariantMap G Y Y' y₀ y₀') (hk : IsClosedEmbedding k.1)
    (hy : IsClosed ({y₀'} : Set Y')) : IsClosedEmbedding (repSmashMap hy₀ hy₀' V k).1 :=
  Smash.isClosedEmbedding_smashFun (S := OnePoint V) (hs₀ := onePoint_smul_infty)
    (hs₀' := onePoint_smul_infty) (hy₀ := hy₀) (hy₀' := hy₀') (.id _) ⟨k.1, k.1.continuous⟩ .id hk
      rfl k.2 OnePoint.isClosed_infty hy

/-- Let the points `p_i` of a space form a locally finite family. If `q` is a closed map and each
`p_i` is the only point with the image `q(p_i)`, then the points `q(p_i)` form a locally finite
family. -/
theorem locallyFinite_singleton_image {ι P R : Type*} [TopologicalSpace P] [T1Space P]
    [TopologicalSpace R] {q : P → R} (hq : IsClosedMap q) {p : ι → P}
    (hp : LocallyFinite fun i ↦ ({p i} : Set P)) (h : ∀ i x, q x = q (p i) → x = p i) :
    LocallyFinite fun i ↦ ({q (p i)} : Set R) := by
  intro r
  let C : Set P := ⋃ i : {i // q (p i) ≠ r}, {p i}
  have hC : IsClosed C := (hp.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦
    isClosed_singleton
  refine ⟨(q '' C)ᶜ, (hq C hC).isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨x, hx, hxr⟩
    obtain ⟨i, rfl⟩ := mem_iUnion.1 hx
    exact i.2 hxr
  · have h1 : ∀ i, (({q (p i)} : Set R) ∩ (q '' C)ᶜ).Nonempty → q (p i) = r := by
      rintro i ⟨_, rfl, hi⟩
      by_contra hne
      exact hi ⟨p i, mem_iUnion.2 ⟨⟨i, hne⟩, rfl⟩, rfl⟩
    rcases {i | (({q (p i)} : Set R) ∩ (q '' C)ᶜ).Nonempty}.eq_empty_or_nonempty with h2 | ⟨i₀, h₀⟩
    · rw [h2]
      exact finite_empty
    · exact (hp.point_finite (p i₀)).subset fun i hi ↦
        (h i (p i₀) ((h1 i₀ h₀).trans (h1 i hi).symm))

/-- Points `s_i ∧ y_i` outside the base point form a locally finite family if this holds for the
points `y_i`. -/
theorem Smash.locallyFinite_mk {ι : Type*} [T1Space S] [T1Space Y] {s : ι → S} {y : ι → Y}
    (hs : ∀ i, s i ≠ s₀) (hy : ∀ i, y i ≠ y₀) (h : LocallyFinite fun i ↦ ({(s i, y i)} : Set _)) :
    LocallyFinite fun i ↦ ({Smash.mk (s i) (y i)} : Set (Smash hs₀ hy₀)) := by
  refine locallyFinite_singleton_image (Smash.isClosedMap_mk isClosed_singleton isClosed_singleton)
    h fun i x hx ↦ ?_
  have h1 : (s i, y i) ∉ wedgeSubMulAction hs₀ hy₀ := fun h' ↦ Or.elim h' (hs i) (hy i)
  exact ((Collapse.mk_eq_mk_iff h1).1 hx.symm).symm

end Smash

/-! ### Lifts along closed embeddings -/

section Lift

variable {G : Type*} [Group G] {A Y Y' : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}

/-- A pointed `G`-map with values in the image of a closed embedding of pointed `G`-spaces is the
composite of a pointed `G`-map with the embedding. -/
theorem PointedEquivariantMap.exists_lift (i : PointedEquivariantMap G Y Y' y₀ y₀')
    (hi : IsClosedEmbedding i.1) (f : PointedEquivariantMap G A Y' a₀ y₀')
    (hf : range f.1 ⊆ range i.1) : ∃ f' : PointedEquivariantMap G A Y a₀ y₀, i.comp f' = f := by
  choose u hu using fun a ↦ hf (mem_range_self a)
  exact ⟨⟨⟨⟨u, hi.isInducing.continuous_iff.2 (f.1.continuous.congr fun a ↦ (hu a).symm)⟩,
    fun g a ↦ hi.injective ((hu _).trans ((f.1.map_smul g a).trans
      ((congrArg (g • ·) (hu a).symm).trans (i.1.map_smul g _).symm)))⟩,
    hi.injective ((hu _).trans (f.2.trans i.2.symm))⟩, Subtype.ext (EquivariantMap.ext hu)⟩

/-- The same for homotopies: if a homotopy between `i f₀` and `i f₁` has values in the image of the
closed embedding `i`, then `f₀` and `f₁` are homotopic. -/
theorem PointedEquivariantMap.homotopic_of_range_subset (i : PointedEquivariantMap G Y Y' y₀ y₀')
    (hi : IsClosedEmbedding i.1) {f₀ f₁ : PointedEquivariantMap G A Y a₀ y₀}
    (h : EquivariantHomotopy (i.comp f₀).1 (i.comp f₁).1) (h₀ : ∀ t, h (t, a₀) = y₀')
    (hf : range h ⊆ range i.1) : PointedEquivariantHomotopic f₀ f₁ := by
  choose u hu using fun a ↦ hf (mem_range_self a)
  exact ⟨{
    toFun := u
    continuous_toFun := hi.isInducing.continuous_iff.2 (h.continuous.congr fun a ↦ (hu a).symm)
    map_zero_left := fun a ↦ hi.injective ((hu _).trans (h.apply_zero a))
    map_one_left := fun a ↦ hi.injective ((hu _).trans (h.apply_one a))
    prop' := fun t g a ↦ hi.injective ((hu _).trans ((h.map_smul t g a).trans
      ((congrArg (g • ·) (hu (t, a)).symm).trans (i.1.map_smul g _).symm))) },
    fun t ↦ hi.injective ((hu _).trans ((h₀ t).trans i.2.symm))⟩

end Lift

/-! ### Exhaustions -/

/-- An exhaustion of the `G`-space `E`: an increasing sequence of closed `G`-subspaces such that
each point of `E` is an interior point of one of them. -/
structure ClosedExhaustion (G : Type*) [Group G] (E : Type*) [TopologicalSpace E]
    [MulAction G E] where
  /-- The subspace `E_n`. -/
  stage : ℕ → SubMulAction G E
  isClosed : ∀ n, IsClosed (stage n : Set E)
  mono : ∀ {n m}, n ≤ m → ∀ e ∈ stage n, e ∈ stage m
  exists_mem_interior : ∀ e, ∃ n, e ∈ interior (stage n : Set E)

namespace ClosedExhaustion

section Maps

variable {G : Type*} [Group G] {E : Type*} [TopologicalSpace E] [MulAction G E]
  (Z : ClosedExhaustion G E)

/-- The inclusion `E_n → E`. -/
def incl (n : ℕ) : EquivariantMap G (Z.stage n) E :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩

/-- The inclusion `E_n → E_m` for `n ≤ m`. -/
def step {n m : ℕ} (h : n ≤ m) : EquivariantMap G (Z.stage n) (Z.stage m) :=
  ⟨⟨fun e ↦ ⟨e.1, Z.mono h _ e.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ ↦ rfl⟩

/-- The inclusions of the stages are compatible with the maps between the stages. -/
theorem incl_comp_step {n m : ℕ} (h : n ≤ m) : (Z.incl m).comp (Z.step h) = Z.incl n := rfl

/-- Points `e_n ∉ E_n` form a locally finite sequence. -/
theorem locallyFinite {e : ℕ → E} (he : ∀ n, e n ∉ Z.stage n) :
    LocallyFinite fun n ↦ ({e n} : Set E) := fun x ↦ by
  obtain ⟨m, hm⟩ := Z.exists_mem_interior x
  refine ⟨_, isOpen_interior.mem_nhds hm, (finite_lt_nat m).subset ?_⟩
  rintro n ⟨_, rfl, h⟩
  exact not_le.1 fun hle ↦ he n (Z.mono hle _ (interior_subset h))

variable {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (b : ℕ) (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]

/-- The map `S^V ∧ (Sᵇ ∧ (E_n⁺ ∧ X)) → S^V ∧ (Sᵇ ∧ (E⁺ ∧ X))`. -/
abbrev repIncl (n : ℕ) : PointedEquivariantMap G
    (RepSuspension G V (SphereHalfSmash.fix (E := Z.stage n) (hx₀ := hx₀) (b := b)))
    (RepSuspension G V (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b))) Smash.base
      Smash.base := repSmashMap _ _ V (SphereHalfSmash.map hx₀ b (Z.incl n))

/-- The map of the suspensions which is induced by the inclusion of a stage is a closed embedding.
-/
theorem isClosedEmbedding_repIncl [T2Space X] (n : ℕ) :
    IsClosedEmbedding (Z.repIncl hx₀ b V n).1 := by
  have hX : IsClosed ({x₀} : Set X) := isClosed_singleton
  have hp : IsClosed ({Sum.inr ()} : Set (AddBasepoint E)) := by
    have h := isClosedMap_inr (X := E) (Y := Unit) _ isClosed_univ
    rwa [image_univ, range_unique] at h
  have h1 : IsClosedEmbedding (HalfSmash.map hx₀ (Z.incl n)).1 := by
    let u : C(AddBasepoint (Z.stage n), AddBasepoint E) :=
      ⟨Sum.map (Z.incl n) id, (Z.incl n).continuous.sumMap continuous_id⟩
    refine Smash.isClosedEmbedding_smashFun (hs₀ := AddBasepoint.smul_base)
      (hs₀' := AddBasepoint.smul_base) (hy₀ := hx₀) (hy₀' := hx₀) (s₀' := Sum.inr ()) u (.id X)
        ?_ .id rfl rfl hp hX
    refine .of_continuous_injective_isClosedMap (ContinuousMap.continuous _)
      (Subtype.val_injective.sumMap Function.injective_id) ?_
    exact (Z.isClosed n).isClosedEmbedding_subtypeVal.isClosedMap.sumMap .id
  exact isClosedEmbedding_repSmashMap V _ (isClosedEmbedding_repSmashMap _ _ h1
    (Smash.isClosed_base hp hX)) (SphereHalfSmash.isClosed_base E hx₀ b hX)

/-- **Compact subsets** of `S^V ∧ (Sᵇ ∧ (E⁺ ∧ X))` are contained in the image of
`S^V ∧ (Sᵇ ∧ (E_n⁺ ∧ X))` for large `n`. -/
theorem exists_subset_range [T2Space E] [T2Space X]
    {K : Set (RepSuspension G V (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b)))}
    (hK : IsCompact K) : ∃ n, K ⊆ range (Z.repIncl hx₀ b V n).1 := by
  by_contra! h
  choose q hqK hq using fun n ↦ not_subset.1 (h n)
  have h1 : ∀ n, ∃ (v : OnePoint V) (s : OnePoint (TrivialRep G b)) (e : E) (x : X),
      e ∉ Z.stage n ∧ v ≠ ∞ ∧ SphereHalfSmash.mk hx₀ s e x ≠ Smash.base ∧
        Smash.mk v (SphereHalfSmash.mk hx₀ s e x) = q n := fun n ↦ by
    have hb : q n ≠ Smash.base := fun h' ↦ hq n ⟨Smash.base, (Z.repIncl hx₀ b V n).2.trans h'.symm⟩
    rcases Collapse.mk_or_pt (q n) with ⟨⟨v, y⟩, h2⟩ | h2
    · induction y using SphereHalfSmash.induction with
      | hbase => exact absurd (h2.symm.trans (Smash.mk_right v)) hb
      | hmk s e x =>
        refine ⟨v, s, e, x, fun he ↦ ?_, ?_, ?_, h2⟩
        · exact hq n ⟨Smash.mk v (SphereHalfSmash.mk hx₀ s ⟨e, he⟩ x), h2⟩
        · rintro rfl
          exact hb (h2.symm.trans (Smash.mk_left _))
        · intro h3
          exact hb (h2.symm.trans ((congrArg (Smash.mk v) h3).trans (Smash.mk_right v)))
    · exact absurd h2 hb
  choose v s e x he hv hy hq' using h1
  have := SphereHalfSmash.t2Space (E := E) (hx₀ := hx₀) (b := b)
  have : T2Space (HalfSmash E hx₀) := Smash.t2Space _ _
  have h2 := Z.locallyFinite he
  have h3 : LocallyFinite fun n ↦ ({(Sum.inl (e n) : AddBasepoint E)} : Set (AddBasepoint E)) :=
    locallyFinite_singleton_image isClosedMap_inl h2 fun i x hx ↦ Sum.inl_injective hx
  have hxn : ∀ n, x n ≠ x₀ := fun n h' ↦ hy n (by rw [h', SphereHalfSmash.mk_pt])
  have hsn : ∀ n, s n ≠ ∞ := fun n h' ↦ hy n (by rw [h']; exact Smash.mk_left _)
  have h4 := Smash.locallyFinite_mk (hs₀ := AddBasepoint.smul_base) (hy₀ := hx₀)
    (fun n ↦ Sum.inl_ne_inr) hxn ((h3.prod_right fun n ↦ {x n}).subset fun n ↦
      (singleton_prod_singleton).ge)
  have h5 := Smash.locallyFinite_mk (S := OnePoint (TrivialRep G b)) (hs₀ := onePoint_smul_infty)
    (hy₀ := HalfSmash.fix E hx₀) hsn
    (fun n h' ↦ hy n ((congrArg (Smash.mk (s n)) h').trans (Smash.mk_right _)))
    ((h4.prod_left fun n ↦ {s n}).subset fun n ↦ (singleton_prod_singleton).ge)
  have h6 := Smash.locallyFinite_mk (S := OnePoint V) (hs₀ := onePoint_smul_infty)
    (hy₀ := SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b)) hv hy
    ((h5.prod_left fun n ↦ {v n}).subset fun n ↦ (singleton_prod_singleton).ge)
  have h7 := h6.finite_nonempty_inter_compact hK
  exact infinite_univ (h7.subset fun n _ ↦ ⟨q n, (hq' n).symm, hqK n⟩)

/-- The preimage of an exhaustion under a `G`-map. -/
def comap {E' : Type*} [TopologicalSpace E'] [MulAction G E'] (p : EquivariantMap G E' E) :
    ClosedExhaustion G E' where
  stage n := ⟨{e | p e ∈ Z.stage n}, fun g e he ↦ by
    change p (g • e) ∈ Z.stage n
    rw [p.map_smul]
    exact (Z.stage n).smul_mem g he⟩
  isClosed n := (Z.isClosed n).preimage p.continuous
  mono h _ he := Z.mono h _ he
  exists_mem_interior e := by
    obtain ⟨n, hn⟩ := Z.exists_mem_interior (p e)
    exact ⟨n, preimage_interior_subset_interior_preimage p.continuous hn⟩

/-- The map between the stages. -/
def comapStage {E' : Type*} [TopologicalSpace E'] [MulAction G E'] (p : EquivariantMap G E' E)
    (n : ℕ) : EquivariantMap G ((Z.comap p).stage n) (Z.stage n) :=
  ⟨⟨fun e ↦ ⟨p e.1, e.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun g e ↦
    Subtype.ext (p.map_smul g e.1)⟩

/-- The map of the `n`-th stages of an inverse image is the restriction of the given map. -/
theorem incl_comp_comapStage {E' : Type*} [TopologicalSpace E'] [MulAction G E']
    (p : EquivariantMap G E' E) (n : ℕ) :
    (Z.incl n).comp (Z.comapStage p n) = p.comp ((Z.comap p).incl n) := rfl

omit [TopologicalSpace X] in
/-- A point of `Sᵇ ∧ (E'⁺ ∧ X)` whose image in `Sᵇ ∧ (E⁺ ∧ X)` is the base point is the base point.
-/
theorem _root_.TopComb.SphereHalfSmash.mk_eq_base_of_map {b : ℕ} {E' : Type*} [TopologicalSpace E']
    [MulAction G E'] (p : EquivariantMap G E' E) {s : OnePoint (TrivialRep G b)} {e : E'} {x : X}
    (h : SphereHalfSmash.mk hx₀ s (p e) x = Smash.base) :
    SphereHalfSmash.mk hx₀ s e x = Smash.base := by
  rcases Collapse.mk_eq_pt_iff.1 h with h1 | h1
  · obtain rfl : s = ∞ := h1
    exact Smash.mk_left _
  · rcases Collapse.mk_eq_pt_iff.1 h1 with h2 | h2
    · exact absurd h2 Sum.inl_ne_inr
    · obtain rfl : x = x₀ := h2
      exact SphereHalfSmash.mk_pt s e

/-- Compact subsets of `S^V ∧ (Sᵇ ∧ (E'⁺ ∧ X))` are contained in the image of a stage, if the
exhaustion of `E'` is the preimage of an exhaustion of the Hausdorff space `E`. -/
theorem exists_subset_range_comap [T2Space E] [T2Space X] {E' : Type*} [TopologicalSpace E']
    [MulAction G E'] (p : EquivariantMap G E' E)
    {K : Set (RepSuspension G V (SphereHalfSmash.fix (E := E') (hx₀ := hx₀) (b := b)))}
    (hK : IsCompact K) : ∃ n, K ⊆ range ((Z.comap p).repIncl hx₀ b V n).1 := by
  let P := repSmashMap (SphereHalfSmash.fix (E := E') (hx₀ := hx₀) (b := b))
    (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b)) V (SphereHalfSmash.map hx₀ b p)
  obtain ⟨n, hn⟩ := Z.exists_subset_range hx₀ b V (hK.image P.1.continuous)
  refine ⟨n, fun q hq ↦ ?_⟩
  rcases Collapse.mk_or_pt q with ⟨⟨v, y⟩, rfl⟩ | rfl
  · induction y using SphereHalfSmash.induction with
    | hbase => exact ⟨Smash.base, ((Z.comap p).repIncl hx₀ b V n).2.trans (Smash.mk_right v).symm⟩
    | hmk s e x =>
      by_cases he : p e ∈ Z.stage n
      · exact ⟨Smash.mk v (SphereHalfSmash.mk hx₀ s ⟨e, he⟩ x), rfl⟩
      · have hb : ∀ q', q' = Smash.base →
            q' ∈ range ((Z.comap p).repIncl hx₀ b V n).1 := fun q' h ↦
          ⟨Smash.base, ((Z.comap p).repIncl hx₀ b V n).2.trans h.symm⟩
        by_cases hv : v = ∞
        · exact hb _ (by rw [hv]; exact Smash.mk_left _)
        by_cases hy : SphereHalfSmash.mk hx₀ s (p e) x = Smash.base
        · refine hb _ ((congrArg (Smash.mk v) ?_).trans (Smash.mk_right v))
          exact SphereHalfSmash.mk_eq_base_of_map hx₀ p hy
        obtain ⟨r, hr⟩ := hn ⟨_, hq, rfl⟩
        have hr' : (Z.repIncl hx₀ b V n).1 r = Smash.mk v (SphereHalfSmash.mk hx₀ s (p e) x) := hr
        have hw : (v, SphereHalfSmash.mk hx₀ s (p e) x) ∉ wedgeSubMulAction onePoint_smul_infty
          (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b)) := fun h ↦ Or.elim h hv hy
        rcases Collapse.mk_or_pt r with ⟨⟨v', y'⟩, rfl⟩ | rfl
        · have h1 := congrArg Prod.snd ((Collapse.mk_eq_mk_iff hw).1 hr'.symm)
          induction y' using SphereHalfSmash.induction with
          | hbase => exact absurd h1 hy
          | hmk s' e' x' =>
            rcases SphereHalfSmash.mk_eq_mk h1 with h2 | h2
            · exact absurd h2 hy
            · exact absurd (h2.2.1 ▸ e'.2) he
        · exact absurd (Collapse.mk_eq_pt_iff.1 (hr'.symm.trans (Z.repIncl hx₀ b V n).2)) hw
  · exact ⟨Smash.base, ((Z.comap p).repIncl hx₀ b V n).2⟩

end Maps

section Stable

variable {G : Type*} [Group G] [TopologicalSpace G] {E : Type*} [TopologicalSpace E] [T2Space E]
  [MulAction G E] (Z : ClosedExhaustion G E) {T X : Type*} [TopologicalSpace T] [CompactSpace T]
  [MulAction G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace X] [T2Space X]
  [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} {b : ℕ}

omit [T2Space E] in
/-- If each compact subset of the suspensions lies in a stage, then each stable class comes from a
stage. -/
theorem exists_map_eq_of_subset_range (h : ∀ (V : ComplexRep G)
      (K : Set (RepSuspension G V (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b)))),
        IsCompact K → ∃ n, K ⊆ range (Z.repIncl hx₀ b V n).1) (z : HalfSmashClasses ht₀ hx₀ b E) :
    ∃ (n : ℕ) (y : HalfSmashClasses ht₀ hx₀ b (Z.stage n)),
      HalfSmashClasses.map ht₀ hx₀ b (Z.incl n) y = z := by
  induction z using stableClassOver_induction with | _ V hV c
  induction c using Quotient.inductionOn with
  | h f =>
    have : CompactSpace (RepSuspension G V ht₀) := compactSpace_repSuspension _ _
    obtain ⟨n, hn⟩ := h V _ (isCompact_range f.1.continuous)
    obtain ⟨f', hf'⟩ := (Z.repIncl hx₀ b V n).exists_lift (Z.isClosedEmbedding_repIncl hx₀ b V n) f
      hn
    refine ⟨n, stableClassOver hV (.mk f'), ?_⟩
    refine (StableClassesOver.mapHom_stableClassOver _ _ hV _).trans (congrArg _ ?_)
    rw [← hf']
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_id]
    rfl

/-- **Each element of `ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` comes from some stage** of an exhaustion of the
Hausdorff space `E`, if `T` is compact. -/
theorem exists_map_eq (z : HalfSmashClasses ht₀ hx₀ b E) :
    ∃ (n : ℕ) (y : HalfSmashClasses ht₀ hx₀ b (Z.stage n)),
      HalfSmashClasses.map ht₀ hx₀ b (Z.incl n) y = z :=
  Z.exists_map_eq_of_subset_range (fun V _ hK ↦ Z.exists_subset_range hx₀ b V hK) z

/-- The same for a space `E'` with a `G`-map `p : E' → E` and the preimage of the exhaustion of
`E`. -/
theorem exists_map_eq_comap {E' : Type*} [TopologicalSpace E'] [MulAction G E']
    (p : EquivariantMap G E' E) (z : HalfSmashClasses ht₀ hx₀ b E') :
    ∃ (n : ℕ) (y : HalfSmashClasses ht₀ hx₀ b ((Z.comap p).stage n)),
      HalfSmashClasses.map ht₀ hx₀ b ((Z.comap p).incl n) y = z :=
  (Z.comap p).exists_map_eq_of_subset_range
    (fun V _ hK ↦ Z.exists_subset_range_comap hx₀ b V p hK) z

/-- **An element of a stage which becomes zero** in `ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` becomes zero in some
stage, if `T` is compact. -/
theorem exists_map_eq_zero {n : ℕ} (y : HalfSmashClasses ht₀ hx₀ b (Z.stage n))
    (hy : HalfSmashClasses.map ht₀ hx₀ b (Z.incl n) y = 0) :
    ∃ (m : ℕ) (h : n ≤ m), HalfSmashClasses.map ht₀ hx₀ b (Z.step h) y = 0 := by
  induction y using stableClassOver_induction with | _ V hV c
  rw [HalfSmashClasses.map, StableClassesOver.mapHom_stableClassOver] at hy
  obtain ⟨U, W, hW, e, he⟩ := exists_stab_eq_zeroClass hy
  have he' : repClassesMap W (.id G t₀) (SphereHalfSmash.map hx₀ b (Z.incl n))
      (stab e.toEquiv e.map_smul c) = zeroClass Smash.base Smash.smul_base :=
    (stabClasses_repClassesMap _ e.map_smul _ _ c).symm.trans he
  rw [← stableClassOver_stab hW e c]
  generalize stab e.toEquiv e.map_smul c = d at he' ⊢
  induction d using Quotient.inductionOn with
  | h f =>
    have h1 : PointedEquivariantHomotopic ((Z.repIncl hx₀ b W n).comp f)
        (.const Smash.base Smash.smul_base) := by
      have := Quotient.exact he'
      rwa [repSmashMap_id] at this
    obtain ⟨K, hK⟩ := h1
    have : CompactSpace (RepSuspension G W ht₀) := compactSpace_repSuspension _ _
    obtain ⟨m₀, hm₀⟩ := Z.exists_subset_range hx₀ b W (isCompact_range K.continuous)
    refine ⟨max n m₀, le_max_left _ _, ?_⟩
    have hstep : ∀ {k m : ℕ} (h : k ≤ m), (Z.repIncl hx₀ b W m).comp (repSmashMap _ _ W
        (SphereHalfSmash.map hx₀ b (Z.step h))) = Z.repIncl hx₀ b W k := fun h ↦ by
      rw [← repSmashMap_comp, ← SphereHalfSmash.map_comp, incl_comp_step]
    have h2 := Z.isClosedEmbedding_repIncl hx₀ b W (max n m₀)
    let F := (repSmashMap SphereHalfSmash.fix SphereHalfSmash.fix W
      (SphereHalfSmash.map hx₀ b (Z.step (le_max_left n m₀)))).comp f
    have hF : (Z.repIncl hx₀ b W (max n m₀)).comp F = (Z.repIncl hx₀ b W n).comp f :=
      congrArg (fun g : PointedEquivariantMap G _ _ _ _ ↦ g.comp f) (hstep (le_max_left n m₀))
    have hK' : PointedEquivariantHomotopic F (.const Smash.base Smash.smul_base) := by
      refine PointedEquivariantMap.homotopic_of_range_subset _ h2
        (f₀ := F) (f₁ := .const Smash.base Smash.smul_base)
        { toFun := K
          continuous_toFun := K.continuous
          map_zero_left := fun a ↦ (K.apply_zero a).trans
            (congrArg (fun g : PointedEquivariantMap G _ _ _ _ ↦ g.1 a) hF).symm
          map_one_left := fun a ↦ (K.apply_one a).trans (Z.repIncl hx₀ b W (max n m₀)).2.symm
          prop' := fun t g a ↦ K.map_smul t g a } hK ?_
      refine hm₀.trans ?_
      rw [← hstep (le_max_right n m₀)]
      rintro _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩
    refine (StableClassesOver.mapHom_stableClassOver _ _ hW _).trans
      (Eq.trans (congrArg _ ?_) (stableClassOver_zeroClass hW))
    refine Eq.trans ?_ (Quotient.sound hK')
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_id]
    rfl

end Stable

end ClosedExhaustion

end TopComb
