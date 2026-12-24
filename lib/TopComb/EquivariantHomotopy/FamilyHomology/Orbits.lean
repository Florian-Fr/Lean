module

public import TopComb.EquivariantHomotopy.FamilyHomology.Theory
public import TopComb.TransformationGroups.NumerableFamilies
public import TopComb.TransformationGroups.RankCovers

/-!
# Comparing equivariant homology theories on orbits

Let `t : h → k` be a natural transformation of additive equivariant homology theories for a
topological group `G`. If `t` is an isomorphism on every `G`-space which has a `G`-map to an orbit
`G/H` with `H ∈ 𝔉`, then `t` is an isomorphism on every `𝔉`-numerable `G`-space
(`GHomologyTheory.Hom.isIsoOver_of_isFamilyNumerable`). No countability, no cofibration and no
passage to a colimit enter:

* `GHomologyTheory.Hom.IsIsoOver t X`: `t` is an isomorphism on every `G`-space over `X`;
* `isIsoOver_of_disjoint_union`, `isIsoOver_of_open_cover_two`: disjoint open unions and unions of
  two open sets (additivity and excision);
* `isIsoOver_of_nat_partition`: a countable numerable cover `(U_n)`, by the function `s = Σ n t_n`:
  the sets `s < N` lie in finite unions of the `U_n`, and `X` is the union of the two open sets
  formed by the strips `]m - 1, m + 1[` with `m` even and with `m` odd;
* a general numerable cover is made countable by the rank sets of `TopComb.rankPartition`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe v u

namespace GHomologyTheory.Hom

variable {G : Type u} [Group G] [TopologicalSpace G] {h k : GHomologyTheory.{v} G}

/-- The transformation `t` is an isomorphism on every `G`-space `Y` which admits a `G`-map to
`X`. -/
def IsIsoOver (t : Hom h k) (X : Type u) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
    EquivariantMap G Y X → t.IsIsoOn (GTopPair.ofSpace Y)

variable {t : Hom h k} {X : Type u} [TopologicalSpace X] [MulAction G X]

theorem IsIsoOver.of_map {X' : Type u} [TopologicalSpace X'] [MulAction G X']
    (hX : t.IsIsoOver X) (f : EquivariantMap G X' X) : t.IsIsoOver X' :=
  fun Y _ _ _ φ => hX Y (f.comp φ)

/-- The transformation is an isomorphism on every pair of `G`-spaces over `X`. -/
theorem IsIsoOver.isIsoOn {P : GTopPair G} (hX : t.IsIsoOver X)
    (f : EquivariantMap G P.carrier X) : t.IsIsoOn P :=
  t.isIsoOn_pair (hX _ (f.comp (GTopPair.inclMap P.sub))) (hX _ f)

/-- The inclusion of one `G`-subspace into a larger one. -/
abbrev subInclusion {U V : SubMulAction G X} (hUV : U ≤ V) : EquivariantMap G U V where
  toFun x := ⟨x.1, hUV x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _
  map_smul' _ _ := rfl

theorem IsIsoOver.mono {U V : SubMulAction G X} (hV : t.IsIsoOver V) (hUV : U ≤ V) :
    t.IsIsoOver U :=
  hV.of_map (subInclusion hUV)

/-- The restriction of a `G`-map `f : Y → X` to `f⁻¹(U) → U`. -/
abbrev preimageMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y] (f : EquivariantMap G Y X)
    (U : SubMulAction G X) : EquivariantMap G (GTopPair.preimageSub f U) U where
  toFun y := ⟨f y.1, y.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' g y := Subtype.ext (f.map_smul g y.1)

/-- Two open `G`-subspaces covering `X`. -/
theorem isIsoOver_of_open_cover_two {U V : SubMulAction G X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) (hUV : ∀ x, x ∈ U ∨ x ∈ V) (h₁ : t.IsIsoOver U)
    (h₂ : t.IsIsoOver V) : t.IsIsoOver X := fun _ _ _ _ f =>
  isIsoOn_of_isOpen_union (U := GTopPair.preimageSub f U) (V := GTopPair.preimageSub f V)
    (hU.preimage f.continuous) (hV.preimage f.continuous) (fun y => hUV (f y))
    (h₁ _ (preimageMap f U)) (h₂ _ (preimageMap f V))
    (h₁ _ ((preimageMap f U).comp (GTopPair.inclMap _)))

/-- A `G`-space which is the disjoint union of open `G`-subspaces `W_j`. -/
theorem isIsoOver_of_disjoint_union (hh : h.IsAdditive) (hk : k.IsAdditive) {J : Type u}
    {W : J → SubMulAction G X} (hW : ∀ j, IsOpen (W j : Set X))
    (hd : ∀ i j x, x ∈ W i → x ∈ W j → i = j) (hc : ∀ x, ∃ j, x ∈ W j)
    (ht : ∀ j, t.IsIsoOver (W j)) : t.IsIsoOver X := by
  intro Y _ _ _ f
  let V : J → SubMulAction G Y := fun j => GTopPair.preimageSub f (W j)
  have hV : ∀ j, IsOpen (V j : Set Y) := fun j => (hW j).preimage f.continuous
  have hcV : ∀ y, ∃ j, y ∈ V j := fun y => hc (f y)
  choose c hcm using hcV
  have hcu : ∀ {j y}, y ∈ V j → c y = j := fun {j y} hy => hd _ _ _ (hcm y) hy
  have hmk : ∀ {j y} (hy : y ∈ V j), (⟨c y, y, hcm y⟩ : Σ j, V j) = ⟨j, y, hy⟩ := by
    intro j y hy
    obtain rfl := hcu hy
    rfl
  let i : EquivariantMap G Y (Σ j, V j) :=
    { toFun := fun y => ⟨c y, y, hcm y⟩
      continuous_toFun := by
        refine continuous_iff_continuousAt.2 fun y => ?_
        refine ((hV (c y)).isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, hcm y⟩)).1 ?_
        exact (continuous_sigmaMk (σ := fun j => V j) (i := c y)).continuousAt.congr
          (Filter.Eventually.of_forall fun z => (hmk z.2).symm)
      map_smul' := fun g y => hmk ((V (c y)).smul_mem g (hcm y)) }
  let r : EquivariantMap G (Σ j, V j) Y :=
    { toFun := fun z => z.2.1
      continuous_toFun := continuous_sigma fun _ => continuous_subtype_val
      map_smul' := fun _ _ => rfl }
  refine IsIsoOn.of_retract (isIsoOn_sigma hh hk (fun j => V j) fun j => ht j _ (preimageMap f _))
    (GTopPair.ofMap i) (GTopPair.ofMap r) ?_
  have : GTopPair.ofMap i ≫ GTopPair.ofMap r = 𝟙 _ := GTopPair.hom_ext fun _ => rfl
  rw [this]
  exact .refl _

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- The points of a supremum of `G`-subspaces. -/
theorem coe_iSup_subMulAction {ι : Sort*} (W : ι → SubMulAction G X) :
    ((⨆ i, W i : SubMulAction G X) : Set X) = ⋃ i, (W i : Set X) :=
  Set.ext fun _ => SubMulAction.mem_iSup.trans mem_iUnion.symm

/-- The union of a disjoint family of open `G`-subspaces. -/
theorem isIsoOver_iSup_of_disjoint (hh : h.IsAdditive) (hk : k.IsAdditive) {J : Type u}
    {W : J → SubMulAction G X} (hW : ∀ j, IsOpen (W j : Set X))
    (hd : ∀ i j x, x ∈ W i → x ∈ W j → i = j) (ht : ∀ j, t.IsIsoOver (W j)) :
    t.IsIsoOver (⨆ j, W j : SubMulAction G X) :=
  isIsoOver_of_disjoint_union hh hk
    (W := fun j => GTopPair.preimageSub (GTopPair.inclMap (⨆ j, W j)) (W j))
    (fun j => (hW j).preimage continuous_subtype_val) (fun i j x => hd i j x.1)
    (fun x => (SubMulAction.mem_iSup (p := W) (x := x.1)).1 x.2)
    fun j => (ht j).of_map (preimageMap (GTopPair.inclMap (⨆ j, W j)) (W j))

/-- The union of two open `G`-subspaces. -/
theorem isIsoOver_sup {U V : SubMulAction G X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) (h₁ : t.IsIsoOver U) (h₂ : t.IsIsoOver V) :
    t.IsIsoOver (U ⊔ V : SubMulAction G X) :=
  isIsoOver_of_open_cover_two (U := GTopPair.preimageSub (GTopPair.inclMap (U ⊔ V)) U)
    (V := GTopPair.preimageSub (GTopPair.inclMap (U ⊔ V)) V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) (fun x => x.2)
    (h₁.of_map (preimageMap (GTopPair.inclMap (U ⊔ V)) U))
    (h₂.of_map (preimageMap (GTopPair.inclMap (U ⊔ V)) V))

/-- The empty `G`-space. -/
theorem isIsoOver_bot (hh : h.IsAdditive) (hk : k.IsAdditive) :
    t.IsIsoOver (⊥ : SubMulAction G X) :=
  isIsoOver_of_disjoint_union hh hk (J := PEmpty) (W := fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun x => x.2.elim) fun j => j.elim

/-- Finite unions of open `G`-subspaces. -/
theorem isIsoOver_iSup_lt (hh : h.IsAdditive) (hk : k.IsAdditive) {U : ℕ → SubMulAction G X}
    (hU : ∀ n, IsOpen (U n : Set X)) (ht : ∀ n, t.IsIsoOver (U n)) (N : ℕ) :
    ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ t.IsIsoOver V ∧ ∀ n < N, U n ≤ V := by
  induction N with
  | zero => exact ⟨⊥, isOpen_empty, isIsoOver_bot hh hk, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨V, hVo, hV, hle⟩ := ih
    refine ⟨V ⊔ U N, hVo.union (hU N), isIsoOver_sup hVo (hU N) hV (ht N), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h' | rfl
    · exact (hle n h').trans le_sup_left
    · exact le_sup_right

/-- The open `G`-subspace on which an invariant continuous function takes values in an open set. -/
abbrev valueSub (s : X → ℝ) (hs : ∀ (g : G) x, s (g • x) = s x) (O : Set ℝ) :
    SubMulAction G X where
  carrier := s ⁻¹' O
  smul_mem' g x hx := by
    rw [mem_preimage, hs]
    exact hx

/-- A `G`-space with an invariant continuous function `s ≥ 0` such that `t` is an isomorphism over
each set `s < N`. -/
theorem isIsoOver_of_exhaustion (hh : h.IsAdditive) (hk : k.IsAdditive) {s : X → ℝ}
    (hsc : Continuous s) (hs : ∀ (g : G) x, s (g • x) = s x) (hs0 : ∀ x, 0 ≤ s x)
    (ht : ∀ N : ℕ, t.IsIsoOver (valueSub s hs (Iio (N : ℝ)))) : t.IsIsoOver X := by
  let S : ℕ → SubMulAction G X := fun m => valueSub s hs (Ioo ((m : ℝ) - 1) (m + 1))
  have hSo : ∀ m, IsOpen (S m : Set X) := fun m => isOpen_Ioo.preimage hsc
  have hSt : ∀ m, t.IsIsoOver (S m) := fun m => (ht (m + 1)).mono fun x hx => by
    change s x < ((m + 1 : ℕ) : ℝ)
    push_cast
    exact hx.2
  have hSd : ∀ m m' x, x ∈ S m → x ∈ S m' → m < m' + 2 := fun m m' x hm hm' => by
    have h1 : (m : ℝ) - 1 < s x := hm.1
    have h2 : s x < (m' : ℝ) + 1 := hm'.2
    have : (m : ℝ) < ((m' + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine isIsoOver_of_open_cover_two (U := ⨆ n : ULift.{u} ℕ, S (2 * n.down))
    (V := ⨆ n : ULift.{u} ℕ, S (2 * n.down + 1)) ?_ ?_ (fun x => ?_)
    (isIsoOver_iSup_of_disjoint hh hk (fun _ => hSo _) (fun i j x hi hj => ?_) fun _ => hSt _)
    (isIsoOver_iSup_of_disjoint hh hk (fun _ => hSo _) (fun i j x hi hj => ?_) fun _ => hSt _)
  · rw [coe_iSup_subMulAction]
    exact isOpen_iUnion fun _ => hSo _
  · rw [coe_iSup_subMulAction]
    exact isOpen_iUnion fun _ => hSo _
  · have hx : x ∈ S ⌊s x⌋₊ := by
      have h1 := Nat.floor_le (hs0 x)
      have h2 := Nat.lt_floor_add_one (s x)
      exact ⟨by linarith, h2⟩
    rcases Nat.even_or_odd' ⌊s x⌋₊ with ⟨m, hm | hm⟩
    · exact Or.inl (SubMulAction.mem_iSup.2 ⟨⟨m⟩, by rwa [hm] at hx⟩)
    · exact Or.inr (SubMulAction.mem_iSup.2 ⟨⟨m⟩, by rwa [hm] at hx⟩)
  · have h1 := hSd _ _ x hi hj
    have h2 := hSd _ _ x hj hi
    exact ULift.down_injective (by omega)
  · have h1 := hSd _ _ x hi hj
    have h2 := hSd _ _ x hj hi
    exact ULift.down_injective (by omega)

/-- A countable cover `(U_n)` by open `G`-subspaces with a subordinate locally finite partition of
unity by invariant functions. -/
theorem isIsoOver_of_nat_partition (hh : h.IsAdditive) (hk : k.IsAdditive)
    {U : ℕ → SubMulAction G X} (hU : ∀ n, IsOpen (U n : Set X)) (ht : ∀ n, t.IsIsoOver (U n))
    (τ : PartitionOfUnity ℕ X) (hτ : ∀ n (g : G) x, τ n (g • x) = τ n x)
    (hτU : ∀ n, support (τ n) ⊆ U n) : t.IsIsoOver X := by
  have hfin : ∀ x, (support fun n => τ n x).Finite := fun x => τ.locallyFinite.point_finite x
  have hfin' : ∀ x, (support fun n : ℕ => (n : ℝ) * τ n x).Finite := fun x =>
    (hfin x).subset fun n hn => right_ne_zero_of_mul hn
  have hsc : Continuous fun x => ∑ᶠ n : ℕ, (n : ℝ) * τ n x :=
    continuous_finsum (fun n => continuous_const.mul (τ n).continuous)
      (τ.locallyFinite.subset fun n x hx => right_ne_zero_of_mul hx)
  refine isIsoOver_of_exhaustion hh hk hsc (fun g x => finsum_congr fun n => by rw [hτ])
    (fun x => finsum_nonneg fun n => mul_nonneg n.cast_nonneg (τ.nonneg n x)) fun N => ?_
  obtain ⟨V, -, hV, hle⟩ := isIsoOver_iSup_lt hh hk hU ht N
  refine hV.mono fun x hx => ?_
  have hx : ∑ᶠ n : ℕ, (n : ℝ) * τ n x < N := hx
  by_contra hxV
  have h0 : ∀ n < N, τ n x = 0 := fun n hn => by
    by_contra h'
    exact hxV (hle n hn (hτU n h'))
  refine absurd hx (not_lt.2 ?_)
  calc (N : ℝ) = N * ∑ᶠ n, τ n x := by rw [τ.sum_eq_one (mem_univ x), mul_one]
    _ = ∑ᶠ n, (N : ℝ) * τ n x := mul_finsum _ _
    _ ≤ _ := finsum_le_finsum ((hfin x).subset fun n hn => right_ne_zero_of_mul hn) (hfin' x)
        fun n => by
          rcases lt_or_ge n N with hn | hn
          · simp [h0 n hn]
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (τ.nonneg n x)

/-- **Comparison of homology theories on numerable `G`-spaces.** Let `t : h → k` be a natural
transformation of additive equivariant homology theories. If `t` is an isomorphism on all
`G`-spaces over `G/H` for every `H ∈ 𝔉`, then `t` is an isomorphism on all `𝔉`-numerable
`G`-spaces. -/
theorem isIsoOver_of_isFamilyNumerable (hh : h.IsAdditive) (hk : k.IsAdditive)
    {𝔉 : Set (Subgroup G)} (ht : ∀ H ∈ 𝔉, t.IsIsoOver (G ⧸ H)) (hX : IsFamilyNumerable 𝔉 X) :
    t.IsIsoOver X := by
  obtain ⟨J, U, H, f, τ, hUo, hH, hfc, hfe, hτU, hτ⟩ := hX
  have hq : ∀ (S : Finset J) (g : G) x, rankFun τ S (g • x) = rankFun τ S x := fun S g x => by
    simp only [rankFun, outMax, ContinuousMap.coe_mk, hτ]
  let W : Finset J → SubMulAction G X := fun S => valueSub (rankFun τ S) (hq S) {0}ᶜ
  have hWo : ∀ S, IsOpen (W S : Set X) := fun S =>
    isOpen_compl_singleton.preimage (rankFun τ S).continuous
  have hWt : ∀ S, t.IsIsoOver (W S) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · refine (isIsoOver_bot hh hk).mono fun x hx => (hx ?_).elim
      simp [rankFun]
    · refine ((ht (H i) (hH i)).of_map ⟨⟨f i, hfc i⟩, hfe i⟩).mono fun x hx => ?_
      exact hτU i (pos_of_rankFun_ne_zero τ hx hi).ne'
  refine isIsoOver_of_nat_partition hh hk
    (U := fun n => ⨆ S : {S : Finset J // S.card = n}, W S.1) (fun n => ?_)
    (fun n => isIsoOver_iSup_of_disjoint hh hk (fun S => hWo _) (fun S T x hS hT => ?_)
      fun S => hWt _) (rankPartition τ) (fun n g x => ?_) fun n x hx => ?_
  · rw [coe_iSup_subMulAction]
    exact isOpen_iUnion fun _ => hWo _
  · exact Subtype.ext (eq_of_card_eq_of_rankSet τ (S.2.trans T.2.symm)
      ⟨x, support_rankFun_subset τ _ hS, support_rankFun_subset τ _ hT⟩)
  · exact rankPartition_apply_eq (fun j => hτ j g x) n
  · obtain ⟨S, hS, hx⟩ := exists_rankFun_ne_zero_of_rankPartition_ne_zero τ hx
    exact SubMulAction.mem_iSup.2 ⟨⟨S, hS⟩, hx⟩

end GHomologyTheory.Hom

end TopComb
