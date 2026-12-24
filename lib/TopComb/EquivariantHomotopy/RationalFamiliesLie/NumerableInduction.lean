module

public import TopComb.EquivariantHomotopy.FamilyHomology.Orbits

/-!
# Local properties of numerable `G`-spaces

Let `R` be a property of `G`-spaces, for a topological group `G`, with the following three
permanence properties (`IsNumerablyLocal`): it passes to equivariant retracts, to disjoint unions,
and from open `G`-subspaces `U`, `V` and `U ∩ V` to `U ∪ V`. If `R` holds for all `G`-spaces with a
`G`-map to an orbit `G/H`, `H ∈ 𝔉`, then it holds for all `𝔉`-numerable `G`-spaces, and for all
`G`-spaces with a `G`-map to one (`isPropOver_of_isFamilyNumerable`).

The proof is that of `GHomologyTheory.Hom.isIsoOver_of_isFamilyNumerable`, where `R` is the property
that a transformation of additive homology theories is an isomorphism. Here it is needed for the
property that a transformation is zero, or zero up to torsion, and for cohomology theories.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

open GHomologyTheory.Hom

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A property of `G`-spaces is **numerably local** if it passes to equivariant retracts, to
disjoint unions, and from two open `G`-subspaces `U`, `V` with `U ∪ V = X` and from `U ∩ V` to
`X`. -/
structure IsNumerablyLocal (R : ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y], Prop) : Prop where
  of_retract : ∀ {Y Z : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] (i : EquivariantMap G Y Z)
    (r : EquivariantMap G Z Y), (∀ y, r (i y) = y) → R Z → R Y
  sigma : ∀ {J : Type u} (Y : J → Type u) [∀ j, TopologicalSpace (Y j)] [∀ j, MulAction G (Y j)]
    [∀ j, ContinuousSMul G (Y j)], (∀ j, R (Y j)) → R (Σ j, Y j)
  of_isOpen_union : ∀ {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {U V : SubMulAction G Y}, IsOpen (U : Set Y) → IsOpen (V : Set Y) → (∀ y, y ∈ U ∨ y ∈ V) →
      R U → R V → R (GTopPair.within U V).sub → R Y

variable {R : ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y], Prop}

variable (R) in
/-- The property `R` holds for every `G`-space which admits a `G`-map to `X`. -/
def IsPropOver (X : Type u) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
    EquivariantMap G Y X → R Y

variable {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- If `R` holds over `X` and there is a `G`-map `X' → X`, then `R` holds over `X'`. -/
theorem IsPropOver.of_map {X' : Type u} [TopologicalSpace X'] [MulAction G X']
    (hX : IsPropOver R X) (f : EquivariantMap G X' X) : IsPropOver R X' :=
  fun Y _ _ _ φ => hX Y (f.comp φ)

/-- If `R` holds over a `G`-subspace, then over all smaller `G`-subspaces. -/
theorem IsPropOver.mono {U V : SubMulAction G X} (hV : IsPropOver R V) (hUV : U ≤ V) :
    IsPropOver R U :=
  hV.of_map (subInclusion hUV)

/-- Two open `G`-subspaces covering `X`. -/
theorem isPropOver_of_open_cover_two (hR : IsNumerablyLocal R) {U V : SubMulAction G X}
    (hU : IsOpen (U : Set X)) (hV : IsOpen (V : Set X)) (hUV : ∀ x, x ∈ U ∨ x ∈ V)
    (h₁ : IsPropOver R U) (h₂ : IsPropOver R V) : IsPropOver R X := fun _ _ _ _ f =>
  hR.of_isOpen_union (U := GTopPair.preimageSub f U) (V := GTopPair.preimageSub f V)
    (hU.preimage f.continuous) (hV.preimage f.continuous) (fun y => hUV (f y))
    (h₁ _ (preimageMap f U)) (h₂ _ (preimageMap f V))
    (h₁ _ ((preimageMap f U).comp (GTopPair.inclMap _)))

/-- A `G`-space which is the disjoint union of open `G`-subspaces `W_j`. -/
theorem isPropOver_of_disjoint_union (hR : IsNumerablyLocal R) {J : Type u}
    {W : J → SubMulAction G X} (hW : ∀ j, IsOpen (W j : Set X))
    (hd : ∀ i j x, x ∈ W i → x ∈ W j → i = j) (hc : ∀ x, ∃ j, x ∈ W j)
    (ht : ∀ j, IsPropOver R (W j)) : IsPropOver R X := by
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
  exact hR.of_retract i r (fun _ => rfl) <|
    hR.sigma (fun j => V j) fun j => ht j _ (preimageMap f _)

/-- The union of a disjoint family of open `G`-subspaces. -/
theorem isPropOver_iSup_of_disjoint (hR : IsNumerablyLocal R) {J : Type u}
    {W : J → SubMulAction G X} (hW : ∀ j, IsOpen (W j : Set X))
    (hd : ∀ i j x, x ∈ W i → x ∈ W j → i = j) (ht : ∀ j, IsPropOver R (W j)) :
    IsPropOver R (⨆ j, W j : SubMulAction G X) :=
  isPropOver_of_disjoint_union hR
    (W := fun j => GTopPair.preimageSub (GTopPair.inclMap (⨆ j, W j)) (W j))
    (fun j => (hW j).preimage continuous_subtype_val) (fun i j x => hd i j x.1)
    (fun x => (SubMulAction.mem_iSup (p := W) (x := x.1)).1 x.2)
    fun j => (ht j).of_map (preimageMap (GTopPair.inclMap (⨆ j, W j)) (W j))

/-- The union of two open `G`-subspaces. -/
theorem isPropOver_sup (hR : IsNumerablyLocal R) {U V : SubMulAction G X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) (h₁ : IsPropOver R U) (h₂ : IsPropOver R V) :
    IsPropOver R (U ⊔ V : SubMulAction G X) :=
  isPropOver_of_open_cover_two hR (U := GTopPair.preimageSub (GTopPair.inclMap (U ⊔ V)) U)
    (V := GTopPair.preimageSub (GTopPair.inclMap (U ⊔ V)) V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) (fun x => x.2)
    (h₁.of_map (preimageMap (GTopPair.inclMap (U ⊔ V)) U))
    (h₂.of_map (preimageMap (GTopPair.inclMap (U ⊔ V)) V))

/-- The empty `G`-space. -/
theorem isPropOver_bot (hR : IsNumerablyLocal R) :
    IsPropOver R (⊥ : SubMulAction G X) :=
  isPropOver_of_disjoint_union hR (J := PEmpty) (W := fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun x => x.2.elim) fun j => j.elim

/-- Finite unions of open `G`-subspaces. -/
theorem isPropOver_iSup_lt (hR : IsNumerablyLocal R) {U : ℕ → SubMulAction G X}
    (hU : ∀ n, IsOpen (U n : Set X)) (ht : ∀ n, IsPropOver R (U n)) (N : ℕ) :
    ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ IsPropOver R V ∧ ∀ n < N, U n ≤ V := by
  induction N with
  | zero => exact ⟨⊥, isOpen_empty, isPropOver_bot hR, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨V, hVo, hV, hle⟩ := ih
    refine ⟨V ⊔ U N, hVo.union (hU N), isPropOver_sup hR hVo (hU N) hV (ht N), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h' | rfl
    · exact (hle n h').trans le_sup_left
    · exact le_sup_right

/-- A `G`-space with an invariant continuous function `s ≥ 0` such that the property holds over
each set `s < N`. -/
theorem isPropOver_of_exhaustion (hR : IsNumerablyLocal R) {s : X → ℝ}
    (hsc : Continuous s) (hs : ∀ (g : G) x, s (g • x) = s x) (hs0 : ∀ x, 0 ≤ s x)
    (ht : ∀ N : ℕ, IsPropOver R (valueSub s hs (Iio (N : ℝ)))) : IsPropOver R X := by
  let S : ℕ → SubMulAction G X := fun m => valueSub s hs (Ioo ((m : ℝ) - 1) (m + 1))
  have hSo : ∀ m, IsOpen (S m : Set X) := fun m => isOpen_Ioo.preimage hsc
  have hSt : ∀ m, IsPropOver R (S m) := fun m => (ht (m + 1)).mono fun x hx => by
    change s x < ((m + 1 : ℕ) : ℝ)
    push_cast
    exact hx.2
  have hSd : ∀ m m' x, x ∈ S m → x ∈ S m' → m < m' + 2 := fun m m' x hm hm' => by
    have h1 : (m : ℝ) - 1 < s x := hm.1
    have h2 : s x < (m' : ℝ) + 1 := hm'.2
    have : (m : ℝ) < ((m' + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine isPropOver_of_open_cover_two hR (U := ⨆ n : ULift.{u} ℕ, S (2 * n.down))
    (V := ⨆ n : ULift.{u} ℕ, S (2 * n.down + 1)) ?_ ?_ (fun x => ?_)
    (isPropOver_iSup_of_disjoint hR (fun _ => hSo _) (fun i j x hi hj => ?_) fun _ => hSt _)
    (isPropOver_iSup_of_disjoint hR (fun _ => hSo _) (fun i j x hi hj => ?_) fun _ => hSt _)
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
theorem isPropOver_of_nat_partition (hR : IsNumerablyLocal R)
    {U : ℕ → SubMulAction G X} (hU : ∀ n, IsOpen (U n : Set X)) (ht : ∀ n, IsPropOver R (U n))
    (τ : PartitionOfUnity ℕ X) (hτ : ∀ n (g : G) x, τ n (g • x) = τ n x)
    (hτU : ∀ n, support (τ n) ⊆ U n) : IsPropOver R X := by
  have hfin : ∀ x, (support fun n => τ n x).Finite := fun x => τ.locallyFinite.point_finite x
  have hfin' : ∀ x, (support fun n : ℕ => (n : ℝ) * τ n x).Finite := fun x =>
    (hfin x).subset fun n hn => right_ne_zero_of_mul hn
  have hsc : Continuous fun x => ∑ᶠ n : ℕ, (n : ℝ) * τ n x :=
    continuous_finsum (fun n => continuous_const.mul (τ n).continuous)
      (τ.locallyFinite.subset fun n x hx => right_ne_zero_of_mul hx)
  refine isPropOver_of_exhaustion hR hsc (fun g x => finsum_congr fun n => by rw [hτ])
    (fun x => finsum_nonneg fun n => mul_nonneg n.cast_nonneg (τ.nonneg n x)) fun N => ?_
  obtain ⟨V, -, hV, hle⟩ := isPropOver_iSup_lt hR hU ht N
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

/-- **Local properties on numerable `G`-spaces.** Let the property `R` of `G`-spaces pass to
retracts, to disjoint unions and to unions of two open `G`-subspaces. If `R` holds for all
`G`-spaces over `G/H`, for every `H ∈ 𝔉`, then it holds for all `𝔉`-numerable `G`-spaces. -/
theorem isPropOver_of_isFamilyNumerable (hR : IsNumerablyLocal R)
    {𝔉 : Set (Subgroup G)} (ht : ∀ H ∈ 𝔉, IsPropOver R (G ⧸ H)) (hX : IsFamilyNumerable 𝔉 X) :
    IsPropOver R X := by
  obtain ⟨J, U, H, f, τ, hUo, hH, hfc, hfe, hτU, hτ⟩ := hX
  have hq : ∀ (S : Finset J) (g : G) x, rankFun τ S (g • x) = rankFun τ S x := fun S g x => by
    simp only [rankFun, outMax, ContinuousMap.coe_mk, hτ]
  let W : Finset J → SubMulAction G X := fun S => valueSub (rankFun τ S) (hq S) {0}ᶜ
  have hWo : ∀ S, IsOpen (W S : Set X) := fun S =>
    isOpen_compl_singleton.preimage (rankFun τ S).continuous
  have hWt : ∀ S, IsPropOver R (W S) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · refine (isPropOver_bot hR).mono fun x hx => (hx ?_).elim
      simp [rankFun]
    · refine ((ht (H i) (hH i)).of_map ⟨⟨f i, hfc i⟩, hfe i⟩).mono fun x hx => ?_
      exact hτU i (pos_of_rankFun_ne_zero τ hx hi).ne'
  refine isPropOver_of_nat_partition hR
    (U := fun n => ⨆ S : {S : Finset J // S.card = n}, W S.1) (fun n => ?_)
    (fun n => isPropOver_iSup_of_disjoint hR (fun S => hWo _) (fun S T x hS hT => ?_)
      fun S => hWt _) (rankPartition τ) (fun n g x => ?_) fun n x hx => ?_
  · rw [coe_iSup_subMulAction]
    exact isOpen_iUnion fun _ => hWo _
  · exact Subtype.ext (eq_of_card_eq_of_rankSet τ (S.2.trans T.2.symm)
      ⟨x, support_rankFun_subset τ _ hS, support_rankFun_subset τ _ hT⟩)
  · exact rankPartition_apply_eq (fun j => hτ j g x) n
  · obtain ⟨S, hS, hx⟩ := exists_rankFun_ne_zero_of_rankPartition_ne_zero τ hx
    exact SubMulAction.mem_iSup.2 ⟨⟨S, hS⟩, hx⟩

end TopComb
