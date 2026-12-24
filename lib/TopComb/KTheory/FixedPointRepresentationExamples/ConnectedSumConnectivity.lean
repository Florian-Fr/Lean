module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import TauCeti.Geometry.Manifold.ConnectedSum.Topology
public import TopComb.EquivariantHomotopy.StableTheory.OpenCoverPair
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.PuncturedStarConvex

@[expose] public section

/-!
# The connectivity of punctured spaces and of connected sums

Let `E` be a real inner product space of dimension `d` and let `n + 2 ≤ d`.

* `TopComb.isNConnected_map_of_spaces`, `TopComb.isNConnected_target`,
  `TopComb.isNConnected_source`: the relation between the connectivity of a map and the
  connectivity of its source and of its target;
* `TopComb.isNConnected_ne_zero`: the space `E ∖ {0}` is `n`-connected;
* `TopComb.isNConnected_puncture`: if `M` is `n`-connected and `e : E → M` is an open embedding,
  then `M ∖ {e 0}` is `n`-connected;
* `TopComb.isNConnected_connectedSum`: the connected sum of two `n`-connected spaces is
  `n`-connected.

The proofs apply the theorem on pairs from an open cover
(`TopComb.isNConnected_subtypeVal_of_cover`) to the covering of `M` by the ball and by `M ∖ {e 0}`
and to the covering of the connected sum by the two punctured summands.
-/

noncomputable section

open Set Topology Function Module TauCeti TauCeti.ConnectedSum
open scoped Topology.Homotopy

namespace TopComb

open TopologicalSpace (IsNConnected isNConnected_iff isNConnected_zero_iff_pathConnectedSpace
  isNConnected_of_topologicalVectorSpace)

section Maps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A map of an `n`-connected space into an `(n + 1)`-connected space is an `(n + 1)`-connected
map. -/
theorem isNConnected_map_of_spaces (hX : IsNConnected n X) (hY : IsNConnected (n + 1) Y)
    (f : C(X, Y)) : f.IsNConnected (n + 1) where
  exists_joined y := by
    obtain ⟨x⟩ := hX.nonempty
    have := hY.pathConnectedSpace
    exact ⟨x, PathConnectedSpace.joined _ _⟩
  injective k hk x := by
    have := hX.subsingleton_homotopyGroup (Nat.lt_succ_iff.1 hk) x
    exact injective_of_subsingleton _
  surjective k hk x b := by
    have := hY.subsingleton_homotopyGroup hk (f x)
    exact ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩

/-- The target of an `n`-connected map of an `n`-connected space is `n`-connected. -/
theorem isNConnected_target {f : C(X, Y)} (hf : f.IsNConnected n) (hX : IsNConnected n X) :
    IsNConnected n Y := by
  obtain ⟨x⟩ := hX.nonempty
  have h : ∀ k ≤ n, Subsingleton (HomotopyGroup (Fin k) Y (f x)) := fun k hk => by
    have := hX.subsingleton_homotopyGroup hk x
    exact (hf.surjective k hk x).subsingleton
  have : PathConnectedSpace Y :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (f x)).2 (h 0 (Nat.zero_le _))
  exact isNConnected_iff.2 ⟨⟨f x⟩, fun k hk y =>
    subsingleton_homotopyGroup_of_pathConnectedSpace (h k hk)⟩

/-- The source of an `(n + 1)`-connected map into an `n`-connected space is `n`-connected. -/
theorem isNConnected_source {f : C(X, Y)} (hf : f.IsNConnected (n + 1)) (hY : IsNConnected n Y) :
    IsNConnected n X := by
  obtain ⟨y⟩ := hY.nonempty
  obtain ⟨x, -⟩ := hf.exists_joined y
  refine isNConnected_iff.2 ⟨⟨x⟩, fun k hk x => ?_⟩
  have := hY.subsingleton_homotopyGroup hk (f x)
  exact (hf.injective k (Nat.lt_succ_of_le hk) x).subsingleton

end Maps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The complement of the origin in a real vector space of dimension at least `n + 2` is
`n`-connected. -/
theorem isNConnected_ne_zero (hE : n + 2 ≤ finrank ℝ E) :
    IsNConnected n {v : E // v ≠ 0} := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := ⟨finrank ℝ E - 1, by omega⟩
  refine (complSingletonHomotopyEquivSphere (0 : E)).isNConnected_space_iff.2
    (isNConnected_iff.2 ⟨⟨⟨‖v‖⁻¹ • v, ?_⟩⟩, fun k hk x => ?_⟩)
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  · exact subsingleton_homotopyGroup_sphere_of_lt hd (by rw [Nat.card_fin]; omega) x

variable {M N : Type*} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]

/-- A preimage in a subspace as a subset of the other space of an open covering. -/
def preimageValHomeomorph {Z : Type*} [TopologicalSpace Z] (A B : Set Z) :
    ((↑) ⁻¹' B : Set A) ≃ₜ {z : Z // z ∈ A ∩ B} where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Let the open sets `A` and `B` cover `Z`, let `A` be `(n + 1)`-connected, `B` path connected and
`A ∩ B` `n`-connected. Then the inclusion `B → Z` is `(n + 1)`-connected. -/
theorem isNConnected_subtypeVal_of_isNConnected {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ) (h1 : IsNConnected (n + 1) A)
    (h2 : IsNConnected 0 B) (h3 : IsNConnected n {z : Z // z ∈ A ∩ B}) :
    (ContinuousMap.subtypeVal B).IsNConnected (n + 1) := by
  refine isNConnected_subtypeVal_of_cover hA hB hAB
    (isNConnected_map_of_spaces ((preimageValHomeomorph A B).isNConnected_space_iff.2 h3) h1 _) ?_
  have h4 : IsNConnected 0 {z : Z // z ∈ B ∩ A} := by
    rw [inter_comm]
    exact h3.mono (Nat.zero_le _)
  have h5 := (preimageValHomeomorph B A).isNConnected_space_iff.2 h4
  have := h2.pathConnectedSpace
  obtain ⟨x⟩ := h5.nonempty
  exact ⟨fun y => ⟨x, PathConnectedSpace.joined _ _⟩, fun k hk => absurd hk (Nat.not_lt_zero k),
    fun k hk x b => by
      have := h2.subsingleton_homotopyGroup hk (ContinuousMap.subtypeVal _ x)
      exact ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩

/-- **Punctured spaces**: let `e : E → M` be an open embedding of a real inner product space of
dimension at least `n + 2` into the `n`-connected and locally path connected space `M`. Then
`M ∖ {e 0}` is `n`-connected. -/
theorem isNConnected_puncture [LocallyPathConnectedSpace M] (hE : n + 2 ≤ finrank ℝ E) {e : E → M}
    (he : IsOpenEmbedding e) (hM : IsNConnected n M) : IsNConnected n (puncture e) := by
  have hrank : 1 < Module.rank ℝ E := by
    have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := E) (by omega)
    rw [← finrank_eq_rank]
    exact_mod_cast (show 1 < finrank ℝ E by omega)
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have := hM.pathConnectedSpace
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h0 : IsNConnected 0 (puncture e) := isNConnected_zero_iff_pathConnectedSpace.2
    (isPathConnected_iff_pathConnectedSpace.1 ((puncture e).isOpen.isConnected_iff_isPathConnected.1
      ⟨⟨e v, mem_puncture.2 (he.injective.ne hv)⟩, isPreconnected_puncture hrank he⟩))
  -- the punctured ball
  let φ : {v : E // v ≠ 0} ≃ₜ {z : M // z ∈ range e ∩ (puncture e : Set M)} :=
    { toFun := fun v => ⟨e v, ⟨v, rfl⟩, mem_puncture.2 (he.injective.ne v.2)⟩
      invFun := fun z => ⟨he.isEmbedding.toHomeomorph.symm ⟨z.1, z.2.1⟩, fun h =>
        mem_puncture.1 z.2.2 (by
        have h1 := congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨z.1, z.2.1⟩)
        rw [h] at h1
        exact h1.symm)⟩
      left_inv := fun v => Subtype.ext (he.isEmbedding.toHomeomorph.symm_apply_apply v.1)
      right_inv := fun z => Subtype.ext (by
        have h1 := congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨z.1, z.2.1⟩)
        exact h1)
      continuous_toFun := (he.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (he.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  refine isNConnected_source (isNConnected_subtypeVal_of_isNConnected (A := range e)
    he.isOpen_range (puncture e).isOpen (eq_univ_of_forall fun x => ?_)
    (he.isEmbedding.toHomeomorph.isNConnected_space_iff.1
      (isNConnected_of_topologicalVectorSpace _ E)) h0
    (φ.isNConnected_space_iff.1 (isNConnected_ne_zero hE))) hM
  by_cases hx : x = e 0
  · exact .inl ⟨0, hx.symm⟩
  · exact .inr (mem_puncture.2 hx)

/-- **Connected sums**: let `e₁ : E → M` and `e₂ : E → N` be open embeddings of a real inner product
space of dimension at least `n + 2` into the `n`-connected and locally path connected spaces `M` and
`N`. Then the connected sum of `M` and `N` along `e₁` and `e₂` is `n`-connected. -/
theorem isNConnected_connectedSum [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace N]
    (hE : n + 2 ≤ finrank ℝ E) {e₁ : E → M} {e₂ : E → N} (he₁ : IsOpenEmbedding e₁)
    (he₂ : IsOpenEmbedding e₂) (hM : IsNConnected n M) (hN : IsNConnected n N) :
    IsNConnected n (ConnectedSum e₁ e₂) := by
  have h1 := isNConnected_puncture hE he₁ hM
  have h2 := isNConnected_puncture hE he₂ hN
  have o1 := isOpenEmbedding_inl he₁ he₂
  have o2 := isOpenEmbedding_inr he₁ he₂
  have h1' := o1.isEmbedding.toHomeomorph.isNConnected_space_iff.1 h1
  have h2' := o2.isEmbedding.toHomeomorph.isNConnected_space_iff.1 h2
  cases n with
  | zero =>
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h3 := (isPathConnected_iff_pathConnectedSpace.2 h1'.pathConnectedSpace).union
      (isPathConnected_iff_pathConnectedSpace.2 h2'.pathConnectedSpace)
      ⟨inl e₁ e₂ ⟨e₁ v, mem_puncture.2 (he₁.injective.ne hv)⟩, ⟨_, rfl⟩,
        ⟨_, apply_inversion_mem_puncture he₂.injective hv⟩, (inl_eq_inr v _ _).symm⟩
    rw [ConnectedSum.range_inl_union_range_inr] at h3
    exact isNConnected_zero_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_univ.2 h3)
  | succ n =>
    refine isNConnected_target (isNConnected_subtypeVal_of_isNConnected o1.isOpen_range
      o2.isOpen_range (ConnectedSum.range_inl_union_range_inr e₁ e₂) h1'
      (h2'.mono (Nat.zero_le _)) ?_) h2'
    have h3 : IsNConnected n {v : E // v ≠ 0} := isNConnected_ne_zero (by omega)
    let j : {v : E // v ≠ 0} → ConnectedSum e₁ e₂ := fun v =>
      inl e₁ e₂ ⟨e₁ v, mem_puncture.2 (he₁.injective.ne v.2)⟩
    have hj : IsOpenEmbedding j := o1.comp (((puncture e₁).isOpen.isOpenEmbedding_subtypeVal
      |>.of_comp_iff _).1 (he₁.comp (isOpen_ne.isOpenEmbedding_subtypeVal)))
    have hr : range j = {z | z ∈ range (inl e₁ e₂) ∩ range (inr e₁ e₂)} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact ⟨⟨_, rfl⟩, ⟨_, apply_inversion_mem_puncture he₂.injective v.2⟩,
          (inl_eq_inr v.1 _ _).symm⟩
      · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
        obtain ⟨v, hv, h4, -⟩ := (inl_eq_inr_iff he₁.injective he₂.injective).1 hy.symm
        exact ⟨⟨v, hv⟩, congrArg (inl e₁ e₂) (Subtype.ext h4)⟩
    exact (hj.isEmbedding.toHomeomorph.trans (.setCongr hr)).isNConnected_space_iff.1 h3

end TopComb
