module

public import TopComb.StableTorsion.CellNeighborhoods
public import TauCeti.Topology.CWComplex.Abstract.CellAttachment
public import TauCeti.Topology.CWComplex.Abstract.AttachCells
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

@[expose] public section

/-!
# The kernel on homotopy groups of an attachment of cells

Let `X` be connected below the degree `N ≥ 1` and let `Y` be obtained from `X` by attaching any
family of `(N + 1)`-cells. If `m + 1 ≤ 2 N - 2` and `πₘ₊₁(Sᴺ)` is a torsion group, then the kernel
of `πₘ₊₁(X) → πₘ₊₁(Y)` is a torsion group:
`TopComb.StableTorsion.hasTorsionKernel_of_relCWComplex` for relative CW complexes and
`TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl` for `TauCeti.cellAttachment`.

**Proof.** For finitely many cells one attaches one cell at a time. At each step the kernel is a
quotient of `πₘ₊₁(Sᴺ)` by the excision theorem of Blakers and Massey. A null-homotopy in `Y` has a
compact image, so it meets the cores of only finitely many cells.
-/

noncomputable section

open Set Topology unitInterval TauCeti Metric Topology.RelCWComplex CategoryTheory
open scoped Topology.Homotopy

namespace TopComb.StableTorsion

section Directed

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ}

/-- **Null-homotopies in a directed union.** Let `Y` be the union of a directed family of open sets
`W i` which contain `A`. A class of `πₙ₊₁(A)` which is trivial in `πₙ₊₁(Y)` is trivial in
`πₙ₊₁(W i)` for some `i`. -/
theorem exists_map_inclusion_eq_one {ι : Type*} [Nonempty ι] {W : ι → Set Y} {A : Set Y}
    (hA : ∀ i, A ⊆ W i) (ho : ∀ i, IsOpen (W i)) (hd : Directed (· ⊆ ·) W)
    (hcov : ⋃ i, W i = univ) (x : A) (a : HomotopyGroup (Fin (n + 1)) A x)
    (ha : HomotopyGroup.map (ContinuousMap.subtypeVal A) rfl a = 1) :
    ∃ i, HomotopyGroup.map (ContinuousMap.inclusion (hA i)) rfl a = 1 := by
  induction a using Quotient.inductionOn with
  | h f =>
  obtain ⟨H⟩ := Quotient.exact (ha.trans HomotopyGroup.one_def)
  obtain ⟨i, hi⟩ := (isCompact_range H.continuous).elim_directed_cover W ho
    (hcov ▸ subset_univ _) hd
  refine ⟨i, .trans ?_ HomotopyGroup.one_def.symm⟩
  refine Quotient.sound (GenLoop.homotopic_of_continuousMap
    ⟨fun z ↦ ⟨H z, hi ⟨z, rfl⟩⟩, by fun_prop⟩ (fun z ↦ Subtype.ext ?_) (fun z ↦ Subtype.ext ?_)
    fun t z hz ↦ Subtype.ext ?_)
  · refine (H.apply_zero z).trans ((GenLoop.map_apply _ _ f z).trans ?_)
    exact (congrArg Subtype.val (GenLoop.map_apply (ContinuousMap.inclusion (hA i)) rfl f z)).symm
  · exact H.apply_one z
  · refine (H.eq_fst t hz).trans ((GenLoop.map_apply _ _ f z).trans ?_)
    exact congrArg Subtype.val (GenLoop.boundary f z hz)

end Directed

/-- The sphere `Sᴺ` is connected below the degree `N`. -/
theorem connectedBelow_sphere (N : ℕ) :
    ConnectedBelow N (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :=
  ⟨⟨sphereNorthPole N⟩, fun k hk x ↦ subsingleton_homotopyGroup_sphere_of_lt
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N + 1)) (by simpa using hk) x⟩

section Complex

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {D : Set Y} [RelCWComplex (univ : Set Y) D]
  {N m : ℕ}

/-- **One more cell.** If `W_F` is connected below the degree `N` and `i ∉ F`, then so is
`W_{F ∪ {i}}`, and the inclusion has torsion kernel on `πₘ₊₁` when `m + 1 ≤ 2 N - 2` and
`πₘ₊₁(Sᴺ)` is a torsion group. -/
theorem cellNbhd_insert (hN : 1 ≤ N)
    (hn : (skeletonLT (univ : Set Y) ((N + 1 + 1 : ℕ) : ℕ∞) : Set Y) = univ)
    (F : Set (cell (univ : Set Y) (N + 1))) (i : cell (univ : Set Y) (N + 1))
    (hi : i ∉ F) (hF : ConnectedBelow N (cellNbhd F)) {G : Set (cell (univ : Set Y) (N + 1))}
    (hG : insert i F = G) (hFG : F ⊆ G) : ConnectedBelow N (cellNbhd G) ∧ (m + 1 ≤ 2 * N - 2 →
      (∀ (s : sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
        (b : HomotopyGroup (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) s),
        IsOfFinOrder b) →
      HasTorsionKernel (ContinuousMap.inclusion (cellNbhd_mono hFG)) m) := by
  subst hG
  -- the open sets, as subsets of `W_{F ∪ {i}}`
  let W : Set Y := cellNbhd (insert i F)
  let U₁ : Set W := (↑) ⁻¹' cellNbhd F
  let U₂ : Set W := (↑) ⁻¹' openCell (N + 1) i
  have hU := cellNbhd_union_openCell F i
  have hs₁ : cellNbhd F ⊆ W := subset_union_left.trans hU.subset
  have hs₂ : openCell (N + 1) i ⊆ W := subset_union_right.trans hU.subset
  let e₁ : cellNbhd F ≃ₜ U₁ := ((preimageValHomeomorph W (cellNbhd F)).trans
    (Homeomorph.setCongr (inter_eq_right.2 hs₁))).symm
  let e₂ : U₂ ≃ₜ ball (0 : Fin (N + 1) → ℝ) 1 :=
    ((preimageValHomeomorph W (openCell (N + 1) i)).trans
      (Homeomorph.setCongr (inter_eq_right.2 hs₂))).trans (openCellHomeomorph (N + 1) i).symm
  let e₁₂ : (U₁ ∩ U₂ : Set W) ≃ₜ (cellNbhd F ∩ openCell (N + 1) i : Set Y) :=
    (preimageValHomeomorph W (cellNbhd F ∩ openCell (N + 1) i)).trans
      (Homeomorph.setCongr (inter_eq_right.2 (inter_subset_left.trans hs₁)))
  have : ContractibleSpace (ball (0 : Fin (N + 1) → ℝ) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace U₂ := e₂.contractibleSpace
  let e := e₁₂.toHomotopyEquiv.trans (cellNbhdInterHomotopyEquiv hi)
  obtain ⟨h₁, h₂⟩ := connectedBelow_and_hasTorsionKernel_of_cover (n := m) (U₁ := U₁) (U₂ := U₂)
    ((isOpen_cellNbhd hn F).preimage continuous_subtype_val)
    ((isOpen_openCell_top hn i).preimage continuous_subtype_val)
    (by rw [← preimage_union, hU]; exact Subtype.coe_preimage_self _) hN
    (hF.of_homotopyEquiv e₁.symm.toHomotopyEquiv) ((connectedBelow_sphere N).of_homotopyEquiv e)
  refine ⟨h₁, fun hm hb ↦ ?_⟩
  have h₃ := h₂ hm fun y b ↦ ((HomotopyGroup.mulEquivOfHomotopyEquiv e y).injective.isOfFinOrder_iff
    (f := (HomotopyGroup.mulEquivOfHomotopyEquiv e y).toMonoidHom)).1 (hb _ _)
  exact h₃.comp (f := (e₁ : C(cellNbhd F, U₁))) (.of_injective fun x ↦
    (HomotopyGroup.map_bijective_of_homotopyEquiv e₁.toHomotopyEquiv x).injective)

/-- **Finitely many cells.** If `W_∅` is connected below the degree `N`, then so is `W_F` for a
finite set `F` of cells. If moreover `m + 1 ≤ 2 N - 2` and `πₘ₊₁(Sᴺ)` is a torsion group, then
`W_∅ → W_F` has torsion kernel on `πₘ₊₁`. -/
theorem cellNbhd_finset (hN : 1 ≤ N)
    (hn : (skeletonLT (univ : Set Y) ((N + 1 + 1 : ℕ) : ℕ∞) : Set Y) = univ)
    (h₀ : ConnectedBelow N (cellNbhd (∅ : Set (cell (univ : Set Y) (N + 1)))))
    (F : Finset (cell (univ : Set Y) (N + 1))) :
    ConnectedBelow N (cellNbhd (F : Set (cell (univ : Set Y) (N + 1)))) ∧ (m + 1 ≤ 2 * N - 2 →
      (∀ (s : sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
        (b : HomotopyGroup (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) s),
        IsOfFinOrder b) →
      HasTorsionKernel (ContinuousMap.inclusion
        (cellNbhd_mono (empty_subset (F : Set (cell (univ : Set Y) (N + 1)))))) m) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h : ((∅ : Finset (cell (univ : Set Y) (N + 1))) :
        Set (cell (univ : Set Y) (N + 1))) = ∅ :=
      Finset.coe_empty
    refine ⟨h.symm ▸ h₀, fun _ _ ↦ .of_injective fun x ↦ ?_⟩
    exact (HomotopyGroup.map_bijective_of_homotopyEquiv
      (Homeomorph.setCongr (congrArg cellNbhd h.symm)).toHomotopyEquiv x).injective
  | insert i F hi ih =>
    have h := cellNbhd_insert (m := m) hN hn (F : Set (cell (univ : Set Y) (N + 1))) i
      (by simpa using hi) ih.1 (Finset.coe_insert i F).symm
      (Finset.coe_subset.2 (Finset.subset_insert i F))
    exact ⟨h.1, fun hm hb ↦ (h.2 hm hb).comp (ih.2 hm hb)⟩

/-- **The kernel of an attachment of `(N + 1)`-cells.** Let `Y` be a relative CW complex over `D`
whose cells all have the dimension `N + 1`, with `D` connected below the degree `N ≥ 1`. If
`m + 1 ≤ 2 N - 2` and `πₘ₊₁(Sᴺ)` is a torsion group, then the kernel of `πₘ₊₁(D) → πₘ₊₁(Y)` is a
torsion group. -/
theorem hasTorsionKernel_of_relCWComplex (hN : 1 ≤ N)
    (hn : (skeletonLT (univ : Set Y) ((N + 1 + 1 : ℕ) : ℕ∞) : Set Y) = univ)
    (hD : (skeletonLT (univ : Set Y) ((N + 1 : ℕ) : ℕ∞) : Set Y) = D)
    (h₀ : ConnectedBelow N D) (hm : m + 1 ≤ 2 * N - 2)
    (hb : ∀ (s : sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
      (b : HomotopyGroup (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) s),
      IsOfFinOrder b) : HasTorsionKernel (ContinuousMap.subtypeVal D) m := by
  classical
  let e : ContinuousMap.HomotopyEquiv D (cellNbhd (∅ : Set (cell (univ : Set Y) (N + 1)))) :=
    (Homeomorph.setCongr hD.symm).toHomotopyEquiv.trans (cellNbhdEmptyHomotopyEquiv hn)
  have h₁ := h₀.of_homotopyEquiv e.symm
  have hs : HasTorsionKernel (ContinuousMap.subtypeVal
      (cellNbhd (∅ : Set (cell (univ : Set Y) (N + 1))))) m := by
    intro x a ha
    obtain ⟨F, hF⟩ := exists_map_inclusion_eq_one
      (W := fun F : Finset (cell (univ : Set Y) (N + 1)) ↦ cellNbhd (F : Set _))
      (fun F ↦ cellNbhd_mono (empty_subset _)) (fun F ↦ isOpen_cellNbhd hn _)
      (Monotone.directed_le fun F G h ↦ cellNbhd_mono (Finset.coe_subset.2 h))
      (eq_univ_of_forall fun x ↦ mem_iUnion.2 (exists_mem_cellNbhd (N + 1) x)) x a ha
    exact (cellNbhd_finset hN hn h₁ F).2 hm hb x a hF
  exact hs.comp (f := e.toFun) (.of_injective fun x ↦
    (HomotopyGroup.map_bijective_of_homotopyEquiv e x).injective)

end Complex

section Attachment

variable {X : TopCat.{0}} [T2Space X] {N m : ℕ} {ι : Type}

/-- **The kernel of an attachment of `(N + 1)`-cells**, for `TauCeti.cellAttachment`. Let `X` be a
Hausdorff space connected below the degree `N ≥ 1`. If `m + 1 ≤ 2 N - 2` and `πₘ₊₁(Sᴺ)` is a torsion
group, then the kernel of `πₘ₊₁(X) → πₘ₊₁(X ∪ ⋃ᵢ Dᴺ⁺¹)` is a torsion group. -/
theorem hasTorsionKernel_cellAttachmentIncl (φ : ι → (TopCat.diskBoundary (N + 1) ⟶ X))
    (hN : 1 ≤ N) (h₀ : ConnectedBelow N X) (hm : m + 1 ≤ 2 * N - 2)
    (hb : ∀ (s : sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
      (b : HomotopyGroup (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) s),
      IsOfFinOrder b) : HasTorsionKernel (cellAttachmentIncl φ).hom m := by
  let c := cellAttachmentAttachCells φ
  let := c.toRelativeCWComplex.toRelCWComplex
  let e : X ≃ₜ range (cellAttachmentIncl φ) :=
    (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph
  have h := hasTorsionKernel_of_relCWComplex (D := range (cellAttachmentIncl φ)) hN
    (c.skeletonLT_toRelCWComplex_eq_univ (N + 1).lt_succ_self)
    (c.skeletonLT_toRelCWComplex le_rfl) (h₀.of_homotopyEquiv e.symm.toHomotopyEquiv) hm hb
  exact h.comp (f := (e : C(X, range (cellAttachmentIncl φ)))) (.of_injective fun x ↦
    (HomotopyGroup.map_bijective_of_homotopyEquiv e.toHomotopyEquiv x).injective)

end Attachment

end TopComb.StableTorsion
