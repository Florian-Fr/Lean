module

public import TopComb.CW.FacePoset
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TopComb.CellPosets.EmbeddedBalls

/-!
# Regular cell complexes as families of balls

A subset `B` of a space is a ball if it is homeomorphic to the closed unit ball of some `ℝ^d`. By
invariance of domain, the interior of `B`, which corresponds to the open unit ball, does not depend
on the homeomorphism. A finite family of balls in a Hausdorff space `X` is the family of the closed
cells of a regular CW complex if and only if the interiors of the balls partition `X` and the
boundary of each ball is a union of other balls of the family.

## Main declarations

* `TopComb.CW.IsClosedBall`, `TopComb.CW.ballInterior`, `TopComb.CW.ballBoundary`: balls in a space
  and their interiors and boundaries; `ballInterior_eq_image` for a given homeomorphism.
* `TopComb.CW.ballInterior_closedCell`, `TopComb.CW.ballBoundary_closedCell`: the closed cells of a
  regular CW complex.
* `TopComb.CW.exists_isRegularCW_closedCells_eq_iff`: **the characterization of the families of
  closed cells of the finite regular CW complexes.**

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 12.4.
-/

@[expose] public section

open Set Metric Topology Function
open Topology.RelCWComplex (closedCell openCell cellFrontier)

namespace TopComb.CW

universe u

variable {X : Type u} [TopologicalSpace X] {B B' : Set X} {d d' : ℕ}

/-- The subset `B` is homeomorphic to the closed unit ball of some `ℝ^d`. -/
def IsClosedBall (B : Set X) : Prop :=
  ∃ d : ℕ, Nonempty (closedBall (0 : Fin d → ℝ) 1 ≃ₜ B)

/-- The interior of a ball in a space: the points that correspond to points of the open unit ball
under a homeomorphism with the closed unit ball. -/
def ballInterior (B : Set X) : Set X :=
  {x | ∃ (d : ℕ) (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B) (v : closedBall (0 : Fin d → ℝ) 1),
    ‖v.1‖ < 1 ∧ (e v : X) = x}

/-- The boundary of a ball in a space. -/
def ballBoundary (B : Set X) : Set X := B \ ballInterior B

theorem ballInterior_subset (B : Set X) : ballInterior B ⊆ B := by
  rintro _ ⟨d, e, v, -, rfl⟩
  exact (e v).2

theorem ballBoundary_subset (B : Set X) : ballBoundary B ⊆ B := sdiff_subset

/-- If the interior of a `d`-ball embeds in a `d'`-ball, then `d ≤ d'`. -/
theorem dim_le_of_subset (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B)
    (e' : closedBall (0 : Fin d' → ℝ) 1 ≃ₜ B') (h : B ⊆ B') : d ≤ d' := by
  let f : ball (0 : Fin d → ℝ) 1 → (Fin d' → ℝ) := fun v =>
    (e'.symm (inclusion h (e (inclusion ball_subset_closedBall v)))).1
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp <| e'.symm.isEmbedding.comp <|
    (IsEmbedding.inclusion h).comp <| e.isEmbedding.comp (IsEmbedding.inclusion _)
  have : Nonempty (ball (0 : Fin d → ℝ) 1) := ⟨⟨0, by simp⟩⟩
  simpa using (isOpen_ball (x := (0 : Fin d → ℝ)) (ε := 1)).isOpenEmbedding_subtypeVal
    |>.finrank_le_of_isEmbedding hf

/-- The dimension of a ball is unique. -/
theorem dim_eq (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B) (e' : closedBall (0 : Fin d' → ℝ) 1 ≃ₜ B) :
    d = d' :=
  (dim_le_of_subset e e' Subset.rfl).antisymm (dim_le_of_subset e' e Subset.rfl)

/-- A homeomorphism of the closed unit ball preserves the open unit ball. -/
theorem norm_homeomorph_lt_one_iff
    (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ closedBall (0 : Fin d → ℝ) 1)
    (v : closedBall (0 : Fin d → ℝ) 1) : ‖(e v).1‖ < 1 ↔ ‖v.1‖ < 1 := by
  have := e.coe_apply_mem_interior_iff (E := Fin d → ℝ) (F := Fin d → ℝ) rfl v
  simpa only [interior_closedBall (0 : Fin d → ℝ) one_ne_zero, mem_ball_zero_iff] using this

/-- The interior of a ball does not depend on the homeomorphism with the unit ball. -/
theorem apply_mem_ballInterior_iff (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B)
    (v : closedBall (0 : Fin d → ℝ) 1) : (e v : X) ∈ ballInterior B ↔ ‖v.1‖ < 1 := by
  refine ⟨?_, fun h => ⟨d, e, v, h, rfl⟩⟩
  rintro ⟨d', e', w, hw, h⟩
  obtain rfl := dim_eq e e'
  have h1 : e.trans e'.symm v = w := by
    rw [Homeomorph.trans_apply, ← Subtype.ext h, e'.symm_apply_apply]
  exact (norm_homeomorph_lt_one_iff (e.trans e'.symm) v).1 (h1 ▸ hw)

theorem ballInterior_eq_image (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B) :
    ballInterior B = (fun v => (e v : X)) '' {v | ‖v.1‖ < 1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := e.surjective ⟨x, ballInterior_subset B hx⟩
    obtain rfl : (e v : X) = x := congrArg Subtype.val hv
    exact ⟨v, (apply_mem_ballInterior_iff e v).1 hx, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨d, e, v, hv, rfl⟩

theorem apply_mem_ballBoundary_iff (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B)
    (v : closedBall (0 : Fin d → ℝ) 1) : (e v : X) ∈ ballBoundary B ↔ ‖v.1‖ = 1 := by
  have := mem_closedBall_zero_iff.1 v.2
  rw [ballBoundary, mem_sdiff, apply_mem_ballInterior_iff, not_lt]
  exact ⟨fun h => this.antisymm h.2, fun h => ⟨(e v).2, h.ge⟩⟩

theorem IsClosedBall.nonempty_ballInterior (h : IsClosedBall B) : (ballInterior B).Nonempty := by
  obtain ⟨d, ⟨e⟩⟩ := h
  exact ⟨_, d, e, ⟨0, by simp⟩, by simp, rfl⟩

/-- A ball in the boundary of a ball has a smaller dimension. -/
theorem dim_lt_of_subset_ballBoundary (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B)
    (e' : closedBall (0 : Fin d' → ℝ) 1 ≃ₜ B') (h : B ⊆ ballBoundary B') : d < d' := by
  have h' := h.trans (ballBoundary_subset B')
  refine (dim_le_of_subset e e' h').lt_of_ne ?_
  rintro rfl
  let f : ball (0 : Fin d → ℝ) 1 → (Fin d → ℝ) := fun v =>
    (e'.symm (inclusion h' (e (inclusion ball_subset_closedBall v)))).1
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp <| e'.symm.isEmbedding.comp <|
    (IsEmbedding.inclusion h').comp <| e.isEmbedding.comp (IsEmbedding.inclusion _)
  let U : TopologicalSpace.Opens (Fin d → ℝ) := ⟨ball 0 1, isOpen_ball⟩
  have hopen : IsOpen (range f) :=
    (Continuous.isOpenEmbedding_of_injective (E := Fin d → ℝ) (F := Fin d → ℝ) (M := U)
      hf.continuous hf.injective rfl).isOpen_range
  have hsub : range f ⊆ sphere 0 1 := by
    rintro _ ⟨v, rfl⟩
    rw [mem_sphere_zero_iff_norm, ← apply_mem_ballBoundary_iff e', e'.apply_symm_apply]
    exact h (e _).2
  have hint := interior_maximal hsub hopen
  rw [interior_sphere (0 : Fin d → ℝ) one_ne_zero] at hint
  exact hint ⟨⟨0, by simp⟩, rfl⟩

/-! ### The closed cells of a regular complex -/

section Regular

variable [T2Space X] [CWComplex (univ : Set X)] [IsRegularCW (univ : Set X)]

/-- The characteristic map of a cell of a regular complex, as a homeomorphism. -/
noncomputable def closedCellHomeomorph {n : ℕ} (i : RelCWComplex.cell (univ : Set X) n) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ closedCell n i where
  toFun v := ⟨RelCWComplex.map n i v.1, v.1, v.2, rfl⟩
  invFun x := ⟨cellInv n i x.1, cellInv_mem i x.2⟩
  left_inv v := Subtype.ext (cellInv_map i v.2)
  right_inv x := Subtype.ext (map_cellInv i x.2)
  continuous_toFun := (RelCWComplex.continuousOn n i).domRestrict.subtype_mk _
  continuous_invFun := (continuousOn_cellInv i).domRestrict.subtype_mk _

theorem isClosedBall_closedCell {n : ℕ} (i : RelCWComplex.cell (univ : Set X) n) :
    IsClosedBall (closedCell n i) := ⟨n, ⟨closedCellHomeomorph i⟩⟩

/-- The interior of a closed cell is the open cell. -/
theorem ballInterior_closedCell {n : ℕ} (i : RelCWComplex.cell (univ : Set X) n) :
    ballInterior (closedCell n i) = openCell n i := by
  rw [ballInterior_eq_image (closedCellHomeomorph i)]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.1, mem_ball_zero_iff.2 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩

/-- The boundary of a closed cell as a ball is its boundary as a cell. -/
theorem ballBoundary_closedCell {n : ℕ} (i : RelCWComplex.cell (univ : Set X) n) :
    ballBoundary (closedCell n i) = cellFrontier n i := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := (closedCellHomeomorph i).surjective ⟨x, ballBoundary_subset _ hx⟩
    obtain rfl : (closedCellHomeomorph i v : X) = x := congrArg Subtype.val hv
    rw [apply_mem_ballBoundary_iff] at hx
    exact ⟨v.1, mem_sphere_zero_iff_norm.2 hx, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (apply_mem_ballBoundary_iff (closedCellHomeomorph i)
      ⟨v, sphere_subset_closedBall hv⟩).2 (mem_sphere_zero_iff_norm.1 hv)

end Regular

/-- **Families of closed cells of regular complexes.** A finite family `𝓑` of balls in a Hausdorff
space `X` is the family of the closed cells of a regular CW complex on `X` if and only if

* every point of `X` lies in the interior of exactly one ball of `𝓑`, and
* the boundary of every ball of `𝓑` is a union of other balls of `𝓑`. -/
theorem exists_isRegularCW_closedCells_eq_iff [T2Space X] {𝓑 : Set (Set X)} (hfin : 𝓑.Finite)
    (hball : ∀ B ∈ 𝓑, IsClosedBall B) :
    (∃ _ : CWComplex (univ : Set X), IsRegularCW (univ : Set X) ∧ closedCells X = 𝓑) ↔
      (∀ x, ∃! B, B ∈ 𝓑 ∧ x ∈ ballInterior B) ∧
        ∀ B ∈ 𝓑, ∃ 𝓒 ⊆ 𝓑, B ∉ 𝓒 ∧ ballBoundary B = ⋃₀ 𝓒 := by
  constructor
  · rintro ⟨_, _, rfl⟩
    have hint (F : FacePoset X) : ballInterior F.1 = openCell F.dim F.cell := by
      rw [← ballInterior_closedCell, F.closedCell_cell]
    have hbd (F : FacePoset X) : ballBoundary F.1 = cellFrontier F.dim F.cell := by
      rw [← ballBoundary_closedCell, F.closedCell_cell]
    refine ⟨fun x => ⟨(FacePoset.carrier x).1, ⟨(FacePoset.carrier x).2, ?_⟩, ?_⟩, ?_⟩
    · rw [hint]
      exact FacePoset.mem_openCell_carrier x
    · rintro B ⟨hB, hx⟩
      rw [hint ⟨B, hB⟩] at hx
      rw [FacePoset.carrier_eq_of_mem hx]
    · intro B hB
      refine ⟨{C | ∃ hC : C ∈ closedCells X, (⟨C, hC⟩ : FacePoset X) < ⟨B, hB⟩}, fun C h => h.1,
        fun h => lt_irrefl _ h.2, ?_⟩
      rw [hbd ⟨B, hB⟩]
      refine Subset.antisymm (fun x hx => ?_) (sUnion_subset fun C hC =>
        FacePoset.subset_cellFrontier_of_lt hC.2)
      have hx1 : x ∈ B := (FacePoset.closedCell_cell (⟨B, hB⟩ : FacePoset X)).subset
        (RelCWComplex.cellFrontier_subset_closedCell _ _ hx)
      refine ⟨(FacePoset.carrier x).1, ⟨(FacePoset.carrier x).2, ?_⟩, FacePoset.mem_carrier x⟩
      refine lt_of_le_of_ne (FacePoset.mem_iff_carrier_le (F := ⟨B, hB⟩).1 hx1) fun h => ?_
      have h1 := FacePoset.mem_openCell_carrier x
      rw [show FacePoset.carrier x = ⟨B, hB⟩ from h, ← hint] at h1
      rw [← hbd] at hx
      exact hx.2 h1
  · rintro ⟨hpart, hbd⟩
    choose! 𝓒 h𝓒 hB𝓒 hbd using hbd
    have hball' : ∀ B : 𝓑, ∃ d : ℕ, Nonempty (closedBall (0 : Fin d → ℝ) 1 ≃ₜ B.1) :=
      fun B => hball B.1 B.2
    choose dim e using hball'
    have e := fun B => (e B).some
    have := hfin.to_subtype
    let c : CellPosets.BallFamily X 𝓑 :=
      { dim := dim
        toFun := fun B v => e B v
        continuous_toFun := fun B => continuous_subtype_val.comp (e B).continuous
        injective_toFun := fun B => Subtype.val_injective.comp (e B).injective
        eq_of_mem := by
          intro B C v w hv hw h
          refine Subtype.ext ((hpart (e B v)).unique ⟨B.2, ⟨_, e B, v, hv, rfl⟩⟩ ⟨C.2, ?_⟩)
          rw [show (e B v : X) = e C w from h]
          exact ⟨_, e C, w, hw, rfl⟩
        frontier := by
          intro B v hv
          have h1 : (e B v : X) ∈ ⋃₀ 𝓒 B.1 :=
            hbd B.1 B.2 ▸ (apply_mem_ballBoundary_iff (e B) v).2 hv
          obtain ⟨C, hC, hx⟩ := h1
          refine ⟨⟨C, h𝓒 B.1 B.2 hC⟩, dim_lt_of_subset_ballBoundary (e ⟨C, h𝓒 B.1 B.2 hC⟩) (e B) ?_,
            (e ⟨C, h𝓒 B.1 B.2 hC⟩).symm ⟨_, hx⟩, ?_⟩
          · rw [hbd B.1 B.2]
            exact subset_sUnion_of_mem hC
          · simp
        cover := by
          intro x
          obtain ⟨B, ⟨hB, hx⟩, -⟩ := hpart x
          exact ⟨⟨B, hB⟩, (e ⟨B, hB⟩).symm ⟨x, ballInterior_subset B hx⟩, by simp⟩ }
    have hrange (B : 𝓑) : range (c.toFun B) = B.1 := by
      change range (Subtype.val ∘ e B) = _
      rw [(e B).surjective.range_comp, Subtype.range_coe]
    let _ := c.cwComplex
    refine ⟨c.cwComplex, c.isRegularCW, Subset.antisymm ?_ fun B hB => ?_⟩
    · rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩
      exact ((c.closedCell_eq B).trans (hrange B)).symm ▸ B.2
    · exact ⟨_, c.cellOf ⟨B, hB⟩, (c.closedCell_eq _).trans (hrange _)⟩

end TopComb.CW
