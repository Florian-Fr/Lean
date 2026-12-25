module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TopComb.FramedManifolds.PairMaps

@[expose] public section

/-!
# Powers in homotopy groups by disjoint copies

Let `c` be a map of the cube `Iᴺ` that is constant on the boundary. Each power `[c]ⁿ`, `n ≥ 1`, is
represented by a map that consists of `n` disjoint copies of `c`: there are `n` affine maps
`x ↦ (…, αⱼ xᵢ + βⱼ, …)` of one coordinate that map the open cube to disjoint subsets, and the map
is `c` on each of these copies and constant outside (`TopComb.FramedManifolds.exists_copies`).
-/

noncomputable section

open Function Set Topology unitInterval
open scoped Topology.Homotopy

namespace TopComb.FramedManifolds

variable {N : ℕ} {Y : Type*} [TopologicalSpace Y] {y : Y}

/-- The retraction of `ℝᴺ` onto the cube `Iᴺ`. -/
def clamp (N : ℕ) : C(Fin N → ℝ, Fin N → I) :=
  ⟨fun x j => projIcc 0 1 zero_le_one (x j), by fun_prop⟩

/-- The open cube `(0, 1)ᴺ`. -/
def openCube (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ j, x j ∈ Ioo (0 : ℝ) 1}

theorem isOpen_openCube (N : ℕ) : IsOpen (openCube N) := by
  have : openCube N = ⋂ j, (fun x : Fin N → ℝ => x j) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)

theorem coe_clamp {x : Fin N → ℝ} (hx : x ∈ openCube N) (j : Fin N) :
    (clamp N x j : ℝ) = x j :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨(hx j).1.le, (hx j).2.le⟩)

theorem clamp_mem_boundary {x : Fin N → ℝ} (hx : x ∉ openCube N) :
    clamp N x ∈ Cube.boundary (Fin N) := by
  simp only [openCube, mem_ofPred_eq, not_forall, mem_Ioo, not_and_or, not_lt] at hx
  obtain ⟨j, hj | hj⟩ := hx
  · exact ⟨j, .inl (projIcc_of_le_left zero_le_one hj)⟩
  · exact ⟨j, .inr (projIcc_of_right_le zero_le_one hj)⟩

theorem mem_openCube_of_ne (p : GenLoop (Fin N) Y y) {x : Fin N → ℝ} (hx : p (clamp N x) ≠ y) :
    x ∈ openCube N := by
  by_contra h
  exact hx (GenLoop.boundary p _ (clamp_mem_boundary h))

/-- The affine map `x ↦ (…, a xᵢ + b, …)` of the `i`-th coordinate. -/
def coordMap (i : Fin N) (a b : ℝ) : C(Fin N → ℝ, Fin N → ℝ) :=
  ⟨fun x => update x i (a * x i + b), by fun_prop⟩

theorem coordMap_apply (i : Fin N) (a b : ℝ) (x : Fin N → ℝ) :
    coordMap i a b x = update x i (a * x i + b) := rfl

theorem coordMap_same (i : Fin N) (a b : ℝ) (x : Fin N → ℝ) :
    coordMap i a b x i = a * x i + b := update_self _ _ _

theorem coordMap_of_ne {i j : Fin N} (h : j ≠ i) (a b : ℝ) (x : Fin N → ℝ) :
    coordMap i a b x j = x j := update_of_ne h _ _

theorem coordMap_coordMap (i : Fin N) (a b a' b' : ℝ) (x : Fin N → ℝ) :
    coordMap i a b (coordMap i a' b' x) = coordMap i (a * a') (a * b' + b) x := by
  rw [coordMap_apply, coordMap_same, coordMap_apply, update_idem, coordMap_apply]
  congr 1
  ring

theorem coordMap_one_zero (i : Fin N) (x : Fin N → ℝ) : coordMap i 1 0 x = x := by
  rw [coordMap_apply, one_mul, add_zero, update_eq_self]

theorem update_clamp (i : Fin N) (a b : ℝ) (x : Fin N → ℝ) :
    update (clamp N x) i (projIcc 0 1 zero_le_one (a * x i + b)) = clamp N (coordMap i a b x) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · rw [update_self]
    exact (congrArg (projIcc 0 1 zero_le_one) (coordMap_same j a b x)).symm
  · rw [update_of_ne h]
    exact (congrArg (projIcc 0 1 zero_le_one) (coordMap_of_ne h a b x)).symm

/-- **Disjoint copies**: `g` consists of the disjoint copies of `c` along the affine maps
`x ↦ (…, αⱼ xᵢ + βⱼ, …)` of the open cube into itself, and is constant outside these copies. -/
structure IsCopies {ι : Type} (i : Fin N) (c g : GenLoop (Fin N) Y y) (α β : ι → ℝ) : Prop where
  pos : ∀ j, 0 < α j
  nonneg : ∀ j, 0 ≤ β j
  add_le : ∀ j, α j + β j ≤ 1
  apply_eq : ∀ j, ∀ x ∈ openCube N, g (clamp N (coordMap i (α j) (β j) x)) = c (clamp N x)
  exists_eq : ∀ x, g (clamp N x) ≠ y → ∃ j, ∃ x' ∈ openCube N, coordMap i (α j) (β j) x' = x
  disjoint : ∀ j k, ∀ x ∈ openCube N, ∀ x' ∈ openCube N,
    coordMap i (α j) (β j) x = coordMap i (α k) (β k) x' → j = k

theorem IsCopies.mem_openCube {ι : Type} {i : Fin N} {c g : GenLoop (Fin N) Y y} {α β : ι → ℝ}
    (h : IsCopies i c g α β) (j : ι) {x : Fin N → ℝ} (hx : x ∈ openCube N) :
    coordMap i (α j) (β j) x ∈ openCube N := by
  intro k
  rcases eq_or_ne k i with rfl | hk
  · rw [coordMap_same]
    have h₁ := mul_pos (h.pos j) (hx k).1
    have h₂ := mul_lt_mul_of_pos_left (hx k).2 (h.pos j)
    exact ⟨by linarith [h.nonneg j], by linarith [h.add_le j]⟩
  · rw [coordMap_of_ne hk]
    exact hx k

theorem isCopies_refl (i : Fin N) (c : GenLoop (Fin N) Y y) :
    IsCopies i c c (fun _ : Unit => 1) fun _ => 0 where
  pos _ := one_pos
  nonneg _ := le_rfl
  add_le _ := by norm_num
  apply_eq _ x _ := by rw [coordMap_one_zero]
  exists_eq x hx := ⟨(), x, mem_openCube_of_ne c hx, coordMap_one_zero i x⟩
  disjoint _ _ _ _ _ _ _ := rfl

/-- Another copy: the loop that is `c` on the half `xᵢ ≤ 1/2` and `g` on the half `xᵢ ≥ 1/2`. -/
theorem IsCopies.transAt {ι : Type} {i : Fin N} {c g : GenLoop (Fin N) Y y} {α β : ι → ℝ}
    (h : IsCopies i c g α β) : IsCopies i c (GenLoop.transAt i c g)
      (fun j : Option ι => j.elim (1 / 2) fun j => 1 / 2 * α j)
      (fun j : Option ι => j.elim 0 fun j => 1 / 2 * β j + 1 / 2) := by
  -- the two halves
  have h₁ (x) (hx : x ∈ openCube N) (hx' : x i ≤ 1 / 2) :
      GenLoop.transAt i c g (clamp N x) = c (clamp N (coordMap i 2 0 x)) := by
    rw [GenLoop.transAt, GenLoop.coe_copy, coe_clamp hx, ite_eq_left hx', ← update_clamp, add_zero]
  have h₂ (x) (hx : x ∈ openCube N) (hx' : 1 / 2 < x i) :
      GenLoop.transAt i c g (clamp N x) = g (clamp N (coordMap i 2 (-1) x)) := by
    rw [GenLoop.transAt, GenLoop.coe_copy, coe_clamp hx, ite_eq_right hx'.not_ge, ← update_clamp,
      ← sub_eq_add_neg]
  have h₃ (j) (x) (hx : x ∈ openCube N) :
      1 / 2 < coordMap i (1 / 2 * α j) (1 / 2 * β j + 1 / 2) x i := by
    rw [coordMap_same]
    have := mul_pos (h.pos j) (hx i).1
    linarith [h.nonneg j]
  have h₄ (x) (hx : x ∈ openCube N) : coordMap i (1 / 2) 0 x i ≤ 1 / 2 := by
    rw [coordMap_same]
    linarith [(hx i).2]
  have hpos (j : Option ι) : 0 < (j.elim (1 / 2) fun j => 1 / 2 * α j : ℝ) := by
    cases j with
    | none => norm_num
    | some j => exact mul_pos one_half_pos (h.pos j)
  have hnonneg (j : Option ι) : 0 ≤ (j.elim 0 fun j => 1 / 2 * β j + 1 / 2 : ℝ) := by
    cases j with
    | none => exact le_rfl
    | some j => exact (by linarith [h.nonneg j] : (0 : ℝ) ≤ 1 / 2 * β j + 1 / 2)
  have hle (j : Option ι) : (j.elim (1 / 2) fun j => 1 / 2 * α j : ℝ) +
      (j.elim 0 fun j => 1 / 2 * β j + 1 / 2 : ℝ) ≤ 1 := by
    cases j with
    | none => norm_num
    | some j => exact (by linarith [h.add_le j] : 1 / 2 * α j + (1 / 2 * β j + 1 / 2) ≤ 1)
  have hmem (j : Option ι) (x) (hx : x ∈ openCube N) :
      coordMap i (j.elim (1 / 2) fun j => 1 / 2 * α j)
        (j.elim 0 fun j => 1 / 2 * β j + 1 / 2) x ∈ openCube N := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · rw [coordMap_same]
      have h₁ := mul_pos (hpos j) (hx k).1
      have h₂ := mul_lt_mul_of_pos_left (hx k).2 (hpos j)
      exact ⟨by linarith [hnonneg j], by linarith [hle j]⟩
    · rw [coordMap_of_ne hk]
      exact hx k
  have hcomp (j) (x) : coordMap i 2 (-1) (coordMap i (1 / 2 * α j) (1 / 2 * β j + 1 / 2) x) =
      coordMap i (α j) (β j) x := by
    rw [coordMap_coordMap]
    congr 2 <;> ring
  refine ⟨hpos, hnonneg, hle, ?_, ?_, ?_⟩
  · rintro (_ | j) x hx
    · refine (h₁ _ (hmem none x hx) (h₄ x hx)).trans ?_
      change c (clamp N (coordMap i 2 0 (coordMap i (1 / 2) 0 x))) = _
      rw [coordMap_coordMap]
      norm_num [coordMap_one_zero]
    · refine (h₂ _ (hmem (some j) x hx) (h₃ j x hx)).trans ?_
      change g (clamp N (coordMap i 2 (-1) (coordMap i (1 / 2 * α j) (1 / 2 * β j + 1 / 2) x))) = _
      rw [hcomp, h.apply_eq j x hx]
  · intro x hx
    have hx' := mem_openCube_of_ne _ hx
    rcases le_or_gt (x i) (1 / 2) with hi | hi
    · rw [h₁ x hx' hi] at hx
      refine ⟨none, _, mem_openCube_of_ne _ hx, ?_⟩
      change coordMap i (1 / 2) 0 (coordMap i 2 0 x) = x
      rw [coordMap_coordMap]
      norm_num [coordMap_one_zero]
    · rw [h₂ x hx' hi] at hx
      obtain ⟨j, x', hx₁, hx₂⟩ := h.exists_eq _ hx
      refine ⟨some j, x', hx₁, ?_⟩
      have h₅ := congrArg (coordMap i (1 / 2) (1 / 2)) hx₂
      rw [coordMap_coordMap, coordMap_coordMap] at h₅
      refine h₅.trans ?_
      norm_num [coordMap_one_zero]
  · rintro (_ | j) (_ | k) x hx x' hx' hxx'
    · rfl
    · exact absurd (h₄ x hx) (not_le.2 ((h₃ k x' hx').trans_eq (congrFun hxx' i).symm))
    · exact absurd (h₄ x' hx') (not_le.2 ((h₃ j x hx).trans_eq (congrFun hxx' i)))
    · refine congrArg some (h.disjoint j k x hx x' hx' ?_)
      rw [← hcomp j, ← hcomp k]
      exact congrArg _ hxx'

/-- The class of a loop of the cube in the homotopy group. -/
def loopClass (c : GenLoop (Fin N) Y y) : HomotopyGroup (Fin N) Y y := Quotient.mk _ c

/-- **Powers by disjoint copies**: for `n ≥ 1` the power `[c]ⁿ` in the homotopy group is represented
by a map that consists of finitely many, but at least one, disjoint copies of `c`. -/
theorem exists_copies [Nonempty (Fin N)] (i : Fin N) (c : GenLoop (Fin N) Y y) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (α β : ι → ℝ) (g : GenLoop (Fin N) Y y),
      loopClass g = loopClass c ^ (n + 1) ∧ IsCopies i c g α β := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, inferInstance, _, _, c, (pow_one _).symm, isCopies_refl i c⟩
  | succ n ih =>
    obtain ⟨ι, _, _, α, β, g, hg, h⟩ := ih
    refine ⟨Option ι, inferInstance, inferInstance, _, _, _, ?_, h.transAt⟩
    rw [pow_succ, ← hg]
    exact HomotopyGroup.mul_spec.symm

end TopComb.FramedManifolds
