module

public import TopComb.ConfigurationCells.LinkClass
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# The coboundary maps of the cells

The vector space with basis the cells of type `l : Fin N → Fin d` and codimension `j` is the space
of functions on `CellIndex d N j`. The map `coboundary d N j` has as coefficients the numbers of
elements of `rayPerms l a` modulo `2`.

* `coboundary_zero`: `coboundary d N 0 = 0`;
* `cellClassMap`: the map from the functions on the cells of codimension `i + 1` to `Hⁱ⁺¹(X_{i+1})`
  given by the classes of the cells, where `X_j` is the union of the charts of codimension at most
  `j`; it is surjective (`cellClassMap_surjective`);
* `linkValues`: the restrictions of a class of `Hⁱ⁺¹(X_{i+1})` to the links of the cells of
  codimension `i + 2`; `linkValues_cellClassMap` and `cellClassMap_linkValues` describe the two
  compositions;
* `coboundary_comp`: the composition of two successive maps `coboundary` is zero.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Postnikov (pull)

variable {d N : ℕ} {a l : Fin N → Fin d} {i j : ℕ}

/-- The cells of codimension `j`. -/
abbrev CellIndex (d N j : ℕ) : Type := {l : Fin N → Fin d // codim l = j}

/-- The map given by the incidence numbers of the cells of codimension `j` and `j + 1`. -/
def coboundary (d N j : ℕ) : (CellIndex d N j → F) →ₗ[F] (CellIndex d N (j + 1) → F) :=
  (Matrix.of fun (a : CellIndex d N (j + 1)) (l : CellIndex d N j) ↦
    ((rayPerms l.1 a.1).card : F)).mulVecLin

theorem coboundary_apply (x : CellIndex d N j → F) (a : CellIndex d N (j + 1)) :
    coboundary d N j x a = ∑ l, ((rayPerms l.1 a.1).card : F) * x l := rfl

/-! ### Codimension zero -/

/-- A cell of codimension one lies in the closure of the cell of codimension zero in an even number
of ways. -/
theorem even_card_rayPerms (hl : codim l = 0) (ha : codim a = 1) : Even (rayPerms l a).card := by
  have hl₀ (k) : (l k).1 = 0 := (Finset.sum_eq_zero_iff.mp hl) k (Finset.mem_univ k)
  obtain ⟨q, hq⟩ : ∃ q, (a q).1 ≠ 0 := by
    by_contra! h
    rw [codim, Finset.sum_eq_zero fun k _ ↦ h k] at ha
    exact zero_ne_one ha
  let τ := Equiv.swap q.castSucc q.succ
  have hne : q.castSucc ≠ q.succ := (Fin.castSucc_lt_succ).ne
  have hmem (σ) (hσ : σ ∈ rayPerms l a) : τ * σ ∈ rayPerms l a := by
    obtain ⟨x, hx, hxσ⟩ := mem_rayPerms.mp hσ
    -- exchange the first coordinates of the points `q` and `q + 1`
    refine mem_rayPerms.mpr ⟨fun i ↦ WithLp.toLp 2 fun m ↦ if m.1 = 0 then x (τ i) m else x i m,
      fun i j k h₁ h₂ h₃ ↦ ?_, fun k ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
    · by_cases hk : (a k).1 = 0
      · have hkq : k.1 ≠ q.1 := fun h ↦ hq (Fin.ext h ▸ hk)
        have hτ (i : Fin (N + 1)) : (τ i).1 = if i.1 = q.1 then q.1 + 1 else
            if i.1 = q.1 + 1 then q.1 else i.1 := by
          simp only [τ, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> rfl
        have := hx (τ i) (τ j) k (by rw [hτ]; split_ifs <;> omega)
          (by rw [hτ]; split_ifs <;> omega) fun k' _ _ ↦ Fin.le_def.mpr (hk ▸ Nat.zero_le _)
        simpa [hk] using this
      · simpa [hk] using hx i j k h₁ h₂ h₃
    · have := Fin.lt_def.mp hm
      rw [hl₀ k] at this
      omega
    · have h (i) : τ (τ i) = i := Equiv.swap_apply_self _ _ _
      have := (hxσ k).2
      simpa [hl₀ k, h] using this
  have h : ∑ _σ ∈ rayPerms l a, (1 : F) = 0 :=
    Finset.sum_involution (fun σ _ ↦ τ * σ) (fun _ _ ↦ by decide) (fun σ _ _ h ↦
      hne (Equiv.swap_eq_refl_iff.mp (mul_eq_right.mp h))) hmem
      fun σ _ ↦ by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [Finset.sum_const, nsmul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

theorem coboundary_zero (d N : ℕ) : coboundary d N 0 = 0 := by
  ext x a
  simp only [LinearMap.coe_comp, Function.comp_apply, coboundary_apply, LinearMap.zero_apply,
    Pi.zero_apply]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [ZMod.natCast_eq_zero_iff_even.mpr (even_card_rayPerms l.2 a.2), zero_mul]

/-! ### The classes of the cells -/

/-- The group of degree `i + 1` of the link of a cell of codimension `i + 2` has dimension one. -/
def linkCoord (h : codim a = i + 2) : H ↥(chartSet a \ cellSet a) (i + 1) ≃ₗ[F] F :=
  have h₁ : finrank F (H ↥(chartSet a \ cellSet a) (i + 1)) = 1 := by
    rw [(isLink_chartSet a).finrank_eq, h]
    simp [linkDim]
  have := Module.finite_of_finrank_eq_succ h₁
  LinearEquiv.ofFinrankEq _ _ (h₁.trans (finrank_self F).symm)

/-- The restrictions of a class to the links of the cells of codimension `i + 2`. -/
def linkValues (d N i : ℕ) :
    H (chartUnion (upTo d N (i + 1))) (i + 1) →ₗ[F] (CellIndex d N (i + 2) → F) :=
  LinearMap.pi fun a ↦ (linkCoord a.2).toLinearMap ∘ₗ res (link_subset_chartUnion a.2) (i + 1)

theorem linkValues_apply (x : H (chartUnion (upTo d N (i + 1))) (i + 1))
    (a : CellIndex d N (i + 2)) :
    linkValues d N i x a = linkCoord a.2 (res (link_subset_chartUnion a.2) (i + 1) x) := rfl

theorem linkValues_eq_zero_iff {x : H (chartUnion (upTo d N (i + 1))) (i + 1)} :
    linkValues d N i x = 0 ↔ ∀ a : CellIndex d N (i + 2),
      res (link_subset_chartUnion a.2) (i + 1) x = 0 :=
  funext_iff.trans (forall_congr' fun a ↦ (linkCoord a.2).map_eq_zero_iff)

/-- The class of degree `i` of the link of a cell of codimension `i + 1` in `exists_linkClass`. -/
def linkClass (l : CellIndex d N (i + 1)) : H ↥(chartSet l.1 \ cellSet l.1) i :=
  (exists_linkClass l.2 rfl).choose

theorem not_isConstant_linkClass (l : CellIndex d N (i + 1)) : ¬ IsConstant (linkClass l) :=
  (exists_linkClass l.2 rfl).choose_spec.1

/-- The classes of the cells of codimension `i + 1`. -/
def cellClassMap (d N i : ℕ) :
    (CellIndex d N (i + 1) → F) →ₗ[F] H (chartUnion (upTo d N (i + 1))) (i + 1) :=
  Fintype.linearCombination F fun l ↦ cellDelta l.2 i (linkClass l)

theorem cellClassMap_apply (x : CellIndex d N (i + 1) → F) :
    cellClassMap d N i x = ∑ l, x l • cellDelta l.2 i (linkClass l) := rfl

theorem cellDelta_eq_zero_of_isConstant (h : codim l = j) {x : H ↥(chartSet l \ cellSet l) i}
    (hx : IsConstant x) : cellDelta h i x = 0 :=
  delta_eq_zero_of_isConstant _ _ _ _ hx

/-- The classes of the cells of codimension `i + 1` generate `Hⁱ⁺¹(X_{i+1}; 𝔽₂)`. -/
theorem cellClassMap_surjective (d N i : ℕ) : Function.Surjective (cellClassMap d N i) := by
  classical
  refine LinearMap.range_eq_top.mp (top_le_iff.mp ?_)
  rw [← iSup_range_cellDelta d N i]
  refine iSup_le fun l ↦ ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := exists_isConstant_sub_smul l.2 (not_isConstant_linkClass l) x
  have h := cellDelta_eq_zero_of_isConstant l.2 hc
  rw [map_sub, sub_eq_zero, map_smul] at h
  refine ⟨Pi.single l c, ?_⟩
  rw [h, cellClassMap, Fintype.linearCombination_apply_single]

/-- The restrictions of the classes of the cells to the next links are given by the incidence
numbers. -/
theorem linkValues_cellClassMap (d N i : ℕ) :
    linkValues d N i ∘ₗ cellClassMap d N i = coboundary d N (i + 1) := by
  refine LinearMap.ext fun x ↦ funext fun a ↦ ?_
  have h (l : CellIndex d N (i + 1)) : linkCoord a.2 (res (link_subset_chartUnion a.2) (i + 1)
      (cellDelta l.2 i (linkClass l))) = ((rayPerms l.1 a.1).card : F) := by
    have h₁ := (exists_linkClass (N := N) l.2 rfl).choose_spec.2 a.1 a.2
    by_cases ho : Odd (rayPerms l.1 a.1).card
    · rw [ZMod.natCast_eq_one_iff_odd.mpr ho]
      exact Fin.eq_one_of_ne_zero _ ((linkCoord a.2).map_ne_zero_iff.mpr (h₁.mpr ho))
    · rw [ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp ho)]
      exact (linkCoord a.2).map_eq_zero_iff.mpr (not_not.mp (mt h₁.mp ho))
  rw [LinearMap.comp_apply, linkValues_apply, cellClassMap_apply, map_sum, map_sum,
    coboundary_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, map_smul, h, smul_eq_mul, mul_comm]

/-- The class with the coefficients given by the restrictions of a class to the next links is
zero. -/
theorem cellClassMap_linkValues (x : H (chartUnion (upTo d N (i + 1))) (i + 1)) :
    cellClassMap d N (i + 1) (linkValues d N i x) = 0 := by
  rw [cellClassMap_apply, ← sum_cellDelta_res x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h₁ : linkCoord a.2 (linkClass a) = 1 :=
    Fin.eq_one_of_ne_zero _ ((linkCoord a.2).map_ne_zero_iff.mpr fun h ↦
      not_isConstant_linkClass a (h ▸ ⟨0, map_zero _⟩))
  rw [← map_smul]
  refine congrArg _ ((linkCoord a.2).injective ?_)
  rw [map_smul, h₁, smul_eq_mul, mul_one, linkValues_apply]

/-- The composition of two successive coboundary maps is zero. -/
theorem coboundary_comp (d N j : ℕ) : coboundary d N (j + 1) ∘ₗ coboundary d N j = 0 := by
  cases j with
  | zero => rw [coboundary_zero, LinearMap.comp_zero]
  | succ i =>
    refine LinearMap.ext fun x ↦ ?_
    rw [← linkValues_cellClassMap, ← linkValues_cellClassMap]
    simp only [LinearMap.comp_apply, cellClassMap_linkValues, map_zero, LinearMap.zero_apply]

/-- The rank of `linkValues` is the rank of the coboundary map. -/
theorem range_linkValues (d N i : ℕ) :
    LinearMap.range (linkValues d N i) = LinearMap.range (coboundary d N (i + 1)) := by
  rw [← linkValues_cellClassMap, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (cellClassMap_surjective d N i))]

end TopComb.ConfigurationCells
