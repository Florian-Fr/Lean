module

public import TopComb.ConfigurationCells.ConvexLink

@[expose] public section

/-!
# Attaching a contractible open set along a link

Let `U` and `W` be open subsets of a space such that `W` is contractible and `U ∩ W` has the mod-2
cohomology groups of the sphere of dimension `c - 1`. Passing from `U` to `U ∪ W` has the same
effect on Betti numbers as attaching a cell of dimension `c`:

* `CellBound X a`: the groups `Hⁱ(X; 𝔽₂)` have dimension at most `a i`, and
  `∑ (-1)ⁱ dim Hⁱ(X; 𝔽₂) = ∑ (-1)ⁱ a i`;
* `CellBound.of_isLink`: if `CellBound U a`, then `CellBound (U ∪ W) (addCell a c)`;
* `eq_zero_of_res`: a condition under which a class on `U ∪ W` that vanishes on `U` and on `W` is
  zero.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)

/-- The groups `Hⁱ(X; 𝔽₂)` have dimension at most `a i`, where `a i = 0` for large `i`, and the
alternating sum of these dimensions is the alternating sum of the numbers `a i`. -/
structure CellBound (X : Type) [TopologicalSpace X] (a : ℕ → ℕ) : Prop where
  finite : ∀ i, Module.Finite F (H X i)
  finrank_le : ∀ i, finrank F (H X i) ≤ a i
  euler : ∃ N, ∀ M, N ≤ M → a M = 0 ∧
    ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * finrank F (H X i) =
      ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * a i

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem CellBound.of_homotopyEquiv {a : ℕ → ℕ} (h : CellBound Y a)
    (e : ContinuousMap.HomotopyEquiv X Y) : CellBound X a := by
  have hf (i : ℕ) : finrank F (H X i) = finrank F (H Y i) :=
    (pullHomotopyEquiv e i).symm.finrank_eq
  refine ⟨fun i ↦ have := h.finite i; Module.Finite.equiv (pullHomotopyEquiv e i),
    fun i ↦ (hf i).trans_le (h.finrank_le i), ?_⟩
  simpa only [hf] using h.euler

theorem CellBound.subsingleton {a : ℕ → ℕ} (h : CellBound X a) {i : ℕ} (hi : a i = 0) :
    Subsingleton (H X i) := by
  have := h.finite i
  exact finrank_zero_iff.mp (Nat.le_zero.mp ((h.finrank_le i).trans_eq hi))

theorem cellBound_of_isEmpty [IsEmpty X] : CellBound X 0 :=
  have h : IsLink 0 X := isLink_zero
  ⟨h.finite, fun i ↦ (h.finrank_eq i).le, 0, fun M _ ↦ ⟨rfl, by simp [h.finrank_eq, linkDim]⟩⟩

/-- The numbers of cells after a cell of dimension `c` is added. -/
def addCell (a : ℕ → ℕ) (c i : ℕ) : ℕ := a i + if i = c then 1 else 0

theorem linkDim_eq (c i : ℕ) : linkDim c i =
    if c = 0 then 0 else (if i = 0 then 1 else 0) + if i + 1 = c then 1 else 0 := by
  cases c <;> simp [linkDim]

/-- The alternating sum of the Betti numbers of a sphere. -/
theorem sum_linkDim {c M : ℕ} (hc : c ≤ M) :
    ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * linkDim c i = if c = 0 then 0 else 1 - (-1) ^ c := by
  cases c with
  | zero => simp [linkDim]
  | succ k =>
    have h0 : 0 < M := by omega
    have h1 : k < M := by omega
    simp only [linkDim, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, h0, h1,
      ite_true, pow_zero, Nat.succ_ne_zero, ite_false, pow_succ]
    ring

/-- The numerical part of the attachment of a cell. -/
theorem numbers_attach {a b h r l : ℕ → ℕ} {c : ℕ} (hl : l = linkDim c) (hrl : ∀ i, r i ≤ l i)
    (hr : c ≠ 0 → 1 ≤ r 0) (h₀ : h 0 + r 0 = b 0 + 1)
    (h₁ : ∀ i, h (i + 1) + r (i + 1) + r i = b (i + 1) + l i) (hba : ∀ i, b i ≤ a i)
    (hE : ∃ N, ∀ M, N ≤ M → a M = 0 ∧ ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * b i =
      ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * a i) :
    (∀ i, h i ≤ addCell a c i) ∧
      ∃ N, ∀ M, N ≤ M → addCell a c M = 0 ∧ ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * h i =
        ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * addCell a c i := by
  subst hl
  constructor
  · intro i
    have hbi := hba i
    have h' : c = 0 ∨ 1 ≤ r 0 := (eq_or_ne c 0).imp_right hr
    rw [addCell]
    rcases i with - | - | i
    · split_ifs <;> omega
    · have h := h₁ 0
      have h₂ := hrl 0
      simp only [linkDim_eq, zero_add, ite_true] at h h₂ hbi ⊢
      split_ifs at h h₂ ⊢ <;> omega
    · have h := h₁ (i + 1)
      simp only [linkDim_eq, Nat.succ_ne_zero, ite_false, zero_add] at h
      split_ifs at h ⊢ <;> omega
  · obtain ⟨N, hN⟩ := hE
    refine ⟨N + c + 2, fun M hM ↦ ⟨?_, ?_⟩⟩
    · simp [addCell, (hN M (by omega)).1, show M ≠ c by omega]
    · have key (M : ℕ) : ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * h i =
          ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * b i + 1 -
            ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * linkDim c i - (-1) ^ M * r M := by
        induction M with
        | zero =>
          simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero, pow_zero]
          have : (h 0 : ℤ) + r 0 = b 0 + 1 := by exact_mod_cast h₀
          linarith
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M + 1),
            Finset.sum_range_succ (fun i ↦ (-1 : ℤ) ^ i * linkDim c i)]
          have : (h (M + 1) : ℤ) + r (M + 1) + r M = b (M + 1) + linkDim c M := by
            exact_mod_cast h₁ M
          rw [pow_succ]
          linear_combination (-(-1 : ℤ) ^ M) * this
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have hr0 : r M = 0 := Nat.le_zero.mp ((hrl M).trans_eq (by
        rw [linkDim_eq]
        split_ifs <;> omega))
      rw [key M, (hN (M + 1) (by omega)).2, sum_linkDim (by omega), hr0]
      have hs : ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * addCell a c i =
          ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * a i + (-1) ^ c := by
        simp only [addCell, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_range, show c < M + 1 by omega, ite_true]
      rw [hs]
      split_ifs with hc
      · subst hc
        simp
      · push_cast
        ring

variable {U W : Set Z}

theorem nonempty_of_finrank_ne_zero {A : Set Z} (h : finrank F (H A 0) ≠ 0) : A.Nonempty := by
  by_contra hA
  have : IsEmpty A := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hA)
  exact h ((isLink_zero (X := A)).finrank_eq 0)

/-- The class with value `1` at every point shows that the restrictions to a nonempty intersection
are not all zero. -/
theorem fromProd_zero_ne_zero (h : (U ∩ W).Nonempty) : fromProd U W 0 ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := exists_value_eq (fun _ : W ↦ (1 : F)) fun _ _ _ ↦ rfl
  obtain ⟨x, hx⟩ := h
  have h1 := congrArg (value (⟨x, hx⟩ : ↥(U ∩ W))) (LinearMap.congr_fun h0 (0, u))
  simp [fromProd, hu] at h1

theorem CellBound.of_isLink {c : ℕ} {a : ℕ → ℕ} (hU : IsOpen U) (hW : IsOpen W)
    [ContractibleSpace W] (hL : IsLink c ↥(U ∩ W)) (h : CellBound U a) :
    CellBound ↥(U ∪ W) (addCell a c) := by
  obtain ⟨δ, h₁, h₂, h₃, h₄⟩ := exists_mayerVietoris hU hW
  have := h.finite
  have := hL.finite
  have := fun i ↦ (finrank_of_contractibleSpace (X := W) i).1
  have hfin (i : ℕ) : Module.Finite F (H ↥(U ∪ W) i) := by
    cases i with
    | zero => exact Module.Finite.of_injective _ h₄
    | succ i =>
      refine Module.finite_def.mpr (Submodule.fg_of_fg_map_of_fg_inf_ker (toProd U W (i + 1))
        (IsNoetherian.noetherian _) ?_)
      rw [top_inf_eq, (h₃ i).linearMap_ker_eq, LinearMap.range_eq_map]
      exact (IsNoetherian.noetherian _).map _
  let r (i : ℕ) := finrank F (LinearMap.range (fromProd U W i))
  have e₁ (i : ℕ) : finrank F (LinearMap.range (toProd U W i)) + r i =
      finrank F (H U i) + if i = 0 then 1 else 0 := by
    rw [← (h₁ i).linearMap_ker_eq, add_comm, LinearMap.finrank_range_add_finrank_ker,
      finrank_prod, (finrank_of_contractibleSpace (X := W) i).2]
  have e₂ (i : ℕ) : r i + finrank F (LinearMap.range (δ i)) = linkDim c i := by
    rw [← hL.finrank_eq, ← LinearMap.finrank_range_add_finrank_ker (δ i),
      (h₂ i).linearMap_ker_eq, add_comm]
  have e₃ (i : ℕ) : finrank F (LinearMap.range (δ i)) +
      finrank F (LinearMap.range (toProd U W (i + 1))) = finrank F (H ↥(U ∪ W) (i + 1)) := by
    rw [← LinearMap.finrank_range_add_finrank_ker (toProd U W (i + 1)),
      (h₃ i).linearMap_ker_eq, add_comm]
  have e₄ : finrank F (LinearMap.range (toProd U W 0)) = finrank F (H ↥(U ∪ W) 0) :=
    LinearMap.finrank_range_of_inj h₄
  have hr : c ≠ 0 → 1 ≤ r 0 := by
    intro hc
    have hne : (U ∩ W).Nonempty := by
      refine nonempty_of_finrank_ne_zero ?_
      rw [hL.finrank_eq, linkDim_eq, ite_eq_right hc, ite_eq_left rfl]
      omega
    exact Submodule.one_le_finrank_iff.mpr (LinearMap.range_eq_bot.not.mpr
      (fromProd_zero_ne_zero hne))
  obtain ⟨hle, heuler⟩ := numbers_attach (h := fun i ↦ finrank F (H ↥(U ∪ W) i)) (r := r)
    (b := fun i ↦ finrank F (H U i)) (c := c) rfl (fun i ↦ (e₂ i) ▸ Nat.le_add_right _ _) hr
    (by have := e₁ 0; simp only [ite_true] at this; omega)
    (fun i ↦ by
      have := e₁ (i + 1)
      rw [ite_eq_right i.succ_ne_zero] at this
      have := e₂ i
      have := e₃ i
      omega) h.finrank_le h.euler
  exact ⟨hfin, hle, heuler⟩

/-- A class of positive degree on `U ∪ W` that vanishes on `U` and on `W` is zero if every class of
degree `i` on `U ∩ W` is a difference of restrictions. -/
theorem eq_zero_of_res {i : ℕ} (hU : IsOpen U) (hW : IsOpen W)
    (hs : Function.Surjective (fromProd U W i)) {x : H ↥(U ∪ W) (i + 1)}
    (h₁ : res Set.subset_union_left (i + 1) x = 0)
    (h₂ : res Set.subset_union_right (i + 1) x = 0) : x = 0 := by
  obtain ⟨δ, -, hδ, h₃, -⟩ := exists_mayerVietoris hU hW
  obtain ⟨y, rfl⟩ := (h₃ i x).mp (Prod.ext h₁ h₂)
  obtain ⟨z, rfl⟩ := hs y
  exact (hδ i).apply_apply_eq_zero z

/-- If `H⁰(U ∩ W; 𝔽₂)` has dimension one, every class of degree zero on `U ∩ W` is a difference of
restrictions. -/
theorem fromProd_zero_surjective (h : finrank F (H ↥(U ∩ W) 0) = 1) :
    Function.Surjective (fromProd U W 0) := by
  have : Module.Finite F (H ↥(U ∩ W) 0) := Module.finite_of_finrank_eq_succ h
  have hr : 1 ≤ finrank F (LinearMap.range (fromProd U W 0)) :=
    Submodule.one_le_finrank_iff.mpr (LinearMap.range_eq_bot.not.mpr
      (fromProd_zero_ne_zero (nonempty_of_finrank_ne_zero (h ▸ one_ne_zero))))
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (h.trans_le hr)))

end TopComb.ConfigurationCells
