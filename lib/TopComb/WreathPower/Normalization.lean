module

public import TopComb.Cohomology.ReducedPower.Multilinear
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

/-!
# The normalization of simplicial modules

For a simplicial module `V` (`ReducedPower.SimplicialModule`) let `Dₘ ⊆ Vₘ` be the span of the
degenerate elements and `Nₘ ⊆ Vₘ` the submodule of the elements whose faces are zero except the
face opposite to the vertex `0`.

* `WreathPower.normalize`: a natural projection `Vₘ → Vₘ` with image `Nₘ` and kernel `Dₘ`, the
  composite of the maps `x ↦ x - sᵢ dᵢ₊₁ x`.
* `WreathPower.sum_face_mem_degenerate`: the alternating sum of the faces of a degenerate element is
  a sum of degenerate elements.
* `WreathPower.bijective_of_bijective_moore`: **a map of simplicial modules that is bijective on the
  submodules `Nₘ` is bijective.** This is a part of the Dold–Kan theorem.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower

/-! ### Cells -/

theorem degen_comp_degen (m : ℕ) {i k : ℕ} (h : i ≤ k) (hk : k ≤ m) :
    (degen m i).comp (degen (m + 1) (k + 1)) = (degen m k).comp (degen (m + 1) i) := by
  refine cell_ext fun x => ?_
  simp only [cell_comp_val, degen_val]
  split_ifs <;> omega

/-- A cell with the same value at the vertices `i` and `i + 1` factors through a codegeneracy. -/
theorem comp_face_comp_degen {l m i : ℕ} (hi : i ≤ l) {μ : Cell (l + 1) m}
    (e : μ ⟨i, by omega⟩ = μ ⟨i + 1, by omega⟩) : (μ.comp (face l i)).comp (degen l i) = μ := by
  refine cell_ext fun x => ?_
  change (μ (face l i (degen l i x))).1 = (μ x).1
  by_cases hx : x.1 = i
  · have e1 : x = ⟨i, by omega⟩ := Fin.ext hx
    have e2 : face l i (degen l i x) = ⟨i + 1, by omega⟩ := Fin.ext (by
      rw [face_val, degen_val]
      dsimp only
      split_ifs <;> omega)
    rw [e2, ← e, e1]
  · have e2 : face l i (degen l i x) = x := Fin.ext (by
      have := x.2
      rw [face_val, degen_val]
      split_ifs <;> omega)
    rw [e2]

/-- A cell that is not injective factors through a codegeneracy. -/
theorem exists_comp_degen {k m : ℕ} {μ : Cell k m} (hμ : ¬ Function.Injective μ) :
    ∃ (l i : ℕ) (hl : k = l + 1), i ≤ l ∧ ∃ ν : Cell l m, μ = hl ▸ ν.comp (degen l i) := by
  have h : ∃ i : ℕ, ∃ hi : i + 1 < k + 1, μ ⟨i, by omega⟩ = μ ⟨i + 1, hi⟩ := by
    by_contra hc
    push Not at hc
    refine hμ (StrictMono.injective (Fin.strictMono_iff_lt_succ.2 ?_))
    cases k with
    | zero => exact fun i => i.elim0
    | succ k =>
      intro i
      exact lt_of_le_of_ne (μ.monotone' (Fin.mk_le_mk.2 (by simp)))
        (hc i.1 (by omega))
  obtain ⟨i, hi, e⟩ := h
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  exact ⟨l, i, rfl, by omega, μ.comp (face l i), (comp_face_comp_degen (by omega) e).symm⟩

theorem degen_not_injective (l i : ℕ) (hi : i ≤ l) : ¬ Function.Injective (degen l i) := by
  intro h
  have := h (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) (Fin.ext (by
    rw [degen_val, degen_val]
    dsimp only
    split_ifs <;> omega))
  exact absurd (congrArg Fin.val this) (by simp)

/-! ### Degenerate elements -/

variable {F : Type} [CommRing F] (V : SimplicialModule F)

/-- **The span of the degenerate elements.** -/
def degenerate : ∀ m, Submodule F (V.obj m)
  | 0 => ⊥
  | m + 1 => Submodule.span F {x | ∃ i ≤ m, ∃ u, V.map (degen m i) u = x}

/-- **The elements whose faces are zero** except the face opposite to the vertex `0`. -/
def moore : ∀ m, Submodule F (V.obj m)
  | 0 => ⊤
  | m + 1 => ⨅ i : Fin (m + 1), LinearMap.ker (V.map (face m (i.1 + 1)))

variable {V}

theorem degen_mem_degenerate {m i : ℕ} (hi : i ≤ m) (u : V.obj m) :
    V.map (degen m i) u ∈ degenerate V (m + 1) :=
  Submodule.subset_span ⟨i, hi, u, rfl⟩

theorem mem_moore_succ {m : ℕ} {x : V.obj (m + 1)} :
    x ∈ moore V (m + 1) ↔ ∀ i ≤ m, V.map (face m (i + 1)) x = 0 := by
  refine (Submodule.mem_iInf _).trans ⟨fun h i hi => LinearMap.mem_ker.1 (h ⟨i, by omega⟩),
    fun h i => LinearMap.mem_ker.2 (h i.1 (by omega))⟩

/-- The value at a cell that is not injective is degenerate. -/
theorem map_mem_degenerate {k m : ℕ} {μ : Cell k m} (hμ : ¬ Function.Injective μ) (x : V.obj m) :
    V.map μ x ∈ degenerate V k := by
  obtain ⟨l, i, rfl, hi, ν, rfl⟩ := exists_comp_degen hμ
  dsimp only
  rw [V.map_comp]
  exact degen_mem_degenerate hi _

theorem map_degen_mem {m : ℕ} {S : Submodule F (V.obj (m + 1))}
    (h : ∀ i ≤ m, ∀ u, V.map (degen m i) u ∈ S) : degenerate V (m + 1) ≤ S := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, hi, u, rfl⟩
  exact h i hi u

/-- **The alternating sum of the faces of a degenerate element** is a sum of degenerate elements. -/
theorem sum_face_mem_degenerate {m : ℕ} {x : V.obj (m + 1)} (hx : x ∈ degenerate V (m + 1)) :
    ∑ j ∈ range (m + 2), (-1 : F) ^ j • V.map (face m j) x ∈ degenerate V m := by
  let D : V.obj (m + 1) →ₗ[F] V.obj m := ∑ j ∈ range (m + 2), (-1 : F) ^ j • V.map (face m j)
  have hD : ∀ x, D x = ∑ j ∈ range (m + 2), (-1 : F) ^ j • V.map (face m j) x := fun x =>
    LinearMap.sum_apply _ _ _
  rw [← hD]
  refine (map_degen_mem (S := (degenerate V m).comap D) fun i hi u => ?_) hx
  rw [Submodule.mem_comap, hD]
  have hi1 : i ∈ range (m + 2) := mem_range.2 (by omega)
  have hi2 : i + 1 ∈ (range (m + 2)).erase i := mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
  rw [← add_sum_erase _ _ hi1, ← add_sum_erase _ _ hi2, ← add_assoc, ← V.map_comp, ← V.map_comp,
    degen_comp_face_self m hi, degen_comp_face_succ m hi, pow_succ, mul_neg_one, neg_smul,
    add_neg_cancel, zero_add]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  rw [mem_erase, mem_erase, mem_range] at hj
  cases m with
  | zero => omega
  | succ m =>
    rw [← V.map_comp]
    rcases Nat.lt_or_ge j i with h | h
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [degen_comp_face_of_lt m (by omega) (by omega), V.map_comp]
      exact degen_mem_degenerate (by omega) _
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [degen_comp_face_of_gt m (by omega) (by omega), V.map_comp]
      exact degen_mem_degenerate (by omega) _

/-! ### The projection -/

variable (V)

/-- The map `x ↦ x - sₖ dₖ₊₁ x`. -/
def clearFace (m k : ℕ) : Module.End F (V.obj (m + 1)) :=
  1 - V.map (degen m k) ∘ₗ V.map (face m (k + 1))

/-- The composite of the maps `clearFace i` for `i < k`, the last one being applied first. -/
def clearFaces (m : ℕ) : ℕ → Module.End F (V.obj (m + 1))
  | 0 => 1
  | k + 1 => clearFaces m k * clearFace V m k

/-- **The projection to the elements with vanishing faces along the degenerate elements.** -/
def normalize : ∀ m, Module.End F (V.obj m)
  | 0 => 1
  | m + 1 => clearFaces V m (m + 1)

variable {V}

theorem clearFace_apply (m k : ℕ) (x : V.obj (m + 1)) :
    clearFace V m k x = x - V.map (degen m k) (V.map (face m (k + 1)) x) := rfl

theorem clearFaces_succ_apply (m k : ℕ) (x : V.obj (m + 1)) :
    clearFaces V m (k + 1) x = clearFaces V m k (clearFace V m k x) := rfl

theorem face_clearFace {m k i : ℕ} (hk : k ≤ i) (hi : i ≤ m) {x : V.obj (m + 1)}
    (hx : ∀ j, k < j → j ≤ m → V.map (face m (j + 1)) x = 0) :
    V.map (face m (i + 1)) (clearFace V m k x) = 0 := by
  rw [clearFace_apply, map_sub, ← V.map_comp]
  rcases hk.eq_or_lt with rfl | h
  · rw [degen_comp_face_succ m hi, V.map_id, sub_self]
  · rw [hx i h hi, zero_sub, neg_eq_zero]
    cases m with
    | zero => omega
    | succ m =>
      rw [degen_comp_face_of_gt m h hi, V.map_comp, ← V.map_comp (face (m + 1) (k + 1)),
        ← Nat.add_sub_cancel i 1, ← face_comp_face m (by omega : k + 1 < i + 1),
        V.map_comp, hx i h hi, map_zero, map_zero]

theorem clearFaces_mem_moore {m : ℕ} : ∀ {k : ℕ} (_ : k ≤ m + 1) {x : V.obj (m + 1)}
    (_ : ∀ j, k ≤ j → j ≤ m → V.map (face m (j + 1)) x = 0),
    clearFaces V m k x ∈ moore V (m + 1)
  | 0, _, _, hx => mem_moore_succ.2 fun i hi => hx i (Nat.zero_le i) hi
  | k + 1, hk, _, hx => clearFaces_mem_moore (k := k) (by omega) fun _ hj hjm =>
      face_clearFace hj hjm fun i hi him => hx i hi him

theorem normalize_mem_moore : ∀ {m : ℕ} (x : V.obj m), normalize V m x ∈ moore V m
  | 0, _ => Submodule.mem_top
  | m + 1, _ => clearFaces_mem_moore le_rfl fun j h h' => by omega

theorem clearFaces_of_mem_moore {m : ℕ} {x : V.obj (m + 1)} (hx : x ∈ moore V (m + 1)) :
    ∀ {k : ℕ} (_ : k ≤ m + 1), clearFaces V m k x = x
  | 0, _ => rfl
  | k + 1, hk => by
    rw [clearFaces_succ_apply, clearFace_apply, mem_moore_succ.1 hx k (by omega), map_zero,
      sub_zero, clearFaces_of_mem_moore hx (by omega)]

theorem normalize_of_mem_moore : ∀ {m : ℕ} {x : V.obj m}, x ∈ moore V m → normalize V m x = x
  | 0, _, _ => rfl
  | _ + 1, _, hx => clearFaces_of_mem_moore hx le_rfl

theorem clearFaces_degen {m : ℕ} : ∀ {k i : ℕ} (_ : i < k) (_ : k ≤ m + 1) (u : V.obj m),
    clearFaces V m k (V.map (degen m i) u) = 0
  | 0, _, h, _, _ => by omega
  | k + 1, i, hi, hk, u => by
    rw [clearFaces_succ_apply, clearFace_apply, ← V.map_comp (degen m i) (face m (k + 1)) u]
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | h
    · rw [degen_comp_face_succ m (by omega), V.map_id, sub_self, map_zero]
    · cases m with
      | zero => omega
      | succ m =>
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [degen_comp_face_of_gt m h (by omega), ← V.map_comp, OrderHom.comp_assoc,
          degen_comp_degen m (by omega) (by omega), ← OrderHom.comp_assoc, V.map_comp, ← map_sub]
        exact clearFaces_degen h (by omega) _

theorem normalize_of_mem_degenerate :
    ∀ {m : ℕ} {x : V.obj m}, x ∈ degenerate V m → normalize V m x = 0
  | 0, x, hx => (Submodule.mem_bot F).1 hx
  | m + 1, x, hx => LinearMap.mem_ker.1 (map_degen_mem
      (S := LinearMap.ker (clearFaces V m (m + 1)))
      (fun _ hi u => LinearMap.mem_ker.2 (clearFaces_degen (by omega) le_rfl u)) hx)

theorem sub_clearFaces_mem {m : ℕ} : ∀ {k : ℕ} (_ : k ≤ m + 1) (x : V.obj (m + 1)),
    x - clearFaces V m k x ∈ degenerate V (m + 1)
  | 0, _, x => by
    change x - x ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  | k + 1, hk, x => by
    rw [clearFaces_succ_apply, ← sub_add_sub_cancel x (clearFace V m k x)]
    refine Submodule.add_mem _ ?_ (sub_clearFaces_mem (by omega) _)
    rw [clearFace_apply, sub_sub_cancel]
    exact degen_mem_degenerate (by omega) _

theorem sub_normalize_mem : ∀ {m : ℕ} (x : V.obj m), x - normalize V m x ∈ degenerate V m
  | 0, x => by
    change x - x ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  | _ + 1, x => sub_clearFaces_mem le_rfl x

/-! ### Naturality -/

variable {W : SimplicialModule F}

theorem hom_clearFaces (φ : SimplicialModule.Hom V W) (m : ℕ) :
    ∀ (k : ℕ) (x : V.obj (m + 1)),
      φ.app (m + 1) (clearFaces V m k x) = clearFaces W m k (φ.app (m + 1) x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [clearFaces_succ_apply, clearFaces_succ_apply, hom_clearFaces φ m k, clearFace_apply,
      clearFace_apply, map_sub, φ.naturality, φ.naturality]

theorem hom_normalize (φ : SimplicialModule.Hom V W) :
    ∀ {m : ℕ} (x : V.obj m), φ.app m (normalize V m x) = normalize W m (φ.app m x)
  | 0, _ => rfl
  | m + 1, x => hom_clearFaces φ m (m + 1) x

theorem hom_mem_moore (φ : SimplicialModule.Hom V W) :
    ∀ {m : ℕ} {x : V.obj m}, x ∈ moore V m → φ.app m x ∈ moore W m
  | 0, _, _ => Submodule.mem_top
  | m + 1, x, hx => mem_moore_succ.2 fun i hi => by
    rw [← φ.naturality, mem_moore_succ.1 hx i hi, map_zero]

/-- **A map of simplicial modules that is bijective on the elements with vanishing faces is
bijective.** -/
theorem bijective_of_bijective_moore (φ : SimplicialModule.Hom V W)
    (h₁ : ∀ m, ∀ x ∈ moore V m, φ.app m x = 0 → x = 0)
    (h₂ : ∀ m, ∀ y ∈ moore W m, ∃ x, φ.app m x = y) (m : ℕ) : Function.Bijective (φ.app m) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    induction m with
    | zero => exact fun x hx => h₁ 0 x Submodule.mem_top hx
    | succ m ih =>
      refine fun x hx => h₁ (m + 1) x (mem_moore_succ.2 fun i hi => ih _ ?_) hx
      rw [φ.naturality, hx, map_zero]
  · induction m with
    | zero => exact fun y => h₂ 0 y Submodule.mem_top
    | succ m ih =>
      intro y
      have h : degenerate W (m + 1) ≤ LinearMap.range (φ.app (m + 1)) := by
        refine map_degen_mem fun i _ u => ?_
        obtain ⟨v, rfl⟩ := ih u
        exact ⟨V.map (degen m i) v, φ.naturality _ _⟩
      obtain ⟨x, hx⟩ := h₂ _ _ (normalize_mem_moore y)
      obtain ⟨x', hx'⟩ := h (sub_normalize_mem y)
      exact ⟨x' + x, by rw [map_add, hx, hx', sub_add_cancel]⟩

end TopComb.WreathPower
