module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.ViaEmbedding

public section

/-! # Cubic generators and even relabelling of simplex vertices -/

open Equiv Equiv.Perm

namespace MetricReconstruction

/-- The embedding of the remaining vertices after vertices `0` and `1`. -/
@[expose]
def simplexCubicVertex {n : ℕ} (i : Fin n) : Fin (n + 2) :=
  ⟨2 + i.val, by omega⟩

@[simp] theorem simplexCubicVertex_val {n : ℕ} (i : Fin n) :
    (simplexCubicVertex i).val = 2 + i.val := rfl

theorem simplexCubicVertex_ne_zero {n : ℕ} (i : Fin n) : simplexCubicVertex i ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  simp only [simplexCubicVertex_val, Fin.val_zero] at hval
  omega

theorem simplexCubicVertex_ne_one {n : ℕ} (i : Fin n) : simplexCubicVertex i ≠ 1 := by
  intro h
  have hval := congrArg Fin.val h
  simp only [simplexCubicVertex_val, Fin.val_one] at hval
  omega

theorem simplexCubicVertex_injective (n : ℕ) :
    Function.Injective (simplexCubicVertex (n := n)) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

/-- An even relabelling fixing the first two vertices can carry any ordered
pair of distinct remaining vertices to any other such pair. -/
theorem exists_even_relabelling_pair_fixing_zero_one_general {n : ℕ} (hn : 6 ≤ n)
    (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : alternatingGroup (Fin (n + 2)), σ.val 0 = 0 ∧ σ.val 1 = 1 ∧
      σ.val (simplexCubicVertex i) = simplexCubicVertex k ∧
      σ.val (simplexCubicVertex j) = simplexCubicVertex l := by
  classical
  let : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n)
      (Nat.card (Fin n) - 2) := alternatingGroup.isMultiplyPretransitive _
  have hpre : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card (Fin n) - 2)
      (by simpa using (show 2 ≤ n - 2 by omega)) (Nat.sub_le _ _)
  obtain ⟨σ, hσi, hσj⟩ := (MulAction.is_two_pretransitive_iff.mp hpre) hij hkl
  let e : Fin n ↪ Fin (n + 2) := ⟨simplexCubicVertex, simplexCubicVertex_injective n⟩
  have he (x : Fin (n + 2)) (hx : x.val < 2) : x ∉ Set.range e := by
    rintro ⟨y, rfl⟩
    change 2 + y.val < 2 at hx
    omega
  have hsign : sign (σ.val.viaEmbedding e) = 1 := by
    unfold Equiv.Perm.viaEmbedding
    rw [sign_extendDomain]
    exact σ.property
  exact ⟨⟨σ.val.viaEmbedding e, hsign⟩,
    Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (he 0 (by simp)),
    Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (he 1 (by simp)),
    (Equiv.Perm.viaEmbedding_apply _ _ _).trans (congrArg e hσi),
    (Equiv.Perm.viaEmbedding_apply _ _ _).trans (congrArg e hσj)⟩

/-- The three-cycle `(0 1 i)` formed from the transpositions based at zero. -/
@[expose]
def simplexCubicGenerator {n : ℕ} (i : Fin n) : alternatingGroup (Fin (n + 2)) :=
  ⟨swap 0 (simplexCubicVertex i) * swap 0 1, by
    rw [mem_alternatingGroup, map_mul, sign_swap (simplexCubicVertex_ne_zero i).symm,
      sign_swap Fin.zero_ne_one]
    decide⟩

/-- The cubic generator as a product of two transpositions. -/
theorem simplexCubicGenerator_val {n : ℕ} (i : Fin n) :
    (simplexCubicGenerator i).val = swap 0 (simplexCubicVertex i) * swap 0 1 := rfl

/-- The cubic generators have order dividing three. -/
theorem simplexCubicGenerator_cube {n : ℕ} (i : Fin n) : simplexCubicGenerator i ^ 3 = 1 := by
  apply Subtype.ext
  change (swap 0 (simplexCubicVertex i) * swap 0 1) ^ 3 = 1
  have h := isThreeCycle_swap_mul_swap_same (simplexCubicVertex_ne_zero i).symm
    Fin.zero_ne_one (simplexCubicVertex_ne_one i)
  rw [← h.orderOf, pow_orderOf_eq_one]

/-- The product of two cubic generators is the indicated pair of transpositions. -/
theorem simplexCubicGenerator_pair_val {n : ℕ} (i j : Fin n) :
    (simplexCubicGenerator i * simplexCubicGenerator j).val =
      swap 0 (simplexCubicVertex i) * swap 1 (simplexCubicVertex j) := by
  change (swap 0 (simplexCubicVertex i) * swap 0 1) *
      (swap 0 (simplexCubicVertex j) * swap 0 1) = _
  rw [mul_assoc, ← mul_assoc (swap (0 : Fin (n + 2)) 1), mul_swap_eq_swap_mul
    (swap (0 : Fin (n + 2)) 1), swap_apply_left,
    swap_apply_of_ne_of_ne (simplexCubicVertex_ne_zero j) (simplexCubicVertex_ne_one j),
    mul_assoc, swap_mul_self, mul_one]

/-- The product of distinct cubic generators is an involution. -/
theorem simplexCubicGenerator_pair_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (simplexCubicGenerator i * simplexCubicGenerator j) ^ 2 = 1 := by
  have h0i := (simplexCubicVertex_ne_zero i).symm
  have h0j := (simplexCubicVertex_ne_zero j).symm
  have h1j := (simplexCubicVertex_ne_one j).symm
  have hv := (simplexCubicVertex_injective n).ne hij
  have hd : [0, simplexCubicVertex i, 1, simplexCubicVertex j].Nodup := by
    simp [h0i, h0j, h1j, hv, simplexCubicVertex_ne_one]
  apply Subtype.ext
  change (simplexCubicGenerator i * simplexCubicGenerator j).val ^ 2 = 1
  rw [simplexCubicGenerator_pair_val, (disjoint_swap_swap hd).commute.mul_pow]
  simp only [pow_two, swap_mul_self, one_mul]

/-- A relabelling fixing vertices zero and one conjugates the cubic
generator according to its action on the remaining vertex. -/
theorem simplexCubicGenerator_conj {n : ℕ} {σ : alternatingGroup (Fin (n + 2))} {i k : Fin n}
    (h0 : σ.val 0 = 0) (h1 : σ.val 1 = 1)
    (hi : σ.val (simplexCubicVertex i) = simplexCubicVertex k) :
    MulAut.conj σ (simplexCubicGenerator i) = simplexCubicGenerator k := by
  apply Subtype.ext
  change σ.val * (swap 0 (simplexCubicVertex i) * swap 0 1) * σ.val⁻¹ = _
  have hfirst : σ.val * swap 0 (simplexCubicVertex i) = swap 0 (simplexCubicVertex k) * σ.val := by
    rw [mul_swap_eq_swap_mul, h0, hi]
  have hsecond : σ.val * swap 0 1 = swap 0 1 * σ.val := by
    rw [mul_swap_eq_swap_mul, h0, h1]
  rw [← mul_assoc σ.val, hfirst, mul_assoc (swap 0 (simplexCubicVertex k)) σ.val, hsecond]
  simp only [simplexCubicGenerator_val, mul_assoc, mul_inv_cancel, mul_one]

/-- Any ordered pair of distinct cubic generators is simultaneously conjugate
to any other ordered pair of distinct cubic generators. -/
theorem exists_simplexCubicGenerator_pair_conj {n : ℕ} (hn : 6 ≤ n)
    (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : alternatingGroup (Fin (n + 2)),
      MulAut.conj σ (simplexCubicGenerator i) = simplexCubicGenerator k ∧
      MulAut.conj σ (simplexCubicGenerator j) = simplexCubicGenerator l := by
  obtain ⟨σ, h0, h1, hi, hj⟩ :=
    exists_even_relabelling_pair_fixing_zero_one_general hn i j k l hij hkl
  exact ⟨σ, simplexCubicGenerator_conj h0 h1 hi, simplexCubicGenerator_conj h0 h1 hj⟩

/-- The cubic generators through vertices `0` and `1` generate the alternating group. -/
theorem closure_range_simplexCubicGenerator (n : ℕ) :
    Subgroup.closure (Set.range (simplexCubicGenerator (n := n))) = ⊤ := by
  let A := alternatingGroup (Fin (n + 2))
  let H := Subgroup.closure (Set.range (simplexCubicGenerator (n := n)))
  let P := H.map A.subtype
  let star (x : Fin (n + 2)) := swap 0 x
  have hstar (x : Fin (n + 2)) (hx : x ≠ 0) : star x * star 1 ∈ P := by
    by_cases h : x = 1
    · subst x
      rw [show star 1 * star 1 = 1 from swap_mul_self _ _]
      exact P.one_mem
    have hx0 : x.val ≠ 0 := fun he => hx (Fin.ext he)
    have hx1 : x.val ≠ 1 := fun he => h (Fin.ext he)
    let i : Fin n := ⟨x.val - 2, by omega⟩
    have hi : simplexCubicVertex i = x := by
      apply Fin.ext
      change 2 + (x.val - 2) = x.val
      omega
    exact ⟨simplexCubicGenerator i, Subgroup.subset_closure (Set.mem_range_self i),
      show swap 0 (simplexCubicVertex i) * swap 0 1 = swap 0 x * swap 0 1 by rw [hi]⟩
  have hpair (x y : Fin (n + 2)) (hx : x ≠ 0) (hy : y ≠ 0) : star x * star y ∈ P := by
    have h := P.mul_mem (hstar x hx) (P.inv_mem (hstar y hy))
    simpa only [star, mul_inv_rev, swap_inv, mul_assoc, swap_mul_self_mul] using h
  have hswap (x y : Fin (n + 2)) (hxy : x ≠ y) : swap x y * star 1 ∈ P := by
    by_cases hx : x = 0
    · subst x
      exact hstar y hxy.symm
    by_cases hy : y = 0
    · subst y
      rw [swap_comm x 0]
      exact hstar x hxy
    have hc : star x * star y = swap x y * star x := by
      change swap 0 x * swap 0 y = _
      rw [mul_swap_eq_swap_mul, swap_apply_left,
        swap_apply_of_ne_of_ne hy (Ne.symm hxy)]
    have h := P.mul_mem (hpair x y hx hy) (hstar x hx)
    rw [hc, mul_assoc] at h
    simpa only [star, swap_mul_self_mul] using h
  have htwo (w x y z : Fin (n + 2)) (hwx : w ≠ x) (hyz : y ≠ z) :
      swap w x * swap y z ∈ P := by
    have h := P.mul_mem (hswap w x hwx) (P.inv_mem (hswap y z hyz))
    simpa only [star, mul_inv_rev, swap_inv, mul_assoc, swap_mul_self_mul] using h
  change H = ⊤
  apply top_unique
  rw [← alternatingGroup.closure_isThreeCycles_eq_top]
  rw [Subgroup.closure_le]
  intro g hg
  change g.val.IsThreeCycle at hg
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hg.card_support]; decide)
  have hword := hg.eq_swap_mul_swap_iff_mem_support.mpr hx
  have hnodup := hg.nodup_iff_mem_support.mpr hx
  have hgP : g.val ∈ P := by
    rw [hword]
    exact htwo _ _ _ _ (by grind) (by grind)
  obtain ⟨g', hg', heq⟩ := hgP
  exact (Subtype.ext heq : g' = g) ▸ hg'

end MetricReconstruction
