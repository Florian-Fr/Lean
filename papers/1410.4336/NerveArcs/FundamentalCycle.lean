module

public import NerveArcs.CyclicBoundary
public import TopComb.Simplicial.OrientedChains

/-!
# The fundamental cycle of the boundary of an even cyclic polytope

The facets of `∂C_{2d}(n)` are the even block sets `s ∪ (s + 1)`, where `s ⊆ ℤ/n` has `d`
elements, no two of them consecutive. With the oriented edges `E_j = [j, j + 1]` (`j ∈ ℤ/n`), the
chain `z = ∑_s E_{s₁} * ⋯ * E_{s_d}` is the elementary symmetric polynomial `e_d(E_0, …, E_{n-1})`
in the commuting products `E_j * c = j * ((j + 1) * c)` (`edgeMul`, `blockChain`); products of
two adjacent edges vanish since they repeat a vertex. As `∂(v * c) = c - v * ∂c`, the boundary of
`e_m(E_0, …, E_{j-1})` is `([j] - [0]) * e_{m-1}(E_0, …, E_{j-1})` (`bd_blockChain`), which is
`0` for `j = n` (`bd_blockChain_self`).

* `NerveArcs.fundCycle n d`: the cycle `e_d(E_0, …, E_{n-1})`.
* `NerveArcs.fundCycle_apply_of_isEvenBlockSet`, `NerveArcs.fundCycle_apply_of_not`: for
  `2d < n` its coefficient is `±1` on every facet of `∂C_{2d}(n)` and `0` elsewhere, so it is a
  fundamental cycle of the embedded sphere.
* `NerveArcs.blockSet_injective`: an even block set with fewer than `n` vertices determines its
  blocks.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.Polytope Fin.NatCast Fin.CommRing

namespace NerveArcs

variable {n : ℕ} [NeZero n]

/-! ### Block sets -/

/-- The union `s ∪ (s + 1)` of the blocks `{i, i + 1}`, `i ∈ s`. -/
def blockSet (s : Finset (Fin n)) : Finset (Fin n) := s ∪ s.image (· + 1)

/-- No two elements of `s` are cyclically consecutive. -/
def IsStartSet (s : Finset (Fin n)) : Prop := ∀ i ∈ s, i + 1 ∉ s

theorem mem_blockSet {s : Finset (Fin n)} {x : Fin n} : x ∈ blockSet s ↔ x ∈ s ∨ x - 1 ∈ s := by
  simp only [blockSet, mem_union, mem_image]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · right; simpa using hy
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨x - 1, h, by ring⟩

theorem blockSet_insert (s : Finset (Fin n)) (j : Fin n) :
    blockSet (insert j s) = insert j (insert (j + 1) (blockSet s)) := by
  ext x
  simp only [blockSet, mem_union, mem_insert, mem_image]
  constructor
  · rintro ((h | h) | ⟨y, (rfl | hy), rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))
  · rintro (h | h | h | ⟨y, hy, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨j, Or.inl rfl, h.symm⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨y, Or.inr hy, rfl⟩

/-- **The blocks of an even block set.** If `s ∪ (s + 1) = s' ∪ (s' + 1)` for sets `s, s'` without
consecutive elements and this set is not all of `ℤ/n`, then `s = s'`. If `x ∈ s ∖ s'`, then
`x - 1 ∈ s'`, `x - 2 ∈ s ∖ s'`, and so on: every vertex would lie in the union. -/
theorem blockSet_injective {s s' : Finset (Fin n)} (hs : IsStartSet s) (hs' : IsStartSet s')
    (h : blockSet s = blockSet s') (hne : blockSet s ≠ univ) : s = s' := by
  have key : ∀ {a b : Finset (Fin n)}, IsStartSet a → IsStartSet b → blockSet a = blockSet b →
      blockSet a ≠ univ → a ⊆ b := by
    intro a b ha hb hab hne x hx
    by_contra hxb
    have step : ∀ t : ℕ, x - ((2 * t : ℕ) : Fin n) ∈ a ∧ x - ((2 * t : ℕ) : Fin n) ∉ b ∧
        x - ((2 * t : ℕ) : Fin n) - 1 ∈ b := by
      intro t
      induction t with
      | zero =>
        simp only [mul_zero, Nat.cast_zero, sub_zero]
        refine ⟨hx, hxb, ?_⟩
        have : x ∈ blockSet b := hab ▸ mem_blockSet.2 (Or.inl hx)
        rcases mem_blockSet.1 this with h | h
        · exact absurd h hxb
        · exact h
      | succ t ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        set y := x - ((2 * t : ℕ) : Fin n)
        have hy : x - ((2 * (t + 1) : ℕ) : Fin n) = y - 1 - 1 := by
          simp only [y]; push_cast; ring
        rw [hy]
        have hya : y - 1 ∈ blockSet a := hab ▸ mem_blockSet.2 (Or.inl h3)
        have hy1 : y - 1 ∉ a := fun h => ha _ h (by simpa using h1)
        have h4 : y - 1 - 1 ∈ a := by
          rcases mem_blockSet.1 hya with h | h
          · exact absurd h hy1
          · exact h
        have h5 : y - 1 - 1 ∉ b := fun h => hb _ h (by simpa using h3)
        refine ⟨h4, h5, ?_⟩
        have : y - 1 - 1 ∈ blockSet b := hab ▸ mem_blockSet.2 (Or.inl h4)
        rcases mem_blockSet.1 this with h | h
        · exact absurd h h5
        · exact h
    apply hne
    rw [eq_univ_iff_forall]
    intro z
    set j := (x - z).val
    have hz : z = x - (j : Fin n) := by simp [j]
    rcases Nat.even_or_odd' j with ⟨t, ht | ht⟩
    · rw [hz, ht]
      exact mem_blockSet.2 (Or.inl (step t).1)
    · have : z = x - ((2 * t : ℕ) : Fin n) - 1 := by rw [hz, ht]; push_cast; ring
      rw [this, hab]
      exact mem_blockSet.2 (Or.inl (step t).2.2)
  exact Subset.antisymm (key hs hs' h hne) (key hs' hs h.symm (h ▸ hne))

theorem card_blockSet {s : Finset (Fin n)} (hs : IsStartSet s) :
    (blockSet s).card = 2 * s.card := by
  have hdisj : Disjoint s (s.image (· + 1)) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv'
    exact hs u hu hv
  rw [blockSet, card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective 1)]
  ring

theorem isEvenBlockSet_iff {d : ℕ} {σ : Finset (Fin n)} :
    IsEvenBlockSet d σ ↔ ∃ s, s.card = d ∧ IsStartSet s ∧ σ = blockSet s := Iff.rfl

/-! ### The chains `e_m(E_0, …, E_{j-1})` -/

/-- Multiplication by the oriented edge `E_j = [j, j + 1]`: `c ↦ j * ((j + 1) * c)`. -/
def edgeMul (n : ℕ) [NeZero n] (j : ℕ) : (Finset (Fin n) →₀ ℤ) →ₗ[ℤ] (Finset (Fin n) →₀ ℤ) :=
  cone ℤ (j : Fin n) ∘ₗ cone ℤ ((j + 1 : ℕ) : Fin n)

/-- `blockChain n j m = e_m(E_0, …, E_{j-1})`, by `e_0 = [∅]` and
`e_{m+1}(E_0, …, E_j) = e_{m+1}(E_0, …, E_{j-1}) + E_j * e_m(E_0, …, E_{j-1})`. -/
def blockChain (n : ℕ) [NeZero n] : ℕ → ℕ → (Finset (Fin n) →₀ ℤ)
  | _, 0 => single ∅ 1
  | 0, _ + 1 => 0
  | j + 1, m + 1 => blockChain n j (m + 1) + edgeMul n j (blockChain n j m)

theorem blockChain_zero_right (j : ℕ) : blockChain n j 0 = single ∅ 1 := by
  cases j <;> rfl

theorem blockChain_zero_succ (m : ℕ) : blockChain n 0 (m + 1) = 0 := rfl

theorem blockChain_succ_succ (j m : ℕ) :
    blockChain n (j + 1) (m + 1) = blockChain n j (m + 1) + edgeMul n j (blockChain n j m) :=
  rfl

theorem bd_blockChain_zero (j : ℕ) : bd ℤ (blockChain n j 0) = 0 := by
  rw [blockChain_zero_right, bd_single_one, bdFace, sum_empty]

/-- `∂ e_{m+1}(E_0, …, E_{j-1}) = ([j] - [0]) * e_m(E_0, …, E_{j-1})`. -/
theorem bd_blockChain (j m : ℕ) :
    bd ℤ (blockChain n j (m + 1)) =
      cone ℤ (j : Fin n) (blockChain n j m) - cone ℤ 0 (blockChain n j m) := by
  induction j generalizing m with
  | zero => rw [blockChain_zero_succ, map_zero, Nat.cast_zero, sub_self]
  | succ j ih =>
    rw [blockChain_succ_succ, map_add, ih m, edgeMul, LinearMap.comp_apply, bd_cone_eq,
      bd_cone_eq]
    set Y := blockChain n j m
    set a : Fin n := (j : Fin n)
    set b : Fin n := ((j + 1 : ℕ) : Fin n)
    cases m with
    | zero =>
      have hY : bd ℤ Y = 0 := bd_blockChain_zero j
      rw [hY, map_zero, sub_zero, show blockChain n (j + 1) 0 = Y by
        simp only [Y, blockChain_zero_right]]
      abel
    | succ m =>
      set W := blockChain n j m
      have hY : bd ℤ Y = cone ℤ a W - cone ℤ 0 W := ih m
      rw [hY, show blockChain n (j + 1) (m + 1) = Y + cone ℤ a (cone ℤ b W) from
        blockChain_succ_succ j m]
      have h1 : cone ℤ a (cone ℤ b (cone ℤ a W)) = 0 := by
        rw [cone_cone ℤ b a, map_neg, cone_cone_self]
        simp
      have h2 : cone ℤ b (cone ℤ a (cone ℤ b W)) = 0 := by
        rw [cone_cone ℤ b a, cone_cone_self]
        simp
      have h3 : cone ℤ a (cone ℤ b (cone ℤ 0 W)) = cone ℤ 0 (cone ℤ a (cone ℤ b W)) := by
        rw [cone_cone ℤ b 0, map_neg, cone_cone ℤ a 0, neg_neg]
      simp only [map_sub, map_add, h1, h2, h3]
      abel

/-- `e_m(E_0, …, E_{n-1})` is a cycle. -/
theorem bd_blockChain_self (m : ℕ) : bd ℤ (blockChain n n m) = 0 := by
  cases m with
  | zero => exact bd_blockChain_zero n
  | succ m => rw [bd_blockChain, Fin.natCast_self, sub_self]

/-! ### Coefficients -/

/-- The vertices `0, …, j - 1` of `ℤ/n`. -/
abbrev initVerts (n : ℕ) [NeZero n] (j : ℕ) : Finset (Fin n) :=
  (range j).image (fun i : ℕ => (i : Fin n))

theorem natCast_notMem_initVerts {j : ℕ} (hj : j < n) : (j : Fin n) ∉ initVerts n j := by
  simp only [mem_image, mem_range, not_exists, not_and]
  intro i hi h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj] at this
  omega

theorem initVerts_succ (j : ℕ) : initVerts n (j + 1) = insert (j : Fin n) (initVerts n j) := by
  rw [initVerts, range_add_one, image_insert]

/-- Every face in the support of `e_m(E_0, …, E_{j-1})`, `j ≤ n`, is a block set `s ∪ (s + 1)` with
`m` starts `s ⊆ {0, …, j - 1}`, no two consecutive. -/
theorem exists_of_blockChain_apply_ne_zero {j m : ℕ} (hj : j ≤ n) {t : Finset (Fin n)}
    (ht : blockChain n j m t ≠ 0) :
    ∃ s ⊆ initVerts n j, s.card = m ∧ IsStartSet s ∧ t = blockSet s := by
  induction j generalizing m t with
  | zero =>
    cases m with
    | zero =>
      rw [blockChain_zero_right] at ht
      have : t = ∅ := by by_contra h; exact ht (single_eq_of_ne' (Ne.symm h))
      exact ⟨∅, empty_subset _, rfl, fun _ h => absurd h (notMem_empty _), by simp [this, blockSet]⟩
    | succ m => exact absurd (by rw [blockChain_zero_succ]; rfl) ht
  | succ j ih =>
    cases m with
    | zero =>
      rw [blockChain_zero_right] at ht
      have : t = ∅ := by by_contra h; exact ht (single_eq_of_ne' (Ne.symm h))
      exact ⟨∅, empty_subset _, rfl, fun _ h => absurd h (notMem_empty _), by simp [this, blockSet]⟩
    | succ m =>
      rw [blockChain_succ_succ, Finsupp.add_apply] at ht
      by_cases h1 : blockChain n j (m + 1) t = 0
      · rw [h1, zero_add, edgeMul, LinearMap.comp_apply] at ht
        obtain ⟨t₁, ht₁, hj₁, rfl⟩ := exists_of_cone_apply_ne_zero ℤ ht
        obtain ⟨t₂, ht₂, hj₂, rfl⟩ := exists_of_cone_apply_ne_zero ℤ ht₁
        obtain ⟨s, hsub, hcard, hst, rfl⟩ := ih (by omega) ht₂
        have hjs : (j : Fin n) ∉ s := fun h => natCast_notMem_initVerts (by omega) (hsub h)
        refine ⟨insert (j : Fin n) s, ?_, by rw [card_insert_of_notMem hjs, hcard], ?_, ?_⟩
        · rw [initVerts_succ]; exact insert_subset_insert _ hsub
        · intro i hi
          have hjb : ((j + 1 : ℕ) : Fin n) ∉ blockSet s := hj₂
          have hj1 : (j : Fin n) + 1 = ((j + 1 : ℕ) : Fin n) := by push_cast; rfl
          rcases mem_insert.1 hi with rfl | hi
          · rw [mem_insert, not_or, hj1]
            refine ⟨fun h => hj₁ (mem_insert.2 (Or.inl h.symm)), fun h => hjb ?_⟩
            exact mem_union_left _ h
          · rw [mem_insert, not_or]
            refine ⟨fun h => hj₁ (mem_insert.2 (Or.inr ?_)), hst i hi⟩
            rw [← h]
            exact mem_union_right _ (mem_image_of_mem _ hi)
        · rw [blockSet_insert]
          congr 2
          push_cast
          rfl
      · obtain ⟨s, hsub, hcard, hst, rfl⟩ := ih (by omega) h1
        refine ⟨s, hsub.trans ?_, hcard, hst, rfl⟩
        rw [initVerts_succ]
        exact subset_insert _ _

/-- The coefficient of `e_m(E_0, …, E_{j-1})`, `j ≤ n`, on a block set `s ∪ (s + 1)` with `m`
starts `s ⊆ {0, …, j - 1}`, no two consecutive, is `±1` when `2m < n`. -/
theorem blockChain_apply_blockSet {j m : ℕ} (hj : j ≤ n) (hm : 2 * m < n) {s : Finset (Fin n)}
    (hsub : s ⊆ initVerts n j) (hcard : s.card = m) (hst : IsStartSet s) :
    blockChain n j m (blockSet s) = 1 ∨ blockChain n j m (blockSet s) = -1 := by
  induction j generalizing m s with
  | zero =>
    have : s = ∅ := by simpa [initVerts] using hsub
    subst this
    obtain rfl : m = 0 := by simpa using hcard.symm
    left
    rw [blockChain_zero_right]
    simp [blockSet]
  | succ j ih =>
    cases m with
    | zero =>
      have : s = ∅ := card_eq_zero.1 hcard
      subst this
      left
      rw [blockChain_zero_right]
      simp [blockSet]
    | succ m =>
      have hjn : j < n := by omega
      have hne : ∀ s' : Finset (Fin n), IsStartSet s' → s'.card = m + 1 → blockSet s' ≠ univ := by
        intro s' hs' hc' h
        have := card_blockSet hs'
        rw [h, card_univ, Fintype.card_fin, hc'] at this
        omega
      rw [blockChain_succ_succ, Finsupp.add_apply]
      by_cases hjs : (j : Fin n) ∈ s
      · -- the first summand vanishes on `s ∪ (s + 1)`
        have h1 : blockChain n j (m + 1) (blockSet s) = 0 := by
          by_contra h
          obtain ⟨s', hsub', hcard', hst', heq⟩ := exists_of_blockChain_apply_ne_zero (by omega) h
          have := blockSet_injective hst hst' heq (hne s hst hcard)
          exact natCast_notMem_initVerts hjn (hsub' (this ▸ hjs))
        rw [h1, zero_add]
        set s₀ := s.erase (j : Fin n)
        have hs₀ : s = insert (j : Fin n) s₀ := (insert_erase hjs).symm
        have hst₀ : IsStartSet s₀ := fun i hi h => hst i (mem_of_mem_erase hi) (mem_of_mem_erase h)
        have hsub₀ : s₀ ⊆ initVerts n j := by
          intro x hx
          have hx' := hsub (mem_of_mem_erase hx)
          rw [initVerts_succ, mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact absurd hx (notMem_erase _ _)
          · exact hx'
        have hcard₀ : s₀.card = m := by rw [card_erase_of_mem hjs, hcard]; rfl
        have hj1 : (j : Fin n) + 1 = ((j + 1 : ℕ) : Fin n) := by push_cast; rfl
        have hb1 : ((j + 1 : ℕ) : Fin n) ∉ blockSet s₀ := by
          rw [← hj1, mem_blockSet, not_or]
          refine ⟨fun h => hst _ hjs (mem_of_mem_erase h), ?_⟩
          simp only [add_sub_cancel_right]
          exact notMem_erase _ _
        have hb0 : (j : Fin n) ∉ insert ((j + 1 : ℕ) : Fin n) (blockSet s₀) := by
          rw [mem_insert, not_or]
          refine ⟨fun h => ?_, ?_⟩
          · have := hst _ hjs
            rw [hj1, ← h] at this
            exact this hjs
          · rw [mem_blockSet, not_or]
            refine ⟨notMem_erase _ _, fun h => hst _ (mem_of_mem_erase h) ?_⟩
            simpa using hjs
        rw [hs₀, blockSet_insert, hj1, edgeMul, LinearMap.comp_apply]
        rw [cone_apply_insert ℤ hb0, cone_apply_insert ℤ hb1]
        have hs1 := neg_one_pow_eq_or ℤ (pos (insert (j : Fin n)
          (insert ((j + 1 : ℕ) : Fin n) (blockSet s₀))) (j : Fin n))
        have hs2 := neg_one_pow_eq_or ℤ (pos (insert ((j + 1 : ℕ) : Fin n) (blockSet s₀))
          ((j + 1 : ℕ) : Fin n))
        simp only [sgn]
        rcases ih (by omega) (by omega) hsub₀ hcard₀ hst₀ with h | h <;>
        rcases hs1 with h' | h' <;> rcases hs2 with h'' | h'' <;> rw [h, h', h''] <;> norm_num
      · -- the second summand vanishes on `s ∪ (s + 1)`
        have hsub' : s ⊆ initVerts n j := by
          intro x hx
          have hx' := hsub hx
          rw [initVerts_succ, mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact absurd hx hjs
          · exact hx'
        have h2 : edgeMul n j (blockChain n j m) (blockSet s) = 0 := by
          by_contra h
          rw [edgeMul, LinearMap.comp_apply] at h
          obtain ⟨t₁, ht₁, hj₁, heq₁⟩ := exists_of_cone_apply_ne_zero ℤ h
          have hjmem : (j : Fin n) ∈ blockSet s := heq₁ ▸ mem_insert_self _ _
          obtain ⟨t₂, ht₂, hj₂, rfl⟩ := exists_of_cone_apply_ne_zero ℤ ht₁
          obtain ⟨s', hsub'', hcard', hst', rfl⟩ :=
            exists_of_blockChain_apply_ne_zero (by omega) ht₂
          have hjs' : (j : Fin n) ∉ s' := fun h => natCast_notMem_initVerts hjn (hsub'' h)
          have hst'' : IsStartSet (insert (j : Fin n) s') := by
            intro i hi
            have hj1 : (j : Fin n) + 1 = ((j + 1 : ℕ) : Fin n) := by push_cast; rfl
            rcases mem_insert.1 hi with rfl | hi
            · rw [mem_insert, not_or, hj1]
              exact ⟨fun h => hj₁ (mem_insert.2 (Or.inl h.symm)),
                fun h => hj₂ (mem_union_left _ h)⟩
            · rw [mem_insert, not_or]
              refine ⟨fun h => hj₁ (mem_insert.2 (Or.inr ?_)), hst' i hi⟩
              rw [← h]
              exact mem_union_right _ (mem_image_of_mem _ hi)
          have heq : blockSet s = blockSet (insert (j : Fin n) s') := by
            rw [heq₁, blockSet_insert]
            congr 2
            push_cast
            rfl
          have := blockSet_injective hst hst'' heq (hne s hst hcard)
          exact hjs (this ▸ mem_insert_self _ _)
        rw [h2, add_zero]
        exact ih (by omega) hm hsub' hcard hst

/-! ### The fundamental cycle -/

/-- The fundamental cycle `e_d(E_0, …, E_{n-1})` of `∂C_{2d}(n)`. -/
def fundCycle (n : ℕ) [NeZero n] (d : ℕ) : Finset (Fin n) →₀ ℤ := blockChain n n d

theorem bd_fundCycle (d : ℕ) : bd ℤ (fundCycle n d) = 0 := bd_blockChain_self d

/-- For `2d < n`, the coefficient of the fundamental cycle on each facet of `∂C_{2d}(n)` is
`±1`. -/
theorem fundCycle_apply_of_isEvenBlockSet {d : ℕ} (hd : 2 * d < n) {σ : Finset (Fin n)}
    (hσ : IsEvenBlockSet d σ) : fundCycle n d σ = 1 ∨ fundCycle n d σ = -1 := by
  obtain ⟨s, hcard, hst, rfl⟩ := hσ
  refine blockChain_apply_blockSet le_rfl hd (fun x _ => ?_) hcard hst
  exact mem_image.2 ⟨x.val, mem_range.2 x.isLt, by simp⟩

/-- The fundamental cycle vanishes off the facets of `∂C_{2d}(n)`. -/
theorem fundCycle_apply_of_not {d : ℕ} {σ : Finset (Fin n)} (hσ : ¬ IsEvenBlockSet d σ) :
    fundCycle n d σ = 0 := by
  by_contra h
  obtain ⟨s, -, hcard, hst, rfl⟩ := exists_of_blockChain_apply_ne_zero le_rfl h
  exact hσ ⟨s, hcard, hst, rfl⟩

/-- The fundamental cycle is a reduced `(2d - 1)`-cycle of every family of faces containing the
facets of `∂C_{2d}(n)`. -/
theorem fundCycle_mem_cycles {d : ℕ} {S : Set (Finset (Fin n))}
    (hS : ∀ σ, IsEvenBlockSet (d + 1) σ → σ ∈ S) :
    fundCycle n (d + 1) ∈ cycles ℤ S (2 * d + 1) := by
  refine ⟨fun σ hσ => ?_, bd_fundCycle (d + 1)⟩
  have h : fundCycle n (d + 1) σ ≠ 0 := Finsupp.mem_support_iff.1 hσ
  by_cases he : IsEvenBlockSet (d + 1) σ
  · exact ⟨hS σ he, by rw [he.card]; ring⟩
  · exact absurd (fundCycle_apply_of_not he) h

end NerveArcs
