module

public import SqueezedShellings.Definitions

/-!
# Pushing vertices to the left and to the right

* `SqueezedShellings.setL_facet`, `SqueezedShellings.setR_facet`: for the vertices of a facet `F`
  with an even index, `L(F, a_k)` is the facet of the tuple `pushLeft a i`, and for the vertices
  with an odd index, `R(F, a_k)` is the facet of the tuple `pushRight a i`.
* `SqueezedShellings.toRidge`: the two encodings of the sets `F - a_k` agree: an index `k` in
  `{1, …, 2t}` is described by the index of the pair and the position in the pair.
-/

@[expose] public section

open Finset TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t : ℕ} {a : Fin t → ℕ}

/-- **The set `L(F, a_k)` for an even index `k`.** -/
theorem setL_facet (ha : IsAdmissible a) (i : Fin t) :
    setL (facet a) (a i + 1) = facet (pushLeft a i) := by
  have hb := ha.isSpaced.pushLeft ha.one_le i
  obtain ⟨j, hji, hpr, heq⟩ := exists_pushRight_pushLeft ha.isSpaced ha.one_le i
  have hbi := pushLeft_self a i
  have hle : pushLeft a i j ≤ a j := pushLeft_le a i j
  generalize pushLeft a i = b at *
  have h1 := ha.one_le i
  have h2 : b j < a i + 1 := by
    have := ha.isSpaced.add_le hji
    omega
  have h3 : b j ∉ facet a := fun h =>
    notMem_erase (b j) (facet b) (heq ▸ mem_erase.2 ⟨h2.ne, h⟩)
  have h4 : b i = b j + 2 * (i - j : ℕ) := by
    have := congrFun hpr i
    rw [pushRight] at this
    split_ifs at this with h
    · exact h.2
    · omega
  have h5 : ell (facet a) (a i + 1) = b j := by
    refine IsGreatest.csSup_eq ⟨⟨h2, h3⟩, fun y ⟨hy, hya⟩ => not_lt.1 fun hlt => hya ?_⟩
    refine (mem_erase.1 (heq ▸ mem_erase.2 ⟨hlt.ne', ?_⟩)).2
    have h6 := Fin.le_def.1 hji
    have h7 := i.isLt
    have h8 := hb.add_le (i := j) (j := ⟨j + (y - b j) / 2, by omega⟩)
      (Fin.le_def.2 (Nat.le_add_right _ _))
    have h9 := hb.add_le (i := ⟨j + (y - b j) / 2, by omega⟩) (j := i) (Fin.le_def.2 (by
      simp only; omega))
    simp only at h8 h9
    exact mem_facet.2 ⟨⟨j + (y - b j) / 2, by omega⟩, by omega⟩
  rw [setL, h5, ← heq, insert_erase (left_mem_facet b j)]

/-- **The set `R(F, a_k)` for an odd index `k`.** -/
theorem setR_facet (ha : IsSpaced a) (i : Fin t) :
    setR (facet a) (a i) = facet (pushRight a i) := by
  have hb := ha.pushRight i
  obtain ⟨j, hij, hpl, heq⟩ := exists_pushLeft_pushRight ha i
  have hbi := pushRight_self a i
  have hle : a j ≤ pushRight a i j := le_pushRight a i j
  generalize pushRight a i = b at *
  have h2 : a i < b j + 1 := by
    have := ha.add_le hij
    omega
  have h3 : b j + 1 ∉ facet a := fun h =>
    notMem_erase (b j + 1) (facet b) (heq ▸ mem_erase.2 ⟨h2.ne', h⟩)
  have h4 : b i + 2 * (j - i : ℕ) = b j := by
    have := congrFun hpl i
    rw [pushLeft] at this
    split_ifs at this with h
    · exact h.2
    · omega
  have h5 : arr (facet a) (a i) = b j + 1 := by
    refine IsLeast.csInf_eq ⟨⟨h2, h3⟩, fun y ⟨hy, hya⟩ => not_lt.1 fun hlt => hya ?_⟩
    refine (mem_erase.1 (heq ▸ mem_erase.2 ⟨hlt.ne, ?_⟩)).2
    have h6 := Fin.le_def.1 hij
    have h7 := j.isLt
    have h8 := hb.add_le (i := i) (j := ⟨i + (y - b i) / 2, by omega⟩)
      (Fin.le_def.2 (Nat.le_add_right _ _))
    have h9 := hb.add_le (i := ⟨i + (y - b i) / 2, by omega⟩) (j := j) (Fin.le_def.2 (by
      simp only; omega))
    simp only at h8 h9
    exact mem_facet.2 ⟨⟨i + (y - b i) / 2, by omega⟩, by omega⟩
  rw [setR, h5, ← heq, insert_erase (right_mem_facet b j)]

/-! ### The two encodings of the ridges -/

/-- The index of the pair of the vertex `a_{k+1}`. -/
def pairIndex (k : Fin (2 * t)) : Fin t := ⟨k / 2, by omega⟩

/-- The set `F - a_{k+1}` as an element of the type that is used in `TopComb.Squeezed.ridge`. -/
def toRidge (x : (Fin t → ℕ) × Fin (2 * t)) : (Fin t → ℕ) × Fin t × Bool :=
  (x.1, pairIndex x.2, decide ((x.2 : ℕ) % 2 = 1))

theorem vtx_of_even {k : Fin (2 * t)} (hk : Even ((k : ℕ) + 1)) :
    vtx a k = a (pairIndex k) + 1 := by
  have h : (k : ℕ) % 2 = 1 := by
    have := Nat.even_iff.1 hk
    omega
  rw [vtx, h, pairIndex]

theorem vtx_of_odd {k : Fin (2 * t)} (hk : Odd ((k : ℕ) + 1)) : vtx a k = a (pairIndex k) := by
  have h : (k : ℕ) % 2 = 0 := by
    have := Nat.odd_iff.1 hk
    omega
  rw [vtx, h, pairIndex, Nat.add_zero]

theorem toRidge_of_even {k : Fin (2 * t)} (hk : Even ((k : ℕ) + 1)) :
    toRidge (a, k) = (a, pairIndex k, true) := by
  have h : (k : ℕ) % 2 = 1 := by
    have := Nat.even_iff.1 hk
    omega
  simp [toRidge, h]

theorem toRidge_of_odd {k : Fin (2 * t)} (hk : Odd ((k : ℕ) + 1)) :
    toRidge (a, k) = (a, pairIndex k, false) := by
  have h : (k : ℕ) % 2 = 0 := by
    have := Nat.odd_iff.1 hk
    omega
  simp [toRidge, h]

theorem ridge_toRidge (x : (Fin t → ℕ) × Fin (2 * t)) : ridge (toRidge x) = del x := by
  obtain ⟨a, k⟩ := x
  rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk
  · rw [toRidge_of_even hk, del, vtx_of_even hk]
    rfl
  · rw [toRidge_of_odd hk, del, vtx_of_odd hk]
    rfl

theorem toRidge_injective : Function.Injective (toRidge (t := t)) := by
  rintro ⟨a, k⟩ ⟨b, l⟩ h
  obtain ⟨rfl, h1, h2⟩ : a = b ∧ pairIndex k = pairIndex l ∧
      decide ((k : ℕ) % 2 = 1) = decide ((l : ℕ) % 2 = 1) := by
    simpa only [toRidge, Prod.mk.injEq] using h
  have h3 : (k : ℕ) / 2 = l / 2 := congrArg Fin.val h1
  have h4 := decide_eq_decide.1 h2
  exact Prod.ext rfl (Fin.ext (by simp only; omega))

theorem toRidge_surjective : Function.Surjective (toRidge (t := t)) := by
  rintro ⟨a, i, s⟩
  cases s with
  | false =>
    refine ⟨(a, ⟨2 * i, by omega⟩), (toRidge_of_odd ⟨i, rfl⟩).trans ?_⟩
    rw [show pairIndex (⟨2 * i, by omega⟩ : Fin (2 * t)) = i from Fin.ext (by
      simp only [pairIndex]; omega)]
  | true =>
    refine ⟨(a, ⟨2 * i + 1, by omega⟩), (toRidge_of_even ⟨i + 1, by simp only; omega⟩).trans ?_⟩
    rw [show pairIndex (⟨2 * i + 1, by omega⟩ : Fin (2 * t)) = i from Fin.ext (by
      simp only [pairIndex]; omega)]

theorem vtx_mem_facet (a : Fin t → ℕ) (k : Fin (2 * t)) : vtx a k ∈ facet a := by
  rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk
  · exact vtx_of_even hk ▸ right_mem_facet a _
  · exact vtx_of_odd hk ▸ left_mem_facet a _

/-- The sequence `a_1, …, a_{2t}` is increasing and consists of the elements of the facet. -/
theorem vtx_strictMono (ha : IsSpaced a) : StrictMono (vtx a) := fun k l hkl => by
  have h := Fin.lt_def.1 hkl
  rw [vtx, vtx]
  rcases Nat.lt_or_ge (k / 2 : ℕ) (l / 2) with h1 | h1
  · have := ha ⟨k / 2, by omega⟩ ⟨l / 2, by omega⟩ (Fin.lt_def.2 h1)
    omega
  · have h2 : (⟨k / 2, by omega⟩ : Fin t) = ⟨l / 2, by omega⟩ := Fin.ext (by simp only; omega)
    rw [h2]
    omega

theorem image_vtx (a : Fin t → ℕ) : univ.image (vtx a) = facet a := by
  ext v
  constructor
  · intro h
    obtain ⟨k, -, rfl⟩ := mem_image.1 h
    exact vtx_mem_facet a k
  · intro h
    obtain ⟨i, rfl | rfl⟩ := mem_facet.1 h
    · refine mem_image.2 ⟨⟨2 * i, by omega⟩, mem_univ _, ?_⟩
      rw [vtx_of_odd ⟨i, rfl⟩]
      exact congrArg a (Fin.ext (by simp only [pairIndex]; omega))
    · refine mem_image.2 ⟨⟨2 * i + 1, by omega⟩, mem_univ _, ?_⟩
      rw [vtx_of_even ⟨i + 1, by simp only; omega⟩]
      exact congrArg (a · + 1) (Fin.ext (by simp only [pairIndex]; omega))

end SqueezedShellings
