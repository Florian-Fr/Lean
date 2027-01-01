module

public import TopComb.QuasitoricManifolds.Lifting.FacetDeterminants
public import TopComb.QuasitoricManifolds.Lifting.MixedBases
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort

/-!
# A matrix over `𝔽₂` whose minors do not occur over `𝔽₃`

Let `b₁, …, b₁₅` be the nonzero vectors of `𝔽₂⁴`. The matrix `B` consists of many copies of the
block of columns `b₁, b₁, b₂, b₂, …, b₁₅, b₁₅`. Consider the sets of four columns whose positions
have alternating parity and whose minor in `B` is one. If the number of blocks is larger than
`3 · 41³⁰`, then no matrix over `𝔽₃` of the same size has nonzero minors on all these sets: up to a
sign there are 41 vectors in `𝔽₃⁴`, so four blocks agree up to signs of the columns, and the columns
of one of these blocks give a pair of families that does not exist by
`TopComb.QuasitoricManifolds.not_exists_mixed_families`.

Columns are numbered from `0`. Therefore the first column of each pair `b_j, b_j` has an even
number, whereas it has an odd number in the article.

## Main results

* `TopComb.QuasitoricManifolds.repeatedColumns b m`: the matrix `B` with `m` columns.
* `TopComb.QuasitoricManifolds.alternatingBases b m`: the sets of four columns.
* `TopComb.QuasitoricManifolds.not_exists_det_ne_zero_of_alternatingBases`: Lemma 2.3 of
  arXiv:2610.07631.
* `TopComb.QuasitoricManifolds.not_isCharacteristic_universalComplex`: the real universal complex of
  `𝔽₂⁴` has no characteristic function over `𝔽₃` and none over `ℤ`; Remark 2.2 of
  arXiv:2610.07631.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
-/

@[expose] public section

open Matrix Finset TopComb.FaceRing PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-- The nonzero vectors of `𝔽₂⁴`. -/
abbrev BinaryLabel : Type := {a : Fin 4 → ZMod 2 // a ≠ 0}

theorem card_binaryLabel : Fintype.card BinaryLabel = 15 := by decide +kernel

/-- The matrix `B` of (2.5) of arXiv:2610.07631, with `m` columns: the columns are
`b₁, b₁, b₂, b₂, …, b₁₅, b₁₅` with period `30`. In the article `m = 30 N`. -/
def repeatedColumns (b : Fin 15 ≃ BinaryLabel) (m : ℕ) : Matrix (Fin 4) (Fin m) (ZMod 2) :=
  of fun r i => (b ⟨i.val % 30 / 2, by omega⟩).1 r

/-- The family `𝒪` of the sets `σ` of four columns whose positions have alternating parity and
that satisfy `det B_σ = 1`. -/
def alternatingBases (b : Fin 15 ≃ BinaryLabel) (m : ℕ) : Set (Finset (Fin m)) :=
  {σ | ∃ hσ : σ.card = 4,
    (∀ k : Fin 3, (σ.orderEmbOfFin hσ k.castSucc).val % 2 ≠ (σ.orderEmbOfFin hσ k.succ).val % 2) ∧
      ((repeatedColumns b m).submatrix id (σ.orderEmbOfFin hσ)).det = 1}

variable {b : Fin 15 ≃ BinaryLabel} {m : ℕ}

theorem card_of_mem_alternatingBases {σ : Finset (Fin m)} (h : σ ∈ alternatingBases b m) :
    σ.card = 4 := h.1

/-- An increasing sequence of four columns gives an element of `𝒪`. -/
theorem image_mem_alternatingBases {i : Fin 4 → Fin m} (hi : StrictMono i)
    (h₁ : ∀ k : Fin 3, (i k.castSucc).val % 2 ≠ (i k.succ).val % 2)
    (h₂ : ((repeatedColumns b m).submatrix id i).det ≠ 0) :
    ∃ hσ : univ.image i ∈ alternatingBases b m,
      (univ.image i).orderEmbOfFin (card_of_mem_alternatingBases hσ) = i := by
  have hc : (univ.image i).card = 4 := by rw [card_image_of_injective _ hi.injective]; simp
  have he : i = (univ.image i).orderEmbOfFin hc :=
    orderEmbOfFin_unique hc (fun k => mem_image_of_mem i (mem_univ k)) hi
  have h₃ : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  refine ⟨⟨hc, ?_, ?_⟩, he.symm⟩
  · rw [← he]
    exact h₁
  · rw [← he]
    exact h₃ _ h₂

/-! ### The real universal complex of `𝔽₂⁴` -/

/-- **The real universal complex** of `𝔽₂⁴`: the vertices are the nonzero vectors, and the faces are
the nonempty linearly independent sets. -/
def universalComplex : PreAbstractSimplicialComplex BinaryLabel where
  faces := {σ | σ.Nonempty ∧ LinearIndependent (ZMod 2) fun a : σ => a.1.1}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτ hne =>
    ⟨hne, hσ.2.comp (Set.inclusion hτ) (Set.inclusion_injective hτ)⟩⟩

/-- **Remark 2.2 of arXiv:2610.07631.** The real universal complex of `𝔽₂⁴` has no characteristic
function over `𝔽₃`, and therefore none over `ℤ`. -/
theorem not_isCharacteristic_universalComplex :
    (∀ Λ : Matrix (Fin 4) BinaryLabel (ZMod 3), ¬ IsCharacteristic universalComplex Λ) ∧
      ∀ Λ : Matrix (Fin 4) BinaryLabel ℤ, ¬ IsCharacteristic universalComplex Λ := by
  have h₃ : ∀ Λ : Matrix (Fin 4) BinaryLabel (ZMod 3), ¬ IsCharacteristic universalComplex Λ := by
    intro Λ hΛ
    refine not_exists_mixed_families ⟨Λ.col, Λ.col, fun a b c d hi => ?_⟩
    have hinj : Function.Injective ![a, b, c, d] := by
      have : Subtype.val ∘ ![a, b, c, d] = ![a.1, b.1, c.1, d.1] := by
        ext i : 1
        fin_cases i <;> rfl
      exact Function.Injective.of_comp (f := Subtype.val) (this ▸ hi.injective)
    have hmem : univ.image ![a, b, c, d] ∈ universalComplex := by
      refine ⟨univ_nonempty.image _, ?_⟩
      let e : Fin 4 ≃ (univ.image ![a, b, c, d] : Finset BinaryLabel) :=
        (Equiv.ofInjective _ hinj).trans (Equiv.subtypeEquivRight fun x => by
          simp only [Set.mem_range, mem_image, mem_univ, true_and])
      refine (linearIndependent_equiv e).mp ?_
      convert hi using 1
      ext i : 1
      fin_cases i <;> rfl
    have h₁ := ((spansFace_image_iff hinj).mp (hΛ _ hmem)).ne_zero
    rw [← det_transpose] at h₁
    convert h₁ using 2
    ext i j
    fin_cases i <;> rfl
  exact ⟨h₃, fun Λ hΛ => h₃ _ (hΛ.map (Int.castRingHom (ZMod 3)))⟩

/-! ### Four blocks -/

/-- The four columns with labels `a`, `c`, `b'`, `d` in the blocks `t 0 < t 1 < t 2 < t 3`. -/
def blockColumns (b : Fin 15 ≃ BinaryLabel) (t : Fin 4 → ℕ) (l : Fin 4 → BinaryLabel) :
    Fin 4 → ℕ := fun k => 30 * t k + 2 * (b.symm (l k)).val + k.val % 2

theorem blockColumns_strictMono {t : Fin 4 → ℕ} (ht : StrictMono t) (l : Fin 4 → BinaryLabel) :
    StrictMono (blockColumns b t l) := by
  refine fun i j hij => ?_
  have := ht hij
  have := (b.symm (l i)).isLt
  simp only [blockColumns]
  omega

/-- The set of the four columns is in `𝒪` if the labels form a basis. -/
theorem exists_mem_alternatingBases {t : Fin 4 → ℕ} (ht : StrictMono t)
    (htm : ∀ k, 30 * t k + 30 ≤ m) {l : Fin 4 → BinaryLabel}
    (hl : (of fun k => (l k).1).det ≠ 0) :
    ∃ (i : Fin 4 → Fin m) (_ : ∀ k, (i k).val = blockColumns b t l k)
      (hσ : univ.image i ∈ alternatingBases b m),
      (univ.image i).orderEmbOfFin (card_of_mem_alternatingBases hσ) = i := by
  let i : Fin 4 → Fin m := fun k => ⟨blockColumns b t l k, by
    have := htm k
    have := (b.symm (l k)).isLt
    simp only [blockColumns]
    omega⟩
  refine ⟨i, fun _ => rfl, image_mem_alternatingBases (fun j k h => blockColumns_strictMono ht l h)
    (fun k => ?_) ?_⟩
  · change (30 * _ + 2 * _ + k.castSucc.val % 2) % 2 ≠ (30 * _ + 2 * _ + k.succ.val % 2) % 2
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  · have : (repeatedColumns b m).submatrix id i = (of fun k => (l k).1)ᵀ := by
      ext r k
      change (b ⟨(30 * _ + 2 * (b.symm (l k)).val + k.val % 2) % 30 / 2, _⟩).1 r = (l k).1 r
      have h : (⟨(30 * t k + 2 * (b.symm (l k)).val + k.val % 2) % 30 / 2, by omega⟩ : Fin 15) =
          b.symm (l k) := Fin.ext (by
        have := (b.symm (l k)).isLt
        dsimp only
        omega)
      rw [h, b.apply_symm_apply]
    rw [this, det_transpose]
    exact hl

/-- **The family `𝒪` is not empty** if there are at least four blocks. -/
theorem alternatingBases_nonempty (b : Fin 15 ≃ BinaryLabel) (hm : 120 ≤ m) :
    (alternatingBases b m).Nonempty := by
  let l : Fin 4 → BinaryLabel := fun k => ⟨Pi.single k 1, by simp⟩
  obtain ⟨i, -, hσ, -⟩ := exists_mem_alternatingBases (b := b) (m := m) (t := fun k => k.val)
    (fun _ _ h => h) (fun k => by have := k.isLt; omega) (l := l) (by
      have : (of fun k => (l k).1) = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
        ext i j
        simp [l, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [this, det_one]
      exact one_ne_zero)
  exact ⟨_, hσ⟩

/-! ### Colors -/

/-- A representative of a vector of `𝔽₃⁴` up to a sign: the first nonzero coordinate is one. -/
def signRep (x : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  if x 0 = 2 ∨ (x 0 = 0 ∧ (x 1 = 2 ∨ (x 1 = 0 ∧ (x 2 = 2 ∨ (x 2 = 0 ∧ x 3 = 2))))) then -x else x

theorem signRep_eq (x : Fin 4 → ZMod 3) : ∃ s : ZMod 3, s ≠ 0 ∧ x = s • signRep x := by
  unfold signRep
  split_ifs
  · exact ⟨-1, by decide, by simp⟩
  · exact ⟨1, by decide, by simp⟩

/-- The set of the colors: the vectors of `𝔽₃⁴` up to a sign. -/
def signReps : Finset (Fin 4 → ZMod 3) := univ.image signRep

theorem card_signReps : signReps.card = 41 := by decide +kernel

/-- The color of a vector. -/
def color (x : Fin 4 → ZMod 3) : signReps := ⟨signRep x, mem_image_of_mem _ (mem_univ x)⟩

/-- **Lemma 2.3 of arXiv:2610.07631.** If the matrix `B` has more than `3 · 41³⁰` blocks of `30`
columns, there is no matrix `A` over `𝔽₃` of the same size such that `det A_σ ≠ 0` for all `σ ∈ 𝒪`.
In the article the number of blocks is `N = 3 · 41³⁰ + 1` and `m = 30 N`. -/
theorem not_exists_det_ne_zero_of_alternatingBases (b : Fin 15 ≃ BinaryLabel)
    (hm : 30 * (3 * 41 ^ 30 + 1) ≤ m) :
    ¬ ∃ A : Matrix (Fin 4) (Fin m) (ZMod 3), ∀ (σ : Finset (Fin m)) (hσ : σ ∈ alternatingBases b m),
      (A.submatrix id (σ.orderEmbOfFin (card_of_mem_alternatingBases hσ))).det ≠ 0 := by
  rintro ⟨A, hA⟩
  obtain ⟨N, hN, hNm⟩ : ∃ N, 3 * 41 ^ 30 < N ∧ 30 * N ≤ m := ⟨_, Nat.lt_succ_self _, hm⟩
  -- the list of the colors of a block
  let col : ℕ → Fin 4 → ZMod 3 := fun i => if h : i < m then A.col ⟨i, h⟩ else 0
  let f : Fin N → Fin 30 → signReps := fun t p => color (col (30 * t.val + p.val))
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := 3) (by
    rw [Fintype.card_fun, Fintype.card_coe, card_signReps, Fintype.card_fin, Fintype.card_fin]
    omega)
  let t : Fin 4 ↪o Fin N := orderEmbOfCardLe _ hc
  have ht : ∀ k, f (t k) = c := fun k => by
    have := orderEmbOfCardLe_mem _ hc k
    simpa using this
  -- the two families
  refine not_exists_mixed_families ⟨fun a => (c ⟨2 * (b.symm a).val, by omega⟩).1,
    fun a => (c ⟨2 * (b.symm a).val + 1, by omega⟩).1, fun a₀ a₁ a₂ a₃ hi => ?_⟩
  rw [linearIndependent_iff_det_ne_zero] at hi
  let l : Fin 4 → BinaryLabel := ![a₀, a₂, a₁, a₃]
  have hl : (of fun k => (l k).1).det ≠ 0 := by
    have : (of fun k => (l k).1) = of ![a₀.1, a₂.1, a₁.1, a₃.1] := by
      ext i j
      fin_cases i <;> rfl
    rw [this, det_swap_middle]
    exact neg_ne_zero.mpr hi
  obtain ⟨i, hi', hσ, he⟩ := exists_mem_alternatingBases (b := b) (m := m) (t := fun k => (t k).val)
    (fun _ _ h => t.strictMono h) (fun k => by have := (t k).isLt; omega) hl
  have h₀ := hA _ hσ
  rw [he, ← det_transpose] at h₀
  -- the columns are multiples of the representatives
  let w : Fin 4 → Fin 4 → ZMod 3 := fun k =>
    (c ⟨2 * (b.symm (l k)).val + k.val % 2, by have := (b.symm (l k)).isLt; omega⟩).1
  have hw : ∀ k, ∃ s : ZMod 3, A.col (i k) = s • w k := fun k => by
    obtain ⟨s, -, hs⟩ := signRep_eq (A.col (i k))
    refine ⟨s, hs.trans (congrArg (s • ·) ?_)⟩
    have h₁ := congrFun (ht k)
      ⟨2 * (b.symm (l k)).val + k.val % 2, by have := (b.symm (l k)).isLt; omega⟩
    have h₂ : col (30 * (t k).val + (2 * (b.symm (l k)).val + k.val % 2)) = A.col (i k) := by
      have h₃ : 30 * (t k).val + (2 * (b.symm (l k)).val + k.val % 2) = (i k).val := by
        rw [hi' k, blockColumns, add_assoc]
      simp only [col, h₃, (i k).isLt, ↓reduceDIte]
    have h₄ := congrArg Subtype.val h₁
    change signRep (col _) = w k at h₄
    rwa [h₂] at h₄
  choose s hs using hw
  have h₁ : (A.submatrix id i)ᵀ = of fun k j => s k * w k j := by
    ext k j
    exact congrFun (hs k) j
  rw [h₁, show (of fun k j => s k * w k j).det = _ from det_mul_column s (of w)] at h₀
  have h₂ : (of w) = of ![w 0, w 1, w 2, w 3] := by
    ext k j
    fin_cases k <;> rfl
  have h₃ := right_ne_zero_of_mul h₀
  change (of w).det ≠ 0 at h₃
  rw [h₂, det_swap_middle] at h₃
  exact neg_ne_zero.mp h₃

end TopComb.QuasitoricManifolds
