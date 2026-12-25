module

public import TopComb.Simplicial.Homology.FlagVanishing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The topological Hall theorem in homology

Let `S` be a simplicial complex (a family of finite sets closed under subsets) whose vertices are
colored by a finite set `ι`. If for every nonempty set `I` of colors the subcomplex induced on the
vertices with colors in `I` has vanishing reduced homology in the single degree `|I| − 2`, with
coefficients in a nonzero commutative ring, then some face of `S` carries all colors
(`TopComb.SetChain.exists_face_image_eq_univ`). For the clique complex of a graph this gives a
clique that meets every color class (`TopComb.SetChain.exists_colorful_clique`).

This is the homological form of the criterion of R. Aharoni and P. Haxell and of R. Meshulam,
*The clique complex and hypergraph matching*, Combinatorica 21 (2001), 89–94; it is quoted as a
result of these papers in Section 4 of R. Aharoni, E. Berger and R. Meshulam, *Eigenvalues and
homology of flag complexes and vector representations of graphs* (arXiv:math/0312482). The version
with homotopical connectivity is `TopComb.TopologicalHall.exists_image_eq_univ`.

The proof sends each set `I` of colors to a chain `c I` of faces with colors in `I`, such that
`∂ (c I) = ∑_{i ∈ I} ± c (I ∖ {i})`; the vanishing of the homology provides these chains one after
the other. For a face `s` with `k` vertices let `colorDet s` be the determinant of the
`k × k` matrix that records which vertex has which of the colors `0, …, k − 1`. Expansion along a
row shows that this functional is compatible with the boundary. So its value on `c {0, …, n − 1}`
is `± 1`, and a face with nonzero determinant has all colors.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-! ### The determinant of the colors of a face -/

/-- The determinant of the matrix with entry `1` in row `i` and column `j` if the `j`-th vertex of
`s` has color `i`, and `0` otherwise, for a set `s` with `k` elements; `0` for the other sets. -/
def colorDet (f : α → ℕ) (k : ℕ) (s : Finset α) : R :=
  if h : s.card = k then
    Matrix.det (Matrix.of fun i j : Fin k => if f (s.orderEmbOfFin h j) = i then (1 : R) else 0)
  else 0

/-- The linear extension of `colorDet` to chains. -/
def colorForm (f : α → ℕ) (k : ℕ) : (Finset α →₀ R) →ₗ[R] R :=
  linearCombination R (colorDet R f k)

theorem colorForm_single (f : α → ℕ) (k : ℕ) (s : Finset α) (a : R) :
    colorForm R f k (single s a) = a * colorDet R f k s := by
  simp [colorForm]

/-- If a color below `k` does not occur on `s`, then the determinant vanishes. -/
theorem colorDet_eq_zero {f : α → ℕ} {k i : ℕ} (hi : i < k) {s : Finset α}
    (h : ∀ v ∈ s, f v ≠ i) : colorDet R f k s = 0 := by
  unfold colorDet
  split_ifs with hs
  · refine Matrix.det_eq_zero_of_row_eq_zero ⟨i, hi⟩ fun j => ?_
    simp [h _ (s.orderEmbOfFin_mem hs j)]
  · rfl

/-- The increasing enumeration of `s` without its `j`-th element. -/
theorem orderEmbOfFin_erase {k : ℕ} {s : Finset α} (h : s.card = k + 1) (j : Fin (k + 1))
    (h' : (s.erase (s.orderEmbOfFin h j)).card = k) (l : Fin k) :
    (s.erase (s.orderEmbOfFin h j)).orderEmbOfFin h' l = s.orderEmbOfFin h (j.succAbove l) := by
  refine (congrFun (Finset.orderEmbOfFin_unique h' (f := fun l => s.orderEmbOfFin h (j.succAbove l))
    (fun l => ?_) ?_) l).symm
  · exact Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne j l ((s.orderEmbOfFin h).injective e),
      s.orderEmbOfFin_mem h _⟩
  · exact (s.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j)

/-- The `j`-th element of `s` has `j` elements of `s` below it. -/
private theorem pos_enum (s : Finset α) {k : ℕ} (h : s.card = k) (j : Fin k) :
    pos s (s.orderEmbOfFin h j) = j := by
  have : s.filter (· < s.orderEmbOfFin h j) =
      (Finset.univ.filter (fun i : Fin k => i < j)).map (s.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      have hx' : x ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hx'
      exact ⟨i, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h i, (s.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  rw [pos, this, Finset.card_map]
  simp only [Fin.lt_def]
  rw [Fin.card_filter_val_lt]
  omega

/-- The color determinant commutes with the boundary up to sign: this is the expansion along the
last row, after the other rows have been added to it. -/
theorem colorForm_bdFace {f : α → ℕ} {k : ℕ} {s : Finset α} (h : s.card = k + 1)
    (hf : ∀ v ∈ s, f v < k + 1) :
    colorForm R f k (bdFace R s) = (-1) ^ k * colorDet R f (k + 1) s := by
  classical
  let e := s.orderEmbOfFin h
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j => if f (e j) = i then (1 : R) else 0
  have hM : colorDet R f (k + 1) s = M.det := by simp [colorDet, h, M, e]
  have hrow : M.updateRow (Fin.last k) (fun _ => 1) =
      M.updateRow (Fin.last k) (∑ i, (1 : R) • M i) := by
    congr 1
    funext j
    rw [Finset.sum_apply]
    have hj := hf _ (s.orderEmbOfFin_mem h j)
    rw [Finset.sum_eq_single (⟨f (e j), hj⟩ : Fin (k + 1))]
    · simp [M]
    · intro i _ hi
      have : f (e j) ≠ i := fun h => hi (Fin.ext h.symm)
      simp [M, this]
    · simp
  have hdet : M.det = (M.updateRow (Fin.last k) (fun _ => 1)).det := by
    rw [hrow, Matrix.det_updateRow_sum, one_smul]
  rw [hM, hdet, Matrix.det_succ_row _ (Fin.last k), Finset.mul_sum, bdFace, map_sum]
  have himg : s = Finset.univ.map e.toEmbedding := by
    refine Finset.coe_injective ?_
    simp [e]
  conv_lhs => rw [himg, Finset.sum_map]
  rw [← himg]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : (s.erase (e j)).card = k := by
    rw [Finset.card_erase_of_mem (s.orderEmbOfFin_mem h j), h]; rfl
  have hsub : colorDet R f k (s.erase (e j)) =
      Matrix.det ((M.updateRow (Fin.last k) (fun _ => 1)).submatrix (Fin.last k).succAbove
        j.succAbove) := by
    rw [colorDet, dite_eq_left hc]
    congr 1
    ext i l
    rw [Matrix.of_apply, orderEmbOfFin_erase h j hc l, Matrix.submatrix_apply,
      Matrix.updateRow_ne (Fin.succAbove_ne _ _)]
    simp [M, e]
  have hpos : pos s (e j) = j := pos_enum s h j
  have hone : M.updateRow (Fin.last k) (fun _ => 1) (Fin.last k) j = 1 := by simp
  rw [map_smul, RelEmbedding.coe_toEmbedding, colorForm_single, one_mul, hsub, sgn, smul_eq_mul,
    hpos, hone, mul_one, Fin.val_last, pow_add, ← mul_assoc, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨k, rfl⟩, one_mul]

theorem colorForm_bd {f : α → ℕ} {k : ℕ} {c : Finset α →₀ R}
    (hc : ∀ s, c s ≠ 0 → s.card = k + 1 ∧ ∀ v ∈ s, f v < k + 1) :
    colorForm R f k (bd R c) = (-1) ^ k * colorForm R f (k + 1) c := by
  have h : ∀ c' : Finset α →₀ R, colorForm R f (k + 1) c' =
      c'.sum fun s a => a * colorDet R f (k + 1) s := fun c' => by simp [colorForm, linearCombination_apply]
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [h, Finsupp.sum, Finsupp.sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨h1, h2⟩ := hc s (Finsupp.mem_support_iff.1 hs)
  rw [bd_single, map_smul, colorForm_bdFace R h1 h2, smul_eq_mul]
  ring

/-- The color form vanishes on a chain of faces that all miss a color below `k`. -/
theorem colorForm_eq_zero {f : α → ℕ} {k i : ℕ} (hi : i < k) {c : Finset α →₀ R}
    (hc : ∀ s, c s ≠ 0 → ∀ v ∈ s, f v ≠ i) : colorForm R f k c = 0 := by
  rw [colorForm, linearCombination_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  simp only [colorDet_eq_zero R hi (hc s (Finsupp.mem_support_iff.1 hs)), smul_zero]

/-! ### The chains of the sets of colors -/

/-- The faces of `S` with all colors in `I`. -/
def colorFaces (S : Set (Finset α)) {ι : Type*} (f : α → ι) (I : Set ι) : Set (Finset α) :=
  {s | s ∈ S ∧ ∀ v ∈ s, f v ∈ I}

/-- The vanishing of the homology in the degrees `|I| − 2` gives chains `c I` of faces with colors
in `I`, with `∂ (c I) = ∑_{i ∈ I} ± c (I ∖ {i})`. -/
theorem exists_colorChains {S : Set (Finset α)} (h0 : ∅ ∈ S) {f : α → ℕ} {n : ℕ}
    (h : ∀ I ⊆ range n, I.Nonempty → Acyc R (colorFaces S f I) (I.card - 1)) (k : ℕ) :
    ∃ c : Finset ℕ → Finset α →₀ R, c ∅ = single ∅ 1 ∧ ∀ I ⊆ range n, I.card ≤ k →
      supp R (colorFaces S f I) I.card (c I) ∧
      bd R (c I) = linearCombination R c (bdFace R I) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => single ∅ 1, rfl, fun I _ hI => ?_⟩
    obtain rfl : I = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hI)
    refine ⟨Finsupp.single_mem_supported R _ ⟨⟨h0, by simp⟩, rfl⟩, ?_⟩
    simp [bd_single_one, bdFace]
  | succ k ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    -- the chain `∑ ± c (I ∖ {i})` is a cycle over the colors `I`
    have hex : ∀ I ⊆ range n, I.card = k + 1 → ∃ y,
        supp R (colorFaces S f I) (k + 1) y ∧ bd R y = linearCombination R c (bdFace R I) := by
      intro I hI hIc
      have hne : I.Nonempty := Finset.card_pos.1 (by omega)
      have hface : ∀ i ∈ I, supp R (colorFaces S f I) k (c (I.erase i)) ∧
          bd R (c (I.erase i)) = linearCombination R c (bdFace R (I.erase i)) := by
        intro i hi
        have hcard : (I.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hIc]; rfl
        obtain ⟨h1, h2⟩ := hc (I.erase i) ((Finset.erase_subset _ _).trans hI) hcard.le
        refine ⟨?_, h2⟩
        rw [hcard, supp_iff] at h1
        rw [supp_iff]
        exact fun s hs => ⟨⟨(h1 s hs).1.1, fun v hv => Finset.erase_subset _ _
          ((h1 s hs).1.2 v hv)⟩, (h1 s hs).2⟩
      have hz : linearCombination R c (bdFace R I) = ∑ i ∈ I, sgn R I i • c (I.erase i) := by
        simp [bdFace, map_sum]
      have hA := h I hI hne
      rw [hIc, Nat.add_sub_cancel] at hA
      refine hA _ ?_ ?_
      · rw [hz]
        exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hface i hi).1
      · rw [hz, map_sum]
        have : ∑ i ∈ I, bd R (sgn R I i • c (I.erase i)) =
            linearCombination R c (bd R (bdFace R I)) := by
          rw [bdFace, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [map_smul, (hface i hi).2, map_smul, bd_single_one, map_smul]
        rw [this, bd_bdFace, map_zero]
    choose! y hy using hex
    refine ⟨fun I => if I ⊆ range n ∧ I.card = k + 1 then y I else c I, ?_, fun I hI hIc => ?_⟩
    · simp [hc0]
    -- the chains of the proper subsets are unchanged
    have hbd : I.card ≤ k + 1 → linearCombination R
        (fun I => if I ⊆ range n ∧ I.card = k + 1 then y I else c I) (bdFace R I) =
          linearCombination R c (bdFace R I) := by
      intro _
      rw [bdFace, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt := Finset.card_erase_lt_of_mem hi
      have : ¬(I.erase i ⊆ range n ∧ (I.erase i).card = k + 1) := fun h => by omega
      simp only [map_smul, linearCombination_single, one_smul, ite_eq_right this]
    rw [hbd hIc]
    by_cases hk : I.card = k + 1
    · simp only [hI, hk, true_and, ite_true]
      exact hy I hI hk
    · simp only [hk, and_false, ite_false]
      exact hc I hI (by omega)

/-- Version of `exists_face_image_eq_univ` with colors `0, …, n − 1`. -/
theorem exists_face_colors_lt [Nontrivial R] {S : Set (Finset α)} (h0 : ∅ ∈ S) {f : α → ℕ}
    {n : ℕ} (h : ∀ I ⊆ range n, I.Nonempty → Acyc R (colorFaces S f I) (I.card - 1)) :
    ∃ s ∈ S, s.card = n ∧ ∀ i < n, ∃ v ∈ s, f v = i := by
  classical
  obtain ⟨c, hc0, hc⟩ := exists_colorChains R h0 h n
  -- the color form is a sign on the chain of the colors `0, …, k − 1`
  have key : ∀ k ≤ n, IsUnit (colorForm R f k (c (range k))) := by
    intro k
    induction k with
    | zero => intro _; simp [hc0, colorForm_single, colorDet]
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := hc (range (k + 1)) (range_subset_range.2 hk) (by simpa using hk)
      rw [supp_iff, card_range] at h1
      have h3 := colorForm_bd R (f := f) (k := k) (c := c (range (k + 1))) fun s hs =>
        ⟨(h1 s hs).2, fun v hv => by simpa using (h1 s hs).1.2 v hv⟩
      rw [h2, bdFace, map_sum, map_sum, Finset.sum_eq_single k] at h3
      · rw [map_smul, linearCombination_single, one_smul, map_smul, smul_eq_mul,
          range_add_one, Finset.erase_insert Finset.notMem_range_self, ← range_add_one] at h3
        have hu : IsUnit (sgn R (range (k + 1)) k * colorForm R f k (c (range k))) :=
          (((isUnit_neg_one (α := R)).pow _)).mul (ih (by omega))
        rw [h3] at hu
        exact isUnit_of_mul_isUnit_right hu
      · intro i hi hik
        have hik' : i < k := by have := mem_range.1 hi; omega
        rw [map_smul, linearCombination_single, one_smul, map_smul]
        obtain ⟨h4, -⟩ := hc ((range (k + 1)).erase i)
          ((Finset.erase_subset _ _).trans (range_subset_range.2 hk))
          ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simpa using hk))
        rw [supp_iff] at h4
        rw [colorForm_eq_zero R hik' fun s hs v hv e => ?_, smul_zero]
        exact (Finset.mem_erase.1 ((h4 s hs).1.2 v hv)).1 e
      · simp
  have hne := (key n le_rfl).ne_zero
  obtain ⟨h1, -⟩ := hc (range n) subset_rfl (by simp)
  rw [supp_iff, card_range] at h1
  rw [colorForm, linearCombination_apply] at hne
  obtain ⟨s, hs, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hs1 := h1 s (Finsupp.mem_support_iff.1 hs)
  refine ⟨s, hs1.1.1, hs1.2, fun i hi => ?_⟩
  by_contra! hcon
  exact hs' (by simp only [colorDet_eq_zero R hi hcon, smul_zero])

/-! ### The Hall theorem -/

/-- **The topological Hall theorem in homology** (Aharoni–Haxell; R. Meshulam, *The clique complex
and hypergraph matching*, Combinatorica 21 (2001)). Let `S` be a simplicial complex, given as a
family of finite sets that contains `∅`, with the vertices colored by the finite set `ι`. If for
every nonempty set `I` of colors the reduced homology in degree `|I| − 2` of the subcomplex induced
on the vertices with colors in `I` vanishes (`Acyc` counts vertices, so that the degree is written
`|I| − 1`), with coefficients in a nonzero commutative ring, then `S` has a face with exactly one
vertex of each color. -/
theorem exists_face_image_eq_univ [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Finset α)} (h0 : ∅ ∈ S) (f : α → ι)
    (h : ∀ I : Finset ι, I.Nonempty → Acyc R (colorFaces S f I) (I.card - 1)) :
    ∃ s ∈ S, s.card = Fintype.card ι ∧ s.image f = Finset.univ := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, hcard, hs'⟩ := exists_face_colors_lt R (n := Fintype.card ι) h0
    (f := fun v => (e (f v) : ℕ)) fun I hI hne => by
      let J : Finset ι := Finset.univ.filter fun i => (e i : ℕ) ∈ I
      have hJ : J.map (e.toEmbedding.trans Fin.valEmbedding) = I := by
        ext i
        simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Fin.valEmbedding_apply, J, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hi
          exact ⟨e.symm ⟨i, mem_range.1 (hI hi)⟩, by simpa using hi, by simp⟩
      have hJc : J.card = I.card := by rw [← hJ, Finset.card_map]
      have hS : colorFaces S (fun v => (e (f v) : ℕ)) (I : Set ℕ) = colorFaces S f J := by
        ext s; simp [colorFaces, J]
      rw [hS, ← hJc]
      exact h J (Finset.card_pos.1 (by rw [hJc]; exact hne.card_pos))
  refine ⟨s, hs, hcard, Finset.eq_univ_of_forall fun i => ?_⟩
  obtain ⟨v, hv, hvi⟩ := hs' (e i) (e i).2
  exact Finset.mem_image.2 ⟨v, hv, e.injective (Fin.ext hvi)⟩

/-- **Colorful cliques.** Let the vertices of a finite graph `G` be colored by the finite set `ι`.
If for every nonempty set `I` of colors the clique complex of the subgraph induced on the vertices
with colors in `I` has vanishing reduced homology in degree `|I| − 2`, with coefficients in a
nonzero commutative ring, then `G` has a clique with exactly one vertex of each color.
R. Meshulam, *The clique complex and hypergraph matching*, Combinatorica 21 (2001). -/
theorem exists_colorful_clique [Nontrivial R] [Fintype α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph α) (f : α → ι)
    (h : ∀ I : Finset ι, I.Nonempty →
      Acyc R (cliqueFaces G (Finset.univ.filter fun v => f v ∈ I)) (I.card - 1)) :
    ∃ s : Finset α, G.IsClique (s : Set α) ∧ s.card = Fintype.card ι ∧
      s.image f = Finset.univ := by
  obtain ⟨s, hs, hs'⟩ := exists_face_image_eq_univ R (S := {s : Finset α | G.IsClique (s : Set α)})
    (by simp) f fun I hI => by
      have : colorFaces {s : Finset α | G.IsClique (s : Set α)} f I =
          cliqueFaces G (Finset.univ.filter fun v => f v ∈ I) := by
        ext s
        simp [colorFaces, cliqueFaces, Finset.subset_iff, and_comm]
      rw [this]
      exact h I hI
  exact ⟨s, hs, hs'⟩

end TopComb.SetChain
