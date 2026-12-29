module

public import TopComb.Simplicial.FanLemma
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Fan's lemma and chromatic numbers of graphs from symmetric triangulations

Two consequences of Ky Fan's combinatorial lemma for a centrally symmetric triangulation `T` of `Sᵈ`
(`TopComb.CSTriangulation`), after T. Müller and M. Stehlík, *Generalised Mycielski graphs and the
Borsuk–Ulam theorem*, Electron. J. Combin. 26 (2019), arXiv:1710.01072, Section 3.

* `TopComb.CSTriangulation.exists_complementary_edge_of_signs`: if the vertices have labels among
  `±1, …, ±(d + 1)`, opposite at antipodal vertices, and every `d`-simplex has labels of both signs,
  then some edge has opposite labels.
* `TopComb.CSTriangulation.le_chromaticNumber_of_antisymmetric`: let the vertices be black and white
  such that antipodal vertices have different colors and no `d`-simplex is monochromatic. Then the
  graph that arises from the edges with a black and a white end by identification of antipodal
  vertices has chromatic number at least `d + 2`.

For the first statement the label `l` is replaced by `(-1)^|l| l`. A positive alternating
`d`-simplex for these labels has the labels `-1, …, -(d + 1)` for `l`.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex

namespace TopComb

namespace CSTriangulation

variable {d : ℕ} {V : Type*} (T : CSTriangulation d V) (l : V → ℤ)

/-- **A consequence of Fan's lemma** (Corollary 3.1 of T. Müller and M. Stehlík, arXiv:1710.01072,
for triangulations aligned with hemispheres): if the vertices of a centrally symmetric triangulation
of `Sᵈ` have labels among `±1, …, ±(d + 1)`, opposite at antipodal vertices, such that every
`d`-simplex has labels of both signs, then some edge has opposite labels. -/
theorem exists_complementary_edge_of_signs [DecidableEq V] (hl : ∀ v, l (T.ι v) = -l v)
    (h0 : ∀ v, l v ≠ 0) (hd : ∀ v, |l v| ≤ d + 1)
    (hs : ∀ σ ∈ T.K, #σ = d + 1 → (∃ v ∈ σ, 0 < l v) ∧ ∃ v ∈ σ, l v < 0) :
    ∃ v w, v ≠ w ∧ {v, w} ∈ T.K ∧ l v + l w = 0 := by
  by_contra! hno
  let m (v : V) : ℤ := (-1) ^ (l v).natAbs * l v
  have habs (v : V) : |m v| = |l v| := by simp [m, abs_mul]
  have hinv (v : V) : l v = (-1) ^ (l v).natAbs * m v := by
    simp only [m]
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  have hc (v w : V) (hvw : v ≠ w) (h : {v, w} ∈ T.K) : m v + m w ≠ 0 := by
    intro h1
    have h2 : (l v).natAbs = (l w).natAbs := by
      have h3 := (habs v).symm.trans ((by rw [eq_neg_of_add_eq_zero_left h1, abs_neg] :
        |m v| = |m w|).trans (habs w))
      rwa [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_inj] at h3
    refine hno v w hvw h ?_
    rw [hinv v, hinv w, h2, ← mul_add, h1, mul_zero]
  obtain ⟨σ, hσK, hσ, k, hk, hpos, hkσ⟩ := Set.nonempty_of_ncard_ne_zero
    (T.odd_ncard_posAlternating m (fun v => by simp [m, hl])
      (fun v => abs_pos.1 (by rw [habs]; exact abs_pos.2 (h0 v))) hc).pos.ne'
  -- the labels `k` are `1, …, d + 1`
  have hle (i : Fin #σ) : k i ≤ d + 1 := by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1
      (hkσ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i) : (-1) ^ (i : ℕ) * k i ∈ σ.image m)
    rw [← Fan.PosForm.abs_eq hpos i, ← hv, habs]
    exact hd v
  have hge (n : ℕ) (hn : n < #σ) : (n : ℤ) + 1 ≤ k ⟨n, hn⟩ := by
    induction n with
    | zero => exact_mod_cast hpos ⟨0, hn⟩
    | succ n ih =>
      have := hk (show (⟨n, by omega⟩ : Fin #σ) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      push_cast
      linarith [ih (by omega)]
  have hub (n : ℕ) (hn : n < #σ) : k ⟨#σ - 1 - n, by omega⟩ ≤ (#σ : ℤ) - n := by
    induction n with
    | zero => simpa [hσ] using hle ⟨#σ - 1, by omega⟩
    | succ n ih =>
      have := hk (show (⟨#σ - 1 - (n + 1), by omega⟩ : Fin #σ) < ⟨#σ - 1 - n, by omega⟩ from by
        simp only [Fin.mk_lt_mk]; omega)
      push_cast
      linarith [ih (by omega)]
  have hki (i : Fin #σ) : k i = i.val + 1 := by
    refine le_antisymm ?_ (hge i i.2)
    have h1 := hub (#σ - 1 - i) (by have := i.2; omega)
    have h2 : (⟨#σ - 1 - (#σ - 1 - i), by have := i.2; omega⟩ : Fin #σ) = i :=
      Fin.ext (by have := i.2; simp only; omega)
    rw [h2] at h1
    have := i.2
    omega
  obtain ⟨v, hvσ, hv⟩ := (hs σ hσK hσ).1
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hkσ ▸ Finset.mem_image_of_mem m hvσ)
  have h1 : (l v).natAbs = i.val + 1 := by
    have h2 := habs v
    rw [← hi, Fan.PosForm.abs_eq hpos i, hki, Int.abs_eq_natAbs] at h2
    exact_mod_cast h2.symm
  have h2 := hinv v
  rw [← hi, h1, ← mul_assoc, ← pow_add, show i.val + 1 + i.val = 2 * i.val + 1 by ring,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at h2
  linarith [hpos i]

/-- **Chromatic numbers from symmetric triangulations** (Section 3 of T. Müller and M. Stehlík,
arXiv:1710.01072): let `T` be a centrally symmetric triangulation of `Sᵈ` with a coloring `κ` of the
vertices by two colors, such that antipodal vertices have different colors and no `d`-simplex is
monochromatic. Let `p` map the vertices to the vertices of a graph `G`, with the same value at
antipodal vertices, such that the edges of `T` with ends of different colors go to edges of `G`.
Then `G` has chromatic number at least `d + 2`. -/
theorem le_chromaticNumber_of_antisymmetric [DecidableEq V] {W : Type*} (G : SimpleGraph W)
    (κ : V → Bool) (hκ : ∀ v, κ (T.ι v) = !κ v)
    (hmono : ∀ σ ∈ T.K, #σ = d + 1 → (∃ v ∈ σ, κ v = true) ∧ ∃ v ∈ σ, κ v = false) (p : V → W)
    (hp : ∀ v, p (T.ι v) = p v)
    (hG : ∀ v w, {v, w} ∈ T.K → κ v ≠ κ w → G.Adj (p v) (p w)) :
    ((d + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  by_contra! hlt
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1
    (Order.le_of_lt_add_one (by exact_mod_cast hlt) : G.chromaticNumber ≤ ((d + 1 : ℕ) : ℕ∞))
  let l (v : V) : ℤ := (if κ v then 1 else -1) * ((c (p v) : ℕ) + 1)
  have hsign (v : V) : (κ v = true ∧ l v = (c (p v) : ℕ) + 1) ∨
      (κ v = false ∧ l v = -((c (p v) : ℕ) + 1)) := by
    cases h : κ v <;> simp [l, h]
  obtain ⟨v, w, -, hvw, h0⟩ := T.exists_complementary_edge_of_signs l
    (fun v => by
      have h1 := hsign v
      have h2 := hsign (T.ι v)
      rw [hκ, hp] at h2
      cases h : κ v <;> simp_all)
    (fun v => by rcases hsign v with h | h <;> rw [h.2] <;> omega)
    (fun v => by
      have := (c (p v)).2
      rcases hsign v with h | h <;> rw [h.2, abs_le] <;> constructor <;> omega)
    (fun σ hσ hcard => by
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hmono σ hσ hcard
      refine ⟨⟨a, ha, ?_⟩, b, hb, ?_⟩
      · rcases hsign a with h | h
        · rw [h.2]; omega
        · simp [h.1] at ha'
      · rcases hsign b with h | h
        · simp [h.1] at hb'
        · rw [h.2]; omega)
  have hne : κ v ≠ κ w := by
    rcases hsign v with h1 | h1 <;> rcases hsign w with h2 | h2 <;> rw [h1.1, h2.1]
    · rw [h1.2, h2.2] at h0; omega
    · decide
    · decide
    · rw [h1.2, h2.2] at h0; omega
  refine c.valid (hG v w hvw hne) (Fin.ext ?_)
  rcases hsign v with h1 | h1 <;> rcases hsign w with h2 | h2 <;> rw [h1.2, h2.2] at h0 <;> omega

end CSTriangulation

end TopComb
