module

public import TopComb.Index.MycielskiBoxComplex
public import TopComb.Index.BorsukGraph

/-!
# Stiebitz's theorem on generalized Mycielski graphs and the Borsuk–Ulam theorem

T. Müller and M. Stehlík, *Generalised Mycielski graphs and the Borsuk–Ulam theorem*, Electron.
J. Combin. 26 (2019), arXiv:1710.01072. Let `𝓜_k` be the set of all graphs obtained from `K₂` by
`k - 2` generalized Mycielski constructions `G ↦ M_r(G)`, where `r ≥ 1` may change from step to step
(`TopComb.IsIteratedMycielski k`).

* `TopComb.IsIteratedMycielski.le_chromaticNumber`: every graph in `𝓜_k` has chromatic number at
  least `k` (M. Stiebitz), and `TopComb.IsIteratedMycielski.chromaticNumber_eq`: it is equal to `k`.
* `TopComb.exists_isIteratedMycielski_almost_antipodal`: for `δ > 0` some graph in `𝓜_{n+2}` has an
  injective map `f` of its vertices to `Sⁿ` with `‖f u + f v‖ < δ` for all edges `{u, v}`;
  `TopComb.exists_isIteratedMycielski_hom_borsukGraph` places it in a Borsuk graph.
* `TopComb.not_exists_odd_map_of_not_colorable`: the Borsuk–Ulam theorem for maps `Sᵐ⁺¹ → Sᵐ`
  follows from the theorem of Stiebitz for the graphs in `𝓜_{m+3}`.
* `TopComb.IsIteratedMycielski.not_colorable_of_not_exists_odd_map`: conversely, the theorem of
  Stiebitz for `𝓜_{m+2}` follows from the Borsuk–Ulam theorem for maps `Sᵐ⁺¹ → Sᵐ`.
* `TopComb.forall_le_chromaticNumber_iff_forall_not_exists_odd_map`: the equivalence.

In the placement the level of `M_r(G)` next to the vertex `z` lies close to a pole of `Sⁿ⁺¹`, the
levels approach the equator with alternating signs of the last coordinate, and the last level, a
copy of `G`, lies on the equator `Sⁿ`. For the converse direction an odd map from `Sᵐ⁺¹` to the box
complex of a graph in `𝓜_{m+2}` is composed with the odd map given by a coloring.
-/

@[expose] public section

noncomputable section

open Finset Real TopComb.Examples

namespace TopComb

/-! ### The graphs -/

section Levels

variable {V : Type*} {G : SimpleGraph V} {r : ℕ}

/-- With the levels counted from the copy of `G`, as in arXiv:1710.01072: the vertices `(u, i)` and
`(v, j)` of `M_r(G)` are adjacent if `{u, v}` is an edge of `G` and `i = j = 0` or `|i - j| = 1`. -/
theorem mycielskiGraph_adj_rev (u v : V) (i j : Fin r) :
    (mycielskiGraph r G).Adj (some (u, i.rev)) (some (v, j.rev)) ↔
      G.Adj u v ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  change (G.Adj u v ∧ Mycielski.LevelAdj r i.rev j.rev) ↔ _
  refine and_congr_right fun _ => ?_
  unfold Mycielski.LevelAdj
  simp only [Fin.val_rev]
  omega

/-- With the levels counted from the copy of `G`, as in arXiv:1710.01072: the vertex `z` is adjacent
to the vertices of the level `r - 1`. -/
theorem mycielskiGraph_adj_none_rev (u : V) (i : Fin r) :
    (mycielskiGraph r G).Adj (some (u, i.rev)) none ↔ i.val + 1 = r := by
  change (i.rev : ℕ) = 0 ↔ _
  rw [Fin.val_rev]
  omega

end Levels

/-- The set `𝓜_k` of generalized Mycielski graphs: the graphs isomorphic to a graph obtained from
`K₂` by `k - 2` generalized Mycielski constructions `M_r`, where `r ≥ 1` may change from step to
step. -/
inductive IsIteratedMycielski : ℕ → ∀ {V : Type}, SimpleGraph V → Prop
  | base : IsIteratedMycielski 2 (⊤ : SimpleGraph (Fin 2))
  | step {k : ℕ} {V : Type} {G : SimpleGraph V} (r : ℕ) (hr : 1 ≤ r)
      (h : IsIteratedMycielski k G) : IsIteratedMycielski (k + 1) (mycielskiGraph r G)
  | iso {k : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
      (h : IsIteratedMycielski k G) : IsIteratedMycielski k H

namespace IsIteratedMycielski

variable {k : ℕ} {V : Type} {G : SimpleGraph V}

theorem two_le (h : IsIteratedMycielski k G) : 2 ≤ k := by
  induction h with
  | base => exact le_rfl
  | step r hr h ih => omega
  | iso e h ih => exact ih

theorem finite (h : IsIteratedMycielski k G) : Finite V := by
  induction h with
  | base => infer_instance
  | step r hr h ih => infer_instance
  | iso e h ih => exact Finite.of_equiv _ e.toEquiv

/-- A graph in `𝓜_k` is isomorphic to a finite graph `H` with `coind B₀(H) ≥ k - 1`. -/
theorem exists_coindexGE (h : IsIteratedMycielski k G) : ∀ d, d + 1 = k →
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      CoindexGE (BoxComplex.involution H) d ∧ Nonempty (H ≃g G) := by
  induction h with
  | base =>
    rintro d hd
    obtain rfl : d = 1 := by omega
    exact ⟨Fin 2, inferInstance, ⊤, BoxComplex.clique_coindex _ id fun i j hij => hij, ⟨.refl⟩⟩
  | @step k V G r hr h ih =>
    rintro d hd
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := h.two_le; omega⟩
    have := h.finite
    let := Fintype.ofFinite V
    obtain ⟨W, _, H, hH, ⟨f⟩⟩ := ih e (by omega)
    refine ⟨_, inferInstance, _, BoxComplex.coindexGE_mycielskiGraph hr hH, ⟨⟨Equiv.optionCongr
      (Equiv.prodCongr f.toEquiv (Equiv.refl _)), ?_⟩⟩⟩
    rintro (_ | ⟨u, i⟩) (_ | ⟨v, j⟩)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact and_congr_left fun _ => f.map_adj_iff
  | iso e h ih =>
    rintro d hd
    obtain ⟨W, _, H, hH, ⟨f⟩⟩ := ih d hd
    exact ⟨W, _, H, hH, ⟨f.trans e⟩⟩

theorem colorable (h : IsIteratedMycielski k G) : G.Colorable k := by
  induction h with
  | base => exact ⟨SimpleGraph.Coloring.mk id fun h => h⟩
  | step r hr h ih => exact colorable_mycielskiGraph r ih
  | iso e h ih => exact ih.of_hom e.symm.toHom

/-- **Stiebitz's theorem**: a graph obtained from `K₂` by `k - 2` generalized Mycielski
constructions has chromatic number at least `k` (M. Stiebitz; Theorem 1.1 of T. Müller and
M. Stehlík, arXiv:1710.01072). -/
theorem le_chromaticNumber (h : IsIteratedMycielski k G) : (k : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by have := h.two_le; omega⟩
  obtain ⟨W, _, H, hH, ⟨f⟩⟩ := h.exists_coindexGE d rfl
  have := BoxComplex.coindexGE_succ_le_chromaticNumber H hH
  exact (by exact_mod_cast this : ((d + 1 : ℕ) : ℕ∞) ≤ H.chromaticNumber).trans
    (SimpleGraph.chromaticNumber_mono_of_hom f.toHom)

/-- The chromatic number of a graph obtained from `K₂` by `k - 2` generalized Mycielski
constructions is `k`. -/
theorem chromaticNumber_eq (h : IsIteratedMycielski k G) : G.chromaticNumber = k :=
  le_antisymm h.colorable.chromaticNumber_le h.le_chromaticNumber

/-- Stiebitz's theorem for `𝓜_{m+2}` from the Borsuk–Ulam theorem for maps `Sᵐ⁺¹ → Sᵐ`: an odd map
from `Sᵐ⁺¹` to the box complex and a coloring with `m + 1` colors give an odd map `Sᵐ⁺¹ → Sᵐ`
(arXiv:1710.01072, the implication from Theorem 1.2 to Theorem 1.1). -/
theorem not_colorable_of_not_exists_odd_map {m : ℕ}
    (hBU : ¬ ∃ g : C(Sphere (m + 1), Sphere m), ∀ x, g (-x) = -g x)
    (h : IsIteratedMycielski (m + 2) G) : ¬ G.Colorable (m + 1) := by
  intro hc
  obtain ⟨W, _, H, ⟨a, ha⟩, ⟨f⟩⟩ := h.exists_coindexGE (m + 1) rfl
  obtain ⟨c⟩ := hc.of_hom f.toHom
  obtain ⟨b, hb1, hb⟩ := BoxComplex.coloring_index H c
  refine hBU ⟨⟨fun x => ⟨b (a x), mem_sphere_zero_iff_norm.2 (hb1 _)⟩,
    (b.continuous.comp a.continuous).subtype_mk _⟩, fun x => Subtype.ext ?_⟩
  exact (congrArg b (ha x)).trans (hb _)

end IsIteratedMycielski

/-! ### Almost antipodal placements -/

namespace MycielskiPlacement

/-- The point of `ℝⁿ⁺²` with first coordinates `x` and last coordinate `b`. -/
def pt {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (b : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x b)

variable {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) (b c : ℝ)

@[simp] theorem pt_castSucc (i : Fin (n + 1)) : pt x b i.castSucc = x i := by simp [pt]

@[simp] theorem pt_last : pt x b (Fin.last (n + 1)) = b := by simp [pt]

theorem pt_add : pt x b + pt y c = pt (x + y) (b + c) := by
  ext i
  induction i using Fin.lastCases <;> simp

theorem norm_pt_sq : ‖pt x b‖ ^ 2 = ‖x‖ ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

theorem norm_pt_le : ‖pt x b‖ ≤ ‖x‖ + |b| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_pt_sq, add_sq, sq_abs]
  nlinarith [mul_nonneg (norm_nonneg x) (abs_nonneg b)]

/-- For points `x, y` of the unit sphere, `dist x y ^ 2 = 4 - ‖x + y‖ ^ 2`. -/
theorem dist_sq (x y : Sphere n) : dist x y ^ 2 = 4 - ‖x.val + y.val‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ x.val y.val
  rw [mem_sphere_zero_iff_norm.1 x.property, mem_sphere_zero_iff_norm.1 y.property] at h
  rw [Subtype.dist_eq, dist_eq_norm]
  linarith

/-- The angle of the level `j` of `M_r(G)`, measured from the pole. -/
def angle (r j : ℕ) : ℝ := π * (j + 1) / (2 * r)

theorem angle_pos {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : 0 < angle r j := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  have := pi_pos
  unfold angle
  positivity

theorem angle_le {r j : ℕ} (hj : j < r) : angle r j ≤ π / 2 := by
  have h1 : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have h2 : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  unfold angle
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [pi_pos]

theorem angle_succ (r j : ℕ) : angle r (j + 1) = angle r j + angle r 0 := by
  unfold angle
  push_cast
  ring

theorem angle_last {r : ℕ} (hr : 1 ≤ r) {j : ℕ} (hj : j + 1 = r) : angle r j = π / 2 := by
  have h1 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have h2 : (j : ℝ) + 1 = r := by exact_mod_cast hj
  unfold angle
  rw [h2]
  field_simp

variable {V : Type*} (f : V → Sphere n) (r : ℕ)

/-- The placement of the vertices of `M_r(G)` in `ℝⁿ⁺²`: the vertex `z` is the north pole, and
`(v, j)` lies at the angle `angle r j` from a pole, above or below the point `f v`. -/
def place : Option (V × Fin r) → EuclideanSpace ℝ (Fin (n + 2))
  | none => pt 0 1
  | some p => pt (sin (angle r p.2) • (f p.1).val) ((-1) ^ (p.2.val + 1) * cos (angle r p.2))

theorem norm_place (p : Option (V × Fin r)) : ‖place f r p‖ = 1 := by
  have h : ‖place f r p‖ ^ 2 = 1 := by
    rcases p with _ | ⟨v, j⟩
    · simp [place, norm_pt_sq]
    · simp only [place, norm_pt_sq, norm_smul, mem_sphere_zero_iff_norm.1 (f v).property, mul_one,
        mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul]
      rw [pow_mul', neg_one_sq, one_pow, one_mul, sin_sq_add_cos_sq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem place_injective (hf : Function.Injective f) : Function.Injective (place f r) := by
  have hcos (v : V) (j : Fin r) : |place f r (some (v, j)) (Fin.last (n + 1))| =
      cos (angle r j) := by
    have h1 := angle_pos (r := r) (by have := j.2; omega) j
    simp only [place, pt_last, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], angle_le j.2⟩)
  have hlt (j : Fin r) : cos (angle r j) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (angle_le j.2)
      (angle_pos (by have := j.2; omega) j)
  have hnone (v : V) (j : Fin r) : place f r none ≠ place f r (some (v, j)) := fun h => by
    have h1 := hcos v j
    rw [← h] at h1
    have h2 := hlt j
    simp only [place, pt_last, abs_one] at h1
    linarith
  rintro (_ | ⟨u, i⟩) (_ | ⟨v, j⟩) h
  · rfl
  · exact (hnone v j h).elim
  · exact (hnone u i h.symm).elim
  · have hr : 1 ≤ r := by have := j.2; omega
    have h1 : cos (angle r i) = cos (angle r j) := by rw [← hcos u i, ← hcos v j, h]
    have hmem (l : Fin r) : angle r l ∈ Set.Icc 0 π :=
      ⟨(angle_pos hr l).le, by linarith [angle_le l.2, pi_pos]⟩
    have h2 := injOn_cos (hmem i) (hmem j) h1
    have h3 : i = j := by
      have h4 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      unfold angle at h2
      field_simp at h2
      exact Fin.ext (by exact_mod_cast add_right_cancel h2)
    subst h3
    have h5 : sin (angle r i) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (angle_pos hr i) (by linarith [angle_le i.2, pi_pos])).ne'
    have h6 : u = v := hf (Subtype.ext (by
      ext l
      have h7 := congrArg (fun w => w l.castSucc) h
      simpa [place, h5] using h7))
    rw [h6]

/-- Adjacent vertices of `M_r(G)` are almost antipodal if this holds for `G` and `r` is large. -/
theorem norm_place_add_lt {G : SimpleGraph V} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ u v, G.Adj u v → ‖(f u).val + (f v).val‖ < δ) {p q : Option (V × Fin r)}
    (h : (mycielskiGraph r G).Adj p q) : ‖place f r p + place f r q‖ < δ + 2 * angle r 0 := by
  have hnorm (v : V) : ‖(f v).val‖ = 1 := mem_sphere_zero_iff_norm.1 (f v).property
  have hpole (v : V) (j : Fin r) (hj : j.val = 0) :
      ‖place f r none + place f r (some (v, j))‖ < δ + 2 * angle r 0 := by
    have h0 := angle_pos (r := r) (by have := j.2; omega) 0
    simp only [place, pt_add, hj, zero_add, pow_one, neg_mul, one_mul]
    refine (norm_pt_le _ _).trans_lt ?_
    rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs]
    have h1 := abs_sin_sub_sin_le (angle r 0) 0
    have h2 := abs_cos_sub_cos_le 0 (angle r 0)
    rw [sin_zero, sub_zero, sub_zero, abs_of_pos h0] at h1
    rw [cos_zero, zero_sub, abs_neg, abs_of_pos h0] at h2
    rw [← sub_eq_add_neg]
    linarith
  have hstep (u v : V) (huv : G.Adj u v) (i j : Fin r) (hij : i.val + 1 = j.val) :
      ‖place f r (some (u, i)) + place f r (some (v, j))‖ < δ + 2 * angle r 0 := by
    have h0 := angle_pos (r := r) (by have := j.2; omega) 0
    have hθ : angle r j = angle r i + angle r 0 := by rw [← hij, angle_succ]
    have hd : |angle r i - angle r j| = angle r 0 := by
      rw [hθ, sub_add_cancel_left, abs_neg, abs_of_pos h0]
    simp only [place, pt_add]
    refine (norm_pt_le _ _).trans_lt ?_
    have h1 := abs_sin_sub_sin_le (angle r i) (angle r j)
    have h2 := abs_cos_sub_cos_le (angle r i) (angle r j)
    rw [hd] at h1 h2
    have h3 : (-1) ^ (i.val + 1) * cos (angle r i) + (-1) ^ (j.val + 1) * cos (angle r j) =
        (-1) ^ (i.val + 1) * (cos (angle r i) - cos (angle r j)) := by
      rw [← hij, pow_succ (-1 : ℝ) (i.val + 1)]
      ring
    have h4 : sin (angle r i) • (f u).val + sin (angle r j) • (f v).val =
        sin (angle r i) • ((f u).val + (f v).val) +
          (sin (angle r j) - sin (angle r i)) • (f v).val := by
      rw [smul_add, sub_smul]
      abel
    rw [h3, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h4]
    have h5 := norm_add_le (sin (angle r i) • ((f u).val + (f v).val))
      ((sin (angle r j) - sin (angle r i)) • (f v).val)
    rw [norm_smul, norm_smul, hnorm, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm] at h5
    have h6 := mul_le_mul_of_nonneg_right (abs_sin_le_one (angle r i))
      (norm_nonneg ((f u).val + (f v).val))
    linarith [hf u v huv]
  rcases p with _ | ⟨u, i⟩ <;> rcases q with _ | ⟨v, j⟩
  · exact (Mycielski.adj_none_none h).elim
  · exact hpole v j h
  · rw [add_comm (place f r _)]
    exact hpole u i h
  · obtain ⟨huv, hij | hij | ⟨hi, hj⟩⟩ := h
    · exact hstep u v huv i j hij
    · rw [add_comm (place f r _)]
      exact hstep v u huv.symm j i hij
    · have hr : 1 ≤ r := by omega
      simp only [place, pt_add, angle_last hr hi, angle_last hr hj, sin_pi_div_two, cos_pi_div_two,
        one_smul, mul_zero, add_zero]
      refine (norm_pt_le _ _).trans_lt ?_
      rw [abs_zero, add_zero]
      linarith [hf u v huv, angle_pos hr 0]

end MycielskiPlacement

open MycielskiPlacement in
/-- **Generalized Mycielski graphs on spheres** (Lemma 4.1 of T. Müller and M. Stehlík,
arXiv:1710.01072): for every `n` and `δ > 0` some graph in `𝓜_{n+2}` has a map `f` of its vertices
to `Sⁿ` such that `‖f u + f v‖ < δ` for every edge `{u, v}`. The map can be chosen injective. -/
theorem exists_isIteratedMycielski_almost_antipodal (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Type) (G : SimpleGraph V) (f : V → Sphere n), IsIteratedMycielski (n + 2) G ∧
      Function.Injective f ∧ ∀ u v, G.Adj u v → ‖(f u).val + (f v).val‖ < δ := by
  induction n generalizing δ with
  | zero =>
    let e : Sphere 0 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have he : e ≠ -e := fun h => by
      have := congrArg (fun x : Sphere 0 => x.val 0) h
      simp [e] at this
      linarith
    refine ⟨Fin 2, ⊤, ![e, -e], .base, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  | succ n ih =>
    obtain ⟨V, G, f, hG, hinj, hf⟩ := ih (half_pos hδ)
    obtain ⟨r, hr⟩ := exists_nat_gt (2 * π / δ)
    have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
    have hr1 : 1 ≤ r := by exact_mod_cast hr0
    refine ⟨_, mycielskiGraph r G, fun p => ⟨place f r p, mem_sphere_zero_iff_norm.2
      (norm_place f r p)⟩, .step r hr1 hG, fun p q h => place_injective f r hinj
      (congrArg Subtype.val h), fun p q h => (norm_place_add_lt f r (half_pos hδ) hf h).trans_le ?_⟩
    have h1 : angle r 0 * 4 ≤ δ := by
      unfold angle
      rw [div_lt_iff₀ hδ] at hr
      rw [Nat.cast_zero, zero_add, mul_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- Some graph in `𝓜_{n+2}` is a subgraph of the Borsuk graph `BG(n, √(4 - δ²))` (Lemma 4.1 of
T. Müller and M. Stehlík, arXiv:1710.01072). -/
theorem exists_isIteratedMycielski_hom_borsukGraph (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Type) (G : SimpleGraph V) (f : G →g borsukGraph n √(4 - δ ^ 2)),
      IsIteratedMycielski (n + 2) G ∧ Function.Injective f := by
  obtain ⟨V, G, f, hG, hinj, hf⟩ := exists_isIteratedMycielski_almost_antipodal n hδ
  refine ⟨V, G, ⟨f, fun {u v} huv => ⟨hinj.ne huv.ne, ?_⟩⟩, hG, hinj⟩
  rw [Real.sqrt_le_left dist_nonneg, MycielskiPlacement.dist_sq]
  linarith [pow_lt_pow_left₀ (hf u v huv) (norm_nonneg _) two_ne_zero]

/-! ### The equivalence -/

/-- **The Borsuk–Ulam theorem from Stiebitz's theorem** (Section 4 of T. Müller and M. Stehlík,
arXiv:1710.01072): if no graph in `𝓜_{m+3}` has a proper coloring with `m + 2` colors, then there
is no continuous map `f : Sᵐ⁺¹ → Sᵐ` with `f (-x) = -f x`. -/
theorem not_exists_odd_map_of_not_colorable {m : ℕ}
    (hS : ∀ (V : Type) (G : SimpleGraph V), IsIteratedMycielski (m + 3) G → ¬ G.Colorable (m + 2)) :
    ¬ ∃ g : C(Sphere (m + 1), Sphere m), ∀ x, g (-x) = -g x := by
  rintro ⟨g, hg⟩
  obtain ⟨α, hα, hcol⟩ := exists_colorable_borsukGraph m
  set β : ℝ := max α 0
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hβ2 : β < 2 := max_lt hα two_pos
  obtain ⟨η, hη0, hη, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ^ 2 ≤ 4 - β ^ 2 ∧ η < 2 := by
    refine ⟨√(4 - β ^ 2) / 2, ?_, ?_, ?_⟩
    · have : 0 < 4 - β ^ 2 := by nlinarith
      positivity
    · rw [div_pow, Real.sq_sqrt (by nlinarith)]
      nlinarith
    · rw [div_lt_iff₀ two_pos, Real.sqrt_lt' (by norm_num)]
      nlinarith
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη0
  obtain ⟨V, G, f, hG, -, hf⟩ := exists_isIteratedMycielski_almost_antipodal (m + 1) hδ0
  refine hS V G hG ((hcol β (le_max_left _ _)).of_hom ⟨fun v => g (f v), fun {u v} huv => ?_⟩)
  have h1 : dist (f u) (-f v) < δ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    simpa using hf u v huv
  have h2 := hδ h1
  rw [hg, Subtype.dist_eq, dist_eq_norm] at h2
  have h3 : ‖(g (f u)).val + (g (f v)).val‖ < η := by simpa using h2
  have h4 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
  have h5 := MycielskiPlacement.dist_sq (g (f u)) (g (f v))
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, dist_self] at h5
    rw [h] at h4
    nlinarith
  · exact le_of_sq_le_sq (by linarith) dist_nonneg

/-- **Stiebitz's theorem is equivalent to the Borsuk–Ulam theorem** (T. Müller and M. Stehlík,
arXiv:1710.01072): the graphs in `𝓜_k` have chromatic number at least `k` for all `k` if and only
if for no `m` there is a continuous map `f : Sᵐ⁺¹ → Sᵐ` with `f (-x) = -f x`. The two implications
are derived separately, from `not_exists_odd_map_of_not_colorable` and
`IsIteratedMycielski.not_colorable_of_not_exists_odd_map`. -/
theorem forall_le_chromaticNumber_iff_forall_not_exists_odd_map :
    (∀ (k : ℕ) (V : Type) (G : SimpleGraph V), IsIteratedMycielski k G →
        (k : ℕ∞) ≤ G.chromaticNumber) ↔
      ∀ m : ℕ, ¬ ∃ g : C(Sphere (m + 1), Sphere m), ∀ x, g (-x) = -g x := by
  refine ⟨fun h m => not_exists_odd_map_of_not_colorable fun V G hG hc => ?_,
    fun h k V G hG => ?_⟩
  · have := (h _ V G hG).trans hc.chromaticNumber_le
    have : m + 3 ≤ m + 2 := by exact_mod_cast this
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by have := hG.two_le; omega⟩
    by_contra! hlt
    refine hG.not_colorable_of_not_exists_odd_map (h m) ?_
    exact SimpleGraph.chromaticNumber_le_iff_colorable.1
      (Order.le_of_lt_add_one (by exact_mod_cast hlt))

/-- **The Borsuk–Ulam theorem** (Theorem 1.2 of arXiv:1710.01072): there is no continuous map
`f : Sᵐ⁺¹ → Sᵐ` with `f (-x) = -f x`. It is stated here as a consequence of Stiebitz's theorem; the
proof of `IsIteratedMycielski.le_chromaticNumber` in this library uses the Borsuk–Ulam theorem. -/
theorem not_exists_odd_map_sphere (m : ℕ) :
    ¬ ∃ g : C(Sphere (m + 1), Sphere m), ∀ x, g (-x) = -g x :=
  forall_le_chromaticNumber_iff_forall_not_exists_odd_map.1
    (fun _ _ _ h => h.le_chromaticNumber) m

end TopComb
