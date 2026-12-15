module

public import TopComb.KTheory.Clutching.Construction
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-!
# Laurent approximation of clutching functions

Atiyah, *K-Theory*, §2.2 (Laurent series); Atiyah–Bott 1964, §2. On `X × S¹`, `X` compact
Hausdorff, the finite sums `∑ⱼ aⱼ(x) zʲ` (`aⱼ ∈ C(X, ℂ)`, `j ∈ ℤ`) form a dense star subalgebra of
`C(X × S¹, ℂ)` (Stone–Weierstrass). Hence an invertible clutching function `G : X × S¹ → GL_α(ℂ)`
is uniformly approximated by Laurent polynomials, and a sufficiently close approximation stays
invertible along the straight segment (invertibility is open and `X × S¹` is compact). After
multiplication by `zⁿ`, `zⁿ G` is homotopic through invertible families to a polynomial
`∑_{k < m} zᵏ A_k(x)`.

* `TopComb.KTheory.laurentSubalgebra`: the star subalgebra of Laurent polynomials, dense by
  `laurentSubalgebra_topologicalClosure`;
* `TopComb.KTheory.polyFun`: the polynomial clutching function `∑_{k < m} zᵏ A_k(x)`;
* `TopComb.KTheory.exists_poly_homotopy`: `zⁿ G` is joined to a polynomial by a path of
  invertible families.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

variable {X : Type*} [TopologicalSpace X]
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The Laurent monomial `g(x) zʲ` on `X × S¹`. -/
def laurentMono (j : ℤ) (g : C(X, ℂ)) : C(X × Circle, ℂ) :=
  ⟨fun p => ((p.2 ^ j : Circle) : ℂ) * g p.1, by fun_prop⟩

/-- Functions on `X × S¹` that are finite sums of Laurent monomials. -/
def IsLaurentFun (F : C(X × Circle, ℂ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ) (g : ι → C(X, ℂ)),
    F = ∑ i, laurentMono (k i) (g i)

theorem isLaurentFun_mono (j : ℤ) (g : C(X, ℂ)) : IsLaurentFun (laurentMono j g) :=
  ⟨Unit, inferInstance, fun _ => j, fun _ => g, by simp⟩

theorem IsLaurentFun.add {F F' : C(X × Circle, ℂ)} (h : IsLaurentFun F)
    (h' : IsLaurentFun F') : IsLaurentFun (F + F') := by
  obtain ⟨ι, _, k, g, rfl⟩ := h
  obtain ⟨ι', _, k', g', rfl⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim k k', Sum.elim g g', by simp [Fintype.sum_sum_type]⟩

theorem laurentMono_mul (j j' : ℤ) (g g' : C(X, ℂ)) :
    laurentMono j g * laurentMono j' g' = laurentMono (j + j') (g * g') := by
  ext p
  simp only [laurentMono, ContinuousMap.mul_apply, ContinuousMap.coe_mk, _root_.zpow_add,
    Circle.coe_mul]
  ring

theorem IsLaurentFun.mul {F F' : C(X × Circle, ℂ)} (h : IsLaurentFun F)
    (h' : IsLaurentFun F') : IsLaurentFun (F * F') := by
  obtain ⟨ι, _, k, g, rfl⟩ := h
  obtain ⟨ι', _, k', g', rfl⟩ := h'
  refine ⟨ι × ι', inferInstance, fun i => k i.1 + k' i.2, fun i => g i.1 * g' i.2, ?_⟩
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  simp [laurentMono_mul]

theorem star_laurentMono (j : ℤ) (g : C(X, ℂ)) :
    star (laurentMono j g) = laurentMono (-j) (star g) := by
  ext p
  simp only [laurentMono, ContinuousMap.star_apply, ContinuousMap.coe_mk, star_mul',
    _root_.zpow_neg, Circle.coe_inv_eq_conj]
  simp only [Complex.star_def]

theorem IsLaurentFun.star {F : C(X × Circle, ℂ)} (h : IsLaurentFun F) :
    IsLaurentFun (star F) := by
  obtain ⟨ι, _, k, g, rfl⟩ := h
  exact ⟨ι, inferInstance, fun i => -k i, fun i => Star.star (g i), by
    simp [star_sum, star_laurentMono]⟩

theorem isLaurentFun_algebraMap (c : ℂ) :
    IsLaurentFun (algebraMap ℂ C(X × Circle, ℂ) c) := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => ContinuousMap.const X c, ?_⟩
  ext p; simp [laurentMono]

/-- The star subalgebra of Laurent polynomials `∑ⱼ aⱼ(x) zʲ` in `C(X × S¹, ℂ)`. -/
def laurentSubalgebra (X : Type*) [TopologicalSpace X] : StarSubalgebra ℂ C(X × Circle, ℂ) where
  carrier := {F | IsLaurentFun F}
  mul_mem' := IsLaurentFun.mul
  one_mem' := by simpa using isLaurentFun_algebraMap (X := X) 1
  add_mem' := IsLaurentFun.add
  zero_mem' := by simpa using isLaurentFun_algebraMap (X := X) 0
  algebraMap_mem' := isLaurentFun_algebraMap
  star_mem' := IsLaurentFun.star

theorem laurentSubalgebra_separatesPoints [CompactSpace X] [T2Space X] :
    (laurentSubalgebra X).SeparatesPoints := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ hne
  by_cases hz : z = z'
  · subst hz
    have hx : x ≠ x' := fun h => hne (by rw [h])
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := x))
      (isClosed_singleton (x := x')) (Set.disjoint_singleton.2 hx)
    let g : C(X, ℂ) := ⟨fun y => (f y : ℂ), by fun_prop⟩
    refine ⟨_, ⟨laurentMono 0 g, isLaurentFun_mono 0 g, rfl⟩, ?_⟩
    simp [laurentMono, g, hf0 (Set.mem_singleton x), hf1 (Set.mem_singleton x')]
  · refine ⟨_, ⟨laurentMono 1 1, isLaurentFun_mono 1 1, rfl⟩, ?_⟩
    simpa [laurentMono] using fun h => hz (Circle.ext h)

theorem laurentSubalgebra_topologicalClosure [CompactSpace X] [T2Space X] :
    (laurentSubalgebra X).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    laurentSubalgebra_separatesPoints

/-- Every continuous function on `X × S¹` is a uniform limit of Laurent polynomials. -/
theorem exists_laurentFun_near [CompactSpace X] [T2Space X] (F : C(X × Circle, ℂ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ L, IsLaurentFun L ∧ ∀ p, ‖F p - L p‖ < ε := by
  have hF : F ∈ (laurentSubalgebra X).topologicalClosure := by
    rw [laurentSubalgebra_topologicalClosure]; trivial
  obtain ⟨L, hL, hdist⟩ := Metric.mem_closure_iff.1 hF ε hε
  refine ⟨L, hL, fun p => ?_⟩
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist p).trans_lt hdist

/-! ### Uniform invertibility near an invertible family -/

/-- Near a continuous family of invertible matrices on a compact space, uniformly close matrices
are invertible. -/
theorem exists_det_ne_zero_of_near {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (G : C(Z, Matrix α α ℂ)) (hG : ∀ p, (G p).det ≠ 0) :
    ∃ δ > 0, ∀ p (M : Matrix α α ℂ), (∀ i j, ‖M i j - G p i j‖ < δ) → M.det ≠ 0 := by
  set B : Set (Matrix α α ℂ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  set K : Set (Z × Matrix α α ℂ) := (Set.univ ×ˢ B) ∩ {q | (G q.1 + q.2).det = 0}
  have hK : IsCompact K := (isCompact_univ.prod hB).inter_right
    (isClosed_eq (Continuous.matrix_det ((G.continuous.comp continuous_fst).add continuous_snd))
      continuous_const)
  have hf : Continuous fun q : Z × Matrix α α ℂ => ∑ i, ∑ j, ‖q.2 i j‖ := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp
      continuous_snd))
  have hmemB : ∀ D : Matrix α α ℂ, (∀ i j, ‖D i j‖ < 1) → D ∈ B := fun D hD =>
    Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => by
      simpa using (hD i j).le
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, one_pos, fun p M hM => fun h0 => ?_⟩
    have : (p, M - G p) ∈ K := ⟨⟨trivial, hmemB _ fun i j => by simpa using hM i j⟩,
      by simp [h0]⟩
    rw [hK0] at this; exact this
  · obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hKne hf.continuousOn
    set f₀ := ∑ i, ∑ j, ‖q₀.2 i j‖
    have hf₀ : 0 < f₀ := by
      rcases (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        norm_nonneg (q₀.2 i j) : 0 ≤ f₀).lt_or_eq with h | h
      · exact h
      · exfalso
        have hD : q₀.2 = 0 := by
          ext i j
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg
            fun j _ => norm_nonneg (q₀.2 i j)).1 h.symm i (Finset.mem_univ _)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (q₀.2 i j)).1 h1 j
            (Finset.mem_univ _)
          simpa using h2
        have := hq₀.2
        simp only [Set.mem_ofPred_eq, hD, add_zero] at this
        exact hG _ this
    set c : ℝ := (Fintype.card α : ℝ) ^ 2 + 1
    have hc : 0 < c := by positivity
    refine ⟨min 1 (f₀ / c), lt_min one_pos (div_pos hf₀ hc), fun p M hM h0 => ?_⟩
    have hmem : (p, M - G p) ∈ K := ⟨⟨trivial, hmemB _ fun i j => by
      simpa using (hM i j).trans_le (min_le_left _ _)⟩, by simp [h0]⟩
    have hle := hmin hmem
    simp only at hle
    have hlt : ∑ i, ∑ j, ‖(M - G p) i j‖ < f₀ := by
      calc ∑ i, ∑ j, ‖(M - G p) i j‖ ≤ ∑ _i : α, ∑ _j : α, f₀ / c := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            simpa using ((hM i j).trans_le (min_le_right _ _)).le
        _ = (Fintype.card α : ℝ) ^ 2 * (f₀ / c) := by simp [sq, mul_assoc]
        _ < f₀ := by
            rw [mul_div_assoc', div_lt_iff₀ hc]
            nlinarith
    exact (not_le.2 hlt) hle

/-! ### Polynomial clutching functions -/

/-- The polynomial clutching function `∑_{k < m} zᵏ A_k(x)`. -/
def polyFun (A : ℕ → C(X, Matrix α α ℂ)) (m : ℕ) : C(X × Circle, Matrix α α ℂ) :=
  ⟨fun p => ∑ k ∈ Finset.range m, ((p.2 : ℂ) ^ k) • A k p.1,
    continuous_finsetSum _ fun k _ => (by fun_prop : Continuous fun p : X × Circle =>
      ((p.2 : ℂ) ^ k)).smul ((A k).continuous.comp continuous_fst)⟩

omit [Fintype α] [DecidableEq α] in
theorem polyFun_apply (A : ℕ → C(X, Matrix α α ℂ)) (m : ℕ) (p : X × Circle) :
    polyFun A m p = ∑ k ∈ Finset.range m, ((p.2 : ℂ) ^ k) • A k p.1 := rfl

omit [DecidableEq α] in
/-- **Laurent approximation**: for every `G` and `ε > 0` there are `n` and a polynomial
`P = ∑_{k < m} zᵏ A_k` with `|zⁿ G - P| < ε` entrywise. -/
theorem exists_polyFun_near [CompactSpace X] [T2Space X] (G : C(X × Circle, Matrix α α ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n m : ℕ) (A : ℕ → C(X, Matrix α α ℂ)), ∀ p i j,
      ‖((p.2 : ℂ) ^ n • G p) i j - polyFun A m p i j‖ < ε := by
  -- entrywise Laurent approximations
  have h := fun i j => exists_laurentFun_near
    (⟨fun p => G p i j, (G.continuous.matrix_elem i j)⟩ : C(X × Circle, ℂ)) hε
  choose L hL hLε using h
  choose ι hι k g hkg using hL
  -- the shift `n` bounds all exponents
  set n : ℕ := Finset.univ.sup fun ij : α × α => Finset.univ.sup fun t : ι ij.1 ij.2 =>
    (k ij.1 ij.2 t).natAbs
  have hn : ∀ i j t, (k i j t).natAbs ≤ n := fun i j t => by
    refine le_trans ?_ (Finset.le_sup (f := fun ij : α × α => Finset.univ.sup
      fun t : ι ij.1 ij.2 => (k ij.1 ij.2 t).natAbs) (Finset.mem_univ (i, j)))
    exact Finset.le_sup (f := fun t : ι i j => (k i j t).natAbs) (Finset.mem_univ t)
  -- the degree of each monomial after the shift
  set d : ∀ i j, ι i j → ℕ := fun i j t => (n + k i j t).toNat
  have hd : ∀ i j t, ((d i j t : ℕ) : ℤ) = n + k i j t := fun i j t => by
    have := hn i j t
    simp only [d]
    rw [Int.toNat_of_nonneg (by omega)]
  -- coefficients grouped by degree
  let A : ℕ → C(X, Matrix α α ℂ) := fun e =>
    ⟨fun x => Matrix.of fun i j => ∑ t ∈ Finset.univ.filter (fun t => d i j t = e), g i j t x,
      continuous_matrix fun i j => continuous_finsetSum _ fun t _ => (g i j t).continuous⟩
  refine ⟨n, 2 * n + 1, A, fun p i j => ?_⟩
  have hentry : polyFun A (2 * n + 1) p i j =
      ∑ t, ((p.2 : ℂ) ^ (d i j t)) * g i j t p.1 := by
    simp only [polyFun_apply, Matrix.sum_apply, Matrix.smul_apply, A, ContinuousMap.coe_mk,
      Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => d i j t) (t := Finset.range (2 * n + 1))
      (fun t _ => by
        have := hn i j t
        have := hd i j t
        simp only [Finset.mem_range]; omega)]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.1 ht).2]
  have hshift : ((p.2 : ℂ) ^ n • G p) i j - polyFun A (2 * n + 1) p i j =
      (p.2 : ℂ) ^ n * (G p i j - L i j p) := by
    rw [hentry, hkg i j, Matrix.smul_apply, smul_eq_mul, mul_sub]
    congr 1
    rw [ContinuousMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [laurentMono, ContinuousMap.coe_mk]
    rw [← mul_assoc]
    congr 1
    have h1 : ((p.2 : ℂ) ^ (d i j t)) = (p.2 : ℂ) ^ (((d i j t : ℕ) : ℤ)) := (zpow_natCast _ _).symm
    rw [h1, hd i j t, zpow_add₀ (Circle.coe_ne_zero _), zpow_natCast]
    simp
  rw [hshift, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  exact hLε i j p

/-- **Polynomial approximation of clutching functions**: `zⁿ G` is joined to a polynomial
clutching function by a path of invertible families. -/
theorem exists_poly_homotopy [CompactSpace X] [T2Space X] (G : C(X × Circle, Matrix α α ℂ))
    (hG : ∀ p, (G p).det ≠ 0) :
    ∃ (n m : ℕ) (A : ℕ → C(X, Matrix α α ℂ)) (H : C(unitInterval × X × Circle, Matrix α α ℂ)),
      (∀ q, (H q).det ≠ 0) ∧ (∀ p, H (0, p) = (p.2 : ℂ) ^ n • G p) ∧
      ∀ p, H (1, p) = polyFun A m p := by
  obtain ⟨δ, hδ, hnear⟩ := exists_det_ne_zero_of_near G hG
  obtain ⟨n, m, A, hA⟩ := exists_polyFun_near G hδ
  let H : C(unitInterval × X × Circle, Matrix α α ℂ) :=
    ⟨fun q => (1 - (q.1 : ℝ)) • ((q.2.2 : ℂ) ^ n • G q.2) + (q.1 : ℝ) • polyFun A m q.2, by
      refine Continuous.add ?_ ?_
      · exact (by fun_prop : Continuous fun q : unitInterval × X × Circle => 1 - (q.1 : ℝ)).smul
          ((by fun_prop : Continuous fun q : unitInterval × X × Circle =>
            (q.2.2 : ℂ) ^ n).smul (G.continuous.comp continuous_snd))
      · exact (by fun_prop : Continuous fun q : unitInterval × X × Circle => (q.1 : ℝ)).smul
          ((polyFun A m).continuous.comp continuous_snd)⟩
  refine ⟨n, m, A, H, fun q => ?_, fun p => by simp [H], fun p => by simp [H]⟩
  obtain ⟨s, p⟩ := q
  set w : ℂ := (p.2 : ℂ) ^ n
  have hw : w ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have hwn : ‖w‖ = 1 := by simp [w]
  set M : Matrix α α ℂ := (1 - (s : ℝ)) • G p + (s : ℝ) • (w⁻¹ • polyFun A m p)
  have hHM : H (s, p) = w • M := by
    simp only [H, ContinuousMap.coe_mk, M, smul_add, smul_comm w (_ : ℝ), smul_smul,
      mul_inv_cancel₀ hw, one_smul]
    rfl
  rw [hHM, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ hw) (hnear p M fun i j => ?_)
  have h1 : M i j - G p i j = (s : ℝ) • (w⁻¹ * (polyFun A m p i j - (w • G p) i j)) := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hw]
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [h1, norm_smul, norm_mul, norm_inv, hwn, inv_one, one_mul, norm_sub_rev]
  calc ‖(s : ℝ)‖ * ‖(w • G p) i j - polyFun A m p i j‖ ≤ 1 * ‖(w • G p) i j -
        polyFun A m p i j‖ := by
        gcongr
        rw [Real.norm_of_nonneg s.2.1]; exact s.2.2
    _ < δ := by rw [one_mul]; exact hA p i j

end TopComb.KTheory
