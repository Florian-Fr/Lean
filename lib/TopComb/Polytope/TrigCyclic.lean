module

public import TopComb.Polytope.Cyclic
public import TopComb.Circle.TrigPoly

/-!
# The trigonometric cyclic polytope

`trigCyclicPts N d` lists the points `γ̃_{2d}(v/n)`, `v = 0, …, N`, `n = N + 1`, of the
trigonometric moment curve `γ̃_{2d}(t) = (cos 2πt, sin 2πt, …, cos 2πdt, sin 2πdt)`
(`TopComb.Circle.trigMomentCurve`). Their convex hull is the trigonometric form of the cyclic
polytope `C_{2d}(n)` (Section 5 of arXiv:1410.4336).

Gale's correspondence (Proposition 5.4 of arXiv:1410.4336): with `θ = π (t + 1/(2n))`, the node
`v/n` goes to the angle `θ_v = π (2v + 1)/(2n) ∈ (0, π)` (`nodeAngle`), and the functions
`c + ⟪z, γ̃_{2d}(t)⟫` agree at the nodes with the functions `sin^{2d} θ · Q(u)`, `u = -cot θ`,
`Q` a real polynomial of degree at most `2d`. Since `sin θ_v > 0`, supporting functionals of the
points `γ̃_{2d}(v/n)` correspond to supporting functionals of the points of the moment curve with
parameters `u_v = -cot θ_v` (`cotParam`).

* `strictMono_cotParam`: the parameters `u_v` increase;
* `mem_boundaryCx_trigCyclicPts_iff`, `isExactFace_trigCyclicPts_iff`: for `2d + 1 ≤ n`, the
  trigonometric cyclic polytope and the cyclic polytope `C_{2d}(n)` with parameters `u_v` have the
  same faces;
* `isNeighborly_trigCyclicPts`, `isSimplicialConfig_trigCyclicPts`: it is `d`-neighborly and
  simplicial;
* `zero_mem_interior_hull_trigCyclicPts`: the origin, the centroid of the points, is an interior
  point.

The correspondence of the two families of functions: `cos^k θ sin^{2d-k} θ` is a trigonometric
polynomial of degree `2d` in `θ` with frequencies of the parity of `2d`, which gives
`sin^{2d} θ · Q(-cot θ)` as a function `c + ⟪z, γ̃_{2d}(t)⟫`. Both families have dimension
`2d + 1` at the `n ≥ 2d + 1` nodes (a polynomial of degree at most `2d` with `2d + 1` roots
vanishes), so they agree there, and the points `γ̃_{2d}(v/n)` lie on no affine hyperplane.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Real Submodule

namespace TopComb.Polytope

/-- The points `γ̃_{2d}(v/(N + 1))`, `v = 0, …, N`, of the trigonometric moment curve. -/
def trigCyclicPts (N d : ℕ) : Fin (N + 1) → EuclideanSpace ℝ (Fin (2 * d)) :=
  fun v => Circle.trigMomentCurve d ((v : ℕ) / (N + 1 : ℝ))

/-! ### Faces through value functions -/

section Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {p : Fin (N + 1) → E}
  {Q : Type*} {F : Q → Fin (N + 1) → ℝ}

/-- Faces of the boundary complex through a family `F` of functions on the vertices that are
exactly the functions `v ↦ c - ℓ (p v)`, if no nonzero functional is constant on the points. -/
theorem mem_boundaryCx_iff_of_values
    (h₁ : ∀ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∃ q, ∀ v, F q v = c - ℓ (p v))
    (h₂ : ∀ q, ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∀ v, F q v = c - ℓ (p v))
    (hflat : ∀ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ v, ℓ (p v) = c) → ℓ = 0)
    {σ : Finset (Fin (N + 1))} :
    σ ∈ (boundaryCx p).faces ↔
      σ.Nonempty ∧ ∃ q, (∀ v, 0 ≤ F q v) ∧ (∀ v ∈ σ, F q v = 0) ∧ ∃ v, F q v ≠ 0 := by
  constructor
  · intro hσ
    obtain ⟨ℓ, hℓ, c, hle, heq⟩ := exists_level hσ
    obtain ⟨q, hq⟩ := h₁ ℓ c
    refine ⟨hσ.1, q, fun v => by rw [hq]; linarith [hle v],
      fun v hv => by rw [hq, heq v hv, sub_self], ?_⟩
    by_contra h
    push Not at h
    exact hℓ (hflat ℓ c fun v => by have := h v; rw [hq] at this; linarith)
  · rintro ⟨⟨w₀, hw₀⟩, q, hpos, hzero, v₀, hv₀⟩
    obtain ⟨ℓ, c, hq⟩ := h₂ q
    refine ⟨⟨w₀, hw₀⟩, ℓ, fun hℓ => hv₀ ?_, fun v w hw => ?_⟩
    · have h0 := hzero w₀ hw₀
      rw [hq, hℓ] at h0 ⊢
      simpa using h0
    · have h1 := hpos v
      have h2 := hzero w hw
      rw [hq] at h1 h2
      linarith

/-- Exact faces through a family `F` of functions on the vertices that are exactly the
functions `v ↦ c - ℓ (p v)`, if no nonzero functional is constant on the points. -/
theorem isExactFace_iff_of_values
    (h₁ : ∀ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∃ q, ∀ v, F q v = c - ℓ (p v))
    (h₂ : ∀ q, ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∀ v, F q v = c - ℓ (p v))
    (hflat : ∀ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ v, ℓ (p v) = c) → ℓ = 0)
    {σ : Finset (Fin (N + 1))}
    (hσ : σ.Nonempty) :
    IsExactFace p σ ↔ ∃ q, (∀ v, 0 ≤ F q v) ∧ (∀ v, F q v = 0 ↔ v ∈ σ) ∧ ∃ v, F q v ≠ 0 := by
  constructor
  · rintro ⟨ℓ, hℓ, c, hc⟩
    obtain ⟨q, hq⟩ := h₁ ℓ c
    refine ⟨q, fun v => by rw [hq]; linarith [(hc v).1],
      fun v => by rw [hq, sub_eq_zero, eq_comm]; exact (hc v).2, ?_⟩
    by_contra h
    push Not at h
    exact hℓ (hflat ℓ c fun v => by have := h v; rw [hq] at this; linarith)
  · rintro ⟨q, hpos, hzero, v₀, hv₀⟩
    obtain ⟨ℓ, c, hq⟩ := h₂ q
    obtain ⟨w₀, hw₀⟩ := hσ
    refine ⟨ℓ, fun hℓ => hv₀ ?_, c, fun v => ⟨?_, ?_⟩⟩
    · have h0 := (hzero w₀).2 hw₀
      rw [hq, hℓ] at h0 ⊢
      simpa using h0
    · have := hpos v
      rw [hq] at this
      linarith
    · rw [← hzero v, hq, sub_eq_zero, eq_comm]

end Values

/-! ### The cyclic polytope through polynomials -/

section CyclicValues

variable {N D : ℕ} {t : Fin (N + 1) → ℝ}

/-- A polynomial of degree at most `D < N + 1` vanishing at `N + 1` distinct parameters is
zero. -/
theorem eq_zero_of_eval_params (ht : Function.Injective t) (hD : D + 1 ≤ N + 1) {q : ℝ[X]}
    (hq : q.natDegree ≤ D) (h0 : ∀ v, q.eval (t v) = 0) : q = 0 := by
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ) (v := t)
    (fun a _ b _ h => ht h) ?_ fun v _ => h0 v
  rw [card_univ, Fintype.card_fin]
  exact (degree_le_natDegree).trans_lt (by exact_mod_cast (show q.natDegree < N + 1 by omega))

/-- The points of the cyclic polytope `C_D(N + 1)`, `D ≤ N`, lie on no affine hyperplane. -/
theorem eq_zero_of_const_cyclicPts (ht : Function.Injective t) (hD : D + 1 ≤ N + 1)
    (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (c : ℝ) (h : ∀ v, ℓ (cyclicPts D t v) = c) :
    ℓ = 0 := by
  by_contra hℓ
  refine functionalPoly_ne_zero hℓ c (eq_zero_of_eval_params ht hD
    (natDegree_functionalPoly_le ℓ c) fun v => ?_)
  rw [eval_functionalPoly, ← h v]
  exact sub_self _

/-- The values `c - ℓ (γ(t_v))` along the moment curve are the values `q(t_v)`, `deg q ≤ D`. -/
theorem exists_eval_eq_cyclicPts (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (c : ℝ) :
    ∃ q : {q : ℝ[X] // q.natDegree ≤ D}, ∀ v, q.1.eval (t v) = c - ℓ (cyclicPts D t v) := by
  refine ⟨⟨-functionalPoly D ℓ c, by rw [natDegree_neg]; exact natDegree_functionalPoly_le ℓ c⟩,
    fun v => ?_⟩
  rw [eval_neg, eval_functionalPoly]
  simp [cyclicPts]

/-- The values `q(t_v)`, `deg q ≤ D`, are values `c - ℓ (γ(t_v))` along the moment curve. -/
theorem exists_functional_eq_eval (q : {q : ℝ[X] // q.natDegree ≤ D}) :
    ∃ (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (c : ℝ),
      ∀ v, q.1.eval (t v) = c - ℓ (cyclicPts D t v) :=
  ⟨-polyFunctional D q.1, q.1.coeff 0, fun v => by
    rw [eval_eq_coeff_zero_add q.2]
    simp [cyclicPts]⟩

end CyclicValues

/-! ### The angles of the nodes -/

/-- The angle `θ_v = π (2v + 1)/(2n)`, `n = N + 1`, of the node `v/n`. -/
def nodeAngle (N : ℕ) (v : Fin (N + 1)) : ℝ := π * (2 * v + 1) / (2 * (N + 1))

/-- The parameter `u_v = -cot θ_v` of the node `v/n`. -/
def cotParam (N : ℕ) (v : Fin (N + 1)) : ℝ := -Real.cot (π * (2 * v + 1) / (2 * (N + 1)))

theorem cotParam_eq (N : ℕ) (v : Fin (N + 1)) : cotParam N v = -Real.cot (nodeAngle N v) := rfl

theorem nodeAngle_pos (N : ℕ) (v : Fin (N + 1)) : 0 < nodeAngle N v := by
  unfold nodeAngle
  positivity

theorem nodeAngle_lt_pi (N : ℕ) (v : Fin (N + 1)) : nodeAngle N v < π := by
  unfold nodeAngle
  have hv : (v : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp v.isLt
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

theorem sin_nodeAngle_pos (N : ℕ) (v : Fin (N + 1)) : 0 < sin (nodeAngle N v) :=
  sin_pos_of_pos_of_lt_pi (nodeAngle_pos N v) (nodeAngle_lt_pi N v)

theorem nodeAngle_eq (N : ℕ) (v : Fin (N + 1)) :
    nodeAngle N v = π * ((v : ℕ) / (N + 1 : ℝ) + 1 / (2 * (N + 1))) := by
  unfold nodeAngle
  field_simp

theorem strictMono_nodeAngle (N : ℕ) : StrictMono (nodeAngle N) := by
  intro v w hvw
  have h : (v : ℝ) < w := by exact_mod_cast hvw
  unfold nodeAngle
  gcongr

/-- `cot` decreases on `(0, π)`. -/
private theorem cot_lt_cot {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) :
    Real.cot b < Real.cot a := by
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (hab.trans hb)
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans hab) hb
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsb hsa]
  rw [sin_sub] at hs
  linarith

theorem strictMono_cotParam (N : ℕ) : StrictMono (cotParam N) := by
  intro v w hvw
  simp only [cotParam_eq, neg_lt_neg_iff]
  exact cot_lt_cot (nodeAngle_pos N v) (strictMono_nodeAngle N hvw) (nodeAngle_lt_pi N w)

/-! ### Gale's correspondence -/

/-- `cos^a θ sin^b θ` is a trigonometric polynomial of degree `a + b` with frequencies of the
parity of `a + b`. -/
theorem cos_pow_mul_sin_pow_mem (a b : ℕ) :
    (fun θ => cos θ ^ a * sin θ ^ b) ∈ span ℝ (Circle.trigGen (a + b)) := by
  induction a with
  | zero =>
    induction b with
    | zero => exact subset_span ⟨0, by simp, by simp, Or.inl (funext fun θ => by simp)⟩
    | succ b ih =>
      have := Circle.mul_sin_mem_span_trigGen ih
      convert this using 1
      funext θ
      simp [pow_succ]
  | succ a ih =>
    have := Circle.mul_cos_mem_span_trigGen ih
    rw [show a + 1 + b = a + b + 1 by ring]
    convert this using 1
    funext θ
    simp only [Pi.mul_apply, pow_succ]
    ring

/-- `sin^D θ · q(-cot θ) = ∑_k q_k (-1)^k cos^k θ sin^{D-k} θ` for `deg q ≤ D`, `sin θ ≠ 0`. -/
theorem sin_pow_mul_eval_neg_cot {D : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ D) {θ : ℝ}
    (hθ : sin θ ≠ 0) :
    sin θ ^ D * q.eval (-Real.cot θ) =
      ∑ k ∈ range (D + 1), q.coeff k * (-1) ^ k * (cos θ ^ k * sin θ ^ (D - k)) := by
  rw [eval_eq_sum_range' (by omega : q.natDegree < D + 1), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsu : sin θ ^ k * (-Real.cot θ) ^ k = (-1) ^ k * cos θ ^ k := by
    rw [← mul_pow, ← mul_pow, Real.cot_eq_cos_div_sin]
    congr 1
    field_simp
  rw [← pow_sub_mul_pow (sin θ) hkD]
  linear_combination (q.coeff k * sin θ ^ (D - k)) * hsu

/-- **Gale's correspondence, polynomial to trigonometric.** For `deg q ≤ 2d` the values
`sin^{2d} θ_v · q(u_v)` are the values of an affine function at the points `γ̃_{2d}(v/n)`. -/
theorem exists_inner_eq_sin_pow_mul_eval {N d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ 2 * d) :
    ∃ (c : ℝ) (z : EuclideanSpace ℝ (Fin (2 * d))), ∀ v,
      sin (nodeAngle N v) ^ (2 * d) * q.eval (cotParam N v) =
        c + inner ℝ z (trigCyclicPts N d v) := by
  let G : ℝ → ℝ := ∑ k ∈ range (2 * d + 1),
    (q.coeff k * (-1) ^ k) • fun θ => cos θ ^ k * sin θ ^ (2 * d - k)
  have hG : G ∈ span ℝ (Circle.trigGen (2 * d)) := by
    refine sum_mem fun k hk => smul_mem _ _ ?_
    have := cos_pow_mul_sin_pow_mem k (2 * d - k)
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hk))] at this
  obtain ⟨c, h, hh, e⟩ := Circle.exists_const_add_of_mem_span_trigGen hG
  obtain ⟨z, hz⟩ :=
    Circle.mem_homTrigSpace_iff.1 (Circle.homTrigSpace_translate hh (1 / (2 * (N + 1))))
  refine ⟨c, z, fun v => ?_⟩
  rw [cotParam_eq, sin_pow_mul_eval_neg_cot hq (sin_nodeAngle_pos N v).ne']
  have hGθ : ∀ θ, G θ =
      ∑ k ∈ range (2 * d + 1), q.coeff k * (-1) ^ k * (cos θ ^ k * sin θ ^ (2 * d - k)) :=
    fun θ => by simp [G, Finset.sum_apply]
  rw [← hGθ, nodeAngle_eq, e, hz]
  rfl

/-! ### Dimension count -/

section Dimension

variable {N d : ℕ}

/-- The values `c + ⟪z, γ̃_{2d}(v/n)⟫` at the nodes. -/
def trigValues (N d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin (2 * d))) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun x v := x.1 + inner ℝ x.2 (trigCyclicPts N d v)
  map_add' x y := by
    funext v
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, Pi.add_apply]
    ring
  map_smul' a x := by
    funext v
    simp [real_inner_smul_left]
    ring

/-- The values `sin^{2d} θ_v · q(u_v)` at the nodes, `deg q ≤ 2d`. -/
def polyValues (N d : ℕ) : degreeLT ℝ (2 * d + 1) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun q v := sin (nodeAngle N v) ^ (2 * d) * (q : ℝ[X]).eval (cotParam N v)
  map_add' q r := by
    funext v
    simp [mul_add]
  map_smul' a q := by
    funext v
    simp
    ring

theorem natDegree_le_of_mem_degreeLT {q : ℝ[X]} (hq : q ∈ degreeLT ℝ (2 * d + 1)) :
    q.natDegree ≤ 2 * d := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hq
  exact natDegree_le_iff_degree_le.2 hq

theorem injective_polyValues (hn : 2 * d + 1 ≤ N + 1) : Function.Injective (polyValues N d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  apply Subtype.ext
  refine eq_zero_of_eval_params (strictMono_cotParam N).injective hn
    (natDegree_le_of_mem_degreeLT q.2) fun v => ?_
  have := congrFun hq v
  simp only [polyValues, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ (sin_nodeAngle_pos N v).ne')

theorem range_polyValues_le :
    LinearMap.range (polyValues N d) ≤ LinearMap.range (trigValues N d) := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨c, z, h⟩ := exists_inner_eq_sin_pow_mul_eval (N := N) (natDegree_le_of_mem_degreeLT q.2)
  exact ⟨(c, z), funext fun v => (h v).symm⟩

theorem finrank_range_polyValues (hn : 2 * d + 1 ≤ N + 1) :
    Module.finrank ℝ (LinearMap.range (polyValues N d)) = 2 * d + 1 := by
  rw [LinearMap.finrank_range_of_inj (injective_polyValues hn), (degreeLTEquiv ℝ _).finrank_eq,
    Module.finrank_fin_fun]

theorem finrank_trigValues_domain :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d))) = 2 * d + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]

theorem range_polyValues_eq (hn : 2 * d + 1 ≤ N + 1) :
    LinearMap.range (polyValues N d) = LinearMap.range (trigValues N d) := by
  refine Submodule.eq_of_le_of_finrank_le range_polyValues_le ?_
  rw [finrank_range_polyValues hn, ← finrank_trigValues_domain]
  exact LinearMap.finrank_range_le _

theorem injective_trigValues (hn : 2 * d + 1 ≤ N + 1) : Function.Injective (trigValues N d) := by
  have h := LinearMap.finrank_range_add_finrank_ker (trigValues N d)
  rw [← range_polyValues_eq hn, finrank_range_polyValues hn, finrank_trigValues_domain] at h
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- **Gale's correspondence, trigonometric to polynomial.** For `2d + 1 ≤ n`, the values of an
affine function at the points `γ̃_{2d}(v/n)` are `sin^{2d} θ_v · q(u_v)` with `deg q ≤ 2d`. -/
theorem exists_sin_pow_mul_eval_eq_inner (hn : 2 * d + 1 ≤ N + 1) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ∃ q : ℝ[X], q.natDegree ≤ 2 * d ∧ ∀ v,
      c + inner ℝ z (trigCyclicPts N d v) =
        sin (nodeAngle N v) ^ (2 * d) * q.eval (cotParam N v) := by
  obtain ⟨q, hq⟩ : trigValues N d (c, z) ∈ LinearMap.range (polyValues N d) := by
    rw [range_polyValues_eq hn]
    exact LinearMap.mem_range_self _ _
  exact ⟨q, natDegree_le_of_mem_degreeLT q.2, fun v => (congrFun hq v).symm⟩

/-- For `2d + 1 ≤ n`, an affine function `c + ⟪z, ·⟫` vanishing at all points `γ̃_{2d}(v/n)`
has `z = 0`. -/
theorem eq_zero_of_inner_trigCyclicPts (hn : 2 * d + 1 ≤ N + 1) {c : ℝ}
    {z : EuclideanSpace ℝ (Fin (2 * d))} (h : ∀ v, c + inner ℝ z (trigCyclicPts N d v) = 0) :
    z = 0 := by
  have := injective_trigValues hn (a₁ := (c, z)) (a₂ := 0)
    (funext fun v => by simp [trigValues, h v])
  exact congrArg Prod.snd this

/-- For `2d + 1 ≤ n`, the points `γ̃_{2d}(v/n)` lie on no affine hyperplane. -/
theorem eq_zero_of_const_trigCyclicPts (hn : 2 * d + 1 ≤ N + 1)
    (ℓ : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ v, ℓ (trigCyclicPts N d v) = c) : ℓ = 0 := by
  have hz := eq_zero_of_inner_trigCyclicPts hn (c := -c)
    (z := (InnerProductSpace.toDual ℝ _).symm ℓ) fun v => by
      rw [InnerProductSpace.toDual_symm_apply, h v]
      ring
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), hz, inner_zero_left]
  rfl

/-- The values `c - ℓ (γ̃_{2d}(v/n))`, `2d + 1 ≤ n`, are the values `sin^{2d} θ_v · q(u_v)`,
`deg q ≤ 2d`. -/
theorem exists_eval_eq_trigCyclicPts (hn : 2 * d + 1 ≤ N + 1)
    (ℓ : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] ℝ) (c : ℝ) :
    ∃ q : {q : ℝ[X] // q.natDegree ≤ 2 * d}, ∀ v,
      sin (nodeAngle N v) ^ (2 * d) * q.1.eval (cotParam N v) = c - ℓ (trigCyclicPts N d v) := by
  obtain ⟨q, hq, h⟩ :=
    exists_sin_pow_mul_eval_eq_inner hn c (-(InnerProductSpace.toDual ℝ _).symm ℓ)
  refine ⟨⟨q, hq⟩, fun v => ?_⟩
  rw [← h v, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  ring

/-- The values `sin^{2d} θ_v · q(u_v)`, `deg q ≤ 2d`, are values `c - ℓ (γ̃_{2d}(v/n))`. -/
theorem exists_functional_eq_sin_pow_mul_eval (q : {q : ℝ[X] // q.natDegree ≤ 2 * d}) :
    ∃ (ℓ : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] ℝ) (c : ℝ), ∀ v,
      sin (nodeAngle N v) ^ (2 * d) * q.1.eval (cotParam N v) = c - ℓ (trigCyclicPts N d v) := by
  obtain ⟨c, z, h⟩ := exists_inner_eq_sin_pow_mul_eval (N := N) q.2
  refine ⟨-innerSL ℝ z, c, fun v => ?_⟩
  rw [h v, neg_apply, innerSL_apply_apply]
  ring

end Dimension

/-! ### Faces of the trigonometric cyclic polytope -/

section Faces

variable {N d : ℕ}

theorem sin_pow_mul_nonneg_iff (N k : ℕ) (v : Fin (N + 1)) (x : ℝ) :
    0 ≤ sin (nodeAngle N v) ^ k * x ↔ 0 ≤ x :=
  mul_nonneg_iff_of_pos_left (pow_pos (sin_nodeAngle_pos N v) k)

theorem sin_pow_mul_eq_zero_iff (N k : ℕ) (v : Fin (N + 1)) (x : ℝ) :
    sin (nodeAngle N v) ^ k * x = 0 ↔ x = 0 := by
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ (sin_nodeAngle_pos N v).ne')]

/-- **The faces of the trigonometric cyclic polytope** (Proposition 5.4 of arXiv:1410.4336): for
`2d + 1 ≤ n` they are the faces of the cyclic polytope `C_{2d}(n)` with parameters
`u_v = -cot θ_v`. -/
theorem mem_boundaryCx_trigCyclicPts_iff (hn : 2 * d + 1 ≤ N + 1) {σ : Finset (Fin (N + 1))} :
    σ ∈ (boundaryCx (trigCyclicPts N d)).faces ↔
      σ ∈ (boundaryCx (cyclicPts (2 * d) (cotParam N))).faces := by
  rw [mem_boundaryCx_iff_of_values (exists_eval_eq_trigCyclicPts hn)
      exists_functional_eq_sin_pow_mul_eval (eq_zero_of_const_trigCyclicPts hn),
    mem_boundaryCx_iff_of_values exists_eval_eq_cyclicPts exists_functional_eq_eval
      (eq_zero_of_const_cyclicPts (strictMono_cotParam N).injective hn)]
  simp only [ne_eq, sin_pow_mul_nonneg_iff, sin_pow_mul_eq_zero_iff]

/-- The exact faces of the trigonometric cyclic polytope are those of the cyclic polytope
`C_{2d}(n)` with parameters `u_v = -cot θ_v`, `2d + 1 ≤ n`. -/
theorem isExactFace_trigCyclicPts_iff (hn : 2 * d + 1 ≤ N + 1) {σ : Finset (Fin (N + 1))}
    (hσ : σ.Nonempty) :
    IsExactFace (trigCyclicPts N d) σ ↔ IsExactFace (cyclicPts (2 * d) (cotParam N)) σ := by
  rw [isExactFace_iff_of_values (exists_eval_eq_trigCyclicPts hn)
      exists_functional_eq_sin_pow_mul_eval (eq_zero_of_const_trigCyclicPts hn) hσ,
    isExactFace_iff_of_values exists_eval_eq_cyclicPts exists_functional_eq_eval
      (eq_zero_of_const_cyclicPts (strictMono_cotParam N).injective hn) hσ]
  simp only [ne_eq, sin_pow_mul_nonneg_iff, sin_pow_mul_eq_zero_iff]

/-- **The trigonometric cyclic polytope is neighborly.** -/
theorem isNeighborly_trigCyclicPts (hn : 2 * d + 1 ≤ N + 1) :
    IsNeighborly (trigCyclicPts N d) d := fun σ hne hcard =>
  (isExactFace_trigCyclicPts_iff hn hne).2
    (isNeighborly_cyclicPts (strictMono_cotParam N) (by omega) σ hne hcard)

/-- **The trigonometric cyclic polytope is simplicial.** -/
theorem isSimplicialConfig_trigCyclicPts (hn : 2 * d + 1 ≤ N + 1) :
    IsSimplicialConfig (trigCyclicPts N d) :=
  isSimplicialConfig_of_isNeighborly finrank_euclideanSpace_fin (isNeighborly_trigCyclicPts hn)

/-! ### The origin is an interior point -/

/-- For `2d + 1 ≤ n`, the points `γ̃_{2d}(v/n)` span `ℝ^{2d}` affinely. -/
theorem affineSpan_trigCyclicPts (hn : 2 * d + 1 ≤ N + 1) :
    affineSpan ℝ (Set.range (trigCyclicPts N d)) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (Set.range_nonempty _)]
  by_contra h
  rw [← Submodule.orthogonal_eq_bot_iff] at h
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 h
  refine hz0 (eq_zero_of_inner_trigCyclicPts hn (c := -inner ℝ z (trigCyclicPts N d 0))
    fun v => ?_)
  have h0 := Submodule.inner_right_of_mem_orthogonal
    (vsub_mem_vectorSpan ℝ (Set.mem_range_self v) (Set.mem_range_self 0)) hz
  rw [vsub_eq_sub, inner_sub_left, real_inner_comm z, real_inner_comm z] at h0
  linarith

/-- The points `γ̃_{2d}(v/n)`, `d < n`, sum to `0`. -/
theorem sum_trigCyclicPts (hn : d < N + 1) : ∑ v, trigCyclicPts N d v = 0 := by
  ext i
  simp only [trigCyclicPts, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
  have key : ∀ g : ℝ → ℝ, (fun t => Circle.trigMomentCurve d t i) = g →
      ∑ m ∈ range (N + 1), g (0 + (m : ℝ) / ((N + 1 : ℕ) : ℝ)) = 0 →
      ∑ v : Fin (N + 1), Circle.trigMomentCurve d ((v : ℕ) / (N + 1 : ℝ)) i = 0 := by
    rintro g rfl hg
    rw [← hg, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    rw [zero_add]
  obtain ⟨j, h₁, h₂, h | h⟩ := Circle.trigMomentCurve_apply i
  · exact key _ h (Circle.sum_cos_sin_nodes h₁ (by omega) 0).1
  · exact key _ h (Circle.sum_cos_sin_nodes h₁ (by omega) 0).2

/-- **The origin is an interior point of the trigonometric cyclic polytope**, `2d + 1 ≤ n`. -/
theorem zero_mem_interior_hull_trigCyclicPts (hn : 2 * d + 1 ≤ N + 1) :
    (0 : EuclideanSpace ℝ (Fin (2 * d))) ∈ interior (hull (trigCyclicPts N d)) := by
  set p := trigCyclicPts N d
  obtain ⟨y, hy⟩ : (interior (hull p)).Nonempty := by
    rw [hull, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact affineSpan_trigCyclicPts hn
  obtain ⟨x, hxS, rfl⟩ := exists_bary_eq p (interior_subset hy)
  set ε : ℝ := 1 / (2 * (N + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεn : 1 / (N + 1 : ℝ) = 2 * ε := by
    rw [hε]
    field_simp
  have hε1 : ε < 1 := by
    have : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    rw [hε, div_lt_one (by positivity)]
    linarith
  have hx1 : ∀ v, x v ≤ 1 := fun v =>
    hxS.2 ▸ single_le_sum (fun w _ => hxS.1 w) (mem_univ v)
  let μ : Fin (N + 1) → ℝ := fun v => (1 / (N + 1) - ε * x v) / (1 - ε)
  have hμ : μ ∈ Simplex N := by
    refine ⟨fun v => div_nonneg ?_ (by linarith), ?_⟩
    · rw [hεn]
      nlinarith [hx1 v]
    · simp only [μ, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hxS.2, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_eq_one_iff_eq (by linarith)]
      push_cast
      field_simp
  have key : (1 - ε) • bary p μ + ε • bary p x = 0 := by
    rw [← bary_add_smul]
    have : (1 - ε) • μ + ε • x = fun _ => 1 / (N + 1 : ℝ) := by
      funext v
      simp only [μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [this]
    simp only [bary]
    rw [← Finset.smul_sum, sum_trigCyclicPts (by omega), smul_zero]
  rw [← key]
  exact (convex_convexHull ℝ _).combo_self_interior_mem_interior (bary_mem_hull p hμ) hy
    (by linarith) hε0 (by ring)

end Faces

end TopComb.Polytope
