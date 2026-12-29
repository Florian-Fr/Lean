module

public import SymRestr.Lib.SignedCount.Degree
public import TopComb.Dimension.DifferentiableImages
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Generic homotopies of equivariant maps

Let `F` and `G` be equivariant maps on the product `S` of the unit spheres of `(ℂⁿ)ᴶ` with the same
weights, differentiable at the points of `S` and with nondegenerate zeros, where the number of
components is `|J| (n - 1)`. We consider the homotopies `(1 - t) F + t G + t (1 - t) Q_q`, where
`Q_q` is a linear combination of equivariant monomials with coefficients `q`. For a dense set of
parameters `(a, q)`, `a ∈ (ℂⁿ)ᴶ`, no zero `z ∈ S` of a map of the homotopy satisfies
`⟨a_j, z_j⟩ = 0` for some `j`: the exceptional parameters form a differentiable image of dimension
one less than the dimension of the space of parameters. To see this one replaces `z` by the point of
its orbit under `(ℂ ∖ 0)ᴶ` with a coordinate `1` in each factor.

* `SymRestr.isDiffImage_of_coordinates`: a set given by equations for some coordinates is a
  differentiable image of small dimension;
* `SymRestr.equivariantSum`: the maps `Q_q`;
* `SymRestr.exists_generic_homotopy`: the homotopy.
-/

@[expose] public section

noncomputable section

open Module Topology Filter Set TopComb
open scoped InnerProductSpace ComplexConjugate

namespace SymRestr

variable {J ι : Type*} {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-! ### Sets given by equations for some coordinates -/

/-- Let `K` be a set of coordinates of `ℂ^κ`. The set of all `y ∈ ℂ^κ` whose coordinates `y_k`,
`k ∈ K`, are differentiable functions of the other coordinates and of a parameter in a space of
dimension `m` is a differentiable image of dimension `m + 2 (|κ| - |K|)`. -/
theorem isDiffImage_of_coordinates {X κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] [DecidableEq κ] (K : Finset κ) (D : Set X)
    (φ : κ → X × (κ → ℂ) → ℂ) (hφ : ∀ k ∈ K, DifferentiableOn ℝ (φ k) (D ×ˢ univ)) {d : ℕ}
    (hd : finrank ℝ X + 2 * Fintype.card κ ≤ d + 2 * K.card) :
    IsDiffImage d {y : κ → ℂ | ∃ x ∈ D,
      ∀ k ∈ K, y k = φ k (x, fun i ↦ if i ∈ K then 0 else y i)} := by
  let E := X × ({k // k ∉ K} → ℂ)
  let e : E → X × (κ → ℂ) := fun p ↦ (p.1, fun k ↦ if h : k ∈ K then 0 else p.2 ⟨k, h⟩)
  have he : Differentiable ℝ e := differentiable_fst.prodMk <| differentiable_pi.2 fun k ↦ by
    by_cases h : k ∈ K
    · simp only [h, dite_true]
      exact differentiable_const _
    · simp only [h, dite_false]
      exact differentiable_pi.1 differentiable_snd (⟨k, h⟩ : {k // k ∉ K})
  let f : E → κ → ℂ := fun p k ↦ if h : k ∈ K then φ k (e p) else p.2 ⟨k, h⟩
  refine .of_countable (ι := Unit) (E := E) ?_ (fun _ ↦ D ×ˢ univ) (fun _ ↦ f) (fun _ ↦ ?_) ?_
  · have h1 : Fintype.card {k // k ∉ K} = Fintype.card κ - K.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have h2 := K.card_le_univ
    simp only [E, finrank_prod, finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, h1]
    omega
  · refine differentiableOn_pi.2 fun k ↦ ?_
    by_cases h : k ∈ K
    · simp only [f, h, dite_true]
      exact (hφ k h).comp he.differentiableOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
    · simp only [f, h, dite_false]
      exact (differentiable_pi.1 differentiable_snd (⟨k, h⟩ : {k // k ∉ K})).differentiableOn
  · rintro y ⟨x, hx, hy⟩
    refine mem_iUnion.2 ⟨(), (x, fun k ↦ y k), ⟨hx, mem_univ _⟩, funext fun k ↦ ?_⟩
    by_cases h : k ∈ K
    · simp only [f, h, dite_true, hy k h]
      rfl
    · simp only [f, h, dite_false]

/-! ### Equivariant monomials -/

/-- The function `x ↦ x^k` for `k ≥ 0` and `x ↦ x̄^{-k}` for `k < 0`. -/
def conjPow (k : ℤ) (x : ℂ) : ℂ := x ^ k.toNat * conj x ^ (-k).toNat

theorem conjPow_ne_zero (k : ℤ) {x : ℂ} (hx : x ≠ 0) : conjPow k x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ ((map_ne_zero _).2 hx))

theorem conjPow_circle_mul (k : ℤ) (t : Circle) (x : ℂ) :
    conjPow k (t * x) = (t : ℂ) ^ k * conjPow k x := by
  have h1 : (t : ℂ) ^ k = (t : ℂ) ^ k.toNat * conj (t : ℂ) ^ (-k).toNat := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow, ← div_eq_mul_inv, ← zpow_natCast,
      ← zpow_natCast, ← zpow_sub₀ (Circle.coe_ne_zero t)]
    congr 1
    omega
  rw [h1, conjPow, conjPow, map_mul, mul_pow, mul_pow]
  ring

theorem differentiable_conjPow (k : ℤ) : Differentiable ℝ (conjPow k) :=
  (differentiable_id.pow _).mul (Complex.conjCLE.differentiable.pow _)

variable [Fintype J]

/-- The product `∏_j x_j^{k_j}` of the entries `x_j = z_{j, c_j}`, with powers of the conjugate for
negative exponents. -/
def conjMonomial (k : J → ℤ) (c : J → Fin n) (z : J → 𝔼 n) : ℂ := ∏ j, conjPow (k j) (z j (c j))

theorem conjMonomial_ne_zero (k : J → ℤ) {c : J → Fin n} {z : J → 𝔼 n} (h : ∀ j, z j (c j) ≠ 0) :
    conjMonomial k c z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ ↦ conjPow_ne_zero _ (h j)

theorem conjMonomial_smul (k : J → ℤ) (c : J → Fin n) (t : J → Circle) (z : J → 𝔼 n) :
    conjMonomial k c (t • z) = (∏ j, (t j : ℂ) ^ k j) * conjMonomial k c z := by
  rw [conjMonomial, conjMonomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ conjPow_circle_mul _ _ _

theorem differentiable_conjMonomial (k : J → ℤ) (c : J → Fin n) :
    Differentiable ℝ (conjMonomial k c : (J → 𝔼 n) → ℂ) := by
  classical
  have h (j : J) : Differentiable ℝ fun z : J → 𝔼 n ↦ conjPow (k j) (z j (c j)) :=
    (differentiable_conjPow (k j)).comp
      (((EuclideanSpace.proj (𝕜 := ℂ) (c j)).restrictScalars ℝ).differentiable.comp
        (differentiable_apply j))
  exact fun z ↦ (HasFDerivAt.finsetProd fun j _ ↦ (h j z).hasFDerivAt).differentiableAt

open Classical in
/-- The equivariant map with the components `∑_c q_{l, c} ∏_j (z_{j, c_j})^{w_{l j}}`, where
negative powers are powers of the conjugate and `c` runs through the maps `J → {1, …, n}`. -/
def equivariantSum (w : ι → J → ℤ) (q : ι × (J → Fin n) → ℂ) (z : J → 𝔼 n) (l : ι) : ℂ :=
  ∑ c : J → Fin n, conjMonomial (w l) c z * q (l, c)

theorem isTorusEquivariant_equivariantSum (w : ι → J → ℤ) (q : ι × (J → Fin n) → ℂ) :
    IsTorusEquivariant w (equivariantSum w q) := fun t z _ l ↦ by
  simp only [equivariantSum, conjMonomial_smul, mul_assoc, Finset.mul_sum]

/-- The homotopy `(1 - t) F + t G + t (1 - t) Q_q`. -/
def genericHomotopy (w : ι → J → ℤ) (F G : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ)
    (q : ι × (J → Fin n) → ℂ) (t : ℝ) (z : J → EuclideanSpace ℂ (Fin n)) (l : ι) : ℂ :=
  (1 - t) * F z l + t * G z l + t * (1 - t) * equivariantSum w q z l

variable {w : ι → J → ℤ} {F G : (J → 𝔼 n) → ι → ℂ}

theorem isTorusEquivariant_genericHomotopy (hF : IsTorusEquivariant w F)
    (hG : IsTorusEquivariant w G) (q : ι × (J → Fin n) → ℂ) (t : ℝ) :
    IsTorusEquivariant w (genericHomotopy w F G q t) := fun s z hz l ↦ by
  rw [genericHomotopy, genericHomotopy, hF s z hz, hG s z hz,
    isTorusEquivariant_equivariantSum w q s z hz]
  ring

omit [Fintype J] in
/-- Solving a linear equation for one coordinate. -/
theorem eq_neg_mul_inv_of_add_sum_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : κ → ℂ} {b : ℂ} {k : κ} (hu : u k ≠ 0) (h : b + ∑ i, u i * v i = 0) :
    v k = -(b + ∑ i, u i * if i = k then 0 else v i) * (u k)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ hu]
  have h1 : ∑ i, u i * v i = u k * v k + ∑ i, u i * if i = k then 0 else v i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun i ↦ u i * if i = k then 0 else v i) (Finset.mem_univ k),
      ite_eq_left rfl, mul_zero, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [h1] at h
  linear_combination h

/-! ### The exceptional parameters -/

/-- The vectors `a_j` in the parameter `y = (a, q)`. -/
def paramVec (y : (J × Fin n) ⊕ (ι × (J → Fin n)) → ℂ) (j : J) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i ↦ y (.inl (j, i))

omit [Fintype J] in
theorem inner_paramVec (y : (J × Fin n) ⊕ (ι × (J → Fin n)) → ℂ) (j : J) (x : 𝔼 n) :
    ⟪paramVec y j, x⟫_ℂ = ∑ i, x i * conj (y (.inl (j, i))) := by
  rw [PiLp.inner_apply]
  rfl

variable [Fintype ι] [DecidableEq J] [DecidableEq ι]

/-- For a vector `x ≠ 0` the parameters with `⟨a_j, x⟩ = 0` form a differentiable image of
dimension one less than the dimension of the space of all parameters. -/
theorem isDiffImage_inner_eq_zero (j : J) {x : 𝔼 n} (hx : x ≠ 0) {d : ℕ}
    (hd : 2 * Fintype.card ((J × Fin n) ⊕ (ι × (J → Fin n))) ≤ d + 1) :
    IsDiffImage d {y : (J × Fin n) ⊕ (ι × (J → Fin n)) → ℂ | ⟪paramVec y j, x⟫_ℂ = 0} := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (PiLp.ext h)
  refine (isDiffImage_of_coordinates (X := ℝ) {.inl (j, i₀)} univ (fun _ p ↦
    conj (-(0 + ∑ i, x i * conj (p.2 (.inl (j, i)))) * (x i₀)⁻¹))
      (fun _ _ ↦ ?_) (d := d) ?_).mono ?_
  · refine Differentiable.differentiableOn ?_
    have h (k : (J × Fin n) ⊕ (ι × (J → Fin n))) :
        Differentiable ℝ fun p : ℝ × ((J × Fin n) ⊕ (ι × (J → Fin n)) → ℂ) ↦ p.2 k :=
      differentiable_pi.1 differentiable_snd k
    have h1 : Differentiable ℝ fun p : ℝ × ((J × Fin n) ⊕ (ι × (J → Fin n)) → ℂ) ↦
        ∑ i, x i * conj (p.2 (.inl (j, i))) := Differentiable.fun_sum fun i _ ↦
      (Complex.conjCLE.differentiable.comp (h _)).const_mul _
    exact Complex.conjCLE.differentiable.comp ((h1.const_add 0).neg.mul_const _)
  · simp only [finrank_self, Finset.card_singleton]
    omega
  · intro y hy
    refine ⟨0, mem_univ _, fun k hk ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.1 hk
    rw [mem_ofPred_eq, inner_paramVec, ← zero_add (∑ i, _)] at hy
    have h := eq_neg_mul_inv_of_add_sum_eq_zero (v := fun i ↦ conj (y (.inl (j, i)))) hi₀ hy
    rw [← Complex.conj_conj (y _), h]
    refine congrArg (fun S ↦ conj (-(0 + S) * (x i₀)⁻¹)) (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hi : i = i₀ <;> simp [hi]

/-- The point of `(ℂⁿ)ᴶ`, `n = m + 1`, whose `j`-th component has a `1` at the place `c_j` and the
entries `ζ_j` at the other places. -/
def chartPoint {m : ℕ} (c : J → Fin (m + 1)) (ζ : J → Fin m → ℂ) (j : J) :
    EuclideanSpace ℂ (Fin (m + 1)) :=
  WithLp.toLp 2 ((c j).insertNth 1 (ζ j))

omit [Fintype J] [DecidableEq J] in
theorem chartPoint_same {m : ℕ} (c : J → Fin (m + 1)) (ζ : J → Fin m → ℂ) (j : J) :
    chartPoint c ζ j (c j) = 1 :=
  Fin.insertNth_apply_same (c j) (α := fun _ ↦ ℂ) 1 (ζ j)

omit [Fintype J] [DecidableEq J] in
theorem chartPoint_ne_zero {m : ℕ} (c : J → Fin (m + 1)) (ζ : J → Fin m → ℂ) (j : J) :
    chartPoint c ζ j ≠ 0 := fun h ↦ by
  have := chartPoint_same c ζ j
  rw [h] at this
  exact zero_ne_one this

omit [Fintype J] [DecidableEq J] in
theorem exists_chartPoint_eq {m : ℕ} {c : J → Fin (m + 1)} {z : J → 𝔼 (m + 1)}
    (hz : ∀ j, z j (c j) = 1) : ∃ ζ, chartPoint c ζ = z := by
  refine ⟨fun j ↦ (c j).removeNth (z j), funext fun j ↦ PiLp.ext fun i ↦ ?_⟩
  change (c j).insertNth (α := fun _ ↦ ℂ) 1 ((c j).removeNth (z j)) i = z j i
  rw [← hz j, Fin.insertNth_self_removeNth]

omit [DecidableEq J] in
theorem differentiable_chartPoint {m : ℕ} (c : J → Fin (m + 1)) :
    Differentiable ℝ (chartPoint c : (J → Fin m → ℂ) → J → 𝔼 (m + 1)) := by
  refine differentiable_pi.2 fun j ↦ ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) ↦ ℂ).symm.differentiable.comp
    (differentiable_pi.2 fun i ↦ ?_)
  induction i using (c j).succAboveCases with
  | x => simp
  | p i =>
    have h : Differentiable ℝ fun ζ : J → Fin m → ℂ ↦ ζ j i :=
      differentiable_pi.1 (differentiable_pi.1 differentiable_id j) i
    simpa using h

/-- For fixed places `c_j` and a fixed index `j₀`, the parameters `(a, q)` for which a map of the
homotopy with `0 < t < 1` has a zero `z` with `z_{j, c_j} = 1` for all `j` and
`⟨a_{j₀}, z_{j₀}⟩ = 0`
form a differentiable image of dimension one less than the dimension of the space of all
parameters. -/
theorem isDiffImage_exceptional {m : ℕ} {F G : (J → 𝔼 (m + 1)) → ι → ℂ}
    (hcard : Fintype.card ι = Fintype.card J * m)
    (hdF : ∀ z ∈ unitSpheres J (m + 1), DifferentiableAt ℝ F z)
    (hdG : ∀ z ∈ unitSpheres J (m + 1), DifferentiableAt ℝ G z) (c : J → Fin (m + 1)) (j₀ : J)
    {d : ℕ} (hd : 2 * Fintype.card ((J × Fin (m + 1)) ⊕ (ι × (J → Fin (m + 1)))) ≤ d + 1) :
    IsDiffImage d {y : (J × Fin (m + 1)) ⊕ (ι × (J → Fin (m + 1))) → ℂ |
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ z : J → 𝔼 (m + 1), (∀ j, z j (c j) = 1) ∧
        genericHomotopy w F G (y ∘ .inr) t (normalize z) = 0 ∧ ⟪paramVec y j₀, z j₀⟫_ℂ = 0} := by
  let κ := (J × Fin (m + 1)) ⊕ (ι × (J → Fin (m + 1)))
  let X := (J → Fin m → ℂ) × ℝ
  let D : Set X := univ ×ˢ Ioo 0 1
  let K : Finset κ := insert (.inl (j₀, c j₀)) (Finset.univ.image fun l : ι ↦ .inr (l, c))
  have hK1 (i : Fin (m + 1)) : (.inl (j₀, i) : κ) ∈ K ↔ i = c j₀ := by simp [K]
  have hK2 (l : ι) (c' : J → Fin (m + 1)) : (.inr (l, c') : κ) ∈ K ↔ c' = c := by
    simp [K, eq_comm]
  have hKcard : K.card = 1 + Fintype.card ι := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ fun l l' h ↦
      congrArg Prod.fst (Sum.inr_injective h), Finset.card_univ, add_comm]
  let ζ : X → J → 𝔼 (m + 1) := fun x ↦ normalize (chartPoint c x.1)
  let u : ι → (J → Fin (m + 1)) → X → ℂ := fun l c' x ↦
    x.2 * (1 - x.2) * conjMonomial (w l) c' (ζ x)
  let b : ι → X → ℂ := fun l x ↦ (1 - x.2) * F (ζ x) l + x.2 * G (ζ x) l
  let φ : κ → X × (κ → ℂ) → ℂ := Sum.elim
    (fun _ p ↦ conj (-(0 + ∑ i, chartPoint c p.1.1 j₀ i * conj (p.2 (.inl (j₀, i))))
      * (chartPoint c p.1.1 j₀ (c j₀))⁻¹))
    (fun q p ↦ -(b q.1 p.1 + ∑ c', u q.1 c' p.1 * p.2 (.inr (q.1, c'))) * (u q.1 c p.1)⁻¹)
  have hu (l : ι) {x : X} (hx : x ∈ D) : u l c x ≠ 0 := by
    have h1 : (x.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.2.1.ne'
    have h2 : (1 - x.2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 (sub_pos.2 hx.2.2).ne'
    refine mul_ne_zero (mul_ne_zero h1 h2) (conjMonomial_ne_zero _ fun j ↦ ?_)
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2
      (chartPoint_ne_zero c x.1 j)))) ?_
    exact (chartPoint_same c x.1 j).trans_ne one_ne_zero
  have hc : Differentiable ℝ fun x : X ↦ chartPoint c x.1 :=
    (differentiable_chartPoint c).comp differentiable_fst
  have hζ : Differentiable ℝ ζ := fun x ↦ by
    have h : DifferentiableAt ℝ (normalize : (J → 𝔼 (m + 1)) → _) (chartPoint c x.1) :=
      differentiableAt_normalize (chartPoint_ne_zero c x.1)
    exact h.comp x (hc x)
  have hζS (x : X) : ζ x ∈ unitSpheres J (m + 1) := normalize_mem (chartPoint_ne_zero c x.1)
  have ht : Differentiable ℝ fun x : X ↦ (x.2 : ℂ) :=
    Complex.ofRealCLM.differentiable.comp differentiable_snd
  have ht' : Differentiable ℝ fun x : X ↦ (1 - x.2 : ℂ) := ht.const_sub 1
  have hud (l : ι) (c') : Differentiable ℝ (u l c') := by
    have h : Differentiable ℝ fun x : X ↦ conjMonomial (w l) c' (ζ x) :=
      (differentiable_conjMonomial (w l) c').comp hζ
    exact (ht.mul ht').mul h
  have hbd (l : ι) : Differentiable ℝ (b l) := fun x ↦
    ((ht' x).mul (differentiableAt_pi.1 (DifferentiableAt.comp x (hdF _ (hζS x)) (hζ x)) l)).add
      ((ht x).mul (differentiableAt_pi.1 (DifferentiableAt.comp x (hdG _ (hζS x)) (hζ x)) l))
  have hproj (k : κ) : Differentiable ℝ fun p : X × (κ → ℂ) ↦ p.2 k :=
    differentiable_pi.1 differentiable_snd k
  refine (isDiffImage_of_coordinates K D φ (fun k hk ↦ ?_) (d := d) ?_).mono ?_
  · rcases k with ⟨j, i⟩ | ⟨l, c'⟩
    · refine Differentiable.differentiableOn ?_
      have h1 (i : Fin (m + 1)) : Differentiable ℝ fun p : X × (κ → ℂ) ↦
          chartPoint c p.1.1 j₀ i :=
        ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiable.comp
          ((differentiable_pi.1 (differentiable_chartPoint c) j₀).comp
            (differentiable_fst.comp differentiable_fst))
      have h2 : Differentiable ℝ fun p : X × (κ → ℂ) ↦
          ∑ i, chartPoint c p.1.1 j₀ i * conj (p.2 (.inl (j₀, i))) :=
        Differentiable.fun_sum fun i _ ↦
          (h1 i).mul (Complex.conjCLE.differentiable.comp (hproj _))
      have h3 : φ (.inl (j, i)) = fun p ↦ conj (-(0 + ∑ i, chartPoint c p.1.1 j₀ i *
          conj (p.2 (.inl (j₀, i)))) * 1⁻¹) := funext fun p ↦ by
        rw [← chartPoint_same c p.1.1 j₀]
        rfl
      rw [h3]
      exact Complex.conjCLE.differentiable.comp ((h2.const_add 0).neg.mul_const _)
    · have h1 : Differentiable ℝ fun p : X × (κ → ℂ) ↦
          -(b l p.1 + ∑ c', u l c' p.1 * p.2 (.inr (l, c'))) :=
        (((hbd l).comp differentiable_fst).add (Differentiable.fun_sum fun c' _ ↦
          ((hud l c').comp differentiable_fst).mul (hproj _))).neg
      refine fun p hp ↦ DifferentiableAt.differentiableWithinAt ?_
      exact (h1 p).mul ((((hud l c).comp differentiable_fst) p).inv (hu l hp.1))
  · rw [hKcard]
    simp only [X, κ, finrank_prod, finrank_pi_fintype, Complex.finrank_real_complex, finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin] at hd ⊢
    have : Fintype.card J * (m * 2) = 2 * Fintype.card ι := by rw [hcard]; ring
    omega
  · rintro y ⟨t, ht, z, hz, h0, ha⟩
    obtain ⟨x, rfl⟩ := exists_chartPoint_eq hz
    refine ⟨(x, t), ⟨mem_univ _, ht⟩, fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [inner_paramVec, ← zero_add (∑ i, _)] at ha
      have h := eq_neg_mul_inv_of_add_sum_eq_zero (v := fun i ↦ conj (y (.inl (j₀, i))))
        (chartPoint_same c x j₀ ▸ one_ne_zero) ha
      rw [← Complex.conj_conj (y _), h]
      refine congrArg (fun S ↦ conj (-(0 + S) * (chartPoint c x j₀ (c j₀))⁻¹))
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      by_cases hi : i = c j₀ <;> simp [hK1, hi]
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hk
      have h1 : b l (x, t) + ∑ c', u l c' (x, t) * y (.inr (l, c')) = 0 := by
        have h2 := congrFun h0 l
        rw [genericHomotopy, equivariantSum, Finset.mul_sum] at h2
        refine Eq.trans ?_ h2
        refine congrArg _ (Finset.sum_congr (by ext; simp) fun c' _ ↦ ?_)
        exact (mul_assoc _ _ _)
      have h := eq_neg_mul_inv_of_add_sum_eq_zero (v := fun c' ↦ y (.inr (l, c')))
        (hu l (x := (x, t)) ⟨mem_univ _, ht⟩) h1
      rw [h]
      refine congrArg (fun S ↦ -(b l (x, t) + S) * (u l c (x, t))⁻¹)
        (Finset.sum_congr rfl fun c' _ ↦ ?_)
      by_cases hi : c' = c <;> simp [hK2, hi]

/-! ### The homotopy -/

omit [Fintype ι] [DecidableEq J] [DecidableEq ι] in
theorem continuousOn_genericHomotopy [Finite ι] (hF : ContinuousOn F (unitSpheres J n))
    (hG : ContinuousOn G (unitSpheres J n)) (q : ι × (J → Fin n) → ℂ) :
    ContinuousOn (fun p : ℝ × (J → 𝔼 n) ↦ genericHomotopy w F G q p.1 p.2)
      (univ ×ˢ unitSpheres J n) := by
  refine continuousOn_pi.2 fun l ↦ ?_
  have ht : Continuous fun p : ℝ × (J → 𝔼 n) ↦ (p.1 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hF' : ContinuousOn (fun p : ℝ × (J → 𝔼 n) ↦ F p.2 l) (univ ×ˢ unitSpheres J n) :=
    (continuousOn_pi.1 hF l).comp continuousOn_snd fun _ h ↦ h.2
  have hG' : ContinuousOn (fun p : ℝ × (J → 𝔼 n) ↦ G p.2 l) (univ ×ˢ unitSpheres J n) :=
    (continuousOn_pi.1 hG l).comp continuousOn_snd fun _ h ↦ h.2
  have hQ : Continuous fun p : ℝ × (J → 𝔼 n) ↦ equivariantSum w q p.2 l :=
    continuous_finsetSum _ fun c _ ↦
      ((differentiable_conjMonomial (w l) c).continuous.comp continuous_snd).mul continuous_const
  exact (((continuous_const.sub ht).continuousOn.mul hF').add (ht.continuousOn.mul hG')).add
    ((ht.mul (continuous_const.sub ht)).mul hQ).continuousOn

omit [DecidableEq J] [DecidableEq ι] in
/-- **Generic homotopies.** Let `F` and `G` be equivariant maps with the same `|J| (n - 1)` weights
which are differentiable at the points of the product `S` of the unit spheres, with transversals
`R` and `R'` of their zero orbits. There are parameters `(a, q)` such that `⟨a_j, z_j⟩ ≠ 0` for all
`j` and all zeros `z ∈ S` of all maps `(1 - t) F + t G + t (1 - t) Q_q`, `0 ≤ t ≤ 1`. -/
theorem exists_generic_homotopy (hn : 1 ≤ n) (hcard : Fintype.card ι = Fintype.card J * (n - 1))
    (hF : IsTorusEquivariant w F) (hdF : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z)
    (hG : IsTorusEquivariant w G) (hdG : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ G z)
    {R R' : Finset (J → 𝔼 n)} (hR : IsZeroTransversal F R) (hR' : IsZeroTransversal G R') :
    ∃ (a : J → 𝔼 n) (q : ι × (J → Fin n) → ℂ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ unitSpheres J n,
      genericHomotopy w F G q t z = 0 → ∀ j, ⟪a j, z j⟫_ℂ ≠ 0 := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨0, 0, fun _ _ _ _ _ j ↦ isEmptyElim j⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let κ := (J × Fin (m + 1)) ⊕ (ι × (J → Fin (m + 1)))
  have hκ : 0 < Fintype.card κ := Fintype.card_pos
  let d := 2 * Fintype.card κ - 1
  have hd : 2 * Fintype.card κ ≤ d + 1 := by omega
  -- the exceptional parameters
  let B₀ (T : Finset (J → 𝔼 (m + 1))) : Set (κ → ℂ) := ⋃ z : T, ⋃ j,
    {y | z.1 j ≠ 0 ∧ ⟪paramVec y j, z.1 j⟫_ℂ = 0}
  have hB₀ (T) : IsDiffImage d (B₀ T) := isDiffImage_iUnion fun z ↦ isDiffImage_iUnion fun j ↦ by
    by_cases hz : z.1 j = 0
    · simp only [hz, ne_eq, not_true_eq_false, false_and]
      exact isDiffImage_empty
    · exact (isDiffImage_inner_eq_zero j hz hd).mono fun y hy ↦ hy.2
  let B₁ : Set (κ → ℂ) := ⋃ c : J → Fin (m + 1), ⋃ j₀, {y | ∃ t ∈ Ioo (0 : ℝ) 1,
    ∃ z : J → 𝔼 (m + 1), (∀ j, z j (c j) = 1) ∧
        genericHomotopy w F G (y ∘ .inr) t (normalize z) = 0 ∧ ⟪paramVec y j₀, z j₀⟫_ℂ = 0}
  have hB₁ : IsDiffImage d B₁ := isDiffImage_iUnion fun c ↦ isDiffImage_iUnion fun j₀ ↦
    isDiffImage_exceptional hcard hdF hdG c j₀ hd
  obtain ⟨y, hy, -⟩ := (((hB₀ R).union (hB₀ R')).union hB₁).exists_notMem (by
    rw [finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ,
      smul_eq_mul]
    omega)
  -- the end points of the homotopy
  have key {Φ : (J → 𝔼 (m + 1)) → ι → ℂ} {T : Finset (J → 𝔼 (m + 1))}
      (hT : IsZeroTransversal Φ T) (hyT : y ∉ B₀ T) {z : J → 𝔼 (m + 1)}
      (hz : z ∈ unitSpheres J (m + 1)) (h0 : Φ z = 0) (j : J) : ⟪paramVec y j, z j⟫_ℂ ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := hT.exists_smul_mem z hz h0
    refine hyT (mem_iUnion.2 ⟨⟨_, ht⟩, mem_iUnion.2 ⟨j, ?_, ?_⟩⟩)
    · exact ne_zero_of_mem_unitSpheres (hT.mem_unitSpheres _ ht) j
    · change ⟪paramVec y j, (t j : ℂ) • z j⟫_ℂ = 0
      rw [inner_smul_right, h, mul_zero]
  refine ⟨paramVec y, y ∘ .inr, fun t ht z hz h0 j₀ h ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · refine key hR (fun h ↦ hy (.inl (.inl h))) hz ?_ j₀ h
    rw [← h0]
    funext l
    simp [genericHomotopy]
  rcases ht.2.eq_or_lt with rfl | ht1
  · refine key hR' (fun h ↦ hy (.inl (.inr h))) hz ?_ j₀ h
    rw [← h0]
    funext l
    simp [genericHomotopy]
  have hz0 := ne_zero_of_mem_unitSpheres hz
  have h1 (j : J) : ∃ i, z j i ≠ 0 := by
    by_contra! h
    exact hz0 j (PiLp.ext h)
  choose c hc using h1
  have hc' (j : J) : (z j (c j))⁻¹ ≠ 0 := inv_ne_zero (hc j)
  refine hy (.inr (mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨j₀, t, ⟨ht0, ht1⟩,
    (fun j ↦ (z j (c j))⁻¹) • z, fun j ↦ inv_mul_cancel₀ (hc j), ?_, ?_⟩⟩))
  · refine ((isTorusEquivariant_genericHomotopy hF hG _ t).normalize_smul_eq_zero hc' hz0).2 ?_
    rwa [normalize_eq_self hz]
  · change ⟪paramVec y j₀, (z j₀ (c j₀))⁻¹ • z j₀⟫_ℂ = 0
    rw [inner_smul_right, h, mul_zero]

end SymRestr
