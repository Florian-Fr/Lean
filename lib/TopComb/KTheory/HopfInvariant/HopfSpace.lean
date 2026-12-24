module

public import TopComb.EquivariantHomotopy.DegreeCongruences.PoleProjection
public import TopComb.EquivariantHomotopy.PairTheories.ConeModels
public import TopComb.KTheory.EquivariantPairs.ConeExactness

/-!
# The mapping cone of the Hopf construction

Let `V` be a finite-dimensional complex inner product space and let `B : V × V → V` be a continuous
map with `|B(a, b)| = |a| |b|` which commutes in each variable with the multiplication by
nonnegative real numbers. The Hopf construction of `B` is the map

  `N(a, b) = (2 B(a, b), |b|² - |a|²)`

of the unit sphere of `V ⊕ V` into the unit sphere of `V ⊕ ℝ`. Its mapping cone is modelled by the
compact subspace

  `X = {((a, b), N(a, b) / (1 + |a|² + |b|²))} ∪ {∞} × S(V ⊕ ℝ)`

of `S^{V ⊕ V} × (V ⊕ ℝ)` (`TopComb.KTheory.HopfSpace`), where `S^{V ⊕ V}` is the one-point
compactification.

* `TopComb.KTheory.HopfSpace.point`: the point of `X` with the homogeneous coordinates
  `[a : b : r]`.
* `TopComb.KTheory.HopfSpace.sphereIncl`: the inclusion `S^V ≅ S(V ⊕ ℝ) → X`.
* `TopComb.KTheory.HopfSpace.isCollapse_proj`: the projection `X → S^{V ⊕ V}` collapses this sphere
  to a point.
-/

@[expose] public section

noncomputable section

open Metric Module Topology Filter Set
open scoped OnePoint

namespace TopComb.KTheory

/-- A continuous map `B : V × V → V` with `|B(a, b)| = |a| |b|` which commutes in each variable with
the multiplication by nonnegative real numbers. -/
structure BiradialMap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The map. -/
  toFun : V × V → V
  continuous_toFun : Continuous toFun
  norm_map' : ∀ a b, ‖toFun (a, b)‖ = ‖a‖ * ‖b‖
  map_smul_left' : ∀ r : ℝ, 0 ≤ r → ∀ a b, toFun (r • a, b) = r • toFun (a, b)
  map_smul_right' : ∀ r : ℝ, 0 ≤ r → ∀ a b, toFun (a, r • b) = r • toFun (a, b)

/-! ### Homogeneous coordinates -/

section Homogeneous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point `c / r` of the one-point compactification of `E`, for `r = 0` the point at
infinity. -/
def homPoint (c : E) (r : ℝ) : OnePoint E := if r = 0 then ∞ else ((r⁻¹ • c : E) : OnePoint E)

theorem homPoint_zero (c : E) : homPoint c 0 = ∞ := ite_eq_left rfl

theorem homPoint_of_ne (c : E) {r : ℝ} (hr : r ≠ 0) :
    homPoint c r = ((r⁻¹ • c : E) : OnePoint E) := ite_eq_right hr

theorem homPoint_one (c : E) : homPoint c 1 = (c : OnePoint E) := by
  rw [homPoint_of_ne c one_ne_zero, inv_one, one_smul]

theorem homPoint_smul (c : E) (r : ℝ) {t : ℝ} (ht : t ≠ 0) :
    homPoint (t • c) (t * r) = homPoint c r := by
  by_cases hr : r = 0
  · rw [hr, mul_zero, homPoint_zero, homPoint_zero]
  · rw [homPoint_of_ne _ hr, homPoint_of_ne _ (mul_ne_zero ht hr), smul_smul]
    have h : (t * r)⁻¹ * t = r⁻¹ := by field_simp
    rw [h]

theorem poleFun_homPoint (c : E) (r : ℝ) (h : 0 < ‖c‖ ^ 2 + r ^ 2) (hr : 0 ≤ r) :
    poleFun (homPoint c r) = WithLp.toLp 2
      ((2 * r / (‖c‖ ^ 2 + r ^ 2)) • c, (‖c‖ ^ 2 - r ^ 2) / (‖c‖ ^ 2 + r ^ 2)) := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [homPoint_zero, poleFun_infty]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · simp
    · have h1 : ‖c‖ ^ 2 ≠ 0 := by
        have := h.ne'
        simpa using this
      change (1 : ℝ) = _
      simp [h1]
  · have h1 : ‖r⁻¹ • c‖ ^ 2 = ‖c‖ ^ 2 / r ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      field_simp
    rw [homPoint_of_ne _ hr.ne', poleFun_coe, h1, smul_smul]
    have h3 := h.ne'
    have h4 : ‖c‖ ^ 2 / r ^ 2 + 1 ≠ 0 := by positivity
    refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (· • _) ?_) ?_)
    · field_simp
    · change (‖c‖ ^ 2 / r ^ 2 - 1) / (‖c‖ ^ 2 / r ^ 2 + 1) = _
      field_simp

variable (E) in
/-- The normalized homogeneous coordinates `(c, r)` with `|c|² + r² = 1` and `r ≥ 0`. -/
abbrev HalfSphere : Type _ := {q : E × ℝ // ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2}

variable [FiniteDimensional ℝ E]

/-- Homogeneous coordinates depend continuously on parameters. -/
theorem continuous_homPoint {T : Type*} [TopologicalSpace T] {c : T → E} {r : T → ℝ}
    (hc : Continuous c) (hr : Continuous r) (h : ∀ t, 0 < ‖c t‖ ^ 2 + r t ^ 2)
    (h0 : ∀ t, 0 ≤ r t) : Continuous fun t ↦ homPoint (c t) (r t) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  have hp : IsEmbedding (poleFun (V := E)) :=
    (continuous_poleFun.isClosedEmbedding poleFun_injective).isEmbedding
  rw [hp.continuous_iff]
  have h1 : ∀ t, ‖c t‖ ^ 2 + r t ^ 2 ≠ 0 := fun t ↦ (h t).ne'
  refine Continuous.congr ?_ fun t ↦ (poleFun_homPoint (c t) (r t) (h t) (h0 t)).symm
  fun_prop (disch := assumption)

/-- A map on `T × S^E` is continuous if it is continuous in normalized homogeneous coordinates. -/
theorem continuous_of_homPoint [Nontrivial E] {T Z : Type*} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [TopologicalSpace Z] {F : T × OnePoint E → Z}
    (h : Continuous fun p : T × HalfSphere E ↦
      F (p.1, homPoint p.2.1.1 p.2.1.2)) : Continuous F := by
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  have : CompactSpace (HalfSphere E) := by
    refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
      ((isCompact_closedBall (0 : E) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const continuous_snd)) ?_)
    rintro ⟨c, r⟩ ⟨h1, h2⟩
    change ‖c‖ ^ 2 + r ^ 2 = 1 at h1
    change 0 ≤ r at h2
    have := norm_nonneg c
    exact ⟨mem_closedBall_zero_iff.2 (by nlinarith), h2, by nlinarith⟩
  let π : T × HalfSphere E → T × OnePoint E := fun p ↦ (p.1, homPoint p.2.1.1 p.2.1.2)
  have hπ : Continuous π := continuous_fst.prodMk (continuous_homPoint (by fun_prop) (by fun_prop)
    (fun p ↦ zero_lt_one.trans_eq p.2.2.1.symm) fun p ↦ p.2.2.2)
  have hs : Function.Surjective π := by
    rintro ⟨t, u⟩
    induction u using OnePoint.rec with
    | infty =>
      obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
      exact ⟨(t, ⟨(e, 0), by simp [he], le_rfl⟩), Prod.ext rfl (homPoint_zero e)⟩
    | coe c =>
      have h1 : 0 < ‖c‖ ^ 2 + 1 := by positivity
      let r := (√(‖c‖ ^ 2 + 1))⁻¹
      have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 h1)
      have h2 : r ^ 2 * (‖c‖ ^ 2 + 1) = 1 := by
        rw [inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
      refine ⟨(t, ⟨(r • c, r), ?_, hr.le⟩), Prod.ext rfl ?_⟩
      · change ‖r • c‖ ^ 2 + r ^ 2 = 1
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        linarith
      · change homPoint (r • c) r = c
        have h3 := homPoint_smul c 1 hr.ne'
        rwa [mul_one, homPoint_one] at h3
  exact (hπ.isClosedMap.isQuotientMap hπ hs).continuous_iff.2 h

end Homogeneous

/-- The direct sum `V ⊕ V` with the euclidean norm. -/
abbrev Double (V : Type*) : Type _ := WithLp 2 (V × V)

/-- The point `(a, b)` of `V ⊕ V`. -/
abbrev pair {V : Type*} (a b : V) : Double V := WithLp.toLp 2 (a, b)

theorem norm_pair_sq {V : Type*} [NormedAddCommGroup V] (a b : V) :
    ‖pair a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _

namespace BiradialMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : BiradialMap V)

/-- **The Hopf construction** `N(a, b) = (2 B(a, b), |b|² - |a|²)`. -/
def hopf (a b : V) : WithLp 2 (V × ℝ) :=
  WithLp.toLp 2 ((2 : ℝ) • B.toFun (a, b), ‖b‖ ^ 2 - ‖a‖ ^ 2)

theorem norm_hopf (a b : V) : ‖B.hopf a b‖ = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  change ‖(2 : ℝ) • B.toFun (a, b)‖ ^ 2 + ‖‖b‖ ^ 2 - ‖a‖ ^ 2‖ ^ 2 = _
  rw [norm_smul, B.norm_map', Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
  ring

theorem hopf_smul {t : ℝ} (ht : 0 ≤ t) (a b : V) :
    B.hopf (t • a) (t • b) = t ^ 2 • B.hopf a b := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · change (2 : ℝ) • B.toFun (t • a, t • b) = t ^ 2 • (2 : ℝ) • B.toFun (a, b)
    rw [B.map_smul_left' t ht, B.map_smul_right' t ht, smul_smul t t, ← sq, smul_comm]
  · change ‖t • b‖ ^ 2 - ‖t • a‖ ^ 2 = t ^ 2 * (‖b‖ ^ 2 - ‖a‖ ^ 2)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht]
    ring

/-- The second coordinate `N(a, b) / (|a|² + |b|² + r²)` of the point `[a : b : r]`. -/
def homValue (a b : V) (r : ℝ) : WithLp 2 (V × ℝ) :=
  (‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2)⁻¹ • B.hopf a b

theorem norm_homValue (a b : V) (r : ℝ) :
    ‖B.homValue a b r‖ = (‖a‖ ^ 2 + ‖b‖ ^ 2) / (‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2) := by
  rw [homValue, norm_smul, B.norm_hopf, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

theorem homValue_smul (a b : V) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    B.homValue (t • a) (t • b) (t * r) = B.homValue a b r := by
  rw [homValue, homValue, B.hopf_smul ht.le, smul_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg ht.le]
  congr 1
  rw [show (t * ‖a‖) ^ 2 + (t * ‖b‖) ^ 2 + (t * r) ^ 2 =
    t ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2) by ring, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (by positivity), one_mul]

theorem snd_homValue (a b : V) (r : ℝ) : (B.homValue a b r).snd =
    (‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2)⁻¹ * (‖b‖ ^ 2 - ‖a‖ ^ 2) := rfl

theorem fst_homValue (a b : V) (r : ℝ) : (B.homValue a b r).fst =
    (‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2)⁻¹ • (2 : ℝ) • B.toFun (a, b) := rfl

theorem continuous_homValue {T : Type*} [TopologicalSpace T] {a b : T → V}
    {r : T → ℝ} (ha : Continuous a) (hb : Continuous b) (hr : Continuous r)
    (h : ∀ t, 0 < ‖a t‖ ^ 2 + ‖b t‖ ^ 2 + r t ^ 2) :
    Continuous fun t ↦ B.homValue (a t) (b t) (r t) := by
  have h1 : ∀ t, ‖a t‖ ^ 2 + ‖b t‖ ^ 2 + r t ^ 2 ≠ 0 := fun t ↦ (h t).ne'
  have h2 := B.continuous_toFun
  unfold homValue hopf
  fun_prop (disch := assumption)

end BiradialMap

/-! ### The space -/

section Space

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : BiradialMap V)

/-- The subset of `S^{V ⊕ V} × (V ⊕ ℝ)` of the points `(z, N(z) / (1 + |z|²))`, `z ∈ V ⊕ V`, and
`(∞, w)`, `|w| = 1`. -/
def hopfSet : Set (OnePoint (Double V) × WithLp 2 (V × ℝ)) :=
  {p | (∃ a b, p = (homPoint (pair a b) 1, B.homValue a b 1)) ∨ p.1 = ∞ ∧ ‖p.2‖ = 1}

/-- **The mapping cone of the Hopf construction** of `B`. -/
def HopfSpace : Type := hopfSet B

instance : TopologicalSpace (HopfSpace B) := inferInstanceAs (TopologicalSpace (hopfSet B))

theorem isCompact_hopfSet [FiniteDimensional ℝ V] : IsCompact (hopfSet B) := by
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  have : ProperSpace (WithLp 2 (V × ℝ)) := FiniteDimensional.proper ℝ _
  let n : OnePoint (Double V) → ℝ := fun z ↦ ((poleFun z).snd + 1) / 2
  have hn : Continuous n := by
    have := continuous_poleFun (V := Double V)
    fun_prop
  have hn1 : ∀ a b : V, n (homPoint (pair a b) 1) = ‖B.homValue a b 1‖ := fun a b ↦ by
    simp only [n]
    rw [poleFun_homPoint _ 1 (by positivity) zero_le_one, B.norm_homValue, norm_pair_sq]
    change ((‖a‖ ^ 2 + ‖b‖ ^ 2 - 1 ^ 2) / (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 ^ 2) + 1) / 2 = _
    field_simp
    ring
  have hn2 : n ∞ = 1 := by
    simp only [n]
    rw [poleFun_infty]
    change ((1 : ℝ) + 1) / 2 = 1
    norm_num
  -- the points whose first coordinate is infinite and the points over `V ⊕ V`
  let C : Set (OnePoint (Double V) × WithLp 2 (V × ℝ)) :=
    {p | (∃ a b, p = (homPoint (pair a b) 1, B.homValue a b 1)) ∨ p.1 = ∞}
  have hC : IsClosed C := by
    let U : Set (Double V × WithLp 2 (V × ℝ)) := {p | p.2 ≠ B.homValue p.1.fst p.1.snd 1}
    have hU : IsOpen U := by
      refine isOpen_ne_fun continuous_snd (B.continuous_homValue (by fun_prop) (by fun_prop)
        continuous_const fun _ ↦ by positivity)
    have h1 : C = ((Prod.map ((↑) : Double V → OnePoint (Double V)) id) '' U)ᶜ := by
      ext ⟨z, w⟩
      induction z using OnePoint.rec with
      | infty =>
        refine iff_of_true (.inr rfl) ?_
        rintro ⟨p, -, hp⟩
        exact OnePoint.coe_ne_infty _ (congrArg Prod.fst hp)
      | coe c =>
        have h2 : homPoint (pair c.fst c.snd) 1 = (c : OnePoint (Double V)) := homPoint_one _
        constructor
        · rintro (⟨a, b, h⟩ | h)
          · rintro ⟨p, hp, hp'⟩
            obtain ⟨h3, h4⟩ := Prod.mk.inj (hp'.trans h)
            rw [homPoint_one] at h3
            have h5 := OnePoint.coe_injective h3
            exact hp (h4.trans (by rw [h5]; rfl))
          · exact absurd h (OnePoint.coe_ne_infty c)
        · intro h
          refine .inl ⟨c.fst, c.snd, Prod.ext h2.symm ?_⟩
          by_contra h3
          exact h ⟨(c, w), h3, rfl⟩
    rw [h1]
    exact ((OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id).isOpenMap U hU).isClosed_compl
  have h1 : hopfSet B = C ∩ {p | ‖p.2‖ = n p.1} := by
    ext ⟨z, w⟩
    constructor
    · rintro (⟨a, b, h⟩ | ⟨h, h'⟩)
      · refine ⟨.inl ⟨a, b, h⟩, ?_⟩
        rw [h]
        exact (hn1 a b).symm
      · refine ⟨.inr h, ?_⟩
        change z = ∞ at h
        rw [h]
        exact h'.trans hn2.symm
    · rintro ⟨h | h, h'⟩
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        change z = ∞ at h
        rw [h] at h'
        exact h'.trans hn2
  have h2 : IsClosed (hopfSet B) := by
    rw [h1]
    exact hC.inter (isClosed_eq (by fun_prop) (hn.comp continuous_fst))
  refine IsCompact.of_isClosed_subset
    ((isCompact_univ (X := OnePoint (Double V))).prod
      (isCompact_closedBall (0 : WithLp 2 (V × ℝ)) 1)) h2 ?_
  rintro p (⟨a, b, rfl⟩ | ⟨-, h⟩)
  · refine ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
    rw [B.norm_homValue]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
  · exact ⟨mem_univ _, mem_closedBall_zero_iff.2 h.le⟩

instance [FiniteDimensional ℝ V] : CompactSpace (HopfSpace B) :=
  isCompact_iff_compactSpace.1 (isCompact_hopfSet B)

instance [FiniteDimensional ℝ V] : T2Space (HopfSpace B) :=
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  inferInstanceAs (T2Space (hopfSet B))

namespace HopfSpace

variable {B}

@[ext]
theorem ext {x y : HopfSpace B} (h : x.1.1 = y.1.1) (h' : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h h')

theorem continuous_mk {T : Type*} [TopologicalSpace T] {f : T → HopfSpace B}
    (h : Continuous fun t ↦ (f t).1.1) (h' : Continuous fun t ↦ (f t).1.2) : Continuous f :=
  (h.prodMk h').subtype_mk _

theorem continuous_fst' : Continuous fun x : HopfSpace B ↦ x.1.1 :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_snd' : Continuous fun x : HopfSpace B ↦ x.1.2 :=
  continuous_snd.comp continuous_subtype_val

variable (B)

/-- **The point** `[a : b : r]` for `(a, b, r) ≠ 0` and `r ≥ 0`. -/
def point (a b : V) (r : ℝ) (h : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2) (h0 : 0 ≤ r) : HopfSpace B :=
  ⟨(homPoint (pair a b) r, B.homValue a b r), by
    rcases h0.eq_or_lt with rfl | hr
    · refine .inr ⟨homPoint_zero _, ?_⟩
      rw [B.norm_homValue]
      have h1 : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≠ 0 := by
        have := h.ne'
        simpa using this
      simp [h1]
    · refine .inl ⟨r⁻¹ • a, r⁻¹ • b, Prod.ext ?_ ?_⟩
      · rw [← homPoint_smul (pair a b) r (inv_ne_zero hr.ne'), inv_mul_cancel₀ hr.ne']
        rfl
      · rw [← B.homValue_smul a b r (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']⟩

theorem point_smul (a b : V) (r : ℝ) {t : ℝ} (ht : 0 < t) (h h0 h' h0') :
    point B (t • a) (t • b) (t * r) h h0 = point B a b r h' h0' :=
  ext (homPoint_smul (pair a b) r ht.ne') (B.homValue_smul a b r ht)

theorem continuous_point [FiniteDimensional ℝ V] {T : Type*} [TopologicalSpace T] {a b : T → V}
    {r : T → ℝ} (ha : Continuous a) (hb : Continuous b) (hr : Continuous r)
    (h : ∀ t, 0 < ‖a t‖ ^ 2 + ‖b t‖ ^ 2 + r t ^ 2) (h0 : ∀ t, 0 ≤ r t) :
    Continuous fun t ↦ point B (a t) (b t) (r t) (h t) (h0 t) :=
  continuous_mk (continuous_homPoint (by fun_prop) hr (fun t ↦ by
    rw [norm_pair_sq]
    exact h t) h0) (B.continuous_homValue ha hb hr h)

/-- The point `(a, b)` of `V ⊕ V`, as a point of the space. -/
def cell (a b : V) : HopfSpace B := point B a b 1 (by positivity) zero_le_one

variable [FiniteDimensional ℝ V]

/-- **The inclusion** of the sphere `S^V ≅ S(V ⊕ ℝ)`. -/
def sphereIncl : C(OnePoint V, HopfSpace B) where
  toFun u := ⟨(∞, poleFun u), .inr ⟨rfl, mem_sphere_zero_iff_norm.1 (poleFun_mem u)⟩⟩
  continuous_toFun := continuous_mk continuous_const continuous_poleFun

theorem sphereIncl_injective : Function.Injective (sphereIncl B) := fun _ _ h ↦
  poleFun_injective (congrArg (fun x : HopfSpace B ↦ x.1.2) h)

/-- **The projection** `X → S^{V ⊕ V}`. -/
def proj : C(HopfSpace B, OnePoint (Double V)) := ⟨fun x ↦ x.1.1, continuous_fst'⟩

theorem proj_eq_infty_iff (x : HopfSpace B) : proj B x = ∞ ↔ x ∈ range (sphereIncl B) := by
  constructor
  · intro h
    obtain ⟨⟨z, w⟩, ⟨a, b, h1⟩ | ⟨_, h1⟩⟩ := x
    · exact absurd ((congrArg Prod.fst h1).symm.trans h) (by
        rw [homPoint_one]
        exact OnePoint.coe_ne_infty _)
    · obtain ⟨u, hu⟩ := exists_poleFun_eq (mem_sphere_zero_iff_norm.2 h1)
      exact ⟨u, HopfSpace.ext h.symm hu⟩
  · rintro ⟨u, rfl⟩
    rfl

omit [FiniteDimensional ℝ V] in
theorem eq_cell_or_eq_infty (x : HopfSpace B) : (∃ a b, x = cell B a b) ∨ x.1.1 = ∞ := by
  obtain ⟨p, ⟨a, b, h⟩ | h⟩ := x
  · exact .inl ⟨a, b, Subtype.ext h⟩
  · exact .inr h.1

/-- The projection `X → S^{V ⊕ V}` collapses the sphere `S^V` to the point at infinity. -/
theorem isCollapse_proj : IsCollapse (proj B) (range (sphereIncl B)) ∞ := by
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  refine PointedGSpace.isCollapse_of_compact (proj B).continuous (fun z ↦ ?_)
    (fun x hx ↦ (proj_eq_infty_iff B x).2 hx) fun x y h hx ↦ ?_
  · induction z using OnePoint.rec with
    | infty => exact ⟨sphereIncl B ∞, rfl⟩
    | coe c => exact ⟨cell B c.fst c.snd, homPoint_one _⟩
  · have hy : y.1.1 ≠ ∞ := fun hy ↦ hx ((proj_eq_infty_iff B x).1 (h.trans hy))
    obtain ⟨a, b, rfl⟩ := (eq_cell_or_eq_infty B x).resolve_right fun h1 ↦
      hx ((proj_eq_infty_iff B x).1 h1)
    obtain ⟨a', b', rfl⟩ := (eq_cell_or_eq_infty B y).resolve_right hy
    have h1 := (homPoint_one (pair a b)).symm.trans (Eq.trans h (homPoint_one (pair a' b')))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WithLp.toLp_injective 2 (OnePoint.coe_injective h1))
    rfl

end HopfSpace

end Space

end TopComb.KTheory
