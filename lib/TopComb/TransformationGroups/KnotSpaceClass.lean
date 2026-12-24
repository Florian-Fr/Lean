module

public import TopComb.TransformationGroups.KnotSpaceModel
public import TopComb.TransformationGroups.HalfTurnFrame
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Metrizable.Basic

/-!
# The class of a map `B - A → S¹`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.10.
Let `A ⊆ B` be closed subsets of `X` and let `S : X → C`, `S(x) = (r, w)`, be a family of Gram
matrices with `r = 0` on `A`, `|w| = r > 0` on `B - A` and `|w| < r` off `B`
(`TopComb.IsGramFamily B A S`). Its **angle** is the map `z_S = w/r : B - A → S¹`
(`TopComb.gramAngle`). The orbit types of `W(S)` are `O(n)` on `A`, `O(n - 1)` on `B - A` and
`O(n - 2)` off `B` (`TopComb.knotStructure`).

* `TopComb.exists_isGramFamily`: every map `g : B - A → S¹` is the angle of a family.
* `TopComb.gramSpaceOver_equivalent_of_homotopic`: `W(S) ≅ W(S')` over `X` when `z_S ≃ z_S'` or
  `z_S ≃ z̄_S'`.
* `TopComb.homotopic_of_gramSpaceOver_equivalent`: the converse, for `X - A` contractible and
  `X - B` connected.

So the equivalence classes over `X` of the spaces `W(S)` are the elements of
`[B - A, S¹]/{±1} = H¹(B - A; ℤ)/{±1}`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Complex ComplexConjugate Matrix
  unitInterval

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Homotopic maps to the circle -/

section Circle

variable {Y : Type*} [TopologicalSpace Y]

/-- **Homotopic maps to the circle differ by an exponential**: `f = e^{iθ} g` for a map
`θ : Y → ℝ`. -/
theorem exists_exp_mul_eq_of_homotopic {f g : C(Y, Circle)} (h : f.Homotopic g) :
    ∃ θ : C(Y, ℝ), ∀ y, f y = Circle.exp (θ y) * g y := by
  obtain ⟨H⟩ := h.symm
  let K : C(I × Y, Circle) := ⟨fun p => H p * (g p.2)⁻¹,
    H.continuous.mul (g.continuous.comp continuous_snd).inv⟩
  have hK : ∀ y, K (0, y) = Circle.exp ((ContinuousMap.const Y (0 : ℝ)) y) := fun y => by
    change H (0, y) * (g y)⁻¹ = Circle.exp 0
    rw [H.apply_zero, mul_inv_cancel, Circle.exp_zero]
  let L := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const Y (0 : ℝ)) hK
  refine ⟨⟨fun y => L (1, y), L.continuous.comp (by fun_prop)⟩, fun y => ?_⟩
  have h1 := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ hK) (1, y)
  change Circle.exp (L (1, y)) = H (1, y) * (g y)⁻¹ at h1
  change f y = Circle.exp (L (1, y)) * g y
  rw [h1, H.apply_one, inv_mul_cancel_right]

/-- **Maps differing by an exponential are homotopic.** -/
theorem homotopic_of_exp_mul_eq {f g : C(Y, Circle)} (θ : C(Y, ℝ))
    (h : ∀ y, f y = Circle.exp (θ y) * g y) : f.Homotopic g :=
  ContinuousMap.Homotopic.symm ⟨
    { toFun := fun p => Circle.exp (p.1 * θ p.2) * g p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp [h] }⟩

/-- A map from a contractible space to the circle is an exponential. -/
theorem exists_exp_eq_of_contractible [ContractibleSpace Y] (f : C(Y, Circle)) :
    ∃ θ : C(Y, ℝ), ∀ y, f y = Circle.exp (θ y) := by
  obtain ⟨z, hz⟩ := id_nullhomotopic Y
  have h : f.Homotopic (ContinuousMap.const Y (f z)) := by
    have := (ContinuousMap.Homotopic.refl f).comp hz
    exact this
  obtain ⟨θ, hθ⟩ := exists_exp_mul_eq_of_homotopic h
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f z)
  refine ⟨⟨fun y => θ y + t, by fun_prop⟩, fun y => ?_⟩
  exact (hθ y).trans ((congrArg (Circle.exp (θ y) * ·) ht.symm).trans (Circle.exp_add _ _).symm)

end Circle

/-! ### Families of Gram matrices -/

variable {n : ℕ} {X : Type} [TopologicalSpace X]

open Classical in
/-- **The orbit structure of Section V.10**: `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and
`O(n)/O(n - 2)` off `B`. -/
def knotStructure (n : ℕ) (B A : Set X) (x : X) : OrbitType (orthogonalGroup (Fin n) ℝ) :=
  if x ∈ A then OrbitType.mk ⊤
  else if x ∈ B then OrbitType.mk (orthogonalStabilizer n 1)
  else OrbitType.mk (orthogonalStabilizer n 2)

/-- **A family of Gram matrices `(r, w)` with the strata `A ⊆ B`**: `r = 0` on `A`, `|w| = r > 0`
on `B - A` and `|w| < r` off `B`. -/
structure IsGramFamily (B A : Set X) (S : C(X, gramCone)) : Prop where
  zero : ∀ x ∈ A, (S x).1.1 = 0
  pos : ∀ x ∉ A, 0 < (S x).1.1
  boundary : ∀ x ∈ B, ‖(S x).1.2‖ = (S x).1.1
  interior : ∀ x ∉ B, ‖(S x).1.2‖ < (S x).1.1

variable {B A : Set X} {S S' : C(X, gramCone)}

theorem IsGramFamily.knotStructure_eq (h : IsGramFamily B A S) (x : X) :
    knotStructure n B A x = coneStructure n (S x) := by
  unfold knotStructure
  split_ifs with h₁ h₂
  · rw [coneStructure_zero (h.zero x h₁)]
  · rw [coneStructure_boundary (h.pos x h₁) (h.boundary x h₂)]
  · rw [coneStructure_interior (h.interior x h₂)]

/-- **The angle `z_S = w/r : B - A → S¹`** of a family of Gram matrices. -/
def gramAngle (h : IsGramFamily B A S) : C(↥(B \ A), Circle) where
  toFun x := ⟨(S x).1.2 / (S x).1.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (h.pos x x.2.2).le,
      h.boundary x x.2.1, div_self (h.pos x x.2.2).ne'])⟩
  continuous_toFun := by
    have h₁ : Continuous fun x : ↥(B \ A) => (S x).1 :=
      continuous_subtype_val.comp (S.continuous.comp continuous_subtype_val)
    exact Continuous.subtype_mk (Continuous.div (continuous_snd.comp h₁)
      (Complex.continuous_ofReal.comp (continuous_fst.comp h₁)) fun x =>
        Complex.ofReal_ne_zero.2 (h.pos x x.2.2).ne') _

theorem coe_gramAngle (h : IsGramFamily B A S) (x : ↥(B \ A)) :
    (gramAngle h x : ℂ) = (S x).1.2 / (S x).1.1 :=
  rfl

theorem IsGramFamily.snd_eq (h : IsGramFamily B A S) (x : ↥(B \ A)) :
    (S x).1.2 = (S x).1.1 * (gramAngle h x : ℂ) := by
  rw [coe_gramAngle, mul_div_cancel₀]
  exact_mod_cast (h.pos x x.2.2).ne'

/-- The conjugate family `(r, w̄)`. -/
def conjFamily (S : C(X, gramCone)) : C(X, gramCone) where
  toFun x := ⟨((S x).1.1, conj (S x).1.2), by
    change ‖conj (S x).1.2‖ ≤ _
    rw [Complex.norm_conj]
    exact (S x).2⟩
  continuous_toFun := by
    have h₁ : Continuous fun x => (S x).1 := continuous_subtype_val.comp S.continuous
    exact ((continuous_fst.comp h₁).prodMk
      (Complex.continuous_conj.comp (continuous_snd.comp h₁))).subtype_mk _

theorem IsGramFamily.conj (h : IsGramFamily B A S) : IsGramFamily B A (conjFamily S) where
  zero := h.zero
  pos := h.pos
  boundary x hx := (Complex.norm_conj _).trans (h.boundary x hx)
  interior x hx := (Complex.norm_conj _).trans_lt (h.interior x hx)

theorem gramAngle_conj (h : IsGramFamily B A S) (x : ↥(B \ A)) :
    gramAngle h.conj x = (gramAngle h x)⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj, coe_gramAngle, coe_gramAngle, map_div₀, Complex.conj_ofReal]
  rfl

/-- The multiple `(φ r, φ w)` of a Gram matrix. -/
theorem smul_mem_gramCone {p : ℝ × ℂ} (hp : p ∈ gramCone) {t : ℝ} (ht : 0 ≤ t) :
    (t * p.1, (t : ℂ) * p.2) ∈ gramCone := by
  change ‖(t : ℂ) * p.2‖ ≤ t * p.1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hp ht

/-- **Every map `B - A → S¹` is the angle of a family of Gram matrices**, for closed subsets
`A ⊆ B` of a metrizable space. -/
theorem exists_isGramFamily [MetrizableSpace X] (hB : IsClosed B) (hA : IsClosed A) (hAB : A ⊆ B)
    (g : C(↥(B \ A), Circle)) : ∃ (S : C(X, gramCone)) (h : IsGramFamily B A S),
      gramAngle h = g := by
  classical
  let := metrizableSpaceMetric X
  -- extend `g` over `X - A`, with values in the disk
  let i : ↥(B \ A) → ↥Aᶜ := fun x => ⟨x, x.2.2⟩
  have hi : IsClosedEmbedding i := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    have : range i = Subtype.val ⁻¹' B := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.1, fun hx => ⟨⟨x, hx, x.2⟩, rfl⟩⟩
    rw [this]
    exact hB.preimage continuous_subtype_val
  obtain ⟨w, hw₁, hw⟩ : ∃ w : C(↥Aᶜ, ℂ), (∀ x, ‖w x‖ ≤ 1) ∧ ∀ x, w (i x) = g x := by
    let g' : C(↥(B \ A), closedBall (0 : ℂ) 1) :=
      ⟨fun x => ⟨g x, by simp⟩, by fun_prop⟩
    obtain ⟨G, hG⟩ := g'.exists_extension hi
    exact ⟨⟨fun x => (G x).1, by fun_prop⟩, fun x => mem_closedBall_zero_iff.1 (G x).2,
      fun x => congrArg Subtype.val (ContinuousMap.congr_fun hG x)⟩
  -- the distance functions
  let a : X → ℝ := fun x => if A = ∅ then 1 else infDist x A
  let b : X → ℝ := fun x => if B = ∅ then 1 else infDist x B
  have ha : Continuous a := by
    by_cases h : A = ∅
    · simpa [a, h] using continuous_const
    · simpa [a, h] using continuous_infDist_pt A
  have hb : Continuous b := by
    by_cases h : B = ∅
    · simpa [b, h] using continuous_const
    · simpa [b, h] using continuous_infDist_pt B
  have ha0 : ∀ x ∈ A, a x = 0 := fun x hx => by
    simp only [a, ite_eq_right (nonempty_of_mem hx).ne_empty, infDist_zero_of_mem hx]
  have ha1 : ∀ x ∉ A, 0 < a x := fun x hx => by
    by_cases h : A = ∅
    · simp [a, h]
    · simp only [a, ite_eq_right h]
      exact (hA.notMem_iff_infDist_pos (nonempty_iff_ne_empty.2 h)).1 hx
  have hb0 : ∀ x ∈ B, b x = 0 := fun x hx => by
    simp only [b, ite_eq_right (nonempty_of_mem hx).ne_empty, infDist_zero_of_mem hx]
  have hb1 : ∀ x ∉ B, 0 < b x := fun x hx => by
    by_cases h : B = ∅
    · simp [b, h]
    · simp only [b, ite_eq_right h]
      exact (hB.notMem_iff_infDist_pos (nonempty_iff_ne_empty.2 h)).1 hx
  clear_value a b
  have hbn : ∀ x, 0 ≤ b x := fun x => by
    by_cases h : x ∈ B
    · exact (hb0 x h).ge
    · exact (hb1 x h).le
  have han : ∀ x, 0 ≤ a x := fun x => by
    by_cases h : x ∈ A
    · exact (ha0 x h).ge
    · exact (ha1 x h).le
  -- the second component `a w/(1 + b)`
  let W : X → ℂ := fun x => if h : x ∈ A then 0 else ((a x / (1 + b x) : ℝ) : ℂ) * w ⟨x, h⟩
  have hq : ∀ x, 0 ≤ a x / (1 + b x) := fun x => div_nonneg (han x) (by linarith [hbn x])
  have hWn : ∀ x, ‖W x‖ ≤ a x / (1 + b x) := fun x => by
    by_cases h : x ∈ A
    · simp only [W, dite_eq_left h, norm_zero]
      exact hq x
    · simp only [W, dite_eq_right h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq x)]
      exact mul_le_of_le_one_right (hq x) (hw₁ _)
  have hqa : ∀ x, a x / (1 + b x) ≤ a x := fun x =>
    div_le_self (han x) (by linarith [hbn x])
  have hWc : Continuous W := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : x ∈ A
    · have hx : W x = 0 := by simp only [W, dite_eq_left h]
      rw [ContinuousAt, hx]
      refine squeeze_zero_norm (fun y => (hWn y).trans (hqa y)) ?_
      have := ha.tendsto x
      rwa [ha0 x h] at this
    · refine ContinuousOn.continuousAt (s := Aᶜ) ?_ (hA.isOpen_compl.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have h₀ : Continuous fun x : X => a x / (1 + b x) :=
        ha.div (continuous_const.add hb) fun y => (add_pos_of_pos_of_nonneg one_pos (hbn y)).ne'
      have h₁ : Continuous fun y : ↥Aᶜ => ((a y / (1 + b y) : ℝ) : ℂ) * w y :=
        (Complex.continuous_ofReal.comp (h₀.comp continuous_subtype_val)).mul w.continuous
      refine h₁.congr fun y => ?_
      simp only [W, domRestrict_apply, dite_eq_right (show (y : X) ∉ A from y.2)]
  let S : C(X, gramCone) := ⟨fun x => ⟨(a x, W x), (hWn x).trans (hqa x)⟩,
    (ha.prodMk hWc).subtype_mk _⟩
  have hWB : ∀ (x : X) (h : x ∉ A) (h' : x ∈ B), W x = a x * (g ⟨x, h', h⟩ : ℂ) := fun x h h' => by
    simp only [W, dite_eq_right h, hb0 x h', add_zero, div_one]
    rw [← hw]
  have hS : IsGramFamily B A S :=
    { zero := ha0
      pos := ha1
      boundary := fun x hx => by
        by_cases h : x ∈ A
        · change ‖W x‖ = a x
          simp only [W, dite_eq_left h, norm_zero, ha0 x h]
        · change ‖W x‖ = a x
          rw [hWB x h hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (han x),
            Circle.norm_coe, mul_one]
      interior := fun x hx => by
        have h : x ∉ A := fun h => hx (hAB h)
        change ‖W x‖ < a x
        refine (hWn x).trans_lt ?_
        exact div_lt_self (ha1 x h) (by linarith [hb1 x hx]) }
  refine ⟨S, hS, ContinuousMap.ext fun x => Subtype.ext ?_⟩
  rw [coe_gramAngle]
  change W x / (a x : ℂ) = _
  rw [hWB x x.2.2 x.2.1, mul_div_cancel_left₀]
  exact_mod_cast (ha1 x x.2.2).ne'

/-! ### Homotopic angles give equivalent spaces -/

section Homotopic

variable (hn : 2 ≤ n) [MetrizableSpace X]

private theorem equivalent_of_homotopic (hB : IsClosed B) (hA : IsClosed A) (hAB : A ⊆ B)
    (h : IsGramFamily B A S) (h' : IsGramFamily B A S')
    (hh : (gramAngle h').Homotopic (gramAngle h)) :
    (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
      (gramSpaceOver hn S' (h'.knotStructure_eq (n := n))) := by
  classical
  let := metrizableSpaceMetric X
  obtain ⟨θ, hθ⟩ := exists_exp_mul_eq_of_homotopic hh
  let i : ↥(B \ A) → ↥Aᶜ := fun x => ⟨x, x.2.2⟩
  have hi : IsClosedEmbedding i := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    have : range i = Subtype.val ⁻¹' B := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.1, fun hx => ⟨⟨x, hx, x.2⟩, rfl⟩⟩
    rw [this]
    exact hB.preimage continuous_subtype_val
  obtain ⟨Θ, hΘ⟩ := θ.exists_extension hi
  -- the rotation by `-θ/2`
  let u : X → ℂ := fun x => if h : x ∈ A then 1 else Circle.exp (-(Θ ⟨x, h⟩ / 2))
  have hu₁ : ∀ x, normSq (u x) = 1 := fun x => by
    by_cases h : x ∈ A
    · simp only [u, dite_eq_left h, map_one]
    · simp only [u, dite_eq_right h, Circle.normSq_coe]
  have huc : ContinuousOn u Aᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : Continuous fun y : ↥Aᶜ => (Circle.exp (-(Θ y / 2)) : ℂ) := by fun_prop
    refine h₁.congr fun y => ?_
    simp only [u, domRestrict_apply, dite_eq_right (show (y : X) ∉ A from y.2)]
  let W : X → ℂ := fun x => (S x).1.2 * conj (u x) ^ 2
  have hWn : ∀ x, ‖W x‖ = ‖(S x).1.2‖ := fun x => by
    have : ‖u x‖ = 1 := by
      have h1 := hu₁ x
      rw [Complex.normSq_eq_norm_sq] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    simp only [W, norm_mul, norm_pow, Complex.norm_conj, this, one_pow, mul_one]
  have hr : Continuous fun x => (S x).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp S.continuous)
  have hw : Continuous fun x => (S x).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp S.continuous)
  have hWc : Continuous W := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ A
    · have h0 : W x = 0 := norm_eq_zero.1 (by
        rw [hWn, h.boundary x (hAB hx), h.zero x hx])
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (fun y => (hWn y).le.trans (S y).2) ?_
      have := hr.tendsto x
      rwa [h.zero x hx] at this
    · refine ContinuousOn.continuousAt (s := Aᶜ) ?_ (hA.isOpen_compl.mem_nhds hx)
      exact hw.continuousOn.mul ((Complex.continuous_conj.comp_continuousOn huc).pow 2)
  let T : C(X, gramCone) := ⟨fun x => ⟨((S x).1.1, W x), (hWn x).le.trans (S x).2⟩,
    (hr.prodMk hWc).subtype_mk _⟩
  have hT : IsGramFamily B A T :=
    { zero := h.zero
      pos := h.pos
      boundary := fun x hx => (hWn x).trans (h.boundary x hx)
      interior := fun x hx => (hWn x).trans_lt (h.interior x hx) }
  refine (gramSpaceOver_equivalent_of_rotation hn (S' := T) _
    (hT.knotStructure_eq) (u := u) (huc.mono fun x hx hxA => hx (h.zero x hxA)) hu₁
      (fun _ => rfl) fun _ => rfl).trans ?_
  refine gramSpaceOver_equivalent_of_angle hn (HereditarilyParacompact.of_metrizableSpace) _ _
    fun x => ?_
  by_cases hxA : x ∈ A
  · exact Or.inl ⟨hT.zero x hxA, h'.zero x hxA⟩
  by_cases hxB : x ∈ B
  · refine Or.inr (Or.inr ⟨hT.pos x hxA, h'.pos x hxA, gramAngle h' ⟨x, hxB, hxA⟩,
      Circle.norm_coe _, ?_, h'.snd_eq ⟨x, hxB, hxA⟩⟩)
    change W x = (S x).1.1 * _
    have h1 : (S x).1.2 = (S x).1.1 * (gramAngle h ⟨x, hxB, hxA⟩ : ℂ) := h.snd_eq ⟨x, hxB, hxA⟩
    have h2 : conj (u x) ^ 2 = (Circle.exp (θ ⟨x, hxB, hxA⟩) : ℂ) := by
      have h3 : Θ ⟨x, hxA⟩ = θ ⟨x, hxB, hxA⟩ := ContinuousMap.congr_fun hΘ ⟨x, hxB, hxA⟩
      simp only [u, dite_eq_right hxA]
      rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, neg_neg, h3, ← Circle.coe_pow]
      congr 1
      rw [pow_two, ← Circle.exp_add, add_halves]
    rw [hθ, Circle.coe_mul, ← h2]
    simp only [W, h1]
    ring
  · exact Or.inr (Or.inl ⟨hT.interior x hxB, h'.interior x hxB⟩)

/-- **Homotopic angles give equivalent spaces** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 283–284): `W(S) ≅ W(S')` over `X` when the angles `B - A → S¹` of `S` and `S'` are
homotopic, or when the angle of `S'` is homotopic to the conjugate of the angle of `S`. -/
theorem gramSpaceOver_equivalent_of_homotopic (hB : IsClosed B) (hA : IsClosed A) (hAB : A ⊆ B)
    (h : IsGramFamily B A S) (h' : IsGramFamily B A S')
    (hh : (gramAngle h').Homotopic (gramAngle h) ∨
      (gramAngle h').Homotopic (gramAngle h)⁻¹) :
    (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
      (gramSpaceOver hn S' (h'.knotStructure_eq (n := n))) := by
  rcases hh with hh | hh
  · exact equivalent_of_homotopic hn hB hA hAB h h' hh
  · refine (gramSpaceOver_equivalent_conj hn (S := S) (S' := conjFamily S) _
      (h.conj.knotStructure_eq) (fun _ => rfl) fun _ => rfl).trans
        (equivalent_of_homotopic hn hB hA hAB h.conj h' ?_)
    have : gramAngle h.conj = (gramAngle h)⁻¹ := ContinuousMap.ext (gramAngle_conj h)
    rwa [this]

end Homotopic

/-! ### Equivalent spaces have homotopic angles -/

section Plane

open scoped RealInnerProductSpace

variable (hn : 2 ≤ n)

/-- The coefficients `a`, `b` of a pair of vectors of the plane of `e₀`, `e₁`. -/
def planeCoeff (M : FramePair n) : ℂ × ℂ :=
  (⟨(⟪sigmaE0 hn, M.1⟫ + ⟪sigmaE1 hn, M.2⟫) / 2, (⟪sigmaE1 hn, M.1⟫ - ⟪sigmaE0 hn, M.2⟫) / 2⟩,
    ⟨(⟪sigmaE0 hn, M.1⟫ - ⟪sigmaE1 hn, M.2⟫) / 2, (⟪sigmaE1 hn, M.1⟫ + ⟪sigmaE0 hn, M.2⟫) / 2⟩)

theorem continuous_planeCoeff : Continuous (planeCoeff hn) := by
  have h : ∀ {f g : FramePair n → ℝ}, Continuous f → Continuous g →
      Continuous fun M => (⟨f M, g M⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  exact (h (by fun_prop) (by fun_prop)).prodMk (h (by fun_prop) (by fun_prop))

theorem basePair_eq : basePair hn = (sigmaE0 hn, sigmaE1 hn) :=
  rfl

/-- **The pairs fixed by `O(n - 2)`** are the composites of `(e₀, e₁)` with the real linear maps
of the plane. -/
theorem frameRight_planeCoeff {M : FramePair n}
    (h : ∀ g ∈ orthogonalStabilizer n 2, g • M = M) :
    frameRight (planeCoeff hn M).1 (planeCoeff hn M).2 (basePair hn) = M := by
  have h₁ := eq_of_forall_orthogonalStabilizer_two hn (v := M.1) fun g hg =>
    congrArg Prod.fst (h g hg)
  have h₂ := eq_of_forall_orthogonalStabilizer_two hn (v := M.2) fun g hg =>
    congrArg Prod.snd (h g hg)
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ h₁.symm
    simp only [frameRight, planeCoeff, basePair_eq]
    module
  · refine Eq.trans ?_ h₂.symm
    simp only [frameRight, planeCoeff, basePair_eq]
    module

theorem planeCoeff_frameRight (a b : ℂ) :
    planeCoeff hn (frameRight a b (basePair hn)) = (a, b) := by
  simp only [planeCoeff, frameRight, basePair_eq, inner_add_right, inner_smul_right,
    inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> · simp only; ring

/-- **The line of a singular pair**: if the isotropy group of `(e₀, e₁) ∘ (z ↦ α (z + ζ z̄))` is
contained in that of `(e₀, e₁) ∘ (z ↦ a z + b z̄)`, `|ζ| = 1`, then `b = ζ ā`. -/
theorem eq_mul_conj_of_stabilizer_le {α a b ζ : ℂ} (hα : conj α = α) (hζ : normSq ζ = 1)
    (h : ∀ g : orthogonalGroup (Fin n) ℝ, g • frameRight α (α * ζ) (basePair hn) =
      frameRight α (α * ζ) (basePair hn) →
        g • frameRight a b (basePair hn) = frameRight a b (basePair hn)) :
    b = ζ * conj a := by
  -- the reflection of the plane in the line of `√ζ`
  obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (M := basePair hn)
    (M' := frameRight 0 ζ (basePair hn)) (by
      rw [pairGram_frameRight, pairGram_basePair, hζ]
      refine Prod.ext (by simp) (by simp))
  have hgf : ∀ a b : ℂ, g • frameRight a b (basePair hn) =
      frameRight (ζ * conj b) (ζ * conj a) (basePair hn) := fun a b => by
    rw [← frameRight_smul, hg, frameRight_frameRight, zero_mul, zero_mul, zero_add, zero_add]
  have h₁ := h g (by
    rw [hgf, map_mul, hα]
    congr 1
    · rw [mul_left_comm, mul_conj, hζ, Complex.ofReal_one, mul_one]
    · exact mul_comm _ _)
  rw [hgf] at h₁
  have h₂ := congrArg (planeCoeff hn) h₁
  rw [planeCoeff_frameRight, planeCoeff_frameRight] at h₂
  exact (congrArg Prod.snd h₂).symm

theorem frameRight_stabilizer_two (a b : ℂ) {g : orthogonalGroup (Fin n) ℝ}
    (hg : g ∈ orthogonalStabilizer n 2) :
    g • frameRight a b (basePair hn) = frameRight a b (basePair hn) := by
  rw [← stabilizer_basePair hn] at hg
  rw [← frameRight_smul, mem_stabilizer_iff.1 hg]

/-- An equivalence over `X` given by maps `a`, `b` with `|a| > |b|` off `B`. -/
private theorem homotopic_aux [ContractibleSpace ↥Aᶜ] (h : IsGramFamily B A S)
    (h' : IsGramFamily B A S') {a b : C(↥Aᶜ, ℂ)}
    (hab : ∀ x : ↥Aᶜ, pairGram (frameRight (a x) (b x) (basePair hn)) = S' x)
    (hb : ∀ x : ↥Aᶜ, x.1 ∉ B → normSq (b x) ≤ normSq (a x))
    (hs : ∀ (x : ↥Aᶜ) (g : orthogonalGroup (Fin n) ℝ),
      g • gramSection hn (S x) = gramSection hn (S x) →
        g • frameRight (a x) (b x) (basePair hn) = frameRight (a x) (b x) (basePair hn)) :
    (gramAngle h).Homotopic (gramAngle h') := by
  have hab' : ∀ x : ↥Aᶜ, (2 * (normSq (a x) + normSq (b x)), 4 * conj (a x) * b x) =
      (S' x : ℝ × ℂ) := fun x => by
    rw [← hab, pairGram_frameRight, pairGram_basePair]
    refine Prod.ext (by simp) ?_
    simp only [map_zero, zero_mul, add_zero]
    push_cast
    ring
  -- `|a| = |b|` on `B - A`
  have hB : ∀ x : ↥(B \ A), b ⟨x, x.2.2⟩ = gramAngle h x * conj (a ⟨x, x.2.2⟩) := fun x => by
    have h0 := h.pos x x.2.2
    have hmem := (S x).2
    have hz : ‖(S x).1.2‖ = (S x).1.1 := h.boundary x x.2.1
    refine eq_mul_conj_of_stabilizer_le hn (α := rootA (S x)) (Complex.conj_ofReal _)
      (Circle.normSq_coe _) fun g hg => hs ⟨x, x.2.2⟩ g ?_
    have hr : rootB (S x) = rootA (S x) * (gramAngle h x : ℂ) := by
      have h1 := four_mul_rootA_sq hmem
      rw [hz, sub_self, Real.sqrt_zero, add_zero] at h1
      have h2 := rootA_mul_rootB h0
      have h3 := h.snd_eq x
      have h4 : (rootA (S x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (rootA_pos h0).ne'
      rw [h3, ← h1] at h2
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) h4) (h2.trans ?_)
      push_cast
      ring
    rw [gramSection, hr]
    exact hg
  have hn₁ : ∀ x : ↥(B \ A), normSq (b ⟨x, x.2.2⟩) = normSq (a ⟨x, x.2.2⟩) := fun x => by
    rw [hB, map_mul, Circle.normSq_coe, normSq_conj, one_mul]
  have ha : ∀ x, a x ≠ 0 := fun x hx => by
    have h1 := congrArg Prod.fst (hab' x)
    have h2 := h'.pos x x.2
    have h3 : normSq (b x) ≤ normSq (a x) := by
      by_cases hxB : x.1 ∈ B
      · exact (hn₁ ⟨x, hxB, x.2⟩).le
      · exact hb x hxB
    rw [← h1] at h2
    rw [hx, map_zero] at h2 h3
    dsimp only at h2
    linarith
  -- `u = a/|a|` is an exponential
  let u : C(↥Aᶜ, Circle) := ⟨fun x => ⟨a x / ‖a x‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (ha x))])⟩,
    Continuous.subtype_mk (a.continuous.div (Complex.continuous_ofReal.comp a.continuous.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha x))) _⟩
  obtain ⟨θ, hθ⟩ := exists_exp_eq_of_contractible u
  refine homotopic_of_exp_mul_eq (⟨fun x => θ ⟨x, x.2.2⟩ + θ ⟨x, x.2.2⟩, by fun_prop⟩) fun x => ?_
  change _ = Circle.exp (_ + _) * _
  rw [Circle.exp_add, ← hθ]
  apply Subtype.ext
  set y : ↥Aᶜ := ⟨x, x.2.2⟩ with hy
  have h1 : ((S' x).1.1 : ℂ) = 4 * (a y * conj (a y)) := by
    have := congrArg Prod.fst (hab' y)
    rw [mul_conj, ← this, hn₁ x]
    push_cast
    ring
  have h2 : (S' x).1.2 = 4 * conj (a y) * (gramAngle h x * conj (a y)) := by
    rw [← hB]
    exact (congrArg Prod.snd (hab' y)).symm
  have h3 : (‖a y‖ : ℂ) * ‖a y‖ = a y * conj (a y) := by
    rw [mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h4 : a y ≠ 0 := ha y
  have h5 : conj (a y) ≠ 0 := (map_ne_zero _).2 h4
  change (gramAngle h x : ℂ) = (a y / ‖a y‖) * (a y / ‖a y‖) * (gramAngle h' x : ℂ)
  rw [coe_gramAngle h', h1, h2, div_mul_div_comm, h3]
  field_simp

/-- **Equivalent spaces have homotopic angles up to conjugation** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 283–284): let `X - A` be contractible and `X - B` connected. If
`W(S) ≅ W(S')` over `X`, then the angle `B - A → S¹` of `S'` is homotopic to that of `S` or to its
conjugate. -/
theorem homotopic_of_gramSpaceOver_equivalent [ContractibleSpace ↥Aᶜ] (hAB : A ⊆ B)
    (hB : IsPreconnected Bᶜ) (h : IsGramFamily B A S) (h' : IsGramFamily B A S')
    (e : (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
      (gramSpaceOver hn S' (h'.knotStructure_eq (n := n)))) :
    (gramAngle h').Homotopic (gramAngle h) ∨ (gramAngle h').Homotopic (gramAngle h)⁻¹ := by
  obtain ⟨Θ, hΘ⟩ := e
  -- the image of the section over `X - A`
  let p : ↥Aᶜ → GramSpace hn S := fun x =>
    GramSpace.mk x (gramSection hn (S x)) (pairGram_gramSection hn (S x).2)
  have hS : Continuous fun x : ↥Aᶜ => (S x).1 :=
    continuous_subtype_val.comp (S.continuous.comp continuous_subtype_val)
  have hp : Continuous p := GramSpace.continuous_mk continuous_subtype_val
    ((continuousOn_gramSection hn).comp_continuous hS fun x => h.pos x x.2) _
  let M : ↥Aᶜ → FramePair n := fun x => Pullback.snd _ (Θ (p x))
  have hM : Continuous M := (Pullback.snd _).continuous.comp (Θ.continuous.comp hp)
  have hMS : ∀ x, pairGram (M x) = S' x := fun x => by
    rw [GramSpace.pairGram_snd]
    exact congrArg (fun y => (S' y : ℝ × ℂ)) (hΘ (p x))
  have hMs : ∀ (x : ↥Aᶜ) (g : orthogonalGroup (Fin n) ℝ),
      g • gramSection hn (S x) = gramSection hn (S x) → g • M x = M x := fun x g hg => by
    have h1 : g • p x = p x := Pullback.ext rfl hg
    have h2 : g • Θ (p x) = Θ (p x) := by rw [← Θ.map_smul, h1]
    exact congrArg (Pullback.snd _) h2
  have hMp : ∀ x, frameRight (planeCoeff hn (M x)).1 (planeCoeff hn (M x)).2 (basePair hn) =
      M x := fun x => frameRight_planeCoeff hn fun g hg =>
    hMs x g (frameRight_stabilizer_two hn _ _ hg)
  let a : C(↥Aᶜ, ℂ) := ⟨fun x => (planeCoeff hn (M x)).1,
    continuous_fst.comp ((continuous_planeCoeff hn).comp hM)⟩
  let b : C(↥Aᶜ, ℂ) := ⟨fun x => (planeCoeff hn (M x)).2,
    continuous_snd.comp ((continuous_planeCoeff hn).comp hM)⟩
  have hab : ∀ x : ↥Aᶜ, frameRight (a x) (b x) (basePair hn) = M x := hMp
  -- the sign of `|a|² - |b|²` is constant off `B`
  have hne : ∀ x : ↥Aᶜ, x.1 ∉ B → normSq (a x) - normSq (b x) ≠ 0 := fun x hx h0 => by
    have h1 := h'.interior x hx
    rw [← hMS, ← hab, pairGram_frameRight, pairGram_basePair] at h1
    simp only [map_zero, zero_mul, add_zero, norm_mul, Complex.norm_conj, Complex.zero_re,
      mul_zero] at h1
    rw [sub_eq_zero, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h0
    have h2 : ‖a x‖ = ‖b x‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h0
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h2] at h1
    norm_num at h1
    nlinarith
  have hc : IsPreconnected {x : ↥Aᶜ | x.1 ∉ B} := by
    have : {x : ↥Aᶜ | x.1 ∉ B} = Subtype.val ⁻¹' Bᶜ := rfl
    rw [this]
    exact IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right (compl_subset_compl.2 hAB)])
  have hd : Continuous fun x => normSq (a x) - normSq (b x) :=
    (Complex.continuous_normSq.comp a.continuous).sub (Complex.continuous_normSq.comp b.continuous)
  have hsign : (∀ x : ↥Aᶜ, x.1 ∉ B → normSq (b x) ≤ normSq (a x)) ∨
      ∀ x : ↥Aᶜ, x.1 ∉ B → normSq (a x) ≤ normSq (b x) := by
    by_contra! hcon
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hcon
    obtain ⟨z, hz, hz'⟩ := hc.intermediate_value hx hy hd.continuousOn
      ⟨(sub_neg.2 hx').le, (sub_pos.2 hy').le⟩
    exact hne z hz hz'
  rcases hsign with hs | hs
  · exact Or.inl (homotopic_aux hn h h' (fun x => (congrArg pairGram (hab x)).trans (hMS x)) hs
      fun x g hg => by rw [hab]; exact hMs x g hg).symm
  · -- compose with the complex conjugation
    have hconj : ∀ x : ↥Aᶜ, frameRight (b x) (a x) (basePair hn) = frameRight 0 1 (M x) :=
      fun x => by
        rw [← hab, frameRight_frameRight]
        simp
    have h1 := homotopic_aux hn h h'.conj (a := b) (b := a) (fun x => by
      rw [hconj, pairGram_frameRight, hMS]
      refine Prod.ext ?_ ?_
      · simp [conjFamily]
      · simp [conjFamily]) hs fun x g hg => by
        rw [hconj, ← frameRight_smul, hMs x g hg]
    have h2 : gramAngle h'.conj = (gramAngle h')⁻¹ := ContinuousMap.ext (gramAngle_conj h')
    have h3 := (ContinuousMap.Homotopic.refl
      (⟨fun z => z⁻¹, continuous_inv⟩ : C(Circle, Circle))).comp h1
    rw [h2] at h3
    refine Or.inr (ContinuousMap.Homotopic.symm ?_)
    convert h3 using 1
    · rfl
    · exact ContinuousMap.ext fun x => (inv_inv _).symm

end Plane

end TopComb
