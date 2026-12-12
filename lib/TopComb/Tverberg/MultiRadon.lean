module

public import TopComb.Index.Products.Regular
public import TopComb.Index.Crosspolytope
public import TopComb.Kneser.Family

@[expose] public section

/-!
# Several Radon pairs avoiding a family

Theorem 4.1 of arXiv:2210.15423 (F. Frick, S. Murray, S. Simon, L. Stemmler, *Transversal
generalizations of hyperplane equipartitions*): let `F` be a family of subsets of the vertex set
`[n + 1]` of `Δ_n` with `χ(KG^{2^k}(F)) ≤ m`, and let `f : Δ_n → ℝ^d` be continuous. If
`D_k^m`, `D_k` the product of the nonzero linear forms in `k` variables over `𝔽₂`, has a monomial
with odd coefficient and exponents at most `e` (`Dickson.AdmissibleOdd k m e`, true for
`m = 2^t + r`, `r < 2^t`, `e = 2^{t+k-1} + r` by `Dickson.admissibleOdd_mlvz`), and
`n ≥ d + e + 1`, then there are `k` Radon pairs `(σ_t, τ_t)` for `f` such that no member of `F`
lies in an intersection `σ_1^± ∩ ⋯ ∩ σ_k^±`.

The configuration space is `(S^n)^k`: a point `x_t` of the sphere, read in coordinates, is a point
of the boundary of the cross-polytope, whose positive and negative supports are a pair of
disjoint faces. The test map has two parts.

* The Radon part is the join map `simplexJoinMap f` of `Index/Crosspolytope.lean` on each factor:
  `k(d + 1)` coordinates, those of factor `t` changing sign under the antipode of factor `t`.
  Its zeros are Radon pairs.
* The family part replaces the distance functions of the paper by
  `φ_l(x, β) = ∑_{A ∈ F, col A = l} ∏_{v ∈ A} w_β(x)_v`, where
  `w_β(x)_v = ∏_t max((-1)^{β_t} x_{t,v}, 0)` is positive exactly on the intersection
  `⋂_t σ_t^{β_t}` (`sideWeight`). So `φ_l(x, β) > 0` exactly when a member of color `l` lies in
  that intersection. The vector `(φ_l(x, β) − mean_γ φ_l(x, γ))_β` lies in the reduced regular
  representation `U_k`, and the antipode of factor `i` translates `β` by `e_i`. At a zero the
  values `φ_l(x, β)` agree for all `β`; they cannot all be positive, since the `2^k` intersections
  are pairwise disjoint and a color class has no `2^k` pairwise disjoint members.

The zero exists by the Fadell–Husseini criterion `Products.exists_zero_regular`: the Euler class
of the target is `D_k^m · ∏_t u_t^{d+1}`, which lies outside `⟨u_t^{n+1}⟩` exactly when `D_k^m`
lies outside `⟨u_t^{n-d}⟩` (`Products.not_mem_span_mul_iff`).
-/

noncomputable section

open Finset MvPolynomial

namespace TopComb

open Products

/-- `w_β(z)_v = ∏_t max((-1)^{β_t} z_{t,v}, 0)`: positive exactly when `v` lies in the positive
support of `z_t` for `β_t = 0` and in the negative support for `β_t = 1`, for every `t`. -/
def sideWeight {k n : ℕ} (z : Fin k → Fin (n + 1) → ℝ) (β : Fin k → ZMod 2)
    (v : Fin (n + 1)) : ℝ :=
  ∏ t, max (walshSign (β t) * z t v) 0

section SideWeight

variable {k n : ℕ}

theorem sideWeight_nonneg (z : Fin k → Fin (n + 1) → ℝ) (β : Fin k → ZMod 2) (v : Fin (n + 1)) :
    0 ≤ sideWeight z β v :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

theorem sideWeight_pos_iff (z : Fin k → Fin (n + 1) → ℝ) (β : Fin k → ZMod 2)
    (v : Fin (n + 1)) : 0 < sideWeight z β v ↔ ∀ t, 0 < walshSign (β t) * z t v := by
  constructor
  · intro h t
    by_contra ht
    push Not at ht
    have : sideWeight z β v = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (max_eq_right ht)
    exact h.ne' this
  · intro h
    exact Finset.prod_pos fun t _ => lt_max_of_lt_left (h t)

/-- Distinct sign patterns give disjoint intersections. -/
theorem not_sideWeight_pos_pos (z : Fin k → Fin (n + 1) → ℝ) {β γ : Fin k → ZMod 2}
    (hβγ : β ≠ γ) (v : Fin (n + 1)) : ¬ (0 < sideWeight z β v ∧ 0 < sideWeight z γ v) := by
  rintro ⟨hβ, hγ⟩
  obtain ⟨t, ht⟩ : ∃ t, β t ≠ γ t := by
    by_contra h
    push Not at h
    exact hβγ (funext h)
  have h1 := (sideWeight_pos_iff z β v).mp hβ t
  have h2 := (sideWeight_pos_iff z γ v).mp hγ t
  rw [walshSign_ne _ _ ht] at h1
  linarith

/-- The antipode of factor `i` translates the sign pattern by `e_i`. -/
theorem sideWeight_update_neg (z : Fin k → Fin (n + 1) → ℝ) (i : Fin k) (β : Fin k → ZMod 2)
    (v : Fin (n + 1)) :
    sideWeight (Function.update z i (-z i)) β v = sideWeight z (β + Pi.single i 1) v := by
  unfold sideWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hti : t = i
  · subst hti
    simp [walshSign_add_one]
  · simp [hti]

theorem continuous_sideWeight {X : Type*} [TopologicalSpace X] {z : X → Fin k → Fin (n + 1) → ℝ}
    (hz : ∀ t v, Continuous fun x => z x t v) (β : Fin k → ZMod 2) (v : Fin (n + 1)) :
    Continuous fun x => sideWeight (z x) β v :=
  continuous_finsetProd _ fun t _ => (continuous_const.mul (hz t v)).max continuous_const

end SideWeight

section FamilyMap

variable {k n m : ℕ}

open Classical in
/-- The family values `φ_l(z, β) = ∑_{A ∈ F, col A = l} ∏_{v ∈ A} w_β(z)_v`: positive exactly when
a member of `F` of color `l` lies in the intersection `⋂_t σ_t^{β_t}`. -/
def familyValue (F : Set (Finset (Fin (n + 1)))) (col : Finset (Fin (n + 1)) → ℕ)
    (z : Fin k → Fin (n + 1) → ℝ) (l : Fin m) (β : Fin k → ZMod 2) : ℝ :=
  ∑ A ∈ univ.filter (fun A => A ∈ F ∧ col A = l), ∏ v ∈ A, sideWeight z β v

/-- The family part of the test map: the family values minus their mean over `β`, a vector of the
reduced regular representation `U_k` in each color. -/
def familyMap (F : Set (Finset (Fin (n + 1)))) (col : Finset (Fin (n + 1)) → ℕ)
    (z : Fin k → Fin (n + 1) → ℝ) (l : Fin m) (β : Fin k → ZMod 2) : ℝ :=
  familyValue F col z l β - (2 ^ k : ℝ)⁻¹ * ∑ γ, familyValue F col z l γ

variable {F : Set (Finset (Fin (n + 1)))} {col : Finset (Fin (n + 1)) → ℕ}

theorem familyValue_nonneg (z : Fin k → Fin (n + 1) → ℝ) (l : Fin m) (β : Fin k → ZMod 2) :
    0 ≤ familyValue F col z l β :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sideWeight_nonneg _ _ _

theorem continuous_familyValue {X : Type*} [TopologicalSpace X]
    {z : X → Fin k → Fin (n + 1) → ℝ} (hz : ∀ t v, Continuous fun x => z x t v) (l : Fin m)
    (β : Fin k → ZMod 2) : Continuous fun x => familyValue F col (z x) l β :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun v _ =>
    continuous_sideWeight hz β v

theorem continuous_familyMap {X : Type*} [TopologicalSpace X]
    {z : X → Fin k → Fin (n + 1) → ℝ} (hz : ∀ t v, Continuous fun x => z x t v) :
    Continuous fun x => (familyMap F col (z x) : Fin m → (Fin k → ZMod 2) → ℝ) :=
  continuous_pi fun l => continuous_pi fun β =>
    (continuous_familyValue hz l β).sub (continuous_const.mul
      (continuous_finsetSum _ fun γ _ => continuous_familyValue hz l γ))

/-- The coordinates of the family part sum to zero. -/
theorem sum_familyMap (z : Fin k → Fin (n + 1) → ℝ) (l : Fin m) :
    ∑ β, familyMap F col z l β = 0 := by
  have hcard : (Fintype.card (Fin k → ZMod 2) : ℝ) = 2 ^ k := by
    simp [ZMod.card]
  simp only [familyMap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard]
  field_simp
  ring

theorem familyValue_update_neg (z : Fin k → Fin (n + 1) → ℝ) (i : Fin k) (l : Fin m)
    (β : Fin k → ZMod 2) :
    familyValue F col (Function.update z i (-z i)) l β =
      familyValue F col z l (β + Pi.single i 1) := by
  simp only [familyValue, sideWeight_update_neg]

/-- The antipode of factor `i` translates the family part by `e_i`. -/
theorem familyMap_update_neg (z : Fin k → Fin (n + 1) → ℝ) (i : Fin k) (l : Fin m)
    (β : Fin k → ZMod 2) :
    familyMap F col (Function.update z i (-z i)) l β = familyMap F col z l (β + Pi.single i 1) := by
  simp only [familyMap, familyValue_update_neg]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl

/-- At a zero of the family part, every family value vanishes: the values agree for all `β`,
and they cannot all be positive, since the `2^k` intersections are pairwise disjoint and a color
class has no `2^k` pairwise disjoint members. -/
theorem familyValue_eq_zero_of_familyMap {z : Fin k → Fin (n + 1) → ℝ}
    (hprop : ∀ σ : Fin (2 ^ k) → Finset (Fin (n + 1)), (∀ i, σ i ∈ F) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, col (σ i) ≠ col (σ j))
    (hD : (familyMap F col z : Fin m → (Fin k → ZMod 2) → ℝ) = 0) (l : Fin m)
    (β : Fin k → ZMod 2) : familyValue F col z l β = 0 := by
  classical
  have heq (γ : Fin k → ZMod 2) : familyValue F col z l γ = familyValue F col z l β := by
    have h1 := congrFun (congrFun hD l) γ
    have h2 := congrFun (congrFun hD l) β
    simp only [familyMap, Pi.zero_apply] at h1 h2
    linarith
  by_contra hne
  have hpos (γ : Fin k → ZMod 2) : ∃ A, (A ∈ F ∧ col A = l) ∧ ∀ v ∈ A, 0 < sideWeight z γ v := by
    have hγ : 0 < familyValue F col z l γ :=
      (heq γ).symm ▸ lt_of_le_of_ne (familyValue_nonneg z l β) (Ne.symm hne)
    obtain ⟨A, hA, hApos⟩ : ∃ A ∈ univ.filter (fun A => A ∈ F ∧ col A = l),
        0 < ∏ v ∈ A, sideWeight z γ v := by
      by_contra hcon
      push Not at hcon
      have : familyValue F col z l γ ≤ 0 := by
        unfold familyValue
        convert Finset.sum_nonpos hcon
      linarith
    refine ⟨A, (Finset.mem_filter.1 hA).2, fun v hv => ?_⟩
    by_contra hv0
    have : sideWeight z γ v = 0 := le_antisymm (not_lt.mp hv0) (sideWeight_nonneg _ _ _)
    rw [Finset.prod_eq_zero hv this] at hApos
    exact lt_irrefl _ hApos
  choose A hAF hApos using hpos
  let eβ : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  obtain ⟨a, b, hab⟩ := hprop (fun a => A (eβ a)) (fun a => (hAF (eβ a)).1) fun a b hab => by
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact not_sideWeight_pos_pos z (eβ.injective.ne hab) v ⟨hApos _ v hva, hApos _ v hvb⟩
  exact hab (by rw [(hAF (eβ a)).2, (hAF (eβ b)).2])

/-- Where every family value vanishes, no member of `F` lies in an intersection of the positive
and negative supports. -/
theorem not_subset_of_familyValue_eq_zero {z : Fin k → Fin (n + 1) → ℝ}
    (hcol : ∀ A ∈ F, col A < m) (h0 : ∀ (l : Fin m) β, familyValue F col z l β = 0) :
    ∀ s : Fin k → Bool, ∀ A ∈ F, ¬ ∀ t, A ⊆ if s t then posSupp (z t) else negSupp (z t) := by
  classical
  intro s A hA hall
  let β : Fin k → ZMod 2 := fun t => if s t then 0 else 1
  let l : Fin m := ⟨col A, hcol A hA⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun B _ =>
    Finset.prod_nonneg fun v _ => sideWeight_nonneg z β v).mp (h0 l β) A
    (by simp [hA, l])
  obtain ⟨v, hv, hv0⟩ := Finset.prod_eq_zero_iff.mp hterm
  have hvpos : 0 < sideWeight z β v := by
    refine (sideWeight_pos_iff _ _ _).mpr fun t => ?_
    have hvt := hall t hv
    cases hst : s t
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hvt
      simp only [β, hst, Bool.false_eq_true, ↓reduceIte, walshSign_one, neg_one_mul,
        Left.neg_pos_iff]
      exact (Finset.mem_filter.mp hvt).2
    · simp only [hst, ↓reduceIte] at hvt
      simp only [β, hst, ↓reduceIte, walshSign_zero, one_mul]
      exact (Finset.mem_filter.mp hvt).2
  exact hvpos.ne' hv0

end FamilyMap

section RadonPart

variable {n d : ℕ}

/-- The Radon part on one factor: `simplexJoinMap f z ∈ ℝ^d × ℝ` read as a vector of `ℝ^{d+1}`. -/
def radonCoord (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (z : Fin (n + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun c => if hq : c.val < d then (simplexJoinMap f z).1 ⟨c.val, hq⟩ else (simplexJoinMap f z).2

theorem radonCoord_neg (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (z : Fin (n + 1) → ℝ) :
    radonCoord f (-z) = -radonCoord f z := by
  funext c
  by_cases hq : c.val < d <;> simp [radonCoord, hq, simplexJoinMap_neg]

theorem continuous_radonCoord {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) : Continuous (radonCoord f) := by
  refine continuous_pi fun c => ?_
  by_cases hq : c.val < d
  · simp only [radonCoord, hq, ↓reduceDIte]
    exact (continuous_apply _).comp (continuous_fst.comp (continuous_simplexJoinMap hf))
  · simp only [radonCoord, hq, ↓reduceDIte]
    exact continuous_snd.comp (continuous_simplexJoinMap hf)

/-- A zero of the Radon part on a nonzero vector `z` is a Radon pair: the positive and negative
supports of `z` are disjoint faces whose images meet. -/
theorem radonPair_of_radonCoord_eq_zero {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    {z : Fin (n + 1) → ℝ} (hz : z ≠ 0) (h0 : radonCoord f z = 0) :
    Disjoint (posSupp z) (negSupp z) ∧
      (f '' face (posSupp z) ∩ f '' face (negSupp z)).Nonempty := by
  refine ⟨disjoint_posSupp_negSupp _, (simplexJoinMap_eq_zero hz ?_).2.2⟩
  refine Prod.ext (funext fun c => ?_) ?_
  · have h1 := congrFun h0 c.castSucc
    simpa [radonCoord, c.isLt] using h1
  · have h1 := congrFun h0 (Fin.last d)
    simpa [radonCoord] using h1

end RadonPart

/-- **Zeros of the test map give Radon pairs avoiding the family.** -/
theorem radonPairs_of_zero {k m d n : ℕ} {F : Set (Finset (Fin (n + 1)))}
    {col : Finset (Fin (n + 1)) → ℕ} (hcol : ∀ A ∈ F, col A < m)
    (hprop : ∀ σ : Fin (2 ^ k) → Finset (Fin (n + 1)), (∀ i, σ i ∈ F) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, col (σ i) ≠ col (σ j))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} {z : Fin k → Fin (n + 1) → ℝ} (hz : ∀ t, z t ≠ 0)
    (hD : (familyMap F col z : Fin m → (Fin k → ZMod 2) → ℝ) = 0)
    (hR : ∀ t, radonCoord f (z t) = 0) :
    ∃ σ τ : Fin k → Finset (Fin (n + 1)),
      (∀ t, Disjoint (σ t) (τ t) ∧ (f '' face (σ t) ∩ f '' face (τ t)).Nonempty) ∧
        ∀ s : Fin k → Bool, ∀ A ∈ F, ¬ ∀ t, A ⊆ if s t then σ t else τ t :=
  ⟨fun t => posSupp (z t), fun t => negSupp (z t),
    fun t => radonPair_of_radonCoord_eq_zero (hz t) (hR t),
    not_subset_of_familyValue_eq_zero hcol (familyValue_eq_zero_of_familyMap hprop hD)⟩

/-- **Several Radon pairs avoiding a family** (Theorem 4.1 of arXiv:2210.15423, with the
dimension condition in the form `Dickson.AdmissibleOdd k m e`). Let `F` be a family of subsets of
`[n + 1]` with `χ(KG^{2^k}(F)) ≤ m` and `f : Δ_n → ℝ^d` continuous. If `D_k^m` has a monomial
with odd coefficient and exponents at most `e`, and `n ≥ d + e + 1`, then there are `k` pairs of
disjoint faces `(σ_t, τ_t)` with `f(σ_t) ∩ f(τ_t) ≠ ∅` such that no member of `F` lies in an
intersection `σ_1^± ∩ ⋯ ∩ σ_k^±` (`σ_t^+ = σ t`, `σ_t^- = τ t`, sign pattern `s`). -/
theorem exists_radonPairs_of_admissibleOdd {k m d n e : ℕ} (h : Dickson.AdmissibleOdd k m e)
    (hn : d + e + 1 ≤ n) (F : Set (Finset (Fin (n + 1)))) (hF : FamilyColorable (2 ^ k) m F)
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin k → Finset (Fin (n + 1)),
      (∀ t, Disjoint (σ t) (τ t) ∧ (f '' face (σ t) ∩ f '' face (τ t)).Nonempty) ∧
        ∀ s : Fin k → Bool, ∀ A ∈ F, ¬ ∀ t, A ⊆ if s t then σ t else τ t := by
  classical
  obtain ⟨col, hcol, hprop⟩ := hF
  -- coordinates of the configuration
  let z (x : Fin k → Examples.Sphere n) (t : Fin k) : Fin (n + 1) → ℝ :=
    fun v => (x t : EuclideanSpace ℝ (Fin (n + 1))) v
  have hz : ∀ t v, Continuous fun x : Fin k → Examples.Sphere n => z x t v := fun t v =>
    (EuclideanSpace.proj v).continuous.comp (continuous_subtype_val.comp (continuous_apply t))
  have hzupd (x : Fin k → Examples.Sphere n) (i : Fin k) :
      z (Function.update x i (-x i)) = Function.update (z x) i (-z x i) := by
    funext t v
    by_cases hti : t = i
    · subst hti
      simp [z]
    · simp [z, Function.update_of_ne hti]
  have hz0 (x : Fin k → Examples.Sphere n) (t : Fin k) : z x t ≠ 0 := by
    intro h0
    have hx : (x t : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      ext v
      exact congrFun h0 v
    have := (x t).2
    simp [hx] at this
  -- the test map
  let D (x : Fin k → Examples.Sphere n) : Fin m → (Fin k → ZMod 2) → ℝ := familyMap F col (z x)
  have hDc : Continuous D := continuous_familyMap hz
  have hsum (x l) : ∑ β, D x l β = 0 := sum_familyMap _ l
  have hDeq (x : Fin k → Examples.Sphere n) (i : Fin k) (l : Fin m) (β : Fin k → ZMod 2) :
      D (Function.update x i (-x i)) l β = D x l (β + Pi.single i 1) := by
    simp only [D, hzupd, familyMap_update_neg]
  let M := k * (d + 1)
  let pr : Fin M ≃ Fin k × Fin (d + 1) := finProdFinEquiv.symm
  let ψ : Fin M → Finset (Fin k) := fun p => {(pr p).1}
  let G (x : Fin k → Examples.Sphere n) (p : Fin M) : ℝ := radonCoord f (z x (pr p).1) (pr p).2
  have hGc : Continuous G := continuous_pi fun p =>
    (continuous_apply _).comp ((continuous_radonCoord hf).comp (continuous_pi fun v => hz _ v))
  have hGeq (x : Fin k → Examples.Sphere n) (i : Fin k) (p : Fin M) :
      G (Function.update x i (-x i)) p = (if i ∈ ψ p then -1 else 1) * G x p := by
    simp only [G, hzupd, ψ, Finset.mem_singleton]
    by_cases hti : (pr p).1 = i
    · subst hti
      simp [radonCoord_neg]
    · have hit : i ≠ (pr p).1 := Ne.symm hti
      simp [hti, hit]
  -- the Fadell–Husseini condition
  have hFH : (Dickson.nonzeroForms k ^ m * ∏ p, ∑ i ∈ ψ p, MvPolynomial.X i) ∉
      Ideal.span (Set.range fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^
        ((fun _ => n) i + 1)) := by
    have hprod : (∏ p, ∑ i ∈ ψ p, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) =
        ∏ i : Fin k, MvPolynomial.X i ^ (fun _ => d + 1) i := by
      simp only [ψ, Finset.sum_singleton]
      rw [Fintype.prod_equiv pr (fun p => (MvPolynomial.X (pr p).1 : MvPolynomial (Fin k) (ZMod 2)))
        (fun q => MvPolynomial.X q.1) fun _ => rfl, Fintype.prod_prod_type]
      simp
    rw [hprod,
      not_mem_span_mul_iff _ (fun _ => n) (fun _ => d + 1) fun _ => show d + 1 ≤ n by omega]
    have h' := (admissibleOdd_iff_not_mem_span k m (n - (d + 1))).mp (h.mono (by omega))
    simpa using h'
  obtain ⟨x, hD, hG⟩ := exists_zero_regular (fun _ => n) ψ hFH D G hDc hGc hsum hDeq hGeq
  refine radonPairs_of_zero hcol hprop (fun t => hz0 x t) hD fun t => funext fun c => ?_
  have h1 := congrFun hG (pr.symm (t, c))
  simpa [G] using h1

end TopComb
