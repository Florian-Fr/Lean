module

public import TopComb.IndexClasses.ProjectiveCarriers

@[expose] public section

/-!
# The value of the power of the Euler class of the tautological line bundle

Let `t ∈ H²(ℂPᵐ; ℝ)` be the Euler class of the tautological line bundle
(`TopComb.IndexClasses.tautClass`). The value of `tᵐ` on the cycle of the complex projective space
is `±1` (`TopComb.IndexClasses.exists_isCarrier_lines`): the class `tᵐ` is the Euler class of the
sum of `m` copies, and `P ↦ (Pe₁, …, Peₘ)` is a section with a single transverse zero.
-/

noncomputable section

open Set Function Topology Module Filter
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization

namespace TopComb.IndexClasses

variable {m : ℕ}

/-- The tautological line bundle. -/
def taut (m : ℕ) : OrBundle (ComplexLines (m + 1)) :=
  .ofComplex (lineProj (m + 1)) isIdempotentElem_lineProj (exists_bound_of_compact _) (k := 0)
    finrank_range_lineProj

/-- **The Euler class of the tautological line bundle.** -/
def tautClass (m : ℕ) : AbsH ℝ (ComplexLines (m + 1)) 2 := (taut m).euler

/-- The standard basis. -/
abbrev bas (i : Fin (m + 1)) : ComplexEuclidean (m + 1) := EuclideanSpace.single i 1

theorem cast_cup {K : Type} [TopologicalSpace K] {p q n n' : ℕ} (h : p + q = n) (h' : n = n')
    (h'' : p + q = n') (a : AbsH ℝ K p) (b : AbsH ℝ K q) :
    h' ▸ cohomologyCup h a b = cohomologyCup h'' a b := by
  subst h'
  rfl

theorem cup_cast {K : Type} [TopologicalSpace K] (x : AbsH ℝ K 2) {k n : ℕ} (h : k * 2 = n)
    {a : AbsH ℝ K n} (ha : h ▸ cupPow x k = a) :
    ∃ h' : (k + 1) * 2 = n + 2, h' ▸ cupPow x (k + 1) = cohomologyCup rfl a x := by
  subst h
  subst ha
  exact ⟨Nat.succ_mul k 2, cast_cup _ _ _ _ _⟩

/-- The operation of the operators on a real vector space. -/
def opReal (m : ℕ) : Op m →L[ℝ] ComplexEuclidean m →L[ℝ] ComplexEuclidean m :=
  ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ

/-- **The sum of `k + 1` copies** of the tautological bundle, with a section. -/
theorem exists_power (m k : ℕ) (hk : k < m) : ∃ (η : OrBundle (ComplexLines (m + 1)))
    (act : Op (m + 1) →L[ℝ] η.E →L[ℝ] η.E) (w : η.E),
    (∀ L, η.P L = act (lineProj (m + 1) L)) ∧
    (∃ h : (k + 1) * 2 = η.rk, h ▸ cupPow (tautClass m) (k + 1) = η.euler) ∧
    (∀ A, act A w = 0 → ∀ i : Fin (m + 1), i ≠ 0 → i.1 ≤ k + 1 → A (bas i) = 0) ∧
    (∀ A, (∀ i, i ≠ 0 → A (bas i) = 0) → act A w = 0) ∧
    ∀ z, act (lineProj (m + 1) (axisLine 0)) z = z → ∃ c : Fin (m + 1) → ℂ,
      ∀ A, (∀ i, i ≠ 0 → i.1 ≤ k + 1 → A (bas i) = c i • bas 0) → act A w = z := by
  have hbas (z : ComplexEuclidean (m + 1)) (hz : lineProj (m + 1) (axisLine 0) z = z) :
      z 0 • bas 0 = z := (lineProj_axisLine 0 z).symm.trans hz
  induction k with
  | zero =>
    have h₀ : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Fin.val h)
    refine ⟨taut m, opReal (m + 1), bas ⟨1, by omega⟩, fun _ ↦ rfl, ⟨rfl, ?_⟩,
      fun A h i hi hi' ↦ ?_, fun A h ↦ h _ h₀,
      fun z hz ↦ ⟨fun _ ↦ (show ComplexEuclidean (m + 1) from z) 0, fun A h ↦ ?_⟩⟩
    · exact cohomologyCup_one_left _ _
    · have h' : i = ⟨1, by omega⟩ := Fin.ext (by
        have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        change i.1 = 1
        omega)
      rw [h']
      exact h
    · exact (h _ h₀ le_rfl).trans (hbas z hz)
  | succ k ih =>
    obtain ⟨η, act, w, h₁, ⟨hr, h₂⟩, h₃, h₄, h₅⟩ := ih (by omega)
    let j : Fin (m + 1) := ⟨k + 2, by omega⟩
    have hj : j ≠ 0 := fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h)
    obtain ⟨hr', h₂'⟩ := cup_cast (tautClass m) hr h₂
    refine ⟨η.sum (taut m), (ContinuousLinearMap.prodMapL ℝ η.E η.E (ComplexEuclidean (m + 1))
      (ComplexEuclidean (m + 1))).comp (act.prod (opReal (m + 1))), (w, bas j), fun L ↦ ?_,
      ⟨hr', h₂'.trans (OrBundle.euler_sum η (taut m)).symm⟩, fun A h i hi hi' ↦ ?_, fun A h ↦ ?_,
      fun z hz ↦ ?_⟩
    · exact ContinuousLinearMap.ext fun v ↦
        Prod.ext (congrArg (fun T : η.E →L[ℝ] η.E ↦ T v.1) (h₁ L)) rfl
    · by_cases h' : i.1 ≤ k + 1
      · exact h₃ A (congrArg Prod.fst h) i hi h'
      · obtain rfl : i = j := Fin.ext (by change i.1 = k + 2; omega)
        exact congrArg Prod.snd h
    · exact Prod.ext (h₄ A h) (h j hj)
    · obtain ⟨c, hc⟩ := h₅ z.1 (congrArg Prod.fst hz)
      refine ⟨fun i ↦ if i = j then (show ComplexEuclidean (m + 1) from z.2) 0 else c i,
        fun A h ↦ Prod.ext (hc A fun i hi hi' ↦ ?_) ?_⟩
      · refine (h i hi (hi'.trans (Nat.le_succ _))).trans ?_
        have : i ≠ j := fun h ↦ by
          have : i.1 = k + 2 := congrArg Fin.val h
          omega
        exact congrArg (· • bas 0) (ite_eq_right this)
      · exact (h j hj le_rfl).trans ((congrArg (· • bas 0) (ite_eq_left rfl)).trans
          (hbas z.2 (congrArg Prod.snd hz)))

/-- A tangent vector of the projective space with given values on the basis. -/
theorem exists_tangent (c : Fin (m + 1) → ℂ) : ∃ A : Op (m + 1), star A = A ∧
    lineProj (m + 1) (axisLine 0) * A + A * lineProj (m + 1) (axisLine 0) = A ∧
    ∀ i, i ≠ 0 → A (bas i) = c i • bas 0 := by
  let v : ComplexEuclidean (m + 1) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else star (c i)
  have hstar (a b : ComplexEuclidean (m + 1)) : star (ketBra a b) = ketBra b a := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
    rw [ketBra_apply, ketBra_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  have hv (i) : ⟪v, bas i⟫_ℂ = if i = 0 then 0 else c i := by
    rw [EuclideanSpace.inner_single_right, one_mul]
    change star (if i = 0 then 0 else star (c i)) = _
    split_ifs
    · exact star_zero _
    · exact star_star _
  have h₀ : ⟪bas (m := m) 0, bas 0⟫_ℂ = (1 : ℂ) := by simp [bas]
  have hv₀ : ⟪bas 0, v⟫_ℂ = 0 := inner_eq_zero_symm.1 ((hv 0).trans (ite_eq_left rfl))
  refine ⟨ketBra (bas 0) v + ketBra v (bas 0), ?_, ?_, fun i hi ↦ ?_⟩
  · rw [op_star_add, hstar, hstar]
    exact add_comm _ _
  · rw [axisLine, lineProj_eq_ketBra (by simp)]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change ⟪bas 0, ⟪v, x⟫_ℂ • bas 0 + ⟪bas 0, x⟫_ℂ • v⟫_ℂ • bas 0 +
      (⟪v, ⟪bas 0, x⟫_ℂ • bas 0⟫_ℂ • bas 0 + ⟪bas 0, ⟪bas 0, x⟫_ℂ • bas 0⟫_ℂ • v) =
        ⟪v, x⟫_ℂ • bas 0 + ⟪bas 0, x⟫_ℂ • v
    simp only [inner_add_right, inner_smul_right, h₀, hv₀, (hv 0).trans (ite_eq_left rfl), mul_one,
      mul_zero, add_zero, zero_smul, zero_add]
  · change ⟪v, bas i⟫_ℂ • bas 0 + ⟪bas 0, bas i⟫_ℂ • v = _
    rw [hv, ite_eq_right hi, show ⟪bas 0, bas i⟫_ℂ = (0 : ℂ) by simp [bas, hi.symm], zero_smul,
      add_zero]

theorem eq_axisLine_zero {L : ComplexLines (m + 1)}
    (h : ∀ i, i ≠ 0 → lineProj (m + 1) L (bas i) = 0) : L = axisLine 0 := by
  obtain ⟨u, hu, hu₁, rfl⟩ := exists_unit L
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨u 0, ?_⟩
  ext i
  by_cases hi : i = 0
  · subst hi
    simp
  · have := h i hi
    rw [lineProj_mk hu₁, smul_eq_zero, EuclideanSpace.inner_single_right] at this
    have h' : u i = 0 := (map_eq_zero (starRingEnd ℂ)).1 (by simpa using this.resolve_right hu)
    simpa [hi, eq_comm] using h'

theorem contDiffOn_prodMap {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E →L[ℝ] E} {f' : X → F →L[ℝ] F} {O : Set X} (hf : ContDiffOn ℝ ∞ f O)
    (hf' : ContDiffOn ℝ ∞ f' O) : ContDiffOn ℝ ∞ (fun x ↦ (f x).prodMap (f' x)) O :=
  (ContinuousLinearMap.prodMapL ℝ E E F F).contDiff.comp_contDiffOn (hf.prodMk hf')

variable {O : Set (Op (m + 1))} {r : Op (m + 1) → Op (m + 1)} {g : C(O, ComplexLines (m + 1))}
  (H : IsSmoothRetraction O r (lineProj (m + 1)) g)

theorem isTransverseZeroSet_sum {O' : Set (Op (m + 1))} (hO : O' ⊆ O)
    (hmem : ∀ L, lineProj (m + 1) L ∈ O') (H₁ : IsTransverseZeroSet (nu H) O'
      (g.comp (inclusionMap hO)) (fun x ↦ 1 - fderiv ℝ r (r x)) (IsSmoothRetraction.tubeSec r)
      (range (lineProj (m + 1)))) (η : OrBundle (ComplexLines (m + 1)))
    (act : Op (m + 1) →L[ℝ] η.E →L[ℝ] η.E) (w : η.E) (e₁ : ∀ L, η.P L = act (lineProj (m + 1) L))
    (e₃ : ∀ A, act A w = 0 → ∀ i, i ≠ 0 → A (bas i) = 0)
    (e₄ : ∀ A, (∀ i, i ≠ 0 → A (bas i) = 0) → act A w = 0)
    (e₅ : ∀ z, act (lineProj (m + 1) (axisLine 0)) z = z → ∃ c : Fin (m + 1) → ℂ,
      ∀ A, (∀ i, i ≠ 0 → A (bas i) = c i • bas 0) → act A w = z) :
    IsTransverseZeroSet ((normalR H).sum η).P O' (g.comp (inclusionMap hO))
      (fun x ↦ (1 - fderiv ℝ r (r x)).prodMap (act (r x)))
      (fun x ↦ (IsSmoothRetraction.tubeSec r x, act (r x) w))
      {lineProj (m + 1) (axisLine 0)} := by
  have hr' : ContDiffOn ℝ ∞ r O' := H.contDiffOn.mono hO
  have hact (L) (z : η.E) : act (lineProj _ L) (act (lineProj _ L) z) = act (lineProj _ L) z := by
    rw [← e₁]
    exact congrArg (fun T : η.E →L[ℝ] η.E ↦ T z) (η.idem L)
  have hzero {x} (hx : x ∈ O') (h₁ : IsSmoothRetraction.tubeSec r x = 0) (h₂ : act (r x) w = 0) :
      x = lineProj (m + 1) (axisLine 0) := by
    obtain ⟨L, rfl⟩ := (H₁.mem_iff x).2 ⟨hx, h₁⟩
    rw [H.retr_coe] at h₂
    rw [eq_axisLine_zero (e₃ _ h₂)]
  refine
    { isOpen := H₁.isOpen
      contDiffOn_proj := contDiffOn_prodMap H₁.contDiffOn_proj (act.contDiff.comp_contDiffOn hr')
      proj_eq := fun p ↦ ContinuousLinearMap.ext fun v ↦ Prod.ext
        (congrArg (fun T : Op (m + 1) →L[ℝ] Op (m + 1) ↦ T v.1) (H₁.proj_eq p)) ?_
      contDiffOn := H₁.contDiffOn.prodMk ((act.flip w).contDiff.comp_contDiffOn hr')
      apply_eq := fun p hp ↦ Prod.ext (H₁.apply_eq p hp) ?_
      transverse := fun p hp h₀ z ↦ ?_
      mem_iff := fun x ↦ ⟨?_, fun h ↦
        hzero h.1 (congrArg Prod.fst h.2) (congrArg Prod.snd h.2)⟩
      isCompact := isCompact_singleton }
  · change act (r p) v.2 = η.P (g ⟨p, hO p.2⟩) v.2
    rw [e₁, H.apply_eq]
  · change act (r p) (act (r p) w) = act (r p) w
    rw [← H.apply_eq ⟨p, hO hp⟩, hact]
  · obtain rfl := hzero hp (congrArg Prod.fst h₀) (congrArg Prod.snd h₀)
    let z₁ : Op (m + 1) := z.1
    let D : Op (m + 1) →L[ℝ] Op (m + 1) := fderiv ℝ r (lineProj (m + 1) (axisLine 0))
    obtain ⟨c, hc⟩ := e₅ (act (lineProj (m + 1) (axisLine 0)) z.2) (hact _ _)
    obtain ⟨A, hA₁, hA₂, hA₃⟩ := exists_tangent c
    have hDA : D A = A := fderiv_eq_self H _ hA₁ hA₂
    have hd₁ := ((H₁.contDiffOn.contDiffAt (H₁.isOpen.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
    have hd₂ : HasFDerivAt (fun x ↦ act (r x) w) ((act.flip w).comp D) _ :=
      (act.flip w).hasFDerivAt.comp _
        ((H.contDiffAt (H.mem (axisLine 0))).differentiableAt (by simp)).hasFDerivAt
    have hDD : D (D z₁) = D z₁ := H.fderiv_fderiv _ z₁
    refine ⟨z₁ - D z₁ + A, ?_⟩
    refine (congrArg (fun T : Op (m + 1) →L[ℝ] Op (m + 1) × η.E ↦
      (1 - fderiv ℝ r (r (lineProj (m + 1) (axisLine 0)))).prodMap
        (act (r (lineProj (m + 1) (axisLine 0)))) (T (z₁ - D z₁ + A)))
          (hd₁.prodMk hd₂).fderiv).trans ?_
    rw [H.retr_coe]
    refine Prod.ext ?_ ?_
    · refine (H.normalOp_fderiv_tubeSec _ _).trans ?_
      change (z₁ - D z₁ + A) - D (z₁ - D z₁ + A) = z₁ - D z₁
      rw [map_add, map_sub, hDD, hDA, sub_self, zero_add, add_sub_cancel_right]
    · change act _ (act (D (z₁ - D z₁ + A)) w) = act _ z.2
      rw [map_add, map_sub D, hDD, hDA, sub_self, zero_add, hc A hA₃, hact]
  · rintro rfl
    refine ⟨hmem _, Prod.ext ((H₁.mem_iff _).1 ⟨_, rfl⟩).2 (e₄ _ fun i hi ↦ ?_)⟩
    rw [H.retr_coe, lineProj_axisLine]
    simp [hi.symm]

/-- The value of a class that is equal to an Euler class. -/
theorem lam_of_euler {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K]
    {ξ η : OrBundle K} {c : C(X, ThomSpace ξ.P)}
    (H : ∀ u : PairH ℝ X {0}ᶜ (ξ.rk + η.rk), IsUnitClass u →
      ξ.lam (add_comm _ _) u c η.euler = 1 ∨ ξ.lam (add_comm _ _) u c η.euler = -1)
    {d n : ℕ} (e : d = η.rk) {a : AbsH ℝ K d} (ha : e ▸ a = η.euler) (h : d + ξ.rk = n)
    {u : PairH ℝ X {0}ᶜ n} (hu : IsUnitClass u) : ξ.lam h u c a = 1 ∨ ξ.lam h u c a = -1 := by
  subst e
  obtain rfl : ξ.rk + η.rk = n := (add_comm _ _).trans h
  subst ha
  exact H u hu

/-- **The value of the power of the Euler class** on the cycle of the projective space is `±1`. -/
theorem exists_isCarrier_lines (hm : m ≠ 0) :
    ∃ c : C(Op (m + 1), ThomSpace (normalR H).P), (normalR H).IsCarrier c ∧
      ∀ {n : ℕ} (h : m * 2 + (normalR H).rk = n) {u : PairH ℝ (Op (m + 1)) {0}ᶜ n},
        IsUnitClass u → (normalR H).lam h u c (cupPow (tautClass m) m) = 1 ∨
          (normalR H).lam h u c (cupPow (tautClass m) m) = -1 := by
  obtain ⟨O', hO, hmem, H₁⟩ := H.exists_isTransverseZeroSet (nu H) fun _ ↦ rfl
  obtain ⟨c, hA, hO₁, t, hc, ht, h₁, h₂⟩ := OrBundle.exists_isCarrier (ξ := normalR H) H₁
    (lineProj (m + 1)) (fun _ ↦ Iff.rfl) fun y h ↦ H.map_eq y
  refine ⟨c, hc, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨η, act, w, e₁, ⟨hr, e₂⟩, e₃, e₄, e₅⟩ := exists_power (k + 1) k k.lt_succ_self
  have H₂ := isTransverseZeroSet_sum H hO hmem H₁ η act w e₁
    (fun A h i hi ↦ e₃ A h i hi (Nat.le_of_lt_succ i.2)) e₄ fun z hz ↦ by
      obtain ⟨c, hc⟩ := e₅ z hz
      exact ⟨c, fun A hA ↦ hc A fun i hi _ ↦ hA i hi⟩
  exact fun {n} h {u} hu ↦ lam_of_euler (fun u hu ↦ OrBundle.lam_euler H₁ hA hO₁
    hc.isCycle.isBounded t ht h₁ h₂ H₂ hu) hr e₂ h hu

end TopComb.IndexClasses
