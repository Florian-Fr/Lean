module

public import TopComb.Arrangement.Salvetti.OrientedMatroid
public import TopComb.Convex.PolyhedralFans
public import TopComb.OrientedMatroid.SimplicialCones

/-!
# Fans of hyperplane arrangements

Let `l i` be finitely many linear forms on a finite-dimensional real vector space `E`. The closed
faces of the arrangement of the hyperplanes `{x | l i x = 0}` form a complete fan. Zero forms and
repeated hyperplanes are allowed.

* `TopComb.AffineArrangement.signCone`: the cone of the points whose signs conform to a sign vector.
  It is the closed face with this sign vector.
* `TopComb.AffineArrangement.fan`: **the fan of an arrangement**; it is complete
  (`TopComb.AffineArrangement.isComplete_fan`).
* `TopComb.AffineArrangement.isInnerPoint_signCone_iff`: the open faces of the arrangement are the
  sets of inner points of the cones.
* `TopComb.AffineArrangement.fanOrderIso`: the cones, ordered by inclusion, correspond to the faces
  of the arrangement, that is, to the covectors of the oriented matroid of the forms.
* `TopComb.AffineArrangement.isPointed_fan_iff`: the fan is pointed if and only if the hyperplanes
  have only `0` in common.
* `TopComb.AffineArrangement.fan_eq_inf`: the fan is the common refinement of the fans of the single
  hyperplanes.
* `TopComb.AffineArrangement.comap_fan`: preimages of the fan under linear maps.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Example 7.4.
-/

@[expose] public section

open Set Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {l : ι → Dual ℝ E} {σ τ : ι → SignType} {x y : E}

/-- One form: the sign of `a` conforms to `s`, in terms of inequalities. -/
private theorem sign_conforms_iff {s : SignType} {a : ℝ} :
    (SignType.sign a ≠ 0 → SignType.sign a = s) ↔ 0 ≤ (s : ℝ) * a ∧ (s = 0 → a = 0) := by
  rcases lt_trichotomy a 0 with h | rfl | h <;>
    rcases SignType.trichotomy s with rfl | rfl | rfl <;>
    first
      | (simp [sign_pos, sign_neg, h, h.le, h.ne, h.ne', not_le.2])
      | simp

private theorem coe_ne_zero {s : SignType} (hs : s ≠ 0) : (s : ℝ) ≠ 0 := by
  rcases SignType.trichotomy s with rfl | rfl | rfl <;> simp_all

/-- A sign vector is compared with the signs of a point by inequalities. -/
theorem signVector_conforms_iff : signVector (centralForms l) x ≤ₛ σ ↔
    ∀ i, 0 ≤ (σ i : ℝ) * l i x ∧ (σ i = 0 → l i x = 0) :=
  forall_congr' fun _ => sign_conforms_iff

/-- The cone of the points whose signs conform to `σ`. If `σ` is the sign vector of a face of the
arrangement, then it is the closed face. -/
def signCone (l : ι → Dual ℝ E) (σ : ι → SignType) : PointedCone ℝ E where
  carrier := {x | signVector (centralForms l) x ≤ₛ σ}
  zero_mem' := signVector_conforms_iff.2 fun i => by simp
  add_mem' {x y} hx hy := signVector_conforms_iff.2 fun i => by
    have h1 := signVector_conforms_iff.1 hx i
    have h2 := signVector_conforms_iff.1 hy i
    rw [map_add, mul_add]
    exact ⟨add_nonneg h1.1 h2.1, fun h => by rw [h1.2 h, h2.2 h, add_zero]⟩
  smul_mem' c x hx := signVector_conforms_iff.2 fun i => by
    have h1 := signVector_conforms_iff.1 hx i
    rw [show c • x = (c : ℝ) • x from rfl, map_smul, smul_eq_mul, mul_left_comm]
    exact ⟨mul_nonneg c.2 h1.1, fun h => by rw [h1.2 h, mul_zero]⟩

theorem mem_signCone : x ∈ signCone l σ ↔ signVector (centralForms l) x ≤ₛ σ := Iff.rfl

theorem mem_signCone_iff :
    x ∈ signCone l σ ↔ ∀ i, 0 ≤ (σ i : ℝ) * l i x ∧ (σ i = 0 → l i x = 0) :=
  signVector_conforms_iff

theorem mem_signCone_self (x : E) : x ∈ signCone l (signVector (centralForms l) x) :=
  SignVector.Conforms.refl _

/-- The closed faces are ordered like the sign vectors. -/
theorem signCone_le_signCone_iff (hσ : σ ∈ faces (centralForms l)) :
    signCone l σ ≤ signCone l τ ↔ σ ≤ₛ τ := by
  obtain ⟨x, rfl⟩ := hσ
  exact ⟨fun h => h (mem_signCone_self x), fun h y hy => SignVector.Conforms.trans hy h⟩

theorem comap_signCone (f : F →ₗ[ℝ] E) :
    (signCone l σ).comap f = signCone (fun i => l i ∘ₗ f) σ := rfl

theorem signCone_inf_isFaceOf : (signCone l σ ⊓ signCone l τ).IsFaceOf (signCone l σ) := by
  refine .of_mem_of_add_mem_left inf_le_left fun {a b} ha hb hab => ⟨ha, ?_⟩
  refine mem_signCone_iff.2 fun i => ?_
  have h1 := mem_signCone_iff.1 ha i
  have h2 := mem_signCone_iff.1 hb i
  have h3 := mem_signCone_iff.1 hab.2 i
  rw [map_add] at h3
  rcases SignType.trichotomy (σ i) with h | h | h <;>
    rcases SignType.trichotomy (τ i) with h' | h' | h' <;>
    simp only [h, h', SignType.coe_neg_one, SignType.coe_zero, SignType.coe_one] at h1 h2 h3 ⊢ <;>
    simp at h1 h2 h3 ⊢ <;> linarith

variable [Finite ι]

/-- **The open faces are the sets of inner points of the closed faces.** -/
theorem isInnerPoint_signCone_iff (hσ : σ ∈ faces (centralForms l)) :
    IsInnerPoint (signCone l σ) x ↔ x ∈ faceSet (centralForms l) σ := by
  have key : ∀ x, IsInnerPoint (signCone l (signVector (centralForms l) x)) x := fun x => by
    refine ⟨mem_signCone_self x, fun y hy => ?_⟩
    have := Fintype.ofFinite ι
    have hx := mem_signCone_iff.1 (mem_signCone_self (l := l) x)
    rw [mem_signCone_iff] at hy
    obtain ⟨ε, hε, h⟩ := exists_pos_forall_mul_le Finset.univ
      (h := fun i => (signVector (centralForms l) x i : ℝ) * l i x)
      (g := fun i => (signVector (centralForms l) x i : ℝ) * l i y) fun i _ => by
        by_cases h0 : l i x = 0
        · have h1 : signVector (centralForms l) x i = 0 := signVector_eq_zero_iff.2 h0
          exact .inr (by simp [h1])
        · refine .inl ((hx i).1.lt_of_ne' (mul_ne_zero ?_ h0))
          exact coe_ne_zero fun h => h0 (signVector_eq_zero_iff.1 h)
    refine ⟨ε, hε, mem_signCone_iff.2 fun i => ⟨?_, fun h0 => ?_⟩⟩
    · rw [map_sub, map_smul, smul_eq_mul]
      have := h i (Finset.mem_univ i)
      linarith
    · rw [map_sub, map_smul, (hx i).2 h0, (hy i).2 h0, smul_zero, sub_zero]
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := hσ
    refine SignVector.Conforms.antisymm h.1 ?_
    exact h.le_of_inf_isFaceOf signCone_inf_isFaceOf (mem_signCone_self x) (mem_signCone_self y)
  · rintro rfl
    exact key x

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem fg_signCone (l : ι → Dual ℝ E) (σ : ι → SignType) : (signCone l σ).FG := by
  refine fg_of_forall_nonneg (ι := ι ⊕ ι)
    (Sum.elim (fun i => if σ i = -1 then -l i else l i) fun i => if σ i = 1 then l i else -l i)
    fun x => ?_
  rw [mem_signCone_iff, Sum.forall, ← forall_and]
  refine forall_congr' fun i => ?_
  rcases SignType.trichotomy (σ i) with h | h | h
  · simp [h]
  · simp only [h, SignType.coe_zero, zero_mul, le_refl, true_and, true_imp_iff, Sum.elim_inl,
      Sum.elim_inr]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), LinearMap.neg_apply,
      neg_nonneg, le_antisymm_iff, and_comm]
  · simp [h]

/-- **The fan of a hyperplane arrangement**: its cones are the closed faces of the arrangement of
the hyperplanes `{x | l i x = 0}` (G. M. Ziegler, *Lectures on Polytopes*, Example 7.4). -/
noncomputable def fan (l : ι → Dual ℝ E) : PolyhedralFan E :=
  .ofInnerPoints (signCone l '' faces (centralForms l)) ((toFinite _).image _)
    (by rintro _ ⟨σ, -, rfl⟩; exact fg_signCone l σ)
    (by rintro _ ⟨σ, -, rfl⟩ _ ⟨τ, -, rfl⟩; exact signCone_inf_isFaceOf)
    (by
      rintro _ - x -
      exact ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, (isInnerPoint_signCone_iff ⟨x, rfl⟩).2 rfl⟩)

theorem mem_cones_fan {C : PointedCone ℝ E} :
    C ∈ (fan l).cones ↔ ∃ σ ∈ faces (centralForms l), signCone l σ = C := Iff.rfl

theorem signCone_signVector_mem_cones (l : ι → Dual ℝ E) (x : E) :
    signCone l (signVector (centralForms l) x) ∈ (fan l).cones := ⟨_, ⟨x, rfl⟩, rfl⟩

/-- **The fan of an arrangement is complete.** -/
theorem isComplete_fan (l : ι → Dual ℝ E) : (fan l).IsComplete :=
  PolyhedralFan.isComplete_iff.2 fun x =>
    ⟨_, signCone_signVector_mem_cones l x, mem_signCone_self x⟩

/-- **The cones of the fan correspond to the faces of the arrangement.** -/
noncomputable def fanOrderIso (l : ι → Dual ℝ E) : Face (centralForms l) ≃o (fan l).cones :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (β := (fan l).cones)
      (fun σ => ⟨signCone l σ.signs, σ.signs, σ.mem, rfl⟩)
      fun σ _ => signCone_le_signCone_iff σ.mem)
    (by rintro ⟨_, σ, hσ, rfl⟩; exact ⟨⟨σ, hσ⟩, rfl⟩)

@[simp] theorem coe_fanOrderIso (σ : Face (centralForms l)) :
    ((fanOrderIso l σ).1 : PointedCone ℝ E) = signCone l σ.signs := rfl

/-- The fan is pointed if and only if the hyperplanes have only `0` in common. -/
theorem isPointed_fan_iff : (fan l).IsPointed ↔ HasTrivialKernel l := by
  have h0 : ∀ x, x ∈ signCone l 0 ↔ ∀ i, l i x = 0 := fun x => by simp [mem_signCone_iff]
  have h1 : signVector (centralForms l) 0 = 0 := funext fun i => by simp [signVector]
  constructor
  · intro h x hx
    have h2 := (PolyhedralFan.IsPointed.bot_isFaceOf h (signCone_signVector_mem_cones l 0))
    have h3 : signCone l 0 ≤ ⊥ :=
      (IsInnerPoint.le_of_isFaceOf (h1 ▸ (isInnerPoint_signCone_iff ⟨0, rfl⟩).2 rfl)
        (h1 ▸ h2) (zero_mem _))
    simpa using h3 ((h0 x).2 hx)
  · intro h
    refine ⟨0, ⟨0, h1⟩, ?_⟩
    ext x
    rw [h0]
    exact ⟨h x, by rintro rfl i; simp⟩

/-- **The fan of an arrangement is the common refinement of the fans of its hyperplanes.** -/
theorem fan_eq_inf [Fintype ι] (l : ι → Dual ℝ E) :
    fan l = Finset.univ.inf fun i => fan fun _ : Unit => l i := by
  refine PolyhedralFan.ext_of_isInnerPoint fun x _ =>
    ⟨_, signCone_signVector_mem_cones l x, PolyhedralFan.mem_cones_finset_inf.2
      ⟨fun i => signCone (fun _ : Unit => l i) (signVector (centralForms fun _ : Unit => l i) x),
        fun i _ => signCone_signVector_mem_cones _ x, ?_⟩,
      (isInnerPoint_signCone_iff ⟨x, rfl⟩).2 rfl⟩
  ext y
  rw [Finset.inf_eq_iInf, Submodule.mem_iInf]
  simp only [Submodule.mem_iInf, Finset.mem_univ, true_imp_iff, mem_signCone]
  exact ⟨fun h i => h i (), fun h i _ => h i⟩

/-- The preimage of the fan of an arrangement under a linear map is the fan of the preimages of the
hyperplanes. -/
theorem comap_fan (f : F →ₗ[ℝ] E) (l : ι → Dual ℝ E) :
    PolyhedralFan.comap f (fan l) = fan fun i => l i ∘ₗ f :=
  PolyhedralFan.ext_of_isInnerPoint fun x _ =>
    ⟨_, PolyhedralFan.mem_cones_comap.2 ⟨_, signCone_signVector_mem_cones l (f x), rfl⟩,
      signCone_signVector_mem_cones _ x,
      (isInnerPoint_signCone_iff (l := fun i => l i ∘ₗ f) ⟨x, rfl⟩).2 rfl⟩

end TopComb.AffineArrangement
