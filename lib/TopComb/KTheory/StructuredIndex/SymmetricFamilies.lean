module

public import TopComb.KTheory.StructuredIndex.HopfSpace
public import TopComb.KTheory.StructuredIndex.IdempotentBundles

/-!
# Families of idempotents with a conjugate-linear structure

Let `X` be a space with an involution. A symmetric family of type `ε` over `X`
(`TopComb.SymmetricFamily`) consists of a finite-dimensional complex space `H` with an involution
`γ` and a conjugate-linear map `J` such that `J² = ε` and `Jγ = γJ`, and of a continuous family of
idempotent operators `e(x)` on `H` which commute with `J` and satisfy `e(-x) γ = γ e(x)`. For
`ε = 1` these are the families of idempotent operators on a real space, and for `ε = -1` they are
the families of idempotent operators on a quaternionic space.

On the sphere `TopComb.PoleSphere E` with the poles `(1, 0)` and `(-1, 0)` the difference of the
traces of `γ e` at the poles is an integer (`TopComb.SymmetricFamily.exists_poleTrace_eq`). The
statement `TopComb.PoleDivisible E ε M` says that this integer is divisible by `M` for each family
of type `ε`.
-/

@[expose] public section

noncomputable section

namespace TopComb

/-! ### Traces of idempotents -/

section Trace

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

/-- The trace of an idempotent endomorphism is the dimension of the image. -/
theorem trace_eq_finrank_range {p : H →ₗ[ℂ] H} (hp : p ∘ₗ p = p) :
    LinearMap.trace ℂ H p = Module.finrank ℂ (LinearMap.range p) := by
  have h : LinearMap.IsProj (LinearMap.range p) p :=
    ⟨fun v ↦ LinearMap.mem_range_self p v, fun _ ⟨v, hv⟩ ↦ by
      rw [← hv]
      exact LinearMap.congr_fun hp v⟩
  exact h.trace

/-- If an involution `γ` commutes with an idempotent `p`, then the trace of `γ p` is an integer. -/
theorem exists_trace_eq_int {γ p : H →ₗ[ℂ] H} (hγ : γ ∘ₗ γ = LinearMap.id) (hp : p ∘ₗ p = p)
    (h : γ ∘ₗ p = p ∘ₗ γ) : ∃ z : ℤ, LinearMap.trace ℂ H (γ ∘ₗ p) = z := by
  let q : H →ₗ[ℂ] H := (2 : ℂ)⁻¹ • (p + γ ∘ₗ p)
  have h1 : (γ ∘ₗ p) ∘ₗ (γ ∘ₗ p) = p := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc p γ p, ← h, LinearMap.comp_assoc, hp,
      ← LinearMap.comp_assoc, hγ, LinearMap.id_comp]
  have h2 : p ∘ₗ (γ ∘ₗ p) = γ ∘ₗ p := by
    rw [← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc, hp]
  have h3 : (γ ∘ₗ p) ∘ₗ p = γ ∘ₗ p := by rw [LinearMap.comp_assoc, hp]
  have hq : q ∘ₗ q = q := by
    simp only [q, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_add,
      hp, h1, h2, h3]
    module
  have h4 : γ ∘ₗ p = (2 : ℂ) • q - p := by
    simp only [q]
    module
  refine ⟨2 * Module.finrank ℂ (LinearMap.range q) - Module.finrank ℂ (LinearMap.range p), ?_⟩
  rw [h4, map_sub, map_smul, trace_eq_finrank_range hq, trace_eq_finrank_range hp]
  push_cast
  rfl

end Trace

/-- **A symmetric family of idempotents** of type `ε` over a space with an involution: the operators
`e(x)` on a finite-dimensional complex space commute with a conjugate-linear map `J` with `J² = ε`,
and are equivariant for an involution `γ` which commutes with `J`. -/
structure SymmetricFamily (X : Type*) [TopologicalSpace X] [MulAction TwoGroup X] (ε : ℂ) where
  /-- The vector space. -/
  space : Type
  [normedAddCommGroup : NormedAddCommGroup space]
  [normedSpace : NormedSpace ℂ space]
  [finiteDimensional : FiniteDimensional ℂ space]
  /-- The involution. -/
  invol : space →L[ℂ] space
  /-- The conjugate-linear map. -/
  struct : space →L⋆[ℂ] space
  /-- The idempotents. -/
  idem : X → space →L[ℂ] space
  invol_invol : ∀ v, invol (invol v) = v
  struct_struct : ∀ v, struct (struct v) = ε • v
  struct_invol : ∀ v, struct (invol v) = invol (struct v)
  continuous_idem : Continuous idem
  idem_idem : ∀ x v, idem x (idem x v) = idem x v
  idem_gen_smul : ∀ x v, idem (TwoGroup.gen • x) (invol v) = invol (idem x v)
  struct_idem : ∀ x v, struct (idem x v) = idem x (struct v)

namespace SymmetricFamily

attribute [instance] normedAddCommGroup normedSpace finiteDimensional

variable {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X] {ε : ℂ}

/-- The pullback of a symmetric family. -/
def pull {Y : Type*} [TopologicalSpace Y] [MulAction TwoGroup Y] (A : SymmetricFamily X ε)
    (f : Y →[TwoGroup] X) (hf : Continuous f) : SymmetricFamily Y ε :=
  { A with
    idem := fun y ↦ A.idem (f y)
    continuous_idem := A.continuous_idem.comp hf
    idem_idem := fun y ↦ A.idem_idem (f y)
    idem_gen_smul := fun y v ↦ by
      rw [map_smul]
      exact A.idem_gen_smul (f y) v
    struct_idem := fun y ↦ A.struct_idem (f y) }

/-- The representation of the group of order two on the space of a family. -/
def rep (A : SymmetricFamily X ε) : Representation ℂ TwoGroup A.space where
  toFun g := if g = 1 then 1 else A.invol.toLinearMap
  map_one' := ite_eq_left rfl
  map_mul' g h := by
    rcases g.eq_one_or with rfl | rfl <;> rcases h.eq_one_or with rfl | rfl
    · simp
    · simp
    · simp
    · rw [TwoGroup.gen_mul_gen, ite_eq_left rfl, ite_eq_right TwoGroup.gen_ne_one]
      exact LinearMap.ext fun v ↦ (A.invol_invol v).symm

theorem rep_gen (A : SymmetricFamily X ε) (v : A.space) : A.rep TwoGroup.gen v = A.invol v := by
  change (if TwoGroup.gen = 1 then (1 : A.space →ₗ[ℂ] A.space) else A.invol.toLinearMap) v = _
  rw [ite_eq_right TwoGroup.gen_ne_one]
  rfl

theorem idem_smul (A : SymmetricFamily X ε) (g : TwoGroup) (x : X) (v : A.space) :
    A.idem (g • x) (A.rep g v) = A.rep g (A.idem x v) := by
  rcases g.eq_one_or with rfl | rfl
  · rw [one_smul, map_one]
    rfl
  · rw [rep_gen, rep_gen]
    exact A.idem_gen_smul x v

open BurnsideRing in
/-- The bundle of the images of the idempotents of a family. -/
def bundle (A : SymmetricFamily X ε) : ContinuousBundle TwoGroup X :=
  opBundle A.rep A.idem A.continuous_idem A.idem_idem A.idem_smul

/-- The trace of `γ e(x)`. -/
def fixedTrace (A : SymmetricFamily X ε) (x : X) : ℂ :=
  LinearMap.trace ℂ A.space (A.invol.toLinearMap ∘ₗ (A.idem x).toLinearMap)

open BurnsideRing in
theorem fixedCharacter_bundle (A : SymmetricFamily X ε) (x : X) (hx : TwoGroup.gen • x = x) :
    fixedCharacter TwoGroup.gen x hx (TauCeti.SplitK0.of A.bundle) = A.fixedTrace x := by
  refine (fixedCharacter_opBundle TwoGroup.gen x hx A.rep A.idem A.continuous_idem A.idem_idem
    A.idem_smul).trans ?_
  exact congrArg (LinearMap.trace ℂ A.space) (LinearMap.ext fun v ↦ A.rep_gen _)

/-- At a fixed point the trace of `γ e(x)` is an integer. -/
theorem exists_fixedTrace_eq (A : SymmetricFamily X ε) (x : X) (hx : TwoGroup.gen • x = x) :
    ∃ z : ℤ, A.fixedTrace x = z := by
  refine exists_trace_eq_int (LinearMap.ext A.invol_invol) (LinearMap.ext (A.idem_idem x))
    (LinearMap.ext fun v ↦ ?_)
  have h := A.idem_gen_smul x v
  rw [hx] at h
  exact h.symm

end SymmetricFamily

/-! ### Families on spheres -/

section Poles

open PoleSphere

variable {E : Type*} [NormedAddCommGroup E]

/-- The difference of the traces of `γ e` at the poles `(-1, 0)` and `(1, 0)`. -/
def SymmetricFamily.poleTrace {ε : ℂ} (A : SymmetricFamily (PoleSphere E) ε) : ℂ :=
  A.fixedTrace (minusPole E) - A.fixedTrace (plusPole E)

/-- The difference of the traces at the poles is an integer. -/
theorem SymmetricFamily.exists_poleTrace_eq {ε : ℂ} (A : SymmetricFamily (PoleSphere E) ε) :
    ∃ z : ℤ, A.poleTrace = z := by
  obtain ⟨a, ha⟩ := A.exists_fixedTrace_eq _ (twoGroup_smul_minusPole (E := E) TwoGroup.gen)
  obtain ⟨b, hb⟩ := A.exists_fixedTrace_eq _ (twoGroup_smul_plusPole (E := E) TwoGroup.gen)
  exact ⟨a - b, by rw [poleTrace, ha, hb, Int.cast_sub]⟩

variable (E) in
/-- For each symmetric family of type `ε` on the sphere for `E` the difference of the traces at the
poles is divisible by `M`. -/
def PoleDivisible (ε : ℂ) (M : ℕ) : Prop :=
  ∀ A : SymmetricFamily (PoleSphere E) ε, ∃ z : ℤ, A.poleTrace = M * z

/-- The divisibility for the sphere for `E'` implies the divisibility for the sphere for `E`, if
there is an equivariant map of the spheres which preserves the poles. -/
theorem PoleDivisible.of_map {E' : Type*} [NormedAddCommGroup E'] {ε : ℂ} {M : ℕ}
    (h : PoleDivisible E' ε M) (f : PoleSphere E' →[TwoGroup] PoleSphere E) (hf : Continuous f)
    (h1 : f (plusPole E') = plusPole E) (h2 : f (minusPole E') = minusPole E) :
    PoleDivisible E ε M := fun A ↦ by
  obtain ⟨z, hz⟩ := h (A.pull f hf)
  refine ⟨z, Eq.trans ?_ hz⟩
  rw [SymmetricFamily.poleTrace, ← h1, ← h2]
  rfl

variable [NormedSpace ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem PoleSphere.mapInjective_ne_zero (f : E' →L[ℝ] E) (h0 : Function.Injective f)
    (p : PoleSphere E') : (p.coords.1, f p.coords.2) ≠ 0 := fun h ↦
  p.coords_ne_zero (Prod.ext (congrArg Prod.fst h :) (h0 ((congrArg Prod.snd h).trans
    f.map_zero.symm)))

/-- The map of the spheres which is given by an injective linear map. -/
def PoleSphere.mapInjective (f : E' →L[ℝ] E) (h0 : Function.Injective f) :
    PoleSphere E' →[TwoGroup] PoleSphere E :=
  have h := mapInjective_ne_zero f h0
  { toFun p := normalize (p.coords.1, f p.coords.2) (h p)
    map_smul' g p := by
      have h1 : ((g • p).coords.1, f (g • p).coords.2) =
          (p.coords.1, g.sign • f p.coords.2) := by
        refine Prod.ext rfl ?_
        change f (g.sign • p.coords.2) = _
        rcases Int.units_eq_one_or g.sign with h | h
        · rw [h, one_smul, one_smul]
        · rw [h, Units.neg_smul, Units.neg_smul, one_smul, one_smul, map_neg]
      refine Eq.trans ?_ (smul_normalize g.sign (h p) (h1 ▸ h (g • p))).symm
      exact normalize_congr h1 (h (g • p)) }

theorem PoleSphere.coords_mapInjective (f : E' →L[ℝ] E) (h0 : Function.Injective f)
    (p : PoleSphere E') : (mapInjective f h0 p).coords =
      ‖(p.coords.1, f p.coords.2)‖⁻¹ • (p.coords.1, f p.coords.2) := rfl

theorem PoleSphere.continuous_mapInjective (f : E' →L[ℝ] E) (h0 : Function.Injective f) :
    Continuous (mapInjective f h0) :=
  continuous_normalize (f := fun p : PoleSphere E' ↦ (p.coords.1, f p.coords.2))
    ((continuous_fst.comp continuous_coords).prodMk
      (f.continuous.comp (continuous_snd.comp continuous_coords)))
    (mapInjective_ne_zero f h0)

/-- The divisibility for the sphere for `E'` implies the divisibility for the sphere for `E`, if
there is an injective linear map from `E'` to `E`. -/
theorem PoleDivisible.of_injective {ε : ℂ} {M : ℕ} (h : PoleDivisible E' ε M) (f : E' →L[ℝ] E)
    (h0 : Function.Injective f) : PoleDivisible E ε M := by
  refine h.of_map (PoleSphere.mapInjective f h0) (PoleSphere.continuous_mapInjective f h0) ?_ ?_
  · refine PoleSphere.ext ?_
    rw [coords_mapInjective, coords_plusPole, coords_plusPole, map_zero, Prod.norm_def]
    simp
  · refine PoleSphere.ext ?_
    rw [coords_mapInjective, coords_minusPole, coords_minusPole, map_zero, Prod.norm_def]
    simp

end Poles

end TopComb
