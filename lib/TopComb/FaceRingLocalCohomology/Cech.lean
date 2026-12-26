module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import TopComb.Simplicial.Homology.SetChains

/-!
# The Čech complex of a module

Let `x_v` be elements of a commutative ring `A`, indexed by a linearly ordered set `ι`, and let `M`
be a module over `A`. For a finite set `τ` of indices let `x^τ` be the product of the `x_v` with
`v ∈ τ`, and `M_τ` the localization of `M` at the powers of `x^τ`. The Čech complex (or stable
Koszul complex) `0 → M → ∏_v M_v → ∏_{v < w} M_{vw} → …` is written on the families `f` with
`f τ ∈ M_τ` for all `τ`: a cochain of degree `i` is a family that vanishes at the sets without `i`
elements, and `(δ f)(τ) = ∑ v ∈ τ, ± f(τ ∖ v)`, where `f(τ ∖ v)` is mapped to the localization `M_τ`
of `M_{τ ∖ v}`. For the variables of a polynomial ring over a noetherian ring, the cohomology of
this complex is the local cohomology of `M` with support in the ideal of the variables; this is
`TopComb.FaceRingLocalCohomology.localCohomologyEquivCechX`.

* `TopComb.FaceRingLocalCohomology.CechModule`: the localization `M_τ`.
* `TopComb.FaceRingLocalCohomology.cechRestrict`: the map `M_σ → M_τ` for `σ ⊆ τ`.
* `TopComb.FaceRingLocalCohomology.cechDiff`: the differential, with
  `TopComb.FaceRingLocalCohomology.cechDiff_cechDiff`.
* `TopComb.FaceRingLocalCohomology.cechCohomology`: the cohomology.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.FaceRingLocalCohomology

variable {ι A : Type*} [CommRing A] (x : ι → A) (M : Type*) [AddCommGroup M] [Module A M]

/-! ### The localizations -/

/-- The localization of `M` at the powers of the product `x^τ` of the elements `x_v`, `v ∈ τ`. -/
abbrev CechModule (τ : Finset ι) : Type _ :=
  LocalizedModule (Submonoid.powers (∏ v ∈ τ, x v)) M

variable {M}

/-- The power `(x^τ)^n` as an element of the monoid of the powers of `x^τ`. -/
def prodPow (τ : Finset ι) (n : ℕ) : Submonoid.powers (∏ v ∈ τ, x v) :=
  ⟨(∏ v ∈ τ, x v) ^ n, n, rfl⟩

/-- The fraction `m / (x^τ)^n`. -/
def frac (τ : Finset ι) (n : ℕ) (m : M) : CechModule x M τ :=
  LocalizedModule.mk m (prodPow x τ n)

theorem exists_eq_frac {τ : Finset ι} (y : CechModule x M τ) : ∃ n m, y = frac x τ n m := by
  induction y using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨_, n, rfl⟩ := s
    exact ⟨n, m, rfl⟩

theorem frac_eq_iff {τ : Finset ι} {n n' : ℕ} {m m' : M} : frac x τ n m = frac x τ n' m' ↔
    ∃ c : ℕ, (∏ v ∈ τ, x v) ^ (c + n') • m = (∏ v ∈ τ, x v) ^ (c + n) • m' := by
  rw [frac, frac, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨⟨_, c, rfl⟩, h⟩
    refine ⟨c, ?_⟩
    rw [pow_add, pow_add, mul_smul, mul_smul]
    exact h
  · rintro ⟨c, h⟩
    refine ⟨⟨_, c, rfl⟩, ?_⟩
    rw [pow_add, pow_add, mul_smul, mul_smul] at h
    exact h

theorem frac_add_pow (τ : Finset ι) (n c : ℕ) (m : M) :
    frac x τ (n + c) ((∏ v ∈ τ, x v) ^ c • m) = frac x τ n m := by
  refine (frac_eq_iff x).mpr ⟨0, ?_⟩
  rw [smul_smul, ← pow_add, Nat.zero_add, Nat.zero_add]

theorem frac_add (τ : Finset ι) (n : ℕ) (m m' : M) :
    frac x τ n (m + m') = frac x τ n m + frac x τ n m' := by
  rw [frac, frac, frac, LocalizedModule.mk_add_mk, ← smul_add,
    LocalizedModule.mk_cancel_common_left]

theorem frac_smul (τ : Finset ι) (n : ℕ) (a : A) (m : M) :
    frac x τ n (a • m) = a • frac x τ n m := (LocalizedModule.smul'_mk _ _ _).symm

theorem frac_zero (τ : Finset ι) (n : ℕ) : frac x τ n (0 : M) = 0 := LocalizedModule.zero_mk _

/-- The product `x^τ` acts as an automorphism of `M_τ`. -/
theorem pow_smul_frac (τ : Finset ι) (n : ℕ) (m : M) :
    (∏ v ∈ τ, x v) ^ n • frac x τ n m = frac x τ 0 m := by
  rw [← frac_smul]
  refine (frac_eq_iff x).mpr ⟨0, ?_⟩
  simp

theorem prod_smul_injective (τ : Finset ι) (n : ℕ) :
    Function.Injective fun y : CechModule x M τ => (∏ v ∈ τ, x v) ^ n • y :=
  IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap (Submonoid.powers (∏ v ∈ τ, x v)) M)
    (prodPow x τ n)

/-! ### The maps between the localizations -/

section Restrict

variable [DecidableEq ι]

variable (M) in
theorem isUnit_algebraMap_prod {σ τ : Finset ι} (h : σ ⊆ τ)
    (s : Submonoid.powers (∏ v ∈ σ, x v)) :
    IsUnit ((algebraMap A (Module.End A (CechModule x M τ))) s) := by
  obtain ⟨_, n, rfl⟩ := s
  have h1 : IsUnit ((algebraMap A (Module.End A (CechModule x M τ))) (∏ v ∈ τ, x v)) :=
    IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ v ∈ τ, x v)) M)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (∏ v ∈ τ, x v))
  have h2 : (algebraMap A (Module.End A (CechModule x M τ))) (∏ v ∈ τ, x v) =
      (algebraMap A (Module.End A (CechModule x M τ))) (∏ v ∈ σ, x v) *
        (algebraMap A (Module.End A (CechModule x M τ))) (∏ v ∈ τ \ σ, x v) := by
    rw [← map_mul, mul_comm, prod_sdiff h]
  rw [h2] at h1
  have h3 : Commute ((algebraMap A (Module.End A (CechModule x M τ))) (∏ v ∈ σ, x v))
      ((algebraMap A (Module.End A (CechModule x M τ))) (∏ v ∈ τ \ σ, x v)) :=
    Algebra.commutes _ _
  have h4 := (h3.isUnit_mul_iff.mp h1).1
  dsimp only
  rw [map_pow]
  exact h4.pow n

variable (M) in
/-- The map `M_σ → M_τ` for `σ ⊆ τ`. -/
def cechRestrict {σ τ : Finset ι} (h : σ ⊆ τ) : CechModule x M σ →ₗ[A] CechModule x M τ :=
  LocalizedModule.lift _ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ v ∈ τ, x v)) M)
    (isUnit_algebraMap_prod x M h)

theorem cechRestrict_frac {σ τ : Finset ι} (h : σ ⊆ τ) (n : ℕ) (m : M) :
    cechRestrict x M h (frac x σ n m) = frac x τ n ((∏ v ∈ τ \ σ, x v) ^ n • m) := by
  have h0 : ∀ m : M, cechRestrict x M h (frac x σ 0 m) = frac x τ 0 m := fun m => by
    have h1 := LinearMap.congr_fun (LocalizedModule.lift_comp (Submonoid.powers (∏ v ∈ σ, x v))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ v ∈ τ, x v)) M)
      (isUnit_algebraMap_prod x M h)) m
    have h2 : ∀ ρ : Finset ι, frac x ρ 0 m =
        LocalizedModule.mkLinearMap (Submonoid.powers (∏ v ∈ ρ, x v)) M m := fun ρ => by
      rw [LocalizedModule.mkLinearMap_apply]
      exact congrArg _ (Subtype.ext (pow_zero _))
    rw [h2, h2]
    exact h1
  refine prod_smul_injective x τ n ?_
  have h1 : (∏ v ∈ τ, x v) ^ n = (∏ v ∈ τ \ σ, x v) ^ n * (∏ v ∈ σ, x v) ^ n := by
    rw [← mul_pow, prod_sdiff h]
  dsimp only
  rw [pow_smul_frac, congrArg (· • cechRestrict x M h (frac x σ n m)) h1]
  rw [mul_smul, ← map_smul, pow_smul_frac, h0, frac_smul]

theorem cechRestrict_cechRestrict {ρ σ τ : Finset ι} (h : ρ ⊆ σ) (h' : σ ⊆ τ)
    (y : CechModule x M ρ) :
    cechRestrict x M h' (cechRestrict x M h y) = cechRestrict x M (h.trans h') y := by
  obtain ⟨n, m, rfl⟩ := exists_eq_frac x y
  rw [cechRestrict_frac, cechRestrict_frac, cechRestrict_frac, smul_smul, ← mul_pow]
  congr 3
  rw [← prod_union (disjoint_sdiff_self_left.mono_right sdiff_subset)]
  congr 1
  ext v
  simp only [mem_union, mem_sdiff]
  have := @h v
  have := @h' v
  tauto

end Restrict

/-! ### The complex -/

variable [LinearOrder ι]

variable (M) in
/-- The differential of the Čech complex, on all families `f` with `f τ ∈ M_τ`. -/
def cechDiff : (∀ τ : Finset ι, CechModule x M τ) →ₗ[A] ∀ τ : Finset ι, CechModule x M τ :=
  LinearMap.pi fun τ => ∑ v ∈ τ, sgn A τ v •
    (cechRestrict x M (erase_subset v τ)).comp (LinearMap.proj (τ.erase v))

theorem cechDiff_apply (f : ∀ τ : Finset ι, CechModule x M τ) (τ : Finset ι) :
    cechDiff x M f τ =
      ∑ v ∈ τ, sgn A τ v • cechRestrict x M (erase_subset v τ) (f (τ.erase v)) := by
  simp [cechDiff]

theorem cechRestrict_congr (f : ∀ τ : Finset ι, CechModule x M τ) {σ σ' τ : Finset ι} (h : σ = σ')
    (hσ : σ ⊆ τ) : cechRestrict x M hσ (f σ) = cechRestrict x M (h ▸ hσ) (f σ') := by
  subst h
  rfl

theorem cechDiff_cechDiff (f : ∀ τ : Finset ι, CechModule x M τ) :
    cechDiff x M (cechDiff x M f) = 0 := by
  funext τ
  rw [cechDiff_apply, Pi.zero_apply]
  simp only [cechDiff_apply, map_sum, map_smul, cechRestrict_cechRestrict, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨v, w⟩ hp
    obtain ⟨hv, hw⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
    dsimp only at hv hw hwv ⊢
    have h := sgn_mul_sgn_erase A hv hw (Ne.symm hwv)
    rw [cechRestrict_congr x f (Finset.erase_right_comm (a := v) (b := w) (s := τ)), ← add_smul, h,
      neg_add_cancel, zero_smul]
  · rintro ⟨v, w⟩ hp _ h
    obtain ⟨-, hw⟩ := Finset.mem_sigma.mp hp
    exact (Finset.mem_erase.mp hw).1 (congrArg Sigma.fst h)
  · rintro ⟨v, w⟩ hp
    obtain ⟨hv, hw⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_sigma.mpr ⟨hw, Finset.mem_erase.mpr ⟨Ne.symm hwv, hv⟩⟩
  · exact fun _ _ => rfl

variable (M) in
/-- The Čech cocycles of degree `i`. -/
def cechCocycles (i : ℕ) : Submodule A (∀ τ : Finset ι, CechModule x M τ) where
  carrier := {f | (∀ τ, τ.card ≠ i → f τ = 0) ∧ cechDiff x M f = 0}
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  add_mem' := fun hf hg => ⟨fun τ hτ => by rw [Pi.add_apply, hf.1 τ hτ, hg.1 τ hτ, add_zero], by
    rw [map_add, hf.2, hg.2, add_zero]⟩
  smul_mem' := fun a f hf => ⟨fun τ hτ => by rw [Pi.smul_apply, hf.1 τ hτ, smul_zero], by
    rw [map_smul, hf.2, smul_zero]⟩

variable (M) in
/-- The Čech coboundaries of degree `i`: the images of the cochains of degree `i - 1`. -/
def cechCoboundaries (i : ℕ) : Submodule A (∀ τ : Finset ι, CechModule x M τ) where
  carrier := {f | ∃ g, (∀ τ, τ.card + 1 ≠ i → g τ = 0) ∧ cechDiff x M g = f}
  zero_mem' := ⟨0, fun _ _ => rfl, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨g + g', fun τ hτ => by rw [Pi.add_apply, hg τ hτ, hg' τ hτ, add_zero], map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨g, hg, rfl⟩
    exact ⟨a • g, fun τ hτ => by rw [Pi.smul_apply, hg τ hτ, smul_zero], map_smul _ _ _⟩

theorem cechCoboundaries_le_cechCocycles (i : ℕ) :
    cechCoboundaries x M i ≤ cechCocycles x M i := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨fun τ hτ => ?_, cechDiff_cechDiff x g⟩
  rw [cechDiff_apply]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [hg _ (by rwa [card_erase_add_one hv]), map_zero, smul_zero]

variable (M) in
/-- The cohomology of the Čech complex of `M` for the elements `x_v` in degree `i`. -/
abbrev cechCohomology (i : ℕ) : Type _ :=
  cechCocycles x M i ⧸ (cechCoboundaries x M i).submoduleOf (cechCocycles x M i)

theorem subsingleton_cechCohomology_iff {i : ℕ} :
    Subsingleton (cechCohomology x M i) ↔ cechCocycles x M i ≤ cechCoboundaries x M i :=
  Submodule.Quotient.subsingleton_iff.trans Submodule.submoduleOf_eq_top

/-- In degree zero the Čech cohomology consists of the elements of `M` that are annihilated by a
power of each `x_v`: a cocycle is `m / 1` with this property. -/
theorem mem_cechCocycles_zero_iff {f : ∀ τ : Finset ι, CechModule x M τ} :
    f ∈ cechCocycles x M 0 ↔ (∀ τ, τ.card ≠ 0 → f τ = 0) ∧
      ∃ m : M, f ∅ = frac x ∅ 0 m ∧ ∀ v, ∃ n : ℕ, x v ^ n • m = 0 := by
  refine and_congr_right fun hf => ?_
  have h1 : ∃ m : M, f ∅ = frac x ∅ 0 m := by
    obtain ⟨n, m, h⟩ := exists_eq_frac x (f ∅)
    refine ⟨m, h.trans ((frac_eq_iff x).mpr ⟨0, by simp⟩)⟩
  have h2 : ∀ m : M, f ∅ = frac x ∅ 0 m → ∀ v,
      (cechDiff x M f {v} = 0 ↔ ∃ n : ℕ, x v ^ n • m = 0) := by
    intro m hm v
    have h3 : cechDiff x M f {v} = sgn A {v} v • frac x {v} 0 m := by
      rw [cechDiff_apply, sum_singleton,
        cechRestrict_congr x f (show ({v} : Finset ι).erase v = ∅ by simp), hm, cechRestrict_frac]
      simp
    have h4 : sgn A ({v} : Finset ι) v = 1 := by simp [sgn, pos, Finset.filter_singleton]
    rw [h3, h4, one_smul, ← frac_zero x {v} 0, frac_eq_iff]
    simp
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, hm, fun v => (h2 m hm v).mp (by rw [h]; rfl)⟩
  · rintro ⟨m, hm, h⟩
    funext τ
    rcases eq_or_ne τ.card 1 with hτ | hτ
    · obtain ⟨v, rfl⟩ := card_eq_one.mp hτ
      exact (h2 m hm v).mpr (h v)
    · rw [cechDiff_apply]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [hf _ (by have := card_erase_add_one hv; omega), map_zero, smul_zero]

end TopComb.FaceRingLocalCohomology
