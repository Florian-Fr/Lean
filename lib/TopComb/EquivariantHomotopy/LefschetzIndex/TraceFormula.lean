module

public import TopComb.EquivariantHomotopy.LefschetzIndex.CrossExchange
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# A trace formula for classes of `(E, E ∖ X) × X`

Let `X` be a subset of a real normed space `E`, and `c ∈ Hₙ((E, E ∖ X) × X; k)`. Two operations are
defined on `c`: the image under `D (u, x) = u - x` in `Hₙ(E, E ∖ 0; k)`, and the endomorphisms
`y ↦ ψ_*(c × y) / o` of `H_s(X; k)`, where `ψ ((u, x'), x) = (u - x, x')` and `o` is a generator of
`Hₙ(E, E ∖ 0; k)`.

* `TopComb.PairHomology.map_diff_eq_sum_trace`: the first is `∑ₛ (-1)ˢ` times the trace of the
  second, if `Hₘ(E, E ∖ 0; k) = 0` for `m ≠ n`; the formula is twisted by a self-map of `X`;
* `TopComb.PairHomology.subsingleton_of_slant_eq`: if the second is the identity for some `c`, then
  `H_s(X; k) = 0` for `s > n`.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.PairHomology

variable (k : Type) [Field k] {E : Type} [NormedAddCommGroup E] (X : Set E)

/-- The map `(u, x) ↦ u - x`. -/
def diff : C(E × X, E) := ⟨fun p ↦ p.1 - p.2, by fun_prop⟩

theorem diff_mem : ∀ p ∈ (Prod.fst ⁻¹' Xᶜ : Set (E × X)), diff X p ∈ ({0}ᶜ : Set E) := by
  rintro ⟨u, x⟩ hu h
  exact hu (sub_eq_zero.1 h ▸ x.2)

/-- The map `((u, x'), x) ↦ (u - x, x')`. -/
def slantMap : C((E × X) × X, E × X) := ⟨fun p ↦ (p.1.1 - p.2, p.1.2), by fun_prop⟩

theorem slantMap_mem : ∀ p ∈ (Prod.fst ⁻¹' (Prod.fst ⁻¹' Xᶜ) : Set ((E × X) × X)),
    slantMap X p ∈ (Prod.fst ⁻¹' ({0}ᶜ : Set E) : Set (E × X)) := by
  rintro ⟨⟨u, x'⟩, x⟩ hu h
  exact hu (sub_eq_zero.1 h ▸ x.2)

variable {X}

section

variable [NormedSpace ℝ E]

/-- The slant map on a triple cross product. -/
theorem map_slantMap_cross (hX : Xᶜ.Nonempty) {p q r pq pr n : ℕ} (hpq : p + q = pq)
    (hpr : p + r = pr) (hn : pq + r = n) (hn' : pr + q = n) (a : Rel k E Xᶜ p) (b : Abs k X q)
    (y : Abs k X r) :
    map k (slantMap X) (slantMap_mem X) n
        (cross k (Prod.fst ⁻¹' Xᶜ) X hn (cross k Xᶜ X hpq a b) y) =
      ((-1 : ℤ) ^ (q * r)) • cross k ({0}ᶜ : Set E) X hn'
        (map k (diff X) (diff_mem X) pr (cross k Xᶜ X hpr a y)) b := by
  have h1 := cross_exchange k hX hpq hpr hn hn' a b y
  have h2 := map_cross k hn' (diff X) (diff_mem X) (ContinuousMap.id X) (cross k Xᶜ X hpr a y) b
  rw [ContinuousMap.singularHomologyMap_id] at h2
  rw [← h2, ← map_zsmul, ← h1, map_map]
  rfl

end

variable {n : ℕ} {o : Rel k E ({0}ᶜ : Set E) n}

/-- A left inverse of `b ↦ o × b`. -/
theorem exists_divide (ho : o ≠ 0) (s : ℕ) :
    ∃ θ : Rel k (E × X) (Prod.fst ⁻¹' ({0}ᶜ : Set E)) (n + s) →ₗ[k] Abs k X s,
      ∀ b, θ (cross k ({0}ᶜ : Set E) X rfl o b) = b := by
  obtain ⟨θ, hθ⟩ := LinearMap.exists_leftInverse_of_injective
    (cross k ({0}ᶜ : Set E) X (q := s) rfl o) (LinearMap.ker_eq_bot.2 (injective_cross k rfl ho))
  exact ⟨θ, fun b ↦ LinearMap.congr_fun hθ b⟩

/-- Division by `o`. -/
def divide (ho : o ≠ 0) (s : ℕ) :
    Rel k (E × X) (Prod.fst ⁻¹' ({0}ᶜ : Set E)) (n + s) →ₗ[k] Abs k X s :=
  (exists_divide k ho s).choose

theorem divide_cross (ho : o ≠ 0) (s : ℕ) (b : Abs k X s) :
    divide k ho s (cross k ({0}ᶜ : Set E) X rfl o b) = b :=
  (exists_divide k ho s).choose_spec b

/-- The endomorphism `y ↦ ψ_*(c × y) / o` of `H_s(X; k)` given by a class `c` of
`Hₙ((E, E ∖ X) × X; k)`. -/
def slant (ho : o ≠ 0) (s : ℕ) :
    Rel k (E × X) (Prod.fst ⁻¹' Xᶜ) n →ₗ[k] Abs k X s →ₗ[k] Abs k X s :=
  (cross k (Prod.fst ⁻¹' Xᶜ) X rfl).compr₂
    (divide k ho s ∘ₗ map k (slantMap X) (slantMap_mem X) (n + s))

theorem slant_apply (ho : o ≠ 0) (s : ℕ) (c : Rel k (E × X) (Prod.fst ⁻¹' Xᶜ) n)
    (y : Abs k X s) :
    slant k ho s c y = divide k ho s (map k (slantMap X) (slantMap_mem X) (n + s)
      (cross k (Prod.fst ⁻¹' Xᶜ) X rfl c y)) :=
  rfl

variable [NormedSpace ℝ E]

/-- The slant endomorphism of a cross product `a × b` vanishes on `H_s` for `s ≠ |b|`. -/
theorem slant_cross_of_ne (hX : Xᶜ.Nonempty) (ho : o ≠ 0)
    (hz : ∀ m, m ≠ n → Subsingleton (Rel k E ({0}ᶜ : Set E) m)) {p q s : ℕ} (hpq : p + q = n)
    (hs : s ≠ q) (a : Rel k E Xᶜ p) (b : Abs k X q) :
    slant k ho s (cross k Xᶜ X hpq a b) = 0 := by
  ext y
  have := hz (p + s) (by omega)
  rw [slant_apply, map_slantMap_cross k hX hpq rfl rfl (by omega),
    Subsingleton.elim (map k (diff X) (diff_mem X) (p + s) _) 0]
  simp

/-- The slant endomorphism of a cross product `a × b` on `H_s` for `s = |b|`. -/
theorem slant_cross_self (hX : Xᶜ.Nonempty) (ho : o ≠ 0) {p q : ℕ} (hpq : p + q = n)
    (a : Rel k E Xᶜ p) (b : Abs k X q) (κ : Abs k X q →ₗ[k] k)
    (hκ : ∀ y, map k (diff X) (diff_mem X) n (cross k Xᶜ X hpq a y) = κ y • o) :
    slant k ho q (cross k Xᶜ X hpq a b) = ((-1 : ℤ) ^ q) • κ.smulRight b := by
  ext y
  rw [slant_apply, map_slantMap_cross k hX hpq hpq rfl rfl, hκ, map_zsmul, map_smul,
    LinearMap.smul_apply, map_smul, divide_cross]
  have h : (-1 : ℤ) ^ (q * q) = (-1) ^ q := by
    rcases Nat.even_or_odd q with h | h
    · rw [h.neg_one_pow, (h.mul_right q).neg_one_pow]
    · rw [h.neg_one_pow, (h.mul h).neg_one_pow]
  rw [h]
  rfl

/-- **The trace formula**: for a self-map `φ` of `X` and a class `c` of `Hₙ((E, E ∖ X) × X; k)`, the
image of `(1 × φ)_* c` under `(u, x) ↦ u - x` is `∑ₛ (-1)ˢ tr(φ_* ∘ slant c)` times the generator
`o` of `Hₙ(E, E ∖ 0; k)`. -/
theorem map_diff_eq_sum_trace (hX : Xᶜ.Nonempty) (ho : o ≠ 0)
    (hspan : ∀ z : Rel k E ({0}ᶜ : Set E) n, ∃ t : k, z = t • o)
    (hz : ∀ m, m ≠ n → Subsingleton (Rel k E ({0}ᶜ : Set E) m))
    [∀ s, Module.Finite k (Abs k X s)] (φ : C(X, X))
    (c : Rel k (E × X) (Prod.fst ⁻¹' Xᶜ) n) :
    map k (diff X) (diff_mem X) n
        (map k ((ContinuousMap.id E).prodMap φ) (prodMap_mem _ (fun _ h ↦ h) φ) n c) =
      (∑ s ∈ Finset.range (n + 1), (-1 : k) ^ s *
        LinearMap.trace k _ (ContinuousMap.singularHomologyMap k s φ ∘ₗ slant k ho s c)) • o := by
  let L : Rel k (E × X) (Prod.fst ⁻¹' Xᶜ) n →ₗ[k] Rel k E ({0}ᶜ : Set E) n :=
    map k (diff X) (diff_mem X) n ∘ₗ
      map k ((ContinuousMap.id E).prodMap φ) (prodMap_mem _ (fun _ h ↦ h) φ) n
  let R : Rel k (E × X) (Prod.fst ⁻¹' Xᶜ) n →ₗ[k] Rel k E ({0}ᶜ : Set E) n :=
    (∑ s ∈ Finset.range (n + 1), (-1 : k) ^ s • (LinearMap.trace k (Abs k X s) ∘ₗ
      LinearMap.llcomp k _ _ _ (ContinuousMap.singularHomologyMap k s φ) ∘ₗ
        slant k ho s)).smulRight o
  have hR (c) : R c = (∑ s ∈ Finset.range (n + 1), (-1 : k) ^ s *
      LinearMap.trace k _ (ContinuousMap.singularHomologyMap k s φ ∘ₗ slant k ho s c)) • o := by
    simp only [R, LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  suffices h : L = R from (LinearMap.congr_fun h c).trans (hR c)
  refine LinearMap.ext_on (span_cross k Xᶜ X n) ?_
  rintro _ ⟨p, q, hpq, a, b, rfl⟩
  -- the functional `y ↦ D_*(a × y) / o`
  obtain ⟨f, hf⟩ : ∃ f : Rel k E ({0}ᶜ : Set E) n →ₗ[k] k, ∀ z, z = f z • o := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k ho
    refine ⟨f, fun z ↦ ?_⟩
    obtain ⟨t, rfl⟩ := hspan z
    simp [hf]
  let κ : Abs k X q →ₗ[k] k := f ∘ₗ map k (diff X) (diff_mem X) n ∘ₗ cross k Xᶜ X hpq a
  have hκ (y) : map k (diff X) (diff_mem X) n (cross k Xᶜ X hpq a y) = κ y • o := hf _
  rw [hR, Finset.sum_eq_single q]
  · have h1 := (map_cross k hpq (ContinuousMap.id E) (A' := Xᶜ) (fun _ h ↦ h) φ a b).trans
      (congrArg (fun a' ↦ cross k Xᶜ X hpq a' (ContinuousMap.singularHomologyMap k q φ b))
        (map_id k (fun _ ↦ rfl) (fun _ h ↦ h) a))
    rw [slant_cross_self k hX ho hpq a b κ hκ]
    refine (congrArg _ h1).trans ((hκ _).trans ?_)
    congr 1
    rw [← Int.cast_smul_eq_zsmul k, LinearMap.comp_smul, map_smul]
    have h2 : ContinuousMap.singularHomologyMap k q φ ∘ₗ κ.smulRight b =
        κ.smulRight (ContinuousMap.singularHomologyMap k q φ b) := by
      ext y
      simp
    rw [h2, LinearMap.trace_smulRight, smul_eq_mul, ← mul_assoc]
    push_cast
    rw [← mul_pow]
    simp
  · intro s _ hs
    rw [slant_cross_of_ne k hX ho hz hpq hs]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- If the slant endomorphism of some class is the identity on `H_s(X; k)`, `s > n`, then
`H_s(X; k) = 0`. -/
theorem subsingleton_of_slant_eq (hX : Xᶜ.Nonempty) (ho : o ≠ 0)
    (hz : ∀ m, m ≠ n → Subsingleton (Rel k E ({0}ᶜ : Set E) m)) {s : ℕ} (hs : n < s)
    (c : Rel k (E × X) (Prod.fst ⁻¹' Xᶜ) n) (hc : slant k ho s c = LinearMap.id) :
    Subsingleton (Abs k X s) := by
  have h : slant k ho s (X := X) = 0 := by
    refine LinearMap.ext_on (span_cross k Xᶜ X n) ?_
    rintro _ ⟨p, q, hpq, a, b, rfl⟩
    exact slant_cross_of_ne k hX ho hz hpq (by omega) a b
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  have h1 := LinearMap.congr_fun hc y
  rw [h] at h1
  exact h1.symm

end TopComb.PairHomology
