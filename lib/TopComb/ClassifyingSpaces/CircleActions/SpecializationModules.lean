module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Tactic.Abel

/-!
# Localization and specialization of modules over a ring with a distinguished element

Let `S` be a commutative ring and `c ∈ S`. A homomorphism of `S`-modules is an isomorphism after
inverting `c`, in a uniform way, if one power of `c` annihilates its kernel and its cokernel. We
prove a five lemma for such homomorphisms between exact triangles, and we compute the specialization
at `c = 1` of modules that are isomorphic to a module of polynomials in `c`. This is the algebra of
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(4.15), for pairs of spaces.

* `TopComb.PowerLocalIso`: a power of `c` annihilates the kernel and the cokernel;
* `TopComb.ExactTriangle`, `TopComb.ExactTriangle.powerLocalIso`, `TopComb.ExactTriangle.bijective`:
  exact triangles of modules and the five lemma;
* `TopComb.powerSum`: the homomorphism `(m_k)_k ↦ ∑_k c^k π(m_k)`;
* `TopComb.specialize`, `TopComb.specialize_eq_zero_iff`, `TopComb.specialize_natural`: the
  specialization at `c = 1` when `powerSum` is bijective;
* `TopComb.specialize_of_powerLocalIso`: specialization after localization.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {S : Type*} [CommRing S]

section Local

variable {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- A homomorphism of `S`-modules is an isomorphism after inverting `c` in a uniform way: `c ^ r`
annihilates its kernel and its cokernel. -/
def PowerLocalIsoAt (c : S) (r : ℕ) (f : M →ₗ[S] N) : Prop :=
  (∀ x, f x = 0 → c ^ r • x = 0) ∧ ∀ y, ∃ x, f x = c ^ r • y

/-- A homomorphism of `S`-modules such that some power of `c` annihilates its kernel and its
cokernel. -/
def PowerLocalIso (c : S) (f : M →ₗ[S] N) : Prop := ∃ r, PowerLocalIsoAt c r f

/-- The exponent can be enlarged. -/
theorem PowerLocalIsoAt.mono {c : S} {r s : ℕ} {f : M →ₗ[S] N} (h : PowerLocalIsoAt c r f)
    (hrs : r ≤ s) : PowerLocalIsoAt c s f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hrs
  refine ⟨fun x hx ↦ by rw [pow_add, mul_smul, h.1 x hx, smul_zero], fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.2 y
  exact ⟨c ^ k • x, by rw [map_smul, hx, smul_smul, pow_add]⟩

/-- Composition with an isomorphism preserves isomorphisms after inverting `c`. -/
theorem PowerLocalIso.comp_bijective {P : Type*} [AddCommGroup P] [Module S P] {c : S}
    {f : M →ₗ[S] N} (h : PowerLocalIso c f) {e : N →ₗ[S] P} (he : Function.Bijective e) :
    PowerLocalIso c (e ∘ₗ f) := by
  obtain ⟨r, h₁, h₂⟩ := h
  refine ⟨r, fun x hx ↦ h₁ x (he.1 (hx.trans (map_zero e).symm)), fun y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := he.2 y
  obtain ⟨x, hx⟩ := h₂ y
  exact ⟨x, by rw [LinearMap.comp_apply, hx, map_smul]⟩

/-- For the exponent zero the condition says that the homomorphism is bijective. -/
theorem powerLocalIsoAt_zero_iff {c : S} {f : M →ₗ[S] N} :
    PowerLocalIsoAt c 0 f ↔ Function.Bijective f := by
  simp only [PowerLocalIsoAt, pow_zero, one_smul]
  exact and_congr (injective_iff_map_eq_zero f).symm Iff.rfl

end Local

/-- Applying exact maps to the entries of finitely supported sequences is exact. -/
theorem exact_mapRange {U V W : Type*} [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
    [AddCommGroup W] [Module S W] {f : U →ₗ[S] V} {g : V →ₗ[S] W} (hfg : Function.Exact f g) :
    Function.Exact (Finsupp.mapRange.linearMap (α := ℕ) f)
      (Finsupp.mapRange.linearMap (α := ℕ) g) := by
  intro y
  constructor
  · intro hy
    have hy' (k : ℕ) : ∃ x, f x = y k := (hfg _).1 (DFunLike.congr_fun hy k)
    choose x hx using hy'
    refine ⟨∑ k ∈ y.support, Finsupp.single k (x k), ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Finsupp.sum_single y)
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hx]
  · rintro ⟨x, rfl⟩
    ext k
    exact hfg.apply_apply_eq_zero (x k)

/-- **An exact triangle of modules** `R → H → A → R → H`, as given by the total cohomology of a pair
of spaces. -/
structure ExactTriangle (S R H A : Type*) [CommRing S] [AddCommGroup R] [Module S R]
    [AddCommGroup H] [Module S H] [AddCommGroup A] [Module S A] where
  /-- The first map `R → H`. -/
  j : R →ₗ[S] H
  /-- The second map `H → A`. -/
  i : H →ₗ[S] A
  /-- The connecting map `A → R`. -/
  d : A →ₗ[S] R
  /-- Exactness at `H`. -/
  exact_ji : Function.Exact j i
  /-- Exactness at `A`. -/
  exact_id : Function.Exact i d
  /-- Exactness at `R`. -/
  exact_dj : Function.Exact d j

namespace ExactTriangle

variable {R H A R' H' A' : Type*} [AddCommGroup R] [Module S R] [AddCommGroup H] [Module S H]
  [AddCommGroup A] [Module S A] [AddCommGroup R'] [Module S R'] [AddCommGroup H'] [Module S H']
  [AddCommGroup A'] [Module S A'] (T : ExactTriangle S R H A) (T' : ExactTriangle S R' H' A')
  {ρ : R →ₗ[S] R'} {h : H →ₗ[S] H'} {a : A →ₗ[S] A'}

/-- **The localized five lemma** with exponents. -/
theorem powerLocalIsoAt (hj : ∀ x, T'.j (ρ x) = h (T.j x)) (hi : ∀ x, T'.i (h x) = a (T.i x))
    (hd : ∀ x, T'.d (a x) = ρ (T.d x)) {c : S} {r : ℕ} (hh : PowerLocalIsoAt c r h)
    (ha : PowerLocalIsoAt c r a) : PowerLocalIsoAt c (r + r + r) ρ := by
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have h₁ : c ^ r • T.j x = 0 := hh.1 _ (by rw [← hj, hx, map_zero])
    obtain ⟨y, hy⟩ := (T.exact_dj (c ^ r • x)).1 (by rw [map_smul, h₁])
    obtain ⟨z, hz⟩ := (T'.exact_id (a y)).1 (by rw [hd, hy, map_smul, hx, smul_zero])
    obtain ⟨z', hz'⟩ := hh.2 z
    have h₂ : c ^ r • (c ^ r • y - T.i z') = 0 := ha.1 _ (by
      rw [map_sub, ← hi, hz', map_smul, map_smul, hz, sub_self])
    rw [smul_sub, sub_eq_zero] at h₂
    have h₃ := congrArg T.d h₂
    rw [map_smul, map_smul, hy, map_smul, (T.exact_id _).2 ⟨z', rfl⟩, smul_zero] at h₃
    rwa [smul_smul, smul_smul, ← pow_add, ← pow_add] at h₃
  · obtain ⟨x, hx⟩ := hh.2 (T'.j y)
    have h₁ : c ^ r • T.i x = 0 := ha.1 _ (by
      rw [← hi, hx, map_smul, (T'.exact_ji _).2 ⟨y, rfl⟩, smul_zero])
    obtain ⟨w, hw⟩ := (T.exact_ji (c ^ r • x)).1 (by rw [map_smul, h₁])
    obtain ⟨v, hv⟩ := (T'.exact_dj (ρ w - c ^ (r + r) • y)).1 (by
      rw [map_sub, hj, hw, map_smul, hx, map_smul, smul_smul, pow_add, sub_self])
    obtain ⟨v', hv'⟩ := ha.2 v
    refine ⟨c ^ r • w - T.d v', ?_⟩
    rw [map_sub, ← hd, hv', map_smul, map_smul, hv, smul_sub, sub_sub_cancel, smul_smul, ← pow_add,
      ← add_assoc]

/-- **The localized five lemma.** If the maps on `H` and on `A` of a morphism of exact triangles are
isomorphisms after inverting `c`, then so is the map on `R`. -/
theorem powerLocalIso (hj : ∀ x, T'.j (ρ x) = h (T.j x)) (hi : ∀ x, T'.i (h x) = a (T.i x))
    (hd : ∀ x, T'.d (a x) = ρ (T.d x)) {c : S} (hh : PowerLocalIso c h) (ha : PowerLocalIso c a) :
    PowerLocalIso c ρ := by
  obtain ⟨r, hr⟩ := hh
  obtain ⟨s, hs⟩ := ha
  exact ⟨_, powerLocalIsoAt T T' hj hi hd (hr.mono (le_max_left r s)) (hs.mono (le_max_right r s))⟩

/-- **The five lemma** for exact triangles. -/
theorem bijective (hj : ∀ x, T'.j (ρ x) = h (T.j x)) (hi : ∀ x, T'.i (h x) = a (T.i x))
    (hd : ∀ x, T'.d (a x) = ρ (T.d x)) (hh : Function.Bijective h) (ha : Function.Bijective a) :
    Function.Bijective ρ :=
  powerLocalIsoAt_zero_iff.1 (powerLocalIsoAt T T' hj hi hd (c := (1 : S))
    (powerLocalIsoAt_zero_iff.2 hh) (powerLocalIsoAt_zero_iff.2 ha))

/-- An exact triangle of modules of finitely supported sequences. -/
def finsupp : ExactTriangle S (ℕ →₀ R) (ℕ →₀ H) (ℕ →₀ A) where
  j := Finsupp.mapRange.linearMap T.j
  i := Finsupp.mapRange.linearMap T.i
  d := Finsupp.mapRange.linearMap T.d
  exact_ji := exact_mapRange T.exact_ji
  exact_id := exact_mapRange T.exact_id
  exact_dj := exact_mapRange T.exact_dj

end ExactTriangle

/-! ### Specialization -/

section Specialize

variable {K : Type*} [CommRing K] {R N : Type*} [AddCommGroup R] [Module K R] [AddCommGroup N]
  [Module K N] [Module S N] [SMulCommClass S K N]

/-- The homomorphism `(m_k)_k ↦ ∑_k c^k π(m_k)`. -/
def powerSum (c : S) (π : R →ₗ[K] N) : (ℕ →₀ R) →ₗ[K] N :=
  Finsupp.lsum K fun k ↦
    { toFun := fun m ↦ c ^ k • π m
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_smul' := fun a x ↦ by rw [map_smul, smul_comm, RingHom.id_apply] }

/-- The value of `powerSum` on a sequence with one entry. -/
@[simp] theorem powerSum_single (c : S) (π : R →ₗ[K] N) (k : ℕ) (m : R) :
    powerSum c π (Finsupp.single k m) = c ^ k • π m :=
  Finsupp.lsum_single _ _ _ _

/-- The homomorphisms `powerSum` are natural. -/
theorem powerSum_mapRange {R' N' : Type*} [AddCommGroup R'] [Module K R'] [AddCommGroup N']
    [Module K N'] [Module S N'] [SMulCommClass S K N'] {c : S} {π : R →ₗ[K] N} {π' : R' →ₗ[K] N'}
    (g : N →+ N') (g₀ : R →ₗ[K] R') (hg : ∀ n, g (c • n) = c • g n)
    (h : ∀ m, g (π m) = π' (g₀ m)) (x : ℕ →₀ R) :
    powerSum c π' (Finsupp.mapRange.linearMap g₀ x) = g (powerSum c π x) := by
  have hg' (k : ℕ) (n : N) : g (c ^ k • n) = c ^ k • g n := by
    induction k with
    | zero => rw [pow_zero, one_smul, one_smul]
    | succ k ih => rw [pow_succ', mul_smul, hg, ih, mul_smul]
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single k m =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, powerSum_single,
      powerSum_single, hg', h]

variable {c : S} {π : R →ₗ[K] N} (hπ : Function.Bijective (powerSum c π))

/-- **Specialization at** `c = 1`: the homomorphism `∑_k c^k π(m_k) ↦ ∑_k m_k`, when every element
has a unique expansion of this form. -/
def specialize : N →ₗ[K] R :=
  (Finsupp.lsum K fun _ ↦ LinearMap.id) ∘ₗ (LinearEquiv.ofBijective _ hπ).symm.toLinearMap

/-- The specialization of `c^k π(m)` is `m`. -/
theorem specialize_smul_apply (k : ℕ) (m : R) : specialize hπ (c ^ k • π m) = m := by
  rw [← powerSum_single]
  refine (congrArg (Finsupp.lsum K fun _ ↦ LinearMap.id)
    ((LinearEquiv.ofBijective _ hπ).symm_apply_apply (Finsupp.single k m))).trans ?_
  exact Finsupp.lsum_single _ _ _ _

/-- The specialization of `π(m)` is `m`. -/
@[simp] theorem specialize_apply (m : R) : specialize hπ (π m) = m := by
  have := specialize_smul_apply hπ 0 m
  rwa [pow_zero, one_smul] at this

include hπ in
/-- Induction over the elements `c^k π(m)`. -/
theorem powerSum_induction {p : N → Prop} (hadd : ∀ x y, p x → p y → p (x + y)) (h0 : p 0)
    (h : ∀ k m, p (c ^ k • π m)) (n : N) : p n := by
  obtain ⟨f, rfl⟩ := hπ.2 n
  induction f using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single k m => rw [powerSum_single]; exact h k m

/-- The specialization is invariant under multiplication by `c`. -/
@[simp] theorem specialize_smul (n : N) : specialize hπ (c • n) = specialize hπ n := by
  refine powerSum_induction (p := fun n ↦ specialize hπ (c • n) = specialize hπ n) hπ
    (fun x y hx hy ↦ ?_) ?_ (fun k m ↦ ?_) n
  · rw [smul_add, map_add, map_add, hx, hy]
  · rw [smul_zero]
  · rw [smul_smul, ← pow_succ', specialize_smul_apply, specialize_smul_apply]

/-- Every element is `π` of its specialization up to a multiple of `c - 1`. -/
theorem exists_eq_add_specialize (n : N) : ∃ m, n = π (specialize hπ n) + (c - 1) • m := by
  refine powerSum_induction (p := fun n ↦ ∃ m, n = π (specialize hπ n) + (c - 1) • m) hπ
    (fun x y hx hy ↦ ?_) ⟨0, ?_⟩ (fun k m ↦ ?_) n
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, map_add, smul_add, add_add_add_comm, ← ha, ← hb]
  · rw [map_zero, map_zero, smul_zero, add_zero]
  · refine ⟨(∑ i ∈ Finset.range k, c ^ i) • π m, ?_⟩
    rw [specialize_smul_apply, smul_smul, mul_geom_sum, sub_smul, one_smul, add_sub_cancel]

/-- **The kernel of the specialization** consists of the multiples of `c - 1`. -/
theorem specialize_eq_zero_iff (n : N) : specialize hπ n = 0 ↔ ∃ m, n = (c - 1) • m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_eq_add_specialize hπ n
    exact ⟨m, by rwa [h, map_zero, zero_add] at hm⟩
  · rintro ⟨m, rfl⟩
    rw [sub_smul, one_smul, map_sub, specialize_smul, sub_self]

/-- **Naturality of the specialization.** -/
theorem specialize_natural {R' N' : Type*} [AddCommGroup R'] [Module K R'] [AddCommGroup N']
    [Module K N'] [Module S N'] [SMulCommClass S K N'] {π' : R' →ₗ[K] N'}
    (hπ' : Function.Bijective (powerSum c π')) (g : N →+ N') (g₀ : R →+ R')
    (hg : ∀ n, g (c • n) = c • g n) (h : ∀ m, g (π m) = π' (g₀ m)) (n : N) :
    specialize hπ' (g n) = g₀ (specialize hπ n) := by
  obtain ⟨m, hm⟩ := exists_eq_add_specialize hπ n
  have h₁ : g n = π' (g₀ (specialize hπ n)) + (c - 1) • g m := by
    conv_lhs => rw [hm]
    rw [map_add, h, sub_smul, sub_smul, map_sub, hg, one_smul, one_smul]
  rw [h₁, map_add, specialize_apply, (specialize_eq_zero_iff hπ' _).2 ⟨_, rfl⟩, add_zero]

/-- **Specialization after localization.** If `i : M → N` is an isomorphism after inverting `c`,
then `i` followed by the specialization at `c = 1` is surjective, and its kernel is `(c - 1) M`. -/
theorem specialize_of_powerLocalIso {M : Type*} [AddCommGroup M] [Module S M] {i : M →ₗ[S] N}
    (hi : PowerLocalIso c i) : (Function.Surjective fun x ↦ specialize hπ (i x)) ∧
      ∀ x, specialize hπ (i x) = 0 ↔ ∃ z, x = (c - 1) • z := by
  obtain ⟨r, hker, hcoker⟩ := hi
  refine ⟨fun m ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hcoker (π m)
    exact ⟨x, by dsimp only; rw [hx, specialize_smul_apply]⟩
  · obtain ⟨m, hm⟩ := (specialize_eq_zero_iff hπ _).1 hx
    obtain ⟨q, hq⟩ := hcoker m
    have h₀ : c ^ r • (c ^ r • x - (c - 1) • q) = 0 := hker _ (by
      rw [map_sub, map_smul, map_smul, hm, hq, smul_comm, sub_self])
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add, smul_comm] at h₀
    refine ⟨c ^ r • q - (∑ j ∈ Finset.range (r + r), c ^ j) • x, ?_⟩
    rw [smul_sub, ← h₀, smul_smul, mul_geom_sum, sub_smul, one_smul, sub_sub_cancel]
  · rintro ⟨z, rfl⟩
    exact (specialize_eq_zero_iff hπ _).2 ⟨i z, map_smul _ _ _⟩

end Specialize

end TopComb
