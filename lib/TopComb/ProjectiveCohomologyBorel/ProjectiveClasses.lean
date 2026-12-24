module

public import TopComb.BorelGeneralGroups.TrivialActions

/-!
# Spaces with the cohomology of a complex projective space

Let `k` be a commutative ring. A class `u ∈ H²(X; k)` is a *projective class of height `n`*
(`TopComb.IsProjectiveClass n u`) if `1, u, …, uⁿ` is a basis of the `k`-module `H*(X; k)`. Then
`H*(X; k) = k[u]/(uⁿ⁺¹)`, the cohomology ring of `ℂPⁿ`.

Let `G` be a topological group, `X` a `G`-space, `X_G = EG ×_G X` and `y ∈ H²(X_G; k)` a class whose
restriction to the fibre `X` is a projective class of height `n`. Then `1, y, …, yⁿ` is a basis of
`H*(X_G; k)` as a module over `H*(BG; k)` (`TopComb.JoinBorel.exists_basis_powers`).

* `TopComb.cohomologyPower`: the powers of a homogeneous class;
* `TopComb.exists_degreeBasis`: a basis of a graded module that consists of homogeneous elements
  gives bases of the homogeneous parts;
* `TopComb.IsProjectiveClass.of_span_eq_top`: if `X` has a projective class of height `n`, every
  generator of the module `H²(X; k)` is one.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopCat Module
open scoped DirectSum TensorProduct

namespace TopComb

/-! ### Homogeneous bases -/

/-- A basis of `⨁ M n` whose elements `b i` are homogeneous of degree `d i` gives bases of the
modules `M q`: the elements `b i` with `d i = q`. -/
theorem exists_degreeBasis {k ι : Type*} [CommRing k] {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]
    [∀ n, Module k (M n)] (b : Basis ι k (⨁ n, M n)) (d : ι → ℕ)
    (h : ∀ i, ∃ v : M (d i), b i = DirectSum.lof k ℕ M (d i) v) (q : ℕ) :
    ∃ β : Basis {i // d i = q} k (M q), ∀ i, DirectSum.lof k ℕ M q (β i) = b i := by
  choose v hv using h
  let w (i : {i // d i = q}) : M q := i.2 ▸ v i.1
  have hw (i : {i // d i = q}) : DirectSum.lof k ℕ M q (w i) = b i := by
    obtain ⟨i, rfl⟩ := i
    exact (hv i).symm
  have hli : LinearIndependent k w := by
    refine LinearIndependent.of_comp (DirectSum.lof k ℕ M q) ?_
    have h₁ : (DirectSum.lof k ℕ M q) ∘ w = b ∘ Subtype.val := funext hw
    rw [h₁]
    exact b.linearIndependent.comp _ Subtype.val_injective
  have hsp : ⊤ ≤ Submodule.span k (Set.range w) := by
    intro x _
    have h₂ (y : ⨁ n, M n) : DirectSum.component k ℕ M q y ∈ Submodule.span k (Set.range w) := by
      have hy : y ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        by_cases hi : d i = q
        · refine Submodule.subset_span ⟨⟨i, hi⟩, ?_⟩
          rw [← hw ⟨i, hi⟩, DirectSum.component.lof_self]
        · rw [hv, DirectSum.component.of, dite_eq_right hi]
          exact zero_mem _
    have h₃ := h₂ (DirectSum.lof k ℕ M q x)
    rwa [DirectSum.component.lof_self] at h₃
  exact ⟨Basis.mk hli hsp, fun i ↦ by rw [Basis.mk_apply, hw]⟩

/-! ### Powers of homogeneous classes -/

universe w

variable {K : Type w} [CommRing K] {X Y : TopCat.{w}}

/-- The power `uⁱ ∈ H^{p i}(X; K)` of a class `u ∈ Hᵖ(X; K)`. -/
def cohomologyPower {p : ℕ} (u : CohomologyGroup K X p) : (i : ℕ) → CohomologyGroup K X (p * i)
  | 0 => cohomologyOne
  | i + 1 => cohomologyCup (Nat.mul_succ p i).symm (cohomologyPower u i) u

/-- The power of a class is its power in the cohomology ring. -/
theorem cohomologyOf_power {p : ℕ} (u : CohomologyGroup K X p) (i : ℕ) :
    cohomologyOf (p * i) (cohomologyPower u i) = cohomologyOf p u ^ i := by
  induction i with
  | zero => rw [pow_zero, ← cohomologyOf_one]; rfl
  | succ i ih => rw [pow_succ, ← ih, cohomologyOf_mul (Nat.mul_succ p i).symm]; rfl

/-- Pullbacks preserve powers. -/
theorem cohomologyMap_power (f : X ⟶ Y) {p : ℕ} (u : CohomologyGroup K Y p) (i : ℕ) :
    cohomologyMap f (p * i) (cohomologyPower u i) = cohomologyPower (cohomologyMap f p u) i := by
  induction i with
  | zero => exact cohomologyMap_one f
  | succ i ih =>
    refine (cohomologyMap_cup f _ _ _).trans ?_
    rw [ih]
    rfl

/-! ### Projective classes -/

/-- A class `u ∈ H²(X; K)` is a **projective class of height `n`** if `1, u, …, uⁿ` is a basis of
the `K`-module `H*(X; K)`: the space `X` has the cohomology of `ℂPⁿ`, with the generator `u`. -/
def IsProjectiveClass (n : ℕ) (u : CohomologyGroup K X 2) : Prop :=
  ∃ b : Basis (Fin (n + 1)) K (CohomologyRing K X), ∀ i, b i = cohomologyOf 2 u ^ (i : ℕ)

namespace IsProjectiveClass

variable {n : ℕ} {u : CohomologyGroup K X 2} (hu : IsProjectiveClass n u)
include hu

/-- The powers `uⁱ` with `2 i = q`, `i ≤ n`, are a basis of `H^q(X; K)`. -/
theorem exists_basis (q : ℕ) : ∃ β : Basis {i : Fin (n + 1) // 2 * (i : ℕ) = q} K
    (CohomologyGroup K X q), ∀ i, cohomologyOf q (β i) = cohomologyOf 2 u ^ (i.1 : ℕ) := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨β, hβ⟩ := exists_degreeBasis b (fun i ↦ 2 * (i : ℕ))
    (fun i ↦ ⟨cohomologyPower u i, by rw [hb]; exact (cohomologyOf_power u i).symm⟩) q
  exact ⟨β, fun i ↦ (hβ i).trans (hb i)⟩

theorem free (q : ℕ) : Module.Free K (CohomologyGroup K X q) :=
  Module.Free.of_basis (hu.exists_basis q).choose

theorem finite (q : ℕ) : Module.Finite K (CohomologyGroup K X q) :=
  Module.Finite.of_basis (hu.exists_basis q).choose

/-- `H^q(X; K) = 0` if `q` is odd or `q > 2 n`. -/
theorem subsingleton {q : ℕ} (hq : ∀ i ≤ n, 2 * i ≠ q) : Subsingleton (CohomologyGroup K X q) := by
  have : IsEmpty {i : Fin (n + 1) // 2 * (i : ℕ) = q} :=
    ⟨fun i ↦ hq i.1 (Nat.le_of_lt_succ i.1.2) i.2⟩
  exact (hu.exists_basis q).choose.repr.toEquiv.subsingleton

/-- `uⁿ⁺¹ = 0`. -/
theorem pow_eq_zero : cohomologyOf 2 u ^ (n + 1) = 0 := by
  have := hu.subsingleton (q := 2 * (n + 1)) fun i hi ↦ by omega
  rw [← cohomologyOf_power, Subsingleton.elim (cohomologyPower u (n + 1)) 0, map_zero]

/-- Every class of degree `2 i`, `i ≤ n`, is a multiple `r uⁱ` with a unique `r`. -/
theorem bijective_smul_power {i : ℕ} (hi : i ≤ n) :
    Function.Bijective fun r : K ↦ r • cohomologyPower u i := by
  obtain ⟨β, hβ⟩ := hu.exists_basis (2 * i)
  let i₀ : {j : Fin (n + 1) // 2 * (j : ℕ) = 2 * i} := ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  have : Unique {j : Fin (n + 1) // 2 * (j : ℕ) = 2 * i} :=
    ⟨⟨i₀⟩, fun j ↦ Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos j.2))⟩
  have h₁ : β i₀ = cohomologyPower u i := DirectSum.of_injective _
    ((hβ i₀).trans (cohomologyOf_power u i).symm)
  have h₂ (r : K) : β.repr.symm (Finsupp.single i₀ r) = r • cohomologyPower u i := by
    rw [Basis.repr_symm_single, h₁]
  constructor
  · intro r s h
    exact Finsupp.single_injective i₀ (β.repr.symm.injective ((h₂ r).trans (h.trans (h₂ s).symm)))
  · intro v
    refine ⟨β.repr v i₀, ?_⟩
    refine (h₂ _).symm.trans ((LinearEquiv.symm_apply_eq _).2 (Finsupp.ext fun j ↦ ?_))
    rw [Subsingleton.elim j i₀, Finsupp.single_eq_same]

/-- If `X` has a projective class of height `n`, then every generator `v` of the `K`-module
`H²(X; K)` is a projective class of height `n`. -/
theorem of_span_eq_top {v : CohomologyGroup K X 2} (hv : Submodule.span K {v} = ⊤) :
    IsProjectiveClass n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨b, hb⟩ := hu
    refine ⟨b, fun i ↦ (hb i).trans ?_⟩
    have hi : (i : ℕ) = 0 := by omega
    rw [hi, pow_zero, pow_zero]
  have hbij := hu.bijective_smul_power (i := 1) hn
  have h₁ : cohomologyPower u 1 = u := cohomologyCup_one_left _ u
  rw [h₁] at hbij
  obtain ⟨r, hr⟩ := hbij.2 v
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hv.ge (Submodule.mem_top (x := u)))
  have hsr : s * r = 1 := hbij.1 (by
    change (s * r) • u = (1 : K) • u
    rw [mul_smul, one_smul]
    exact (congrArg (s • ·) hr).trans hs)
  have hr' : IsUnit r := .of_mul_eq_one_right s hsr
  obtain ⟨b, hb⟩ := hu
  refine ⟨b.unitsSMul fun i ↦ hr'.unit ^ (i : ℕ), fun i ↦ ?_⟩
  rw [Basis.unitsSMul_apply, hb, ← hr]
  change _ = cohomologyOf 2 (r • u) ^ (i : ℕ)
  rw [map_smul, smul_pow]
  rfl

end IsProjectiveClass

/-! ### The basis of the equivariant cohomology -/

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type} [CommRing k]

variable (G X k) in
/-- The ring `H*(X_G; k)` as a module over `H*(BG; k)` through the projection `p : X_G → BG`:
`a · w = p^* a ⌣ w`. -/
abbrev ringModule : Module (CohomologyRing k (of (MilnorJoin.Base G)))
    (CohomologyRing k (of (Space G X))) :=
  Module.compHom _ (cohomologyRingMap (K := k) (projHom G X)).toRingHom

/-- **The basis `1, y, …, yⁿ`.** Let `y ∈ H²(X_G; k)` restrict to a projective class of height `n`
on the fibre `X`. Then `1, y, …, yⁿ` is a basis of `H*(X_G; k)` over `H*(BG; k)`. -/
theorem exists_basis_powers {n : ℕ} {e : MilnorJoin G} {y : CohomologyGroup k (of (Space G X)) 2}
    (hy : IsProjectiveClass n (cohomologyMap (fiberIncl G X e) 2 y)) :
    letI := ringModule G X k
    ∃ b : Basis (Fin (n + 1)) (CohomologyRing k (of (MilnorJoin.Base G)))
        (CohomologyRing k (of (Space G X))), ∀ i, b i = cohomologyOf 2 y ^ (i : ℕ) := by
  let _ := ringModule G X k
  choose β hβ using hy.exists_basis
  let c (q : ℕ) (i : {i : Fin (n + 1) // 2 * (i : ℕ) = q}) :
    CohomologyGroup k (of (Space G X)) q := i.2 ▸ cohomologyPower y i.1
  have hc (q : ℕ) i : cohomologyOf q (c q i) = cohomologyOf 2 y ^ (i.1 : ℕ) := by
    obtain ⟨i, rfl⟩ := i
    exact cohomologyOf_power y i
  let t (q : ℕ) : CohomologyGroup k (of X) q →ₗ[k] CohomologyGroup k (of (Space G X)) q :=
    (β q).constr k (c q)
  have ht₀ (q : ℕ) i : t q (β q i) = c q i := (β q).constr_basis k (c q) i
  have ht (q : ℕ) v : cohomologyMap (fiberIncl G X e) q (t q v) = v := by
    refine LinearMap.congr_fun ((β q).ext (f₁ := cohomologyMap (fiberIncl G X e) q ∘ₗ t q)
      (f₂ := LinearMap.id) fun i ↦ DirectSum.of_injective q ?_) v
    change cohomologyOf q (cohomologyMap (fiberIncl G X e) q (t q (β q i))) = cohomologyOf q (β q i)
    rw [ht₀, ← cohomologyRingMap_of, hc, map_pow, cohomologyRingMap_of, hβ]
  obtain ⟨φ, hφ, hφ'⟩ := exists_absoluteExtensionEquiv t ht hy.free hy.finite
  obtain ⟨b, hb⟩ := hy
  let φ' : (CohomologyRing k (of (MilnorJoin.Base G)) ⊗[k] CohomologyRing k (of X))
      ≃ₗ[CohomologyRing k (of (MilnorJoin.Base G))] CohomologyRing k (of (Space G X)) :=
    { φ with map_smul' := hφ' }
  refine ⟨(b.baseChange _).map φ', fun i ↦ ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply]
  let i' : {j : Fin (n + 1) // 2 * (j : ℕ) = 2 * (i : ℕ)} := ⟨i, rfl⟩
  have h₁ : b i = cohomologyOf (2 * (i : ℕ)) (β _ i') := (hb i).trans (hβ _ i').symm
  change φ (1 ⊗ₜ b i) = _
  rw [h₁, hφ, map_one, one_mul, ht₀]
  exact hc _ i'

end JoinBorel

end TopComb
