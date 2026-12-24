module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Ranks and Euler characteristics of the pages of a spectral sequence

Let `R` be a Noetherian ring for which ranks are additive in short exact sequences, for example a
division ring or `ℤ`, and `rk` the rank of a finitely generated module.

For a bigraded module `X` let `TopComb.SpectralSequence.diagonalRank X d` be the sum of the ranks of
the `X^{p,q}` with `p + q = d`, and `TopComb.SpectralSequence.bigradedEulerChar X` the sum of all
`(-1)^{p+q} rk X^{p,q}`.

Let `(E_r)` be a cohomological spectral sequence with `E_r^{p,q} = 0` for `p < a` and for `p > b`
that converges to the graded module `H` (`TopComb.SpectralSequence.Convergence`): for
`r > b - a` the entries `E_r^{p,q}` are the graded pieces of a finite filtration of `H^{p+q}`. If
the entries of a page `E_n` are finitely generated, then there are numbers `e_d ≥ 0` with

`∑_{p+q=d} rk E_n^{p,q} = rk H^d + e_d + e_{d-1}`

for all `d` (`TopComb.SpectralSequence.Convergence.exists_diagonalRank_eq`). This gives the
inequalities

* `rk H^d ≤ ∑_{p+q=d} rk E_n^{p,q}` (`TopComb.SpectralSequence.Convergence.finrank_le`),
* `rk H^d - rk H^{d-1} - rk H^{d+1} ≥ ∑_{p+q=d} rk E_n^{p,q} - ∑_{p+q=d-1} rk E_n^{p,q} -
  ∑_{p+q=d+1} rk E_n^{p,q}` (`TopComb.SpectralSequence.Convergence.le_finrank_sub`),

and the equality of the Euler characteristics of `E_n` and `H`
(`TopComb.SpectralSequence.Convergence.bigradedEulerChar_eq`). Moreover `H^d = 0` if `E_n^{p,q} = 0`
for all `p + q = d` (`TopComb.SpectralSequence.Convergence.subsingleton`); this holds over every
ring.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module

universe v

namespace TopComb

namespace SpectralSequence

variable {R : Type*} [Ring R]

/-! ### Subquotients -/

/-- The homology of a complex of modules in degree `i` vanishes if the complex vanishes there. -/
theorem subsingleton_homology {κ : Type*} {c : ComplexShape κ}
    (A : HomologicalComplex (ModuleCat.{v} R) c) (i : κ) [Subsingleton (A.X i)] :
    Subsingleton (A.homology i) := by
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨x, rfl⟩ := A.moduleCatHomologyClass_surjective rfl
    (LinearMap.ker (A.d i (c.next i)).hom).subtype (fun z ↦ z.2) (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) ξ
  rw [Subsingleton.elim x 0, map_zero]

section Ranks

variable [IsNoetherianRing R]

instance finite_homology {κ : Type*} {c : ComplexShape κ}
    (A : HomologicalComplex (ModuleCat.{v} R) c) (i : κ) [Module.Finite R (A.X i)] :
    Module.Finite R (A.homology i) :=
  Module.Finite.of_surjective _ (A.moduleCatHomologyClass_surjective rfl
    (LinearMap.ker (A.d i (c.next i)).hom).subtype (fun z ↦ z.2) fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)

variable [HasRankNullity.{v} R]

theorem finrank_range_add_finrank_ker {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Finite R M] (f : M →ₗ[R] N) :
    finrank R (LinearMap.range f) + finrank R (LinearMap.ker f) = finrank R M := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- The rank of a term of a complex is the rank of its homology and the ranks of the images of the
two differentials. -/
theorem finrank_X_eq {κ : Type*} {c : ComplexShape κ}
    (A : HomologicalComplex (ModuleCat.{v} R) c) {i j k : κ} (hij : c.prev j = i)
    (hjk : c.next j = k) [Module.Finite R (A.X j)] :
    finrank R (A.X j) = finrank R (A.homology j) + finrank R (LinearMap.range (A.d j k).hom) +
      finrank R (LinearMap.range (A.d i j).hom) := by
  have h₁ := finrank_range_add_finrank_ker (A.d j k).hom
  let π := A.moduleCatHomologyClass hjk (LinearMap.ker (A.d j k).hom).subtype fun z ↦ z.2
  have hπ : Function.Surjective π :=
    A.moduleCatHomologyClass_surjective hjk _ _ fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  have h₂ := finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top] at h₂
  have hle : LinearMap.range (A.d i j).hom ≤ LinearMap.ker (A.d j k).hom := by
    rintro _ ⟨y, rfl⟩
    exact HomologicalComplex.d_comp_d_apply A i j k y
  have h₃ : LinearMap.ker π = (LinearMap.range (A.d i j).hom).submoduleOf
      (LinearMap.ker (A.d j k).hom) := by
    ext z
    exact A.moduleCatHomologyClass_eq_zero_iff hjk _ _ hij z
  rw [h₃, (Submodule.submoduleOfEquivOfLe hle).finrank_eq] at h₂
  lia

end Ranks

/-! ### Diagonal sums of ranks -/

/-- The sum of the ranks of the entries `X^{p,q}` with `p + q = d`. (The value is zero if
infinitely many ranks are not zero.) -/
def diagonalRank (X : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)) (d : ℤ) : ℕ :=
  ∑ᶠ p : ℤ, finrank R (X (p, d - p))

theorem diagonalRank_congr {X Y : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)}
    (h : ∀ i, finrank R (X i) = finrank R (Y i)) (d : ℤ) : diagonalRank X d = diagonalRank Y d :=
  finsum_congr fun _ ↦ h _

section Additive

variable [Nontrivial R]

theorem support_finrank_subset {X : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)} {a b : ℤ}
    (h : ∀ p q, p < a ∨ b < p → Subsingleton (X (p, q))) (d : ℤ) :
    (Function.support fun p : ℤ ↦ finrank R (X (p, d - p))) ⊆ Finset.Icc a b := by
  refine Function.support_subset_iff'.2 fun p hp ↦ ?_
  have := h p (d - p) (by
    rw [Finset.coe_Icc, Set.mem_Icc] at hp
    lia)
  exact finrank_zero_of_subsingleton

/-- For entries in the strip `a ≤ p ≤ b` the sum of the ranks over the diagonal `p + q = d` is a
sum over the integers `p` of the interval `[a, b]`. -/
theorem diagonalRank_eq_sum {X : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)} {a b : ℤ}
    (h : ∀ p q, p < a ∨ b < p → Subsingleton (X (p, q))) (d : ℤ) :
    diagonalRank X d = ∑ p ∈ Finset.Icc a b, finrank R (X (p, d - p)) :=
  finsum_eq_sum_of_support_subset _ (support_finrank_subset h d)

variable [IsNoetherianRing R] [HasRankNullity.{v} R]

/-- **One page.** Let `A` be a bigraded complex with entries in the strip `a ≤ p ≤ b` and a
differential of bidegree `(u, v)`, `u + v = 1`. There are numbers `e_d` such that the sum of the
ranks of the entries of `A` over the diagonal `d` is the corresponding sum for the homology of `A`,
plus `e_d + e_{d-1}`. -/
theorem exists_diagonalRank_eq_homology {a b u v : ℤ} (huv : u + v = 1)
    (A : HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' (⟨u, v⟩ : ℤ × ℤ)))
    (h : ∀ p q, p < a ∨ b < p → Subsingleton (A.X (p, q))) (hf : ∀ i, Module.Finite R (A.X i)) :
    ∃ e : ℤ → ℕ, ∀ d, diagonalRank A.X d =
      diagonalRank (fun i ↦ A.homology i) d + e d + e (d - 1) := by
  let ρ (d p : ℤ) : ℕ := finrank R (LinearMap.range (A.d (p, d - p) (p + u, d + 1 - (p + u))).hom)
  have hρ (d p : ℤ) (hp : p < a ∨ b < p) : ρ d p = 0 := by
    have := h p (d - p) hp
    have : Subsingleton (LinearMap.range (A.d (p, d - p) (p + u, d + 1 - (p + u))).hom) :=
      LinearMap.surjective_rangeRestrict _ |>.subsingleton
    exact finrank_zero_of_subsingleton
  have hs (g : ℤ → ℕ) (hg : ∀ p, p < a ∨ b < p → g p = 0) : (Function.support g).Finite :=
    (Finset.Icc a b).finite_toSet.subset (Function.support_subset_iff'.2 fun p hp ↦ hg p (by
      rw [Finset.coe_Icc, Set.mem_Icc] at hp
      lia))
  have hs₁ (d : ℤ) := hs (ρ d) (hρ d)
  have hs₂ (d : ℤ) : (Function.support fun p ↦ finrank R (A.homology (p, d - p))).Finite :=
    hs _ fun p hp ↦ by
      have := h p (d - p) hp
      have := subsingleton_homology A (p, d - p)
      exact finrank_zero_of_subsingleton
  have hs₃ (d : ℤ) : (Function.support fun p ↦ ρ (d - 1) (p - u)).Finite :=
    (hs₁ (d - 1)).preimage (f := fun p : ℤ ↦ p - u) (sub_left_injective.injOn)
  refine ⟨fun d ↦ ∑ᶠ p, ρ d p, fun d ↦ ?_⟩
  have e₁ : ∑ᶠ p, ρ (d - 1) p = ∑ᶠ p, ρ (d - 1) (p - u) :=
    (finsum_comp_equiv (Equiv.subRight u)).symm
  change _ = _ + _ + ∑ᶠ p, ρ (d - 1) p
  rw [e₁, diagonalRank, diagonalRank, ← finsum_add_distrib (hs₂ d) (hs₁ d),
    ← finsum_add_distrib (((hs₂ d).union (hs₁ d)).subset (Function.support_add _ _)) (hs₃ d)]
  refine finsum_congr fun p ↦ ?_
  have hprev : (ComplexShape.up' (⟨u, v⟩ : ℤ × ℤ)).prev (p, d - p) =
      (p - u, d - 1 - (p - u)) :=
    ComplexShape.prev_eq' _ (Prod.ext (sub_add_cancel p u) (by
      change d - 1 - (p - u) + v = d - p
      lia))
  have hnext : (ComplexShape.up' (⟨u, v⟩ : ℤ × ℤ)).next (p, d - p) =
      (p + u, d + 1 - (p + u)) :=
    ComplexShape.next_eq' _ (Prod.ext rfl (by
      change d - p + v = d + 1 - (p + u)
      lia))
  have key := finrank_X_eq A hprev hnext
  have key₂ : ∀ m m', m = p → m' = d - p →
      finrank R (LinearMap.range (A.d (p - u, d - 1 - (p - u)) (m, m')).hom) =
        finrank R (LinearMap.range (A.d (p - u, d - 1 - (p - u)) (p, d - p)).hom) := by
    rintro _ _ rfl rfl
    rfl
  rw [key]
  congr 1
  exact (key₂ _ _ (sub_add_cancel p u) (by lia)).symm

/-! ### Spectral sequences -/

section Pages

variable {r₀ : ℤ} (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀)

omit [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{v} R] in
/-- If `E_n^{p,q} = 0`, then `E_r^{p,q} = 0` for all `r ≥ n`. -/
theorem subsingleton_page_of_le (i : ℤ × ℤ) (n : ℤ) (hn : r₀ ≤ n)
    (h : Subsingleton ((E.page n hn).X i)) (r : ℤ) (hr : n ≤ r) :
    Subsingleton ((E.page r (hn.trans hr)).X i) := by
  induction r, hr using Int.leInduction with
  | base => exact h
  | succ r hr ih =>
    have := ih
    have := subsingleton_homology (E.page r (hn.trans hr)) i
    exact (E.iso r (r + 1) i rfl (hn.trans hr)).toLinearEquiv.symm.injective.subsingleton

omit [Nontrivial R] [HasRankNullity.{v} R] in
/-- If `E_n^{p,q}` is finitely generated, then so is `E_r^{p,q}` for all `r ≥ n`. -/
theorem finite_page_of_le (i : ℤ × ℤ) (n : ℤ) (hn : r₀ ≤ n)
    (h : Module.Finite R ((E.page n hn).X i)) (r : ℤ) (hr : n ≤ r) :
    Module.Finite R ((E.page r (hn.trans hr)).X i) := by
  induction r, hr using Int.leInduction with
  | base => exact h
  | succ r hr ih =>
    have := ih
    have := finite_homology (E.page r (hn.trans hr)) i
    exact Module.Finite.equiv (E.iso r (r + 1) i rfl (hn.trans hr)).toLinearEquiv

omit [Nontrivial R] in
/-- The ranks of the entries do not increase from one page to the next:
`rk E_r^{p,q} ≤ rk E_n^{p,q}` for `r ≥ n`. -/
theorem finrank_page_le (i : ℤ × ℤ) (n : ℤ) (hn : r₀ ≤ n)
    (h : Module.Finite R ((E.page n hn).X i)) (r : ℤ) (hr : n ≤ r) :
    finrank R ((E.page r (hn.trans hr)).X i) ≤ finrank R ((E.page n hn).X i) := by
  induction r, hr using Int.leInduction with
  | base => exact le_rfl
  | succ r hr ih =>
    have := finite_page_of_le E i n hn h r hr
    rw [← (E.iso r (r + 1) i rfl (hn.trans hr)).toLinearEquiv.finrank_eq]
    have := finrank_X_eq (E.page r (hn.trans hr)) (j := i) rfl rfl
    lia

/-- **Two pages.** For `n ≤ r` there are numbers `e_d` such that
`∑_{p+q=d} rk E_n^{p,q} = ∑_{p+q=d} rk E_r^{p,q} + e_d + e_{d-1}` for all `d`. -/
theorem exists_diagonalRank_page_eq {a b : ℤ} (n : ℤ) (hn : r₀ ≤ n)
    (h : ∀ p q, p < a ∨ b < p → Subsingleton ((E.page n hn).X (p, q)))
    (hf : ∀ i, Module.Finite R ((E.page n hn).X i)) (r : ℤ) (hr : n ≤ r) :
    ∃ e : ℤ → ℕ, ∀ d, diagonalRank (E.page n hn).X d =
      diagonalRank (E.page r (hn.trans hr)).X d + e d + e (d - 1) := by
  induction r, hr using Int.leInduction with
  | base => exact ⟨0, fun _ ↦ rfl⟩
  | succ r hr ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := exists_diagonalRank_eq_homology (a := a) (b := b) (add_sub_cancel r 1)
      (E.page r (hn.trans hr)) (fun p q hp ↦ subsingleton_page_of_le E _ n hn (h p q hp) r hr)
        fun i ↦ finite_page_of_le E i n hn (hf i) r hr
    refine ⟨e + e', fun d ↦ ?_⟩
    have := diagonalRank_congr (fun i ↦
      (E.iso r (r + 1) i rfl (hn.trans hr)).toLinearEquiv.finrank_eq) d
    rw [he, he', this, Pi.add_apply, Pi.add_apply]
    ring

end Pages

/-! ### Convergence -/

omit [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{v} R] in
/-- **Convergence of a spectral sequence.** The data consist of a decreasing filtration
`Hᵈ = F^a Hᵈ ⊇ F^{a+1} Hᵈ ⊇ ⋯ ⊇ F^{b+1} Hᵈ = 0` for each `d`, and isomorphisms
`E_r^{p,q} ≅ F^p H^{p+q}/F^{p+1} H^{p+q}` for `r > b - a`; moreover all entries `E_r^{p,q}` with
`p < a` or `p > b` vanish. The spectral sequence of a finite filtration of a cochain complex is an
example (`TopComb.CochainFiltration.IsFiniteBetween.convergence`). -/
structure Convergence {r₀ : ℤ} (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀)
    (H : ℤ → Type v) [∀ d, AddCommGroup (H d)] [∀ d, Module R (H d)] (a b : ℤ) where
  /-- The submodules `F^p Hᵈ`. -/
  fil : ℤ → ∀ d, Submodule R (H d)
  anti : ∀ {p q : ℤ}, p ≤ q → ∀ d, fil q d ≤ fil p d
  eq_top : ∀ d, fil a d = ⊤
  eq_bot : ∀ d, fil (b + 1) d = ⊥
  subsingleton_page : ∀ (r : ℤ) (hr : r₀ ≤ r) (p q : ℤ), p < a ∨ b < p →
    Subsingleton ((E.page r hr).X (p, q))
  /-- The isomorphisms `E_r^{p,q} ≅ F^p H^{p+q}/F^{p+1} H^{p+q}`. -/
  graded : ∀ (r : ℤ) (hr : r₀ ≤ r), b - a < r → ∀ (p q d : ℤ), p + q = d →
    ((E.page r hr).X (p, q) ≃ₗ[R] (fil p d ⧸ (fil (p + 1) d).submoduleOf (fil p d)))

namespace Convergence

variable {r₀ : ℤ} {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀} {H : ℤ → Type v}
  [∀ d, AddCommGroup (H d)] [∀ d, Module R (H d)] {a b : ℤ} (C : Convergence E H a b)

section Any

omit [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{v} R]

theorem fil_natCast_eq_bot (d : ℤ) : C.fil (a + ((b + 1 - a).toNat : ℤ)) d = ⊥ :=
  le_bot_iff.1 (C.eq_bot d ▸ C.anti (by lia) d)

include C in
/-- **Vanishing.** If the entries `E_n^{p,q}`, `p + q = d`, of some page vanish, then `Hᵈ = 0`. -/
theorem subsingleton (n : ℤ) (hn : r₀ ≤ n) (d : ℤ)
    (h : ∀ p q, p + q = d → Subsingleton ((E.page n hn).X (p, q))) : Subsingleton (H d) := by
  obtain ⟨r, hr, hr'⟩ : ∃ r, n ≤ r ∧ b - a < r := ⟨max n (b - a + 1), le_max_left _ _, by lia⟩
  have key (k : ℕ) : C.fil (a + k) d = ⊤ := by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero, C.eq_top d]
    | succ k ih =>
      have := subsingleton_page_of_le E _ n hn (h (a + k) (d - (a + k)) (by lia)) r hr
      have h' := (C.graded r (hn.trans hr) hr' (a + k) (d - (a + k)) d
        (by lia)).symm.injective.subsingleton
      rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf,
        Submodule.comap_subtype_eq_top, ih, top_le_iff] at h'
      rw [Nat.cast_succ, ← add_assoc]
      exact h'
  have h₁ := (key _).symm.trans (C.fil_natCast_eq_bot d)
  exact (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top h₁.symm)

include C in
/-- **One nonzero entry on a diagonal.** If all entries `E_r^{p',q'}`, `p' + q' = d`, `p' ≠ p`, of a
page with `r > b - a` vanish, then `Hᵈ ≅ E_r^{p,d-p}`. -/
theorem nonempty_equiv_of_subsingleton (r : ℤ) (hr : r₀ ≤ r) (hr' : b - a < r) (p q d : ℤ)
    (hd : p + q = d)
    (h : ∀ p' q', p' + q' = d → p' ≠ p → Subsingleton ((E.page r hr).X (p', q'))) :
    Nonempty (H d ≃ₗ[R] (E.page r hr).X (p, q)) := by
  have step (j : ℤ) (hj : j ≠ p) : C.fil j d ≤ C.fil (j + 1) d := by
    have := h j (d - j) (by lia) hj
    have := (C.graded r hr hr' j (d - j) d (by lia)).symm.injective.subsingleton
    rwa [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf,
      Submodule.comap_subtype_eq_top] at this
  have top (k : ℕ) : a + k ≤ p → C.fil (a + k) d = ⊤ := by
    induction k with
    | zero => intro _; rw [Nat.cast_zero, add_zero, C.eq_top d]
    | succ k ih =>
      intro hk
      rw [Nat.cast_succ, ← add_assoc]
      exact top_le_iff.1 (ih (by lia) ▸ step (a + k) (by lia))
  have bot (k : ℕ) : p < b + 1 - k → C.fil (b + 1 - k) d = ⊥ := by
    induction k with
    | zero => intro _; rw [Nat.cast_zero, sub_zero, C.eq_bot d]
    | succ k ih =>
      intro hk
      refine le_bot_iff.1 (ih (by lia) ▸ (step _ (by lia)).trans (C.anti (by push_cast; lia) d))
  have h₁ : C.fil p d = ⊤ := by
    rcases le_or_gt p a with hp | hp
    · exact top_le_iff.1 (C.eq_top d ▸ C.anti hp d)
    · have := top (p - a).toNat (by lia)
      rwa [show a + ((p - a).toNat : ℤ) = p by lia] at this
  have h₂ : C.fil (p + 1) d = ⊥ := by
    rcases le_or_gt (b + 1) (p + 1) with hp | hp
    · exact le_bot_iff.1 (C.eq_bot d ▸ C.anti hp d)
    · have := bot (b - p).toNat (by lia)
      rwa [show b + 1 - ((b - p).toNat : ℤ) = p + 1 by lia] at this
  have h₃ : (C.fil (p + 1) d).submoduleOf (C.fil p d) = ⊥ := by
    rw [h₂]
    exact Submodule.ker_subtype _
  exact ⟨((C.graded r hr hr' p q d hd) ≪≫ₗ Submodule.quotEquivOfEqBot _ h₃ ≪≫ₗ
    LinearEquiv.ofTop _ h₁).symm⟩

end Any

variable (n : ℤ) (hn : r₀ ≤ n) (hf : ∀ i, Module.Finite R ((E.page n hn).X i))

include C hf

omit [Nontrivial R] in
theorem finite_and_finrank_fil (r : ℤ) (hr : n ≤ r) (hr' : b - a < r) (d : ℤ) (k : ℕ) :
    ∀ j : ℤ, C.fil (j + k) d = ⊥ → Module.Finite R (C.fil j d) ∧
      finrank R (C.fil j d) = ∑ i ∈ Finset.range k,
        finrank R ((E.page r (hn.trans hr)).X (j + i, d - (j + i))) := by
  induction k with
  | zero =>
    intro j hj
    rw [Nat.cast_zero, add_zero] at hj
    rw [hj]
    exact ⟨inferInstance, by simp⟩
  | succ k ih =>
    intro j hj
    obtain ⟨h₁, h₂⟩ := ih (j + 1) (by rwa [add_right_comm, add_assoc, ← Nat.cast_succ])
    have hle : C.fil (j + 1) d ≤ C.fil j d := C.anti (by lia) d
    let e := C.graded r (hn.trans hr) hr' j (d - j) d (by lia)
    have := finite_page_of_le E (j, d - j) n hn (hf _) r hr
    have : Module.Finite R (C.fil j d ⧸ (C.fil (j + 1) d).submoduleOf (C.fil j d)) :=
      Module.Finite.equiv e
    have : Module.Finite R ((C.fil (j + 1) d).submoduleOf (C.fil j d)) :=
      Module.Finite.equiv (Submodule.submoduleOfEquivOfLe hle).symm
    refine ⟨Module.Finite.of_submodule_quotient ((C.fil (j + 1) d).submoduleOf (C.fil j d)), ?_⟩
    have : Module.Finite R (C.fil j d) :=
      Module.Finite.of_submodule_quotient ((C.fil (j + 1) d).submoduleOf (C.fil j d))
    rw [← Submodule.finrank_quotient_add_finrank ((C.fil (j + 1) d).submoduleOf (C.fil j d)),
      ← e.finrank_eq, (Submodule.submoduleOfEquivOfLe hle).finrank_eq, h₂, Finset.sum_range_succ',
      add_comm, Nat.cast_zero, add_zero]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [add_right_comm, add_assoc, ← Nat.cast_succ]

omit [Nontrivial R] in
/-- If the entries of some page are finitely generated, then so are the modules `Hᵈ`. -/
theorem finite (d : ℤ) : Module.Finite R (H d) := by
  obtain ⟨r, hr, hr'⟩ : ∃ r, n ≤ r ∧ b - a < r := ⟨max n (b - a + 1), le_max_left _ _, by lia⟩
  have h := (C.finite_and_finrank_fil n hn hf r hr hr' d (b + 1 - a).toNat a
    (C.fil_natCast_eq_bot d)).1
  rw [C.eq_top d] at h
  exact Module.Finite.equiv Submodule.topEquiv

/-- The limit page: `rk Hᵈ = ∑_{p+q=d} rk E_r^{p,q}` for `r > b - a`. -/
theorem finrank_eq_diagonalRank (r : ℤ) (hr : n ≤ r) (hr' : b - a < r) (d : ℤ) :
    finrank R (H d) = diagonalRank (E.page r (hn.trans hr)).X d := by
  have h := (C.finite_and_finrank_fil n hn hf r hr hr' d (b + 1 - a).toNat a
    (C.fil_natCast_eq_bot d)).2
  rw [C.eq_top d, finrank_top] at h
  rw [h, diagonalRank_eq_sum (C.subsingleton_page r _)]
  refine Finset.sum_bij (fun i _ ↦ a + (i : ℤ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by lia)
    (fun p hp ↦ ?_) fun i _ ↦ rfl
  · rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    lia
  · rw [Finset.mem_Icc] at hp
    exact ⟨(p - a).toNat, by rw [Finset.mem_range]; lia, by lia⟩

/-- **The ranks of a page and of the limit.** If the entries of the page `E_n` are finitely
generated, then there are numbers `e_d` with
`∑_{p+q=d} rk E_n^{p,q} = rk Hᵈ + e_d + e_{d-1}` for all `d`. -/
theorem exists_diagonalRank_eq :
    ∃ e : ℤ → ℕ, ∀ d, diagonalRank (E.page n hn).X d = finrank R (H d) + e d + e (d - 1) := by
  obtain ⟨r, hr, hr'⟩ : ∃ r, n ≤ r ∧ b - a < r := ⟨max n (b - a + 1), le_max_left _ _, by lia⟩
  obtain ⟨e, he⟩ := exists_diagonalRank_page_eq E n hn (C.subsingleton_page n hn) hf r hr
  exact ⟨e, fun d ↦ by rw [he, C.finrank_eq_diagonalRank n hn hf r hr hr']⟩

/-- `rk Hᵈ ≤ ∑_{p+q=d} rk E_n^{p,q}`. -/
theorem finrank_le (d : ℤ) : finrank R (H d) ≤ diagonalRank (E.page n hn).X d := by
  obtain ⟨e, he⟩ := C.exists_diagonalRank_eq n hn hf
  rw [he]
  lia

/-- `rk Hᵈ - rk Hᵈ⁻¹ - rk Hᵈ⁺¹` is at least the corresponding expression for the sums of the ranks
of the entries of the page `E_n` over the diagonals `d`, `d - 1` and `d + 1`. -/
theorem le_finrank_sub (d : ℤ) :
    (diagonalRank (E.page n hn).X d : ℤ) - diagonalRank (E.page n hn).X (d - 1) -
        diagonalRank (E.page n hn).X (d + 1) ≤
      (finrank R (H d) : ℤ) - finrank R (H (d - 1)) - finrank R (H (d + 1)) := by
  obtain ⟨e, he⟩ := C.exists_diagonalRank_eq n hn hf
  rw [he, he, he, add_sub_cancel_right]
  push_cast
  lia

end Convergence

end Additive

/-! ### Euler characteristics -/

/-- **The Euler characteristic of a bigraded module**: the sum of all `(-1)^{p+q} rk X^{p,q}`. (The
value is zero if infinitely many ranks are not zero.) -/
def bigradedEulerChar (X : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)) : ℤ :=
  ∑ᶠ i : ℤ × ℤ, ((i.1 + i.2).negOnePow : ℤ) * finrank R (X i)

/-- The signs `(-1)^{p+q}` for a differential of bidegree `(a, b)` with `a + b = 1`. -/
@[implicit_reducible]
def eulerCharSigns {a b : ℤ} (hab : a + b = 1) :
    (ComplexShape.up' (⟨a, b⟩ : ℤ × ℤ)).EulerCharSigns where
  χ i := (i.1 + i.2).negOnePow
  χ_next := by
    rintro i _ rfl
    change (i.1 + a + (i.2 + b)).negOnePow = _
    rw [show i.1 + a + (i.2 + b) = i.1 + i.2 + 1 by lia, Int.negOnePow_succ]

/-- `TopComb.SpectralSequence.bigradedEulerChar` is the Euler characteristic of Mathlib for the
signs `(-1)^{p+q}`. -/
theorem eulerChar_eq_bigradedEulerChar {a b : ℤ} (hab : a + b = 1)
    (X : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)) :
    letI := eulerCharSigns hab
    GradedObject.eulerChar (ComplexShape.up' (⟨a, b⟩ : ℤ × ℤ)) X = bigradedEulerChar X := rfl

section

variable {X : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)} (h : (GradedObject.finrankSupport X).Finite)

include h

theorem finite_support_diagonal (d : ℤ) :
    (Function.support fun p : ℤ ↦ finrank R (X (p, d - p))).Finite :=
  h.preimage (f := fun p : ℤ ↦ (p, d - p)) fun _ _ _ _ e ↦ congrArg Prod.fst e

theorem finite_support_diagonalRank : (Function.support (diagonalRank X)).Finite := by
  refine (h.image fun i ↦ i.1 + i.2).subset fun d hd ↦ ?_
  have h₀ : ¬∀ p : ℤ, finrank R (X (p, d - p)) = 0 := fun h₀ ↦
    hd ((finsum_congr h₀).trans finsum_zero)
  obtain ⟨p, hp⟩ := not_forall.1 h₀
  exact ⟨(p, d - p), hp, add_sub_cancel p d⟩

/-- The Euler characteristic of a bigraded module is the alternating sum of the sums of the ranks
over the diagonals. -/
theorem bigradedEulerChar_eq_finsum_diagonalRank :
    bigradedEulerChar X = ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * diagonalRank X d := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun i ↦ (i.2, i.1 - i.2)
      invFun := fun i ↦ (i.1 + i.2, i.1)
      left_inv := fun i ↦ Prod.ext (add_sub_cancel _ _) rfl
      right_inv := fun i ↦ Prod.ext rfl (add_sub_cancel_left _ _) }
  rw [bigradedEulerChar, ← finsum_comp_equiv σ, finsum_curry]
  · refine finsum_congr fun d ↦ ?_
    have := ((AddMonoidHom.mulLeft (d.negOnePow : ℤ)).comp (Nat.castAddMonoidHom ℤ)).map_finsum
      (finite_support_diagonal h d)
    refine Eq.trans (finsum_congr fun p ↦ ?_) this.symm
    change ((p + (d - p)).negOnePow : ℤ) * _ = _
    rw [add_sub_cancel]
    rfl
  · refine (h.preimage σ.injective.injOn).subset fun i hi h₀ ↦ hi ?_
    change _ * ((finrank R (X (σ i)) : ℕ) : ℤ) = 0
    rw [show finrank R (X (σ i)) = 0 from h₀, Nat.cast_zero, mul_zero]

end

/-- Numbers that differ by `e_d + e_{d-1}` have the same alternating sum. -/
theorem finsum_negOnePow_eq {a b e : ℤ → ℕ} (ha : (Function.support a).Finite)
    (h : ∀ d, a d = b d + e d + e (d - 1)) :
    ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * a d = ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * b d := by
  have hs (g : ℤ → ℕ) (hg : ∀ d, g d ≤ a d) :
      (Function.support fun d : ℤ ↦ (d.negOnePow : ℤ) * g d).Finite :=
    ha.subset fun d hd h₀ ↦ hd (by
      have h₀' : a d = 0 := h₀
      change _ * ((g d : ℕ) : ℤ) = 0
      rw [show g d = 0 by have := hg d; lia, Nat.cast_zero, mul_zero])
  have hb := hs b fun d ↦ by rw [h]; lia
  have he := hs e fun d ↦ by rw [h]; lia
  have he' := hs (fun d ↦ e (d - 1)) fun d ↦ by rw [h]; lia
  have h₁ : ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * (e (d - 1) : ℕ) =
      -∑ᶠ d : ℤ, (d.negOnePow : ℤ) * e d := by
    rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)), ← finsum_neg_distrib]
    refine finsum_congr fun d ↦ ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, Int.negOnePow_succ, Units.val_neg, neg_mul]
  have h₂ : ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * a d = ∑ᶠ d : ℤ, ((d.negOnePow : ℤ) * b d +
      (d.negOnePow : ℤ) * e d + (d.negOnePow : ℤ) * (e (d - 1) : ℕ)) :=
    finsum_congr fun d ↦ by rw [h]; push_cast; ring
  rw [h₂, finsum_add_distrib ((hb.union he).subset (Function.support_add _ _)) he',
    finsum_add_distrib hb he, h₁, add_neg_cancel_right]

namespace Convergence

variable [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{v} R] {r₀ : ℤ}
  {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀} {H : ℤ → Type v}
  [∀ d, AddCommGroup (H d)] [∀ d, Module R (H d)] {a b : ℤ} (C : Convergence E H a b)

include C in
/-- **The Euler characteristic of a page.** If the entries of the page `E_n` are finitely generated
and only finitely many of them have positive rank, then the sum of all `(-1)^{p+q} rk E_n^{p,q}` is
the Euler characteristic `∑ (-1)ᵈ rk Hᵈ`. -/
theorem bigradedEulerChar_eq (n : ℤ) (hn : r₀ ≤ n) (hf : ∀ i, Module.Finite R ((E.page n hn).X i))
    (hs : (GradedObject.finrankSupport (E.page n hn).X).Finite) :
    bigradedEulerChar (E.page n hn).X = ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * finrank R (H d) := by
  obtain ⟨e, he⟩ := C.exists_diagonalRank_eq n hn hf
  rw [bigradedEulerChar_eq_finsum_diagonalRank hs,
    finsum_negOnePow_eq (finite_support_diagonalRank hs) he]

end Convergence

end SpectralSequence

end TopComb
