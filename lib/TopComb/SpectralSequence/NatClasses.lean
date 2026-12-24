module

public import TopComb.SpectralSequence.Embedding

/-!
# Elements of the pages for cochain complexes with degrees in `ℕ`

Let `L` be a cochain complex of modules with degrees in `ℕ` and let `F^p L^n` be submodules,
decreasing in `p` and preserved by the differential. The spectral sequence of the filtration is
defined with the extension of `L` by zero to the degrees in `ℤ`
(`TopComb.CochainFiltration.ofNat`). This file describes the elements of its pages by cochains of
`L`:

* `TopComb.CochainFiltration.natZ S hd r p n`: the submodule of the `x ∈ F^p L^n` with
  `d x ∈ F^{p+r}`.
* `TopComb.CochainFiltration.natClass`: the element of `E_r^{p,q}`, `p + q = n`, represented by such
  a cochain; every element has this form (`surjective_natClass`), and `x` represents zero if and
  only if `x - d w ∈ F^{p+1}` for some `w ∈ F^{p-r+1}` (`natClass_eq_zero_iff`).
* `TopComb.CochainFiltration.page_d_natClass`: the differential `d_r` is induced by the differential
  of `L`.
* `TopComb.moduleCatHomologyClass_congr`: homology classes of cycles with two parametrizations.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex ComplexShape

universe v

/-- Two parametrizations of cycles give the same homology classes on elements with the same
value. -/
theorem TopComb.moduleCatHomologyClass_congr {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) {n m : ι} (hm : c.next n = m) {Z Z' : Type*}
    [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z'] {j : Z →ₗ[R] K.X n}
    {j' : Z' →ₗ[R] K.X n} (hj : ∀ z, K.d n m (j z) = 0) (hj' : ∀ z, K.d n m (j' z) = 0) {z : Z}
    {z' : Z'} (h : j z = j' z') :
    K.moduleCatHomologyClass hm j hj z = K.moduleCatHomologyClass hm j' hj' z' := by
  rw [moduleCatHomologyClass_apply, moduleCatHomologyClass_apply]
  congr 1
  apply K.moduleCat_iCycles_injective n
  rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, h]

namespace TopComb.CochainFiltration

variable {R : Type*} [Ring R] {L : CochainComplex (ModuleCat.{v} R) ℕ}
  (S : ℤ → ∀ i, Submodule R (L.X i)) (hS : ∀ {p q : ℤ}, p ≤ q → ∀ i, S q i ≤ S p i)
  (hd : ∀ p i j (x : L.X i), x ∈ S p i → L.d i j x ∈ S p j)

theorem embeddingUpNat_f_eq (n : ℕ) : embeddingUpNat.f n = (n : ℤ) := rfl

/-- The cochains `x ∈ F^p L^n` with `d x ∈ F^{p+r}`. -/
def natZ (r p : ℤ) (n : ℕ) : Submodule R (L.X n) :=
  S p n ⊓ (S (p + r) (n + 1)).comap (L.d n (n + 1)).hom

variable {S} {r p q : ℤ} {n : ℕ}

theorem mem_natZ {x : L.X n} :
    x ∈ natZ S r p n ↔ x ∈ S p n ∧ L.d n (n + 1) x ∈ S (p + r) (n + 1) := Iff.rfl

theorem d_mem_natZ {x : L.X n} (hx : x ∈ natZ S r p n) :
    L.d n (n + 1) x ∈ natZ S r (p + r) (n + 1) := by
  refine ⟨hx.2, ?_⟩
  have h : L.d (n + 1) (n + 1 + 1) (L.d n (n + 1) x) = 0 :=
    ConcreteCategory.congr_hom (L.d_comp_d n (n + 1) (n + 1 + 1)) x
  exact Eq.mpr (congrArg (· ∈ S (p + r + r) (n + 1 + 1)) h) (zero_mem _)

theorem extendEquiv_mem_Z {x : L.X n} (hx : x ∈ natZ S r p n) :
    extendEquiv embeddingUpNat L (embeddingUpNat_f_eq n) x ∈ (ofNat S hS hd).Z r p n := by
  refine mem_Z.2 ⟨(extendEquiv_mem_ofEmbedding S hS hd (embeddingUpNat_f_eq _) x).2 hx.1, ?_⟩
  have h : embeddingUpNat.f (n + 1) = (n : ℤ) + 1 := Nat.cast_succ n
  rw [d_extendEquiv embeddingUpNat L (embeddingUpNat_f_eq n) h]
  exact (extendEquiv_mem_ofEmbedding S hS hd h _).2 hx.2

/-- The extension by zero on the cochains in `F^p` with coboundary in `F^{p+r}`. -/
def natZMap : natZ S r p n →ₗ[R] (ofNat S hS hd).Z r p n :=
  (extendEquiv embeddingUpNat L (embeddingUpNat_f_eq n)).toLinearMap.restrict
    fun _ hx => extendEquiv_mem_Z hS hd hx

theorem coe_natZMap (x : natZ S r p n) :
    (natZMap hS hd x).1 = extendEquiv embeddingUpNat L (embeddingUpNat_f_eq n) x.1 := rfl

theorem surjective_natZMap : Function.Surjective (natZMap hS hd : natZ S r p n →ₗ[R] _) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := (extendEquiv embeddingUpNat L (embeddingUpNat_f_eq n)).surjective y
  refine ⟨⟨x, (extendEquiv_mem_ofEmbedding S hS hd (embeddingUpNat_f_eq _) x).1 hy.1, ?_⟩, rfl⟩
  have h : embeddingUpNat.f (n + 1) = (n : ℤ) + 1 := Nat.cast_succ n
  have h' := (mem_Z.1 hy).2
  rw [d_extendEquiv embeddingUpNat L (embeddingUpNat_f_eq n) h] at h'
  exact (extendEquiv_mem_ofEmbedding S hS hd h _).1 h'

/-- **The element of `E_r^{p,q}` represented by a cochain** `x ∈ F^p L^n` with `d x ∈ F^{p+r}`,
where `p + q = n`. -/
def natClass (hr : 0 ≤ r) (hn : p + q = n) :
    natZ S r p n →ₗ[R] ((ofNat S hS hd).spectralSequence.page r hr).X (p, q) :=
  (ofNat S hS hd).pageClass r hr p q n hn ∘ₗ natZMap hS hd

theorem surjective_natClass (hr : 0 ≤ r) (hn : p + q = n) :
    Function.Surjective (natClass (S := S) hS hd hr hn) :=
  ((ofNat S hS hd).surjective_pageClass r p q n hr hn).comp (surjective_natZMap hS hd)

/-- **When a cochain represents zero.** -/
theorem natClass_eq_zero_iff (hr : 0 ≤ r) (hn : p + q = n) (x : natZ S r p n) :
    natClass hS hd hr hn x = 0 ↔ ∃ w ∈ S (p - r + 1) ((up ℕ).prev n),
      x.1 - L.d ((up ℕ).prev n) n w ∈ S (p + 1) n := by
  refine ((ofNat S hS hd).pageClass_eq_zero_iff r p q n hr hn _).trans
    ((mem_W_iff (natZMap hS hd x).2).trans ?_)
  rw [coe_natZMap]
  rcases n with _ | n
  · have := subsingleton_extend_X embeddingUpNat L (n := ((0 : ℕ) : ℤ) - 1) fun i hi => by
      have : (i : ℤ) = ((0 : ℕ) : ℤ) - 1 := hi
      omega
    have h₀ : ∀ w, L.d ((up ℕ).prev 0) 0 w = 0 := fun w => by
      rw [L.shape _ _ (by simp)]
      rfl
    constructor
    · rintro ⟨w, -, h⟩
      rw [Subsingleton.elim w 0, map_zero, sub_zero] at h
      refine ⟨0, zero_mem _, ?_⟩
      rw [h₀, sub_zero]
      exact (extendEquiv_mem_ofEmbedding S hS hd (embeddingUpNat_f_eq _) _).1 h
    · rintro ⟨w, -, h⟩
      rw [h₀, sub_zero] at h
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, sub_zero]
      exact (extendEquiv_mem_ofEmbedding S hS hd (embeddingUpNat_f_eq _) _).2 h
  · rw [show (up ℕ).prev (n + 1) = n from CochainComplex.prev_nat_succ n]
    have hn' : embeddingUpNat.f n = ((n + 1 : ℕ) : ℤ) - 1 := by
      change (n : ℤ) = _
      omega
    rw [(extendEquiv embeddingUpNat L hn').surjective.exists]
    refine exists_congr fun w => and_congr (extendEquiv_mem_ofEmbedding S hS hd hn' w) ?_
    rw [d_extendEquiv embeddingUpNat L hn' (embeddingUpNat_f_eq (n + 1)), ← map_sub]
    exact extendEquiv_mem_ofEmbedding S hS hd (embeddingUpNat_f_eq _) _

/-- **The differential `d_r` on representatives** is the differential of `L`. -/
theorem page_d_natClass (hr : 0 ≤ r) (hn : p + q = n) {q' : ℤ} (hq' : p + r + q' = (n + 1 : ℕ))
    (x : natZ S r p n) :
    ((ofNat S hS hd).spectralSequence.page r hr).d (p, q) (p + r, q') (natClass hS hd hr hn x) =
      natClass hS hd hr hq' ⟨L.d n (n + 1) x.1, d_mem_natZ x.2⟩ := by
  refine ((ofNat S hS hd).page_d_pageClass r p q n hr hn _ q' (by exact_mod_cast hq')).trans ?_
  have key : ∀ (m : ℤ) (h : embeddingUpNat.f (n + 1) = m) (hm : p + r + q' = m)
      (y : (ofNat S hS hd).Z r (p + r) m),
      y.1 = extendEquiv embeddingUpNat L h (L.d n (n + 1) x.1) →
        (ofNat S hS hd).pageClass r hr (p + r) q' m hm y =
          natClass hS hd hr hq' ⟨L.d n (n + 1) x.1, d_mem_natZ x.2⟩ := by
    rintro _ rfl hm y hy
    exact congrArg _ (Subtype.ext hy)
  exact key _ (Nat.cast_succ n) _ _
    (d_extendEquiv embeddingUpNat L (embeddingUpNat_f_eq n) (Nat.cast_succ n) x.1)

end TopComb.CochainFiltration
