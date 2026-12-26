module

public import TopComb.GenericLefschetz.MonomialIdeal
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Properties of the generic point that hold on a nonempty open set

Let `R` be a domain with field of fractions `F`; the main example is the polynomial ring in the
coefficients of the linear forms. A homomorphism `φ : R → K` to a field is a *point* of `R` with
values in `K`. A property of points *holds generically* if there is `δ ≠ 0` in `R` such that it
holds for all `φ` with `φ δ ≠ 0` (`TopComb.GenericLefschetz.HoldsGenerically`). For a polynomial
ring over `ℚ` and real points this is an open dense set of real vectors.

Let `Θ` be linear forms on `L` and `ℓ` a linear form with coefficients in `R`.

* `TopComb.GenericLefschetz.holdsGenerically_specialize_mem_span`: if classes over `R` are linear
  combinations of other classes over `F`, then this is generically true for their images.
* `TopComb.GenericLefschetz.holdsGenerically_spansFace`: the condition for a linear system of
  parameters.
* `TopComb.GenericLefschetz.holdsGenerically_isNondegenerateOn`: let `w_1, …, w_s` be classes of
  degree `k` over `R`. If the Hodge–Riemann form over `F` is nondegenerate on the span of the `w_j`,
  then generically the form over `K` is nondegenerate on the span of the images of the `w_j`. The
  condition is that a Gram determinant is not zero.
* `TopComb.GenericLefschetz.HasHallLamanRelations`: the strong Lefschetz property and the
  Hall–Laman relations for all squarefree monomial ideals and their annihilators.
* `TopComb.GenericLefschetz.holdsGenerically_hasHallLamanRelations`: **if the Hodge–Riemann forms
  over `F` are anisotropic, the Hall–Laman relations hold generically.**
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GenericLefschetz

universe w

/-! ### Generic properties -/

section Generically

variable {R : Type*} [CommRing R]

/-- A property of the homomorphisms `φ` from `R` to fields **holds generically** if there is `δ ≠ 0`
in `R` such that it holds for all `φ` with `φ δ ≠ 0`. -/
def HoldsGenerically (P : ∀ (K : Type w) [Field K], (R →+* K) → Prop) : Prop :=
  ∃ δ : R, δ ≠ 0 ∧ ∀ (K : Type w) [Field K] (φ : R →+* K), φ δ ≠ 0 → P K φ

theorem HoldsGenerically.mono {P Q : ∀ (K : Type w) [Field K], (R →+* K) → Prop}
    (h : HoldsGenerically P) (hPQ : ∀ (K : Type w) [Field K] (φ : R →+* K), P K φ → Q K φ) :
    HoldsGenerically Q := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun K _ φ hφ => hPQ K φ (h K φ hφ)⟩

theorem holdsGenerically_of_ne_zero {δ : R} (hδ : δ ≠ 0) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) => φ δ ≠ 0 := ⟨δ, hδ, fun _ _ _ h => h⟩

variable [IsDomain R]

theorem HoldsGenerically.and {P Q : ∀ (K : Type w) [Field K], (R →+* K) → Prop}
    (hP : HoldsGenerically P) (hQ : HoldsGenerically Q) :
    HoldsGenerically fun K _ φ => P K φ ∧ Q K φ := by
  obtain ⟨δ, hδ, h⟩ := hP
  obtain ⟨δ', hδ', h'⟩ := hQ
  refine ⟨δ * δ', mul_ne_zero hδ hδ', fun K _ φ hφ => ?_⟩
  rw [map_mul] at hφ
  exact ⟨h K φ (left_ne_zero_of_mul hφ), h' K φ (right_ne_zero_of_mul hφ)⟩

theorem HoldsGenerically.forall {κ : Type*} [Finite κ]
    {P : κ → ∀ (K : Type w) [Field K], (R →+* K) → Prop} (h : ∀ a, HoldsGenerically (P a)) :
    HoldsGenerically fun K _ φ => ∀ a, P a K φ := by
  have := Fintype.ofFinite κ
  choose δ hδ h using h
  refine ⟨∏ a, δ a, Finset.prod_ne_zero_iff.mpr fun a _ => hδ a, fun K _ φ hφ a => h a K φ ?_⟩
  rw [map_prod] at hφ
  exact Finset.prod_ne_zero_iff.mp hφ a (Finset.mem_univ a)

end Generically

variable {ι R F : Type*} [Fintype ι] [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] {n : ℕ} {L : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin n) ι R}

/-! ### Relations -/

omit [IsDomain R] in
theorem algebraMap_ne_zero_of_ne_zero {r : R} (hr : r ≠ 0) : algebraMap R F r ≠ 0 := fun h =>
  hr ((map_eq_zero_iff _ (IsFractionRing.injective R F)).mp h)

/-- Linear relations over the field of fractions have multiples over the domain. -/
theorem exists_smul_eq_sum {κ : Type*} [Fintype κ] {b : κ → ParamQuotient L Θ}
    {x : ParamQuotient L Θ} (hx : specialize (algebraMap R F) L Θ x ∈
      Submodule.span F (Set.range fun a => specialize (algebraMap R F) L Θ (b a))) :
    ∃ r : R, r ≠ 0 ∧ ∃ c : κ → R, r • x = ∑ a, c a • b a := by
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  obtain ⟨⟨s, hs⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) y
  choose c hc using h
  have h1 : specialize (algebraMap R F) L Θ (s • x - ∑ a, c a • b a) = 0 := by
    rw [map_sub, map_sum, specialize_smul, ← hy, Finset.smul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [specialize_smul, smul_smul, hc a]
    congr 1
    exact (Algebra.smul_def _ _).symm
  obtain ⟨r, hr, h2⟩ := exists_smul_eq_zero h1
  refine ⟨r * s, mul_ne_zero hr (nonZeroDivisors.ne_zero hs), fun a => r * c a, ?_⟩
  rw [smul_sub, sub_eq_zero, smul_smul, Finset.smul_sum] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _

variable (F) in
/-- If a class over `R` is a combination of other classes over the field of fractions, then this
holds generically. -/
theorem holdsGenerically_specialize_mem_span {κ : Type*} [Finite κ] {b : κ → ParamQuotient L Θ}
    {x : ParamQuotient L Θ} (hx : specialize (algebraMap R F) L Θ x ∈
      Submodule.span F (Set.range fun a => specialize (algebraMap R F) L Θ (b a))) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) => specialize φ L Θ x ∈
      Submodule.span K (Set.range fun a => specialize φ L Θ (b a)) := by
  have := Fintype.ofFinite κ
  obtain ⟨r, hr, c, h⟩ := exists_smul_eq_sum hx
  refine ⟨r, hr, fun K _ φ hφ => (Submodule.smul_mem_iff _ hφ).mp ?_⟩
  rw [← specialize_smul, h, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [specialize_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

omit [Fintype ι] in
variable (F) in
/-- If the linear forms are a linear system of parameters over the field of fractions, then they
are one generically. -/
theorem holdsGenerically_spansFace [Finite ι]
    (h : ∀ σ ∈ L, SpansFace (Θ.map (algebraMap R F)) σ) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) => ∀ σ ∈ L, SpansFace (Θ.map φ) σ := by
  classical
  suffices h1 : ∀ σ : Finset ι, HoldsGenerically fun (K : Type w) _ (φ : R →+* K) =>
      σ ∈ L → SpansFace (Θ.map φ) σ from HoldsGenerically.forall h1
  intro σ
  by_cases hσ : σ ∈ L
  · obtain ⟨M, hM⟩ := spansFace_iff.mp (h σ hσ)
    obtain ⟨⟨r, hr⟩, h2⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
      fun a : σ × Fin n => M a.1 a.2
    choose y hy using h2
    refine ⟨r, nonZeroDivisors.ne_zero hr, fun K _ φ hφ _ => spansFace_iff.mpr
      ⟨Matrix.of fun v i => (φ r)⁻¹ * φ (y (v, i)), ?_⟩⟩
    ext v v'
    have h3 : ∑ i, y (v, i) * Θ i v' = if v = v' then r else 0 := by
      refine IsFractionRing.injective R F ?_
      have h4 := congrFun (congrFun hM v) v'
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id] at h4
      rw [map_sum]
      calc ∑ i, algebraMap R F (y (v, i) * Θ i v')
          = ∑ i, algebraMap R F r * (M v i * algebraMap R F (Θ i v')) :=
            Finset.sum_congr rfl fun i _ => by
              rw [map_mul, hy (v, i), ← mul_assoc]
              exact congrArg (· * _) (Algebra.smul_def _ _)
        _ = _ := by
            rw [← Finset.mul_sum, h4, Matrix.one_apply]
            split_ifs
            · rw [mul_one]
            · rw [mul_zero, map_zero]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply, id]
    simp only [mul_assoc, ← map_mul]
    rw [← Finset.mul_sum, ← map_sum, h3, Matrix.one_apply]
    split_ifs
    · exact inv_mul_cancel₀ hφ
    · rw [map_zero, mul_zero]
  · exact ⟨1, one_ne_zero, fun K _ φ _ h => absurd h hσ⟩

/-! ### Gram determinants -/

omit [IsDomain R] in
/-- The products of a combination of the vectors `v a` with the vectors `v b`. -/
theorem smul_sum_mul_eq {K : Type*} [Field K] (φ : R →+* K) {κ : Type*} [Fintype κ]
    {v : κ → ParamQuotient L Θ} {ℓ b : ParamQuotient L Θ} {e : ℕ} {r : R} {G : Matrix κ κ R}
    (h : ∀ a a', r • (v a * v a' * ℓ ^ e) = G a a' • b) (x : κ → K) (a' : κ) :
    φ r • ((∑ a, x a • specialize φ L Θ (v a)) * specialize φ L Θ (v a') *
      specialize φ L Θ ℓ ^ e) = Matrix.vecMul x (G.map φ) a' • specialize φ L Θ b := by
  rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum, Matrix.vecMul, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := congrArg (specialize φ L Θ) (h a a')
  rw [specialize_smul, specialize_smul, map_mul, map_mul, map_pow] at h1
  rw [smul_mul_assoc, smul_mul_assoc, smul_comm, h1, smul_smul, Matrix.map_apply]

/-- The products `u y ℓ ^ e` vanish for all `y` in a span if they vanish for the generators. -/
theorem mul_mul_eq_zero_of_mem_span {K H κ : Type*} [Field K] [CommRing H] [Algebra K H] {v : κ → H}
    {u z : H} (h : ∀ a, u * v a * z = 0) {y : H} (hy : y ∈ Submodule.span K (Set.range v)) :
    u * y * z = 0 := by
  have h1 : Submodule.span K (Set.range v) ≤
      LinearMap.ker ((LinearMap.mulRight K z).comp (LinearMap.mulLeft K u)) :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact h a)
  exact h1 hy

/-- If the part of degree `n` over the field of fractions is a line, it has a generator that comes
from a class over the domain. -/
theorem exists_top_generator (htop : finrank F (gradedPiece L (Θ.map (algebraMap R F)) n) = 1) :
    ∃ b ∈ gradedPiece L Θ n, ∀ y ∈ gradedPiece L Θ n, specialize (algebraMap R F) L Θ y ∈
      Submodule.span F (Set.range fun _ : Unit => specialize (algebraMap R F) L Θ b) := by
  have : Nontrivial (gradedPiece L (Θ.map (algebraMap R F)) n) :=
    Module.nontrivial_of_finrank_pos (htop ▸ Nat.one_pos)
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : gradedPiece L (Θ.map (algebraMap R F)) n)
  obtain ⟨r, hr, h1⟩ := exists_specialize_eq_smul (R := R) (κ := Unit) (x := fun _ => x)
    fun _ => hx
  obtain ⟨b, hb, h2⟩ := h1 ()
  have hbF : specialize (algebraMap R F) L Θ b ≠ 0 := by
    rw [h2]
    exact smul_ne_zero (algebraMap_ne_zero_of_ne_zero hr) fun h => hx0 (Subtype.ext h)
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨_, specialize_mem_gradedPiece _ hb⟩ : gradedPiece L (Θ.map (algebraMap R F)) n)
    fun h => hbF (congrArg Subtype.val h)).mp htop ⟨_, specialize_mem_gradedPiece _ hy⟩
  rw [Set.range_const]
  exact Submodule.mem_span_singleton.mpr ⟨s, congrArg Subtype.val hs⟩

/-- The generator of the part of degree `n` is generically not zero, provided that this part is a
line. -/
theorem holdsGenerically_top_ne_zero {b : ParamQuotient L Θ}
    (hb : ∀ y ∈ gradedPiece L Θ n, specialize (algebraMap R F) L Θ y ∈
      Submodule.span F (Set.range fun _ : Unit => specialize (algebraMap R F) L Θ b)) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) =>
      finrank K (gradedPiece L (Θ.map φ) n) = 1 → specialize φ L Θ b ≠ 0 := by
  have h1 : ∀ m : {m : ι →₀ ℕ // m.degree = n}, HoldsGenerically
      fun (K : Type w) _ (φ : R →+* K) => specialize φ L Θ (monomialClass L Θ m) ∈
        Submodule.span K (Set.range fun _ : Unit => specialize φ L Θ b) := by
    rintro ⟨m, rfl⟩
    exact holdsGenerically_specialize_mem_span F (hb _ (monomialClass_mem_gradedPiece m))
  refine (HoldsGenerically.forall h1).mono fun K _ φ h1 h2 h0 => ?_
  have h3 : gradedPiece L (Θ.map φ) n = ⊥ := by
    rw [gradedPiece_eq_span, Submodule.span_eq_bot]
    rintro _ ⟨m, rfl⟩
    have h4 := h1 m
    rw [h0, Set.range_const, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot,
      specialize_monomialClass] at h4
    exact h4
  rw [h3, finrank_bot] at h2
  exact zero_ne_one h2

variable (F) in
/-- **Nondegenerate subspaces remain nondegenerate generically.** Let `w a` be finitely many classes
of degree `k` over the domain `R`, `2 k ≤ n`, and let the part of degree `n` be a line over the
field of fractions. If the form `(a, b) ↦ a b ℓ ^ (n - 2 k)` is nondegenerate on the span of the
images of the `w a` over the field of fractions, then generically the form over the field `K` is
nondegenerate on the span of the images of the `w a`, provided that the part of degree `n` over `K`
is a line. -/
theorem holdsGenerically_isNondegenerateOn {κ : Type*} [Finite κ] {w : κ → ParamQuotient L Θ}
    {k : ℕ} (hk : 2 * k ≤ n) (hw : ∀ a, w a ∈ gradedPiece L Θ k) {ℓ : ParamQuotient L Θ}
    (hℓ : ℓ ∈ gradedPiece L Θ 1)
    (htop : finrank F (gradedPiece L (Θ.map (algebraMap R F)) n) = 1)
    (h : IsNondegenerateOn (specialize (algebraMap R F) L Θ ℓ) (n - 2 * k)
      (Submodule.span F (Set.range fun a => specialize (algebraMap R F) L Θ (w a)))) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) =>
      finrank K (gradedPiece L (Θ.map φ) n) = 1 →
        IsNondegenerateOn (specialize φ L Θ ℓ) (n - 2 * k)
          (Submodule.span K (Set.range fun a => specialize φ L Θ (w a))) := by
  classical
  obtain ⟨b, hb, hspanF⟩ := exists_top_generator htop
  have h1 := holdsGenerically_top_ne_zero.{w} hspanF
  -- A subfamily that is a basis over the field of fractions.
  obtain ⟨κ₀, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (K := F) fun a => specialize (algebraMap R F) L Θ (w a)
  have : Finite κ₀ := Finite.of_injective a ha
  have := Fintype.ofFinite κ₀
  set v : κ₀ → ParamQuotient L Θ := w ∘ a with hv
  have hvF : (fun a => specialize (algebraMap R F) L Θ (w a)) ∘ a =
      fun a => specialize (algebraMap R F) L Θ (v a) := rfl
  rw [hvF] at hspan hli
  have h2 : ∀ a, HoldsGenerically fun (K : Type w) _ (φ : R →+* K) => specialize φ L Θ (w a) ∈
      Submodule.span K (Set.range fun a => specialize φ L Θ (v a)) := fun a =>
    holdsGenerically_specialize_mem_span F (by
      rw [hspan]
      exact Submodule.subset_span ⟨a, rfl⟩)
  -- The Gram matrix.
  set e := n - 2 * k with he
  have h3 : ∀ q : κ₀ × κ₀, v q.1 * v q.2 * ℓ ^ e ∈ gradedPiece L Θ n := fun q =>
    mul_pow_mem (A := gradedPiece L Θ) hℓ (show k + k + e = n by omega)
      (SetLike.mul_mem_graded (hw _) (hw _))
  choose r hr g hg using fun q => exists_smul_eq_sum (F := F) (hspanF _ (h3 q))
  set G : Matrix κ₀ κ₀ R := Matrix.of fun a a' =>
    (∏ q ∈ Finset.univ.erase (a, a'), r q) * g (a, a') () with hG
  have hr0 : ∏ q, r q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => hr q
  have h4 : ∀ a a', (∏ q, r q) • (v a * v a' * ℓ ^ e) = G a a' • b := fun a a' => by
    have h5 : ∑ i, g (a, a') i • b = g (a, a') () • b := Fintype.sum_unique _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, a')), mul_comm, mul_smul, hg (a, a'), h5,
      smul_smul]
    rfl
  have hdet : G.det ≠ 0 := by
    intro h0
    have h5 : (G.map (algebraMap R F)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    obtain ⟨x, hx, hxG⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h5
    obtain ⟨y, hy, hne⟩ := h (∑ a, x a • specialize (algebraMap R F) L Θ (v a)) (hspan ▸
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
      fun h0 => hx (funext (Fintype.linearIndependent_iff.mp hli x h0))
    refine hne (mul_mul_eq_zero_of_mem_span (fun a' => ?_) (hspan.symm ▸ hy))
    have h7 := smul_sum_mul_eq (algebraMap R F) h4 x a'
    rw [hxG, Pi.zero_apply, zero_smul] at h7
    exact (smul_eq_zero.mp h7).resolve_left (algebraMap_ne_zero_of_ne_zero hr0)
  refine ((h1.and (HoldsGenerically.forall h2)).and
    ((holdsGenerically_of_ne_zero hr0).and (holdsGenerically_of_ne_zero hdet))).mono
      fun K _ φ hφ hK => ?_
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hφ
  have h9 : Submodule.span K (Set.range fun a => specialize φ L Θ (w a)) =
      Submodule.span K (Set.range fun a => specialize φ L Θ (v a)) :=
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact h6 a))
      (Submodule.span_mono (by rintro _ ⟨a', rfl⟩; exact ⟨a a', rfl⟩))
  rw [h9]
  intro u hu hne
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
  by_contra! hcon
  have h10 : Matrix.vecMul x (G.map φ) = 0 := funext fun a' => by
    have h11 := smul_sum_mul_eq φ h4 x a'
    rw [hcon _ (Submodule.subset_span ⟨a', rfl⟩), smul_zero] at h11
    exact (smul_eq_zero.mp h11.symm).resolve_right (h5 hK)
  have h12 : (G.map φ).det ≠ 0 := by
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h13 := Matrix.eq_zero_of_vecMul_eq_zero h12 h10
  refine hne (Finset.sum_eq_zero fun a _ => ?_)
  rw [h13, Pi.zero_apply, zero_smul]

/-! ### The Hall–Laman relations -/

/-- **The strong Lefschetz property and the Hall–Laman relations.** The linear forms `Θ` are a
linear system of parameters for `L`; the reduction `H = K[L] / (Θ)` with the element `ℓ` of degree
one is a Lefschetz algebra with top degree `n`, so that the maps `ℓ ^ (n - 2 k) : H_k → H_{n - k}`
are isomorphisms for `2 k ≤ n`; and the forms `(a, b) ↦ a b ℓ ^ (n - 2 k)` on `H_k` are
nondegenerate on the part of degree `k` of every squarefree monomial ideal and of its
annihilator. -/
structure HasHallLamanRelations {K : Type*} [Field K] (L : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin n) ι K) (ℓ : ParamQuotient L Θ) : Prop where
  spansFace : ∀ σ ∈ L, SpansFace Θ σ
  isLefschetzAlgebra : IsLefschetzAlgebra (gradedPiece L Θ) ℓ n
  isNondegenerateOn_ideal : ∀ (S : Set (Finset ι)) (k : ℕ), 2 * k ≤ n →
    IsNondegenerateOn ℓ (n - 2 * k)
      ((squarefreeIdeal L Θ S).restrictScalars K ⊓ gradedPiece L Θ k)
  isNondegenerateOn_annihilator : ∀ (S : Set (Finset ι)) (k : ℕ), 2 * k ≤ n →
    IsNondegenerateOn ℓ (n - 2 * k)
      ((squarefreeIdeal L Θ S).annihilator.restrictScalars K ⊓ gradedPiece L Θ k)

section Anisotropic

variable {c : ι → R}
  (h : IsAnisotropicFamily (gradedPiece L (Θ.map (algebraMap R F)))
    (linearClass L _ (algebraMap R F ∘ c)) n)
  (htop : finrank F (gradedPiece L (Θ.map (algebraMap R F)) n) = 1)
include h htop

/-- The Hall–Laman relations hold generically for the squarefree monomial ideals. -/
theorem holdsGenerically_ideal (S : Set (Finset ι)) {k : ℕ} (hk : 2 * k ≤ n) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) =>
      finrank K (gradedPiece L (Θ.map φ) n) = 1 →
        IsNondegenerateOn (linearClass L (Θ.map φ) (φ ∘ c)) (n - 2 * k)
          ((squarefreeIdeal L (Θ.map φ) S).restrictScalars K ⊓ gradedPiece L (Θ.map φ) k) := by
  have h1 := holdsGenerically_isNondegenerateOn.{w} F (κ := MonomialOver S k)
    (w := fun m => monomialClass L Θ m.exponent) hk (fun m => by
      have h1 := monomialClass_mem_gradedPiece (L := L) (Θ := Θ) m.exponent
      rwa [show m.exponent.degree = k from m.1.2] at h1) (linearClass_mem c) htop (by
      simp only [specialize_monomialClass]
      rw [← squarefreeIdeal_inf_gradedPiece, specialize_linearClass]
      exact h.isNondegenerateOn hk inf_le_right)
  refine h1.mono fun K _ φ h2 h3 => ?_
  have h4 := h2 h3
  simp only [specialize_monomialClass] at h4
  rwa [← squarefreeIdeal_inf_gradedPiece, specialize_linearClass] at h4

/-- The Hodge–Riemann form is generically nondegenerate on the preimages of squarefree monomial
ideals under the Lefschetz map. -/
theorem holdsGenerically_preimage
    (hF : IsLefschetzAlgebra (gradedPiece L (Θ.map (algebraMap R F)))
      (linearClass L _ (algebraMap R F ∘ c)) n) (S : Set (Finset ι)) {k : ℕ} (hk : 2 * k ≤ n) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) =>
      IsLefschetzAlgebra (gradedPiece L (Θ.map φ)) (linearClass L _ (φ ∘ c)) n →
        IsNondegenerateOn (linearClass L (Θ.map φ) (φ ∘ c)) (n - 2 * k)
          (gradedPiece L (Θ.map φ) k ⊓ ((squarefreeIdeal L (Θ.map φ) S).restrictScalars K).comap
            (LinearMap.mulRight K (linearClass L _ (φ ∘ c) ^ (n - 2 * k)))) := by
  -- Preimages of multiples of the monomials.
  have h1 : ∀ m : MonomialOver S (n - k), ∃ w ∈ gradedPiece L Θ k, ∃ s : R, s ≠ 0 ∧
      w * linearClass L Θ c ^ (n - 2 * k) = s • monomialClass L Θ m.exponent := by
    intro m
    have h2 := monomialClass_mem_gradedPiece (L := L) (Θ := Θ.map (algebraMap R F)) m.exponent
    rw [show m.exponent.degree = n - k from m.1.2] at h2
    obtain ⟨y, hy, hym⟩ := hF.exists_mul_pow_eq hk h2
    obtain ⟨r, hr, h3⟩ := exists_specialize_eq_smul (R := R) (κ := Unit) (x := fun _ => y)
      fun _ => hy
    obtain ⟨w, hw, hwy⟩ := h3 ()
    obtain ⟨r', hr', h4⟩ := exists_smul_eq_zero (F := F)
      (x := w * linearClass L Θ c ^ (n - 2 * k) - r • monomialClass L Θ m.exponent) (by
        rw [map_sub, map_mul, map_pow, specialize_linearClass, hwy, smul_mul_assoc, hym,
          specialize_smul, specialize_monomialClass, sub_self])
    refine ⟨r' • w, Submodule.smul_mem _ _ hw, r' * r, mul_ne_zero hr' hr, ?_⟩
    rw [smul_sub, sub_eq_zero] at h4
    rw [smul_mul_assoc, h4, smul_smul]
  choose w hw s hs hws using h1
  have h2 := holdsGenerically_isNondegenerateOn.{w} F (w := w) hk hw (linearClass_mem c) htop (by
    rw [specialize_linearClass]
    refine h.isNondegenerateOn hk (Submodule.span_le.mpr ?_)
    rintro _ ⟨m, rfl⟩
    exact specialize_mem_gradedPiece _ (hw m))
  refine (h2.and (HoldsGenerically.forall fun m => holdsGenerically_of_ne_zero (hs m))).mono
    fun K _ φ h3 hK => ?_
  obtain ⟨h3, h4⟩ := h3
  have h5 : ∀ m, specialize φ L Θ (w m) * linearClass L (Θ.map φ) (φ ∘ c) ^ (n - 2 * k) =
      φ (s m) • monomialClass L (Θ.map φ) m.exponent := fun m => by
    have h6 := congrArg (specialize φ L Θ) (hws m)
    rwa [map_mul, map_pow, specialize_linearClass, specialize_smul, specialize_monomialClass] at h6
  have h6 : Submodule.span K (Set.range fun m => specialize φ L Θ (w m)) =
      gradedPiece L (Θ.map φ) k ⊓ ((squarefreeIdeal L (Θ.map φ) S).restrictScalars K).comap
        (LinearMap.mulRight K (linearClass L _ (φ ∘ c) ^ (n - 2 * k))) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu => ?_
    · rintro _ ⟨m, rfl⟩
      refine ⟨specialize_mem_gradedPiece φ (hw m), ?_⟩
      change specialize φ L Θ (w m) * _ ∈ (squarefreeIdeal L (Θ.map φ) S).restrictScalars K
      rw [h5]
      exact Submodule.smul_mem _ _ (monomialClass_mem_squarefreeIdeal m.2)
    · have h7 : u * linearClass L (Θ.map φ) (φ ∘ c) ^ (n - 2 * k) ∈
          (squarefreeIdeal L (Θ.map φ) S).restrictScalars K ⊓ gradedPiece L (Θ.map φ) (n - k) :=
        ⟨hu.2, mul_pow_mem (A := gradedPiece L (Θ.map φ)) (linearClass_mem _) (by omega) hu.1⟩
      have := Fintype.ofFinite (MonomialOver S (n - k))
      rw [squarefreeIdeal_inf_gradedPiece] at h7
      obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h7
      have h8 : u = ∑ m, (x m * (φ (s m))⁻¹) • specialize φ L Θ (w m) := by
        rw [← sub_eq_zero]
        by_contra hne
        refine (hK.isNondegenerateOn k hk).mul_pow_ne_zero (sub_mem hu.1 (Submodule.sum_mem _
          fun m _ => Submodule.smul_mem _ _ (specialize_mem_gradedPiece φ (hw m)))) hne ?_
        rw [sub_mul, ← hx, Finset.sum_mul, sub_eq_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_mul_assoc, h5, smul_smul, mul_assoc, inv_mul_cancel₀ (h4 m), mul_one]
      rw [h8]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have h7 := h3 hK.finrank_top
  rwa [h6, specialize_linearClass] at h7

end Anisotropic

/-- **The Hall–Laman relations hold generically if the Hodge–Riemann forms are anisotropic over the
field of fractions.** Let `R` be a domain with field of fractions `F`, and `L` a complex that is
Gorenstein* of dimension `d` over `F`, with a linear system of parameters `Θ` and a linear form `ℓ`
with coefficients in `R`. If `u ^ 2 ℓ ^ (d + 1 - 2 i) ≠ 0` for all `u ≠ 0` of degree `i` in the
reduction over `F`, `2 i ≤ d + 1`, then there is `δ ≠ 0` in `R` such that the strong Lefschetz
property and the Hall–Laman relations hold for `φ Θ` and `φ ℓ` for all homomorphisms `φ` to fields
`K` with `φ δ ≠ 0` such that `L` is Gorenstein* over `K`. -/
theorem holdsGenerically_hasHallLamanRelations [DecidableEq ι] {d : ℕ}
    {Θ : Matrix (Fin (d + 1)) ι R} {c : ι → R} (hL : IsGorensteinStar F L d)
    (hΘ : ∀ σ ∈ L, SpansFace (Θ.map (algebraMap R F)) σ)
    (h : IsAnisotropicFamily (gradedPiece L (Θ.map (algebraMap R F)))
      (linearClass L _ (algebraMap R F ∘ c)) (d + 1)) :
    HoldsGenerically fun (K : Type w) _ (φ : R →+* K) => IsGorensteinStar K L d →
      HasHallLamanRelations L (Θ.map φ) (linearClass L _ (φ ∘ c)) := by
  have htop := finrank_gradedPiece_top hL hΘ
  have hF := isLefschetzAlgebra_of_isGorensteinStar hL hΘ (linearClass_mem _) fun i hi =>
    h.isNondegenerateOn hi le_rfl
  have : Finite {k // 2 * k ≤ d + 1} :=
    ((Set.finite_Iic (d + 1)).subset fun k (hk : 2 * k ≤ d + 1) => by
      rw [Set.mem_Iic]
      omega : {k | 2 * k ≤ d + 1}.Finite).to_subtype
  have h1 := HoldsGenerically.forall fun q : Set (Finset ι) × {k // 2 * k ≤ d + 1} =>
    holdsGenerically_ideal.{w} h htop q.1 q.2.2
  have h2 := HoldsGenerically.forall fun q : Set (Finset ι) × {k // 2 * k ≤ d + 1} =>
    holdsGenerically_preimage.{w} h htop hF q.1 q.2.2
  refine ((holdsGenerically_spansFace.{w} F hΘ).and (h1.and h2)).mono fun K _ φ h3 hK => ?_
  obtain ⟨h3, h4, h5⟩ := h3
  have htopK := finrank_gradedPiece_top hK h3
  have h6 : IsLefschetzAlgebra (gradedPiece L (Θ.map φ)) (linearClass L _ (φ ∘ c)) (d + 1) :=
    isLefschetzAlgebra_of_isGorensteinStar hK h3 (linearClass_mem _) fun k hk => by
      have h7 := h4 ({∅}, ⟨k, hk⟩) htopK
      rwa [squarefreeIdeal_singleton_empty, Submodule.restrictScalars_top, top_inf_eq] at h7
  exact ⟨h3, h6, fun S k hk => h4 (S, ⟨k, hk⟩) htopK, fun S k hk =>
    h6.isNondegenerateOn_annihilator hk squarefreeIdeal_homogeneous (h5 (S, ⟨k, hk⟩) h6)⟩

end TopComb.GenericLefschetz
