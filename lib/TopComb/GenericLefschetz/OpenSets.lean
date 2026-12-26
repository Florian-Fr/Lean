module

public import TopComb.GenericLefschetz.CharZero
public import TopComb.GenericLefschetz.Generically
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Matrix

/-!
# Open sets of linear systems of parameters with the Hall–Laman relations

Let `L` be a complex of dimension `d` on the finite set `ι` that is Gorenstein* over the field with
two elements. The coefficients of `d + 1` linear forms `Θ` and of a further linear form `ℓ` with
values in a field `K` are a point of the affine space with coordinates `(i, v)`, `i ≤ d + 1`,
`v ∈ ι` (`TopComb.GenericLefschetz.pointOf`).

* `TopComb.GenericLefschetz.exists_polynomial_rat`: there is a polynomial `δ ≠ 0` with rational
  coefficients such that over all fields `K` of characteristic zero the strong Lefschetz property
  and the Hall–Laman relations hold for all `Θ` and `ℓ` with `δ (Θ, ℓ) ≠ 0`.
* `TopComb.GenericLefschetz.exists_polynomial_zmod_two`: the same for fields of characteristic two
  and a polynomial over the field with two elements.
* `TopComb.GenericLefschetz.exists_polynomial_of_infinite`: over an infinite field of characteristic
  zero or two these pairs contain a nonempty Zariski open set.
* `TopComb.GenericLefschetz.exists_isOpen_dense_of_polynomial`: over a topological field without
  isolated points the pairs with `δ (Θ, ℓ) ≠ 0` contain, for all `Θ` in an open dense set, an open
  dense set of forms `ℓ`.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GenericLefschetz

universe w

variable {ι : Type*} [Fintype ι]

/-- The coefficients of the linear forms `Θ` and of the linear form with coefficients `c`, as a
point of the affine space with the coordinates `(i, v)`. -/
def pointOf {K : Type*} {n : ℕ} (Θ : Matrix (Fin n) ι K) (c : ι → K) : Fin (n + 1) × ι → K :=
  fun p => Fin.snoc (α := fun _ => ι → K) Θ c p.1 p.2

omit [Fintype ι] in
theorem pointOf_castSucc {K : Type*} {n : ℕ} (Θ : Matrix (Fin n) ι K) (c : ι → K) (i : Fin n)
    (v : ι) : pointOf Θ c (i.castSucc, v) = Θ i v :=
  congrFun (Fin.snoc_castSucc (α := fun _ => ι → K) c Θ i) v

omit [Fintype ι] in
theorem pointOf_last {K : Type*} {n : ℕ} (Θ : Matrix (Fin n) ι K) (c : ι → K) (v : ι) :
    pointOf Θ c (Fin.last n, v) = c v :=
  congrFun (Fin.snoc_last (α := fun _ => ι → K) c Θ) v

omit [Fintype ι] in
theorem pointOf_eta {K : Type*} {n : ℕ} (y : Fin (n + 1) × ι → K) :
    pointOf (fun i v => y (i.castSucc, v)) (fun v => y (Fin.last n, v)) = y := by
  funext ⟨i, v⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact pointOf_last _ _ v
  · exact pointOf_castSucc _ _ i v

/-! ### Polynomial conditions -/

section Polynomial

variable [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **From the generic point to an open set.** Let `L` be Gorenstein* over the field `k`. If the
Hodge–Riemann forms at the generic point over `k` are anisotropic, there is a polynomial `δ ≠ 0`
over `k` such that the strong Lefschetz property and the Hall–Laman relations hold for all linear
forms `Θ` and `ℓ` over extensions of `k` with `δ (Θ, ℓ) ≠ 0`. -/
theorem exists_polynomial_of_isAnisotropicFamily {k : Type*} [Field k] (hL : IsGorensteinStar k L d)
    (h : IsAnisotropicFamily (gradedPiece L (genericMatrix k ι (d + 1)))
      (linearClass L _ (genericRow k ι (d + 1))) (d + 1)) :
    ∃ δ : MvPolynomial (Fin (d + 1 + 1) × ι) k, δ ≠ 0 ∧ ∀ (K : Type w) [Field K] [Algebra k K]
      (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), aeval (pointOf Θ c) δ ≠ 0 →
        HasHallLamanRelations L Θ (linearClass L Θ c) := by
  let R := MvPolynomial (Fin (d + 1 + 1) × ι) k
  obtain ⟨δ, hδ, h1⟩ := holdsGenerically_hasHallLamanRelations.{w} (R := R)
    (F := GenericField k ι (d + 1)) (L := L) (Θ := fun i v => (X (i.castSucc, v) : R))
    (c := fun v => (X (Fin.last _, v) : R)) (isGorensteinStar_genericField hL _)
    (spansFace_genericMatrix hL.isPure) h
  refine ⟨δ, hδ, fun K _ _ Θ c h2 => ?_⟩
  have h3 := h1 K (aeval (pointOf Θ c)).toRingHom h2 (by
    rw [isGorensteinStar_iff] at hL ⊢
    exact ⟨hL.1, hL.2.1.ringHom (algebraMap k K), hL.2.2⟩)
  have h4 : Matrix.map (fun i v => (X (i.castSucc, v) : R))
      (aeval (R := k) (pointOf Θ c)).toRingHom = Θ := by
    ext i v
    exact (aeval_X _ _).trans (pointOf_castSucc Θ c i v)
  have h5 : (aeval (R := k) (pointOf Θ c)).toRingHom ∘ (fun v => (X (Fin.last _, v) : R)) = c :=
    funext fun v => (aeval_X _ _).trans (pointOf_last Θ c v)
  rwa [h4, h5] at h3

/-- **The Hall–Laman relations in characteristic zero.** Let `L` be a complex of dimension `d` that
is Gorenstein* over the field with two elements. There is a polynomial `δ ≠ 0` with rational
coefficients such that over all fields `K` of characteristic zero the strong Lefschetz property and
the Hall–Laman relations hold for all linear forms `Θ` and `ℓ` with `δ (Θ, ℓ) ≠ 0`. -/
theorem exists_polynomial_rat (hL : IsGorensteinStar (ZMod 2) L d) :
    ∃ δ : MvPolynomial (Fin (d + 1 + 1) × ι) ℚ, δ ≠ 0 ∧ ∀ (K : Type w) [Field K] [CharZero K]
      (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), aeval (pointOf Θ c) δ ≠ 0 →
        HasHallLamanRelations L Θ (linearClass L Θ c) := by
  obtain ⟨δ, hδ, h⟩ := exists_polynomial_of_isAnisotropicFamily.{w}
    (KuehnelBounds.isGorensteinStar_of_charZero ℚ hL) (isAnisotropicFamily_of_charZero ℚ hL)
  exact ⟨δ, hδ, fun K _ _ => h K⟩

/-- **The Hall–Laman relations in characteristic two.** Let `L` be a complex of dimension `d` that
is Gorenstein* over the field with two elements. There is a polynomial `δ ≠ 0` over this field such
that over all fields `K` of characteristic two the strong Lefschetz property and the Hall–Laman
relations hold for all linear forms `Θ` and `ℓ` with `δ (Θ, ℓ) ≠ 0`. -/
theorem exists_polynomial_zmod_two (hL : IsGorensteinStar (ZMod 2) L d) :
    ∃ δ : MvPolynomial (Fin (d + 1 + 1) × ι) (ZMod 2), δ ≠ 0 ∧
      ∀ (K : Type w) [Field K] [Algebra (ZMod 2) K]
        (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), aeval (pointOf Θ c) δ ≠ 0 →
          HasHallLamanRelations L Θ (linearClass L Θ c) :=
  exists_polynomial_of_isAnisotropicFamily hL (isAnisotropicFamily_of_charTwo hL)

/-- **The Hall–Laman relations over infinite fields of characteristic zero or two** hold on a
nonempty Zariski open set of pairs of linear systems of parameters and linear forms. -/
theorem exists_polynomial_of_infinite (hL : IsGorensteinStar (ZMod 2) L d) (K : Type*) [Field K]
    [Infinite K] (hK : CharZero K ∨ CharP K 2) :
    ∃ δ : MvPolynomial (Fin (d + 1 + 1) × ι) K,
      (∃ (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), eval (pointOf Θ c) δ ≠ 0) ∧
      ∀ (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), eval (pointOf Θ c) δ ≠ 0 →
        HasHallLamanRelations L Θ (linearClass L Θ c) := by
  have key : ∀ (k : Type) [Field k] [Algebra k K] (δ : MvPolynomial (Fin (d + 1 + 1) × ι) k),
      δ ≠ 0 → (∀ (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), aeval (pointOf Θ c) δ ≠ 0 →
        HasHallLamanRelations L Θ (linearClass L Θ c)) →
      ∃ δ : MvPolynomial (Fin (d + 1 + 1) × ι) K,
        (∃ (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), eval (pointOf Θ c) δ ≠ 0) ∧
        ∀ (Θ : Matrix (Fin (d + 1)) ι K) (c : ι → K), eval (pointOf Θ c) δ ≠ 0 →
          HasHallLamanRelations L Θ (linearClass L Θ c) := fun k _ _ δ hδ h => by
    refine ⟨map (algebraMap k K) δ, ?_, fun Θ c h1 => h Θ c (by
      rwa [aeval_def, ← eval_map])⟩
    have h1 : map (algebraMap k K) δ ≠ 0 := fun h0 => hδ
      ((map_injective _ (algebraMap k K).injective) (h0.trans (map_zero _).symm))
    by_contra! h2
    refine h1 (MvPolynomial.funext fun y => ?_)
    have h3 := h2 (fun i v => y (i.castSucc, v)) fun v => y (Fin.last _, v)
    rwa [pointOf_eta] at h3
  rcases hK with hK | hK
  · obtain ⟨δ, hδ, h⟩ := exists_polynomial_rat hL
    exact key ℚ δ hδ (h K)
  · let _ := ZMod.algebra K 2
    obtain ⟨δ, hδ, h⟩ := exists_polynomial_zmod_two hL
    exact key (ZMod 2) δ hδ (h K)

end Polynomial

/-! ### Open dense sets -/

section Topology

variable {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {n : ℕ}

omit [Fintype ι] in
theorem continuous_eval_pointOf (δ : MvPolynomial (Fin (n + 1) × ι) 𝕜) :
    Continuous fun q : Matrix (Fin n) ι 𝕜 × (ι → 𝕜) => eval (pointOf q.1 q.2) δ := by
  refine (MvPolynomial.continuous_eval δ).comp (continuous_pi fun ⟨i, v⟩ => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [pointOf_last]
    exact (continuous_apply v).comp continuous_snd
  · simp only [pointOf_castSucc]
    exact (continuous_fst.matrix_elem i v)

variable [T1Space 𝕜] [PerfectSpace 𝕜]

omit [Fintype ι] in
/-- **Nonvanishing sets of polynomials in the coefficients.** Let `δ ≠ 0` be a polynomial in the
coefficients of `n` linear forms `Θ` and of a linear form `ℓ` over a topological field without
isolated points. The matrices `Θ` such that `δ (Θ, ℓ) ≠ 0` for some `ℓ` are an open dense set, and
for each of them the forms `ℓ` with `δ (Θ, ℓ) ≠ 0` are an open dense set. -/
theorem exists_isOpen_dense_of_polynomial {δ : MvPolynomial (Fin (n + 1) × ι) 𝕜} (hδ : δ ≠ 0) :
    ∃ 𝓤 : Set (Matrix (Fin n) ι 𝕜), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤, ∃ 𝓛 : Set (ι → 𝕜),
      IsOpen 𝓛 ∧ Dense 𝓛 ∧ ∀ c ∈ 𝓛, eval (pointOf Θ c) δ ≠ 0 := by
  have hcont := continuous_eval_pointOf δ
  refine ⟨Prod.fst '' {q : Matrix (Fin n) ι 𝕜 × (ι → 𝕜) | eval (pointOf q.1 q.2) δ ≠ 0},
    isOpenMap_fst _ (isOpen_ne.preimage hcont), ?_, ?_⟩
  · let f : (Fin (n + 1) × ι → 𝕜) → Matrix (Fin n) ι 𝕜 := fun y i v => y (i.castSucc, v)
    have hf : Continuous f := continuous_pi fun i => continuous_pi fun v => continuous_apply _
    have hsurj : Function.Surjective f := fun Θ => ⟨pointOf Θ 0, by
      ext i v
      exact pointOf_castSucc Θ 0 i v⟩
    refine (hsurj.denseRange.dense_image hf (dense_setOf_eval_ne_zero δ hδ)).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(f y, fun v => y (Fin.last _, v)), ?_, rfl⟩
    change eval (pointOf (f y) fun v => y (Fin.last _, v)) δ ≠ 0
    rwa [pointOf_eta]
  · rintro _ ⟨⟨Θ, c₀⟩, h0, rfl⟩
    refine ⟨{c | eval (pointOf Θ c) δ ≠ 0},
      isOpen_ne.preimage (hcont.comp (Continuous.prodMk_right Θ)), ?_, fun c hc => hc⟩
    -- The polynomial in the coefficients of the form for a fixed matrix.
    let p : MvPolynomial ι 𝕜 := aeval (fun q : Fin (n + 1) × ι =>
      pointOf (fun i v => (C (Θ i v) : MvPolynomial ι 𝕜)) X q) δ
    have hp : ∀ c, eval c p = eval (pointOf Θ c) δ := fun c => by
      have h1 := map_aeval (R := 𝕜) (fun q : Fin (n + 1) × ι =>
        pointOf (fun i v => (C (Θ i v) : MvPolynomial ι 𝕜)) X q) (eval c) δ
      rw [h1, coe_eval₂Hom]
      have h2 : (eval c).comp (algebraMap 𝕜 (MvPolynomial ι 𝕜)) = RingHom.id 𝕜 := by
        ext r
        exact eval_C r
      rw [h2]
      change eval₂ _ _ δ = eval₂ _ _ δ
      congr 1
      funext ⟨i, v⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [pointOf_last Θ]
        exact (congrArg (eval c) (pointOf_last _ _ v)).trans (eval_X v)
      · rw [pointOf_castSucc Θ]
        exact (congrArg (eval c) (pointOf_castSucc _ _ i v)).trans (eval_C _)
    have hp0 : p ≠ 0 := by
      intro h1
      have h2 := hp c₀
      rw [h1, map_zero] at h2
      exact h0 h2.symm
    have h3 := dense_setOf_eval_ne_zero p hp0
    simpa only [hp] using h3

end Topology

end TopComb.GenericLefschetz
