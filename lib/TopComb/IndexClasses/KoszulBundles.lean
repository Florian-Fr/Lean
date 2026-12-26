module

public import TopComb.IndexClasses.KoszulOperators
public import TopComb.IndexClasses.SeriesCoefficients
public import TopComb.IndexClasses.TensorLines

@[expose] public section

/-!
# A bundle over `ℂPᴺ` that is trivial off each point

Let `N > 0` be even. On `ℂPᴺ` let `E_S`, `S ⊆ {1, …, N}`, be the line bundle of the tensor products
with the factor `u` at the places of `S`, for the line of `u`. The bundle `ξ` is the sum of the
`E_S` with `|S|` even and of a complement of the sum of the `E_S` with `|S|` odd. By the Koszul
operators, `ξ` is trivial on the complement of a point, for each point of a dense open set; by the
multiplicativity of the classes, its class in the top degree is not zero
(`TopComb.IndexClasses.exists_koszulBundle`).
-/

noncomputable section

open Set Function Topology Module Filter PowerSeries
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry
open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate

namespace TopComb.IndexClasses

/-- **Maps out of a projective space** from maps on the unit vectors. -/
theorem exists_descent {m : ℕ} {Y : Type} [TopologicalSpace Y] {F : ComplexEuclidean m → Y}
    (hF : Continuous F) (h : ∀ u (c : ℂ), ‖u‖ = 1 → ‖c‖ = 1 → F (c • u) = F u) :
    ∃ G : C(ComplexLines m, Y), ∀ u (hu : u ≠ 0), ‖u‖ = 1 → G (.mk ℂ u hu) = F u := by
  choose φ hφ hφ' hL using fun L : ComplexLines m ↦ exists_unit L
  have key (u) (hu : u ≠ 0) (h₁ : ‖u‖ = 1) : F (φ (.mk ℂ u hu)) = F u := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (hφ _) hu).1 (hL (.mk ℂ u hu)).symm
    rw [← hc]
    refine h u c h₁ ?_
    have := congrArg norm hc
    rwa [norm_smul, h₁, hφ', mul_one] at this
  have h₂ : (fun L ↦ F (φ L)) ∘ Projectivization.mk' ℂ =
      fun v : {v : ComplexEuclidean m // v ≠ 0} ↦ F ((‖v.1‖⁻¹ : ℂ) • v.1) := funext fun v ↦ by
    have h₃ : (‖v.1‖⁻¹ : ℂ) ≠ 0 := inv_ne_zero (by simpa using v.2)
    have h₄ : ‖(‖v.1‖⁻¹ : ℂ) • v.1‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)]
    refine (congrArg (fun L ↦ F (φ L)) ?_).trans (key _ (smul_ne_zero h₃ v.2) h₄)
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ v.2 _).2 ⟨(‖v.1‖ : ℂ), by
      rw [smul_smul, mul_inv_cancel₀ (by simpa using v.2), one_smul]⟩
  have h₃ : Continuous fun v : {v : ComplexEuclidean m // v ≠ 0} ↦ F ((‖v.1‖⁻¹ : ℂ) • v.1) := by
    have h₄ : Continuous fun v : {v : ComplexEuclidean m // v ≠ 0} ↦ (‖v.1‖⁻¹ : ℂ) :=
      ((Complex.continuous_ofReal.comp continuous_norm).comp continuous_subtype_val).inv₀
        fun v ↦ by simpa using v.2
    exact hF.comp (h₄.smul continuous_subtype_val)
  exact ⟨⟨fun L ↦ F (φ L), Projectivization.isOpenQuotientMap_mk'.isQuotientMap.continuous_iff.2
    (h₂ ▸ h₃)⟩, key⟩

section Blocks

variable {K : Type} [TopologicalSpace K] {ι W : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The operator `Q` on the copy with the number `i`. -/
def blk (i : ι) (Q : C(K, W →L[ℂ] W)) : C(K, (ι → W) →L[ℂ] (ι → W)) :=
  ⟨fun x ↦ (ContinuousLinearMap.single ℂ (fun _ : ι ↦ W) i).comp
    ((Q x).comp (ContinuousLinearMap.proj i)), by fun_prop⟩

theorem blk_apply (i : ι) (Q : C(K, W →L[ℂ] W)) (x : K) (φ : ι → W) :
    blk i Q x φ = Pi.single i (Q x (φ i)) := rfl

theorem isIdempotentElem_blk (i : ι) {Q : C(K, W →L[ℂ] W)} (hQ : ∀ x, IsIdempotentElem (Q x))
    (x : K) : IsIdempotentElem (blk i Q x) := ContinuousLinearMap.ext fun φ ↦ by
  change blk i Q x (blk i Q x φ) = _
  rw [blk_apply, blk_apply, Pi.single_eq_same]
  exact congrArg (Pi.single i) (congrArg (fun T : W →L[ℂ] W ↦ T (φ i)) (hQ x))

theorem blk_blk {i j : ι} (h : i ≠ j) (Q Q' : C(K, W →L[ℂ] W)) (x : K) (φ : ι → W) :
    blk i Q x (blk j Q' x φ) = 0 := by
  rw [blk_apply, blk_apply, Pi.single_eq_of_ne h, map_zero, Pi.single_zero]

theorem ccls_blk [CompactSpace K] [PathConnectedSpace K] [FiniteDimensional ℂ W] (i : ι)
    {Q : C(K, W →L[ℂ] W)} (hQ : ∀ x, IsIdempotentElem (Q x)) (d : ℕ) :
    ccls (blk i Q) (isIdempotentElem_blk i hQ) d = ccls Q hQ d :=
  ccls_eq_of_iso _ _
    { T := .const K ((ContinuousLinearMap.proj i : (ι → W) →L[ℂ] W).restrictScalars ℝ)
      T' := .const K ((ContinuousLinearMap.single ℂ (fun _ : ι ↦ W) i).restrictScalars ℝ)
      proj_apply := fun x v ↦ by
        change Q x v = blk i Q x (Pi.single i v) i
        rw [blk_apply, Pi.single_eq_same, Pi.single_eq_same]
      inv_apply := fun x φ h ↦ by
        change blk i Q x φ = φ at h
        change Pi.single i (φ i) = φ
        rw [← h, blk_apply, Pi.single_eq_same]
      bounded := ⟨‖(ContinuousLinearMap.single ℂ (fun _ : ι ↦ W) i).restrictScalars ℝ‖,
        fun _ ↦ le_rfl⟩ } d

end Blocks

variable {N : ℕ}

/-- The sum of copies of the tensor power, one for each set `S`. -/
abbrev KSum (N : ℕ) : Type := Finset (Fin N) → ComplexEuclidean (tdim N N + 1)

/-- The projection onto the line of the tensor product with the factor `u` at the places of `S`. -/
def tensorProj (S : Finset (Fin N)) :
    C(ComplexLines (N + 1),
      ComplexEuclidean (tdim N N + 1) →L[ℂ] ComplexEuclidean (tdim N N + 1)) :=
  (lineProj (tdim N N + 1)).comp (tensorLine N S)

theorem isIdempotentElem_tensorProj (S : Finset (Fin N)) (L : ComplexLines (N + 1)) :
    IsIdempotentElem (tensorProj S L) := isIdempotentElem_lineProj _

theorem tensorProj_mk (S : Finset (Fin N)) {u : ComplexEuclidean (N + 1)} (hu : ‖u‖ = 1)
    (h : u ≠ 0) (v : ComplexEuclidean (tdim N N + 1)) :
    tensorProj S (.mk ℂ u h) v = ⟪tens (legs S u), v⟫_ℂ • tens (legs S u) := by
  have h₁ : ‖tens (legs S u)‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_tens_legs S hu]
    simp
  change lineProj _ (tensorLine N S (.mk ℂ u h)) v = _
  rw [tensorLine_mk, lineProj_mk h₁]

/-- The operator that is the projection on the copies with an even number and the complementary
projection on the copies with an odd number. -/
theorem exists_family (hN : N ≠ 0) (hN' : Even N) :
    ∃ (P : C(ComplexLines (N + 1), KSum N →L[ℂ] KSum N)) (hP : ∀ L, IsIdempotentElem (P L)),
      (∀ L φ S, P L φ S = if Even S.card then tensorProj S L (φ S) else
        φ S - tensorProj S L (φ S)) ∧ ccls P hP (N * 2) ≠ 0 := by
  obtain ⟨F, hF₀, hF₁, hF⟩ := exists_series (tdim N N)
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  -- the series of the line bundles
  have hs (S : Finset (Fin N)) : HasSeries (ccls (tensorProj S) (isIdempotentElem_tensorProj S))
      (tautClass N) (rescale (S.card : ℝ) F) := by
    have h : HasSeries (ccls (tensorProj S) (isIdempotentElem_tensorProj S))
        (absPull (tensorLine N {i₀}) 2 (tautClass (tdim N N))) (rescale (S.card : ℝ) F) := by
      have h₁ := hF.absPull (absPull_tensorLine hN S i₀ _)
      refine fun k ↦ Eq.trans ?_ (h₁ k)
      exact ccls_comp isIdempotentElem_lineProj (tensorLine N S) _
    exact hasSeries_of_eq_or_neg (absPull_tensorLine_singleton (m := N) i₀)
      (fun k hk ↦ by rw [coeff_rescale, hF₁ k hk, mul_zero]) h
  let A (S : Finset (Fin N)) := blk S (tensorProj S)
  have hA (S) (L) : IsIdempotentElem (A S L) :=
    isIdempotentElem_blk S (isIdempotentElem_tensorProj S) L
  have hsA (S) : HasSeries (ccls (A S) (hA S)) (tautClass N) (rescale (S.card : ℝ) F) := fun k ↦
    (ccls_blk S (isIdempotentElem_tensorProj S) _).trans (hs S k)
  let I : C(ComplexLines (N + 1),
    ComplexEuclidean (tdim N N + 1) →L[ℂ] ComplexEuclidean (tdim N N + 1)) := .const _ 1
  have hI (L) : IsIdempotentElem (I L) := ContinuousLinearMap.ext fun _ ↦ rfl
  let B (S : Finset (Fin N)) := blk S (if Even S.card then I else tensorProj S)
  have hB' (S : Finset (Fin N)) (L) :
      IsIdempotentElem ((if Even S.card then I else tensorProj S) L) := by
    split_ifs
    · exact hI L
    · exact isIdempotentElem_tensorProj S L
  have hB (S) (L) : IsIdempotentElem (B S L) := isIdempotentElem_blk S (hB' S) L
  have hsB (S : Finset (Fin N)) : HasSeries (ccls (B S) (hB S)) (tautClass N)
      (if Even S.card then 1 else rescale (S.card : ℝ) F) := fun k ↦ by
    refine (ccls_blk S (hB' S) _).trans ?_
    revert k
    change HasSeries (ccls _ (hB' S)) _ _
    have h (Q) (hQ : ∀ x, IsIdempotentElem (Q x))
        (h : Q = if Even S.card then I else tensorProj S) :
        HasSeries (ccls Q hQ) (tautClass N)
          (if Even S.card then 1 else rescale (S.card : ℝ) F) := by
      split_ifs at h ⊢
      · subst h
        exact hasSeries_of_eq_zero (ccls_zero _) (fun d hd ↦ ccls_one _ (fun _ _ ↦ rfl) hd) _
      · subst h
        exact hs S
    exact h _ _ rfl
  obtain ⟨hR, hsR⟩ := hasSeries_ccls_sum Finset.univ hB (fun i j h ↦ blk_blk h _ _) hsB
  obtain ⟨hQ, hsQ⟩ := hasSeries_ccls_sum (Finset.univ.filter fun S : Finset (Fin N) ↦ Even S.card)
    hA (fun i j h ↦ blk_blk h _ _) hsA
  set R := ∑ S, B S with hRdef
  set Q := ∑ S with Even S.card, A S with hQdef
  have hR' (L φ) (S : Finset (Fin N)) : R L φ S =
      if Even S.card then φ S else tensorProj S L (φ S) := by
    rw [hRdef, sum_fam_apply, Finset.sum_apply, Finset.sum_eq_single S]
    · rw [blk_apply, Pi.single_eq_same]
      split_ifs <;> rfl
    · intro T _ hT
      rw [blk_apply, Pi.single_eq_of_ne hT.symm]
    · exact fun h ↦ (h (Finset.mem_univ S)).elim
  have hQ' (L φ) (S : Finset (Fin N)) : Q L φ S =
      if Even S.card then tensorProj S L (φ S) else 0 := by
    rw [hQdef, sum_fam_apply, Finset.sum_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single S]
      · rw [blk_apply, Pi.single_eq_same]
      · intro T _ hT
        rw [blk_apply, Pi.single_eq_of_ne hT.symm]
      · exact fun h' ↦ (h' (Finset.mem_filter.2 ⟨Finset.mem_univ S, h⟩)).elim
    · refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [blk_apply, Pi.single_eq_of_ne]
      rintro rfl
      exact h (Finset.mem_filter.1 hT).2
  have hid (S : Finset (Fin N)) (L) (v) : tensorProj S L (tensorProj S L v) = tensorProj S L v :=
    congrArg (fun T : _ →L[ℂ] _ ↦ T v) (isIdempotentElem_tensorProj S L)
  let C : C(ComplexLines (N + 1), KSum N →L[ℂ] KSum N) := .const _ 1 - R
  have hC' (L φ) (S : Finset (Fin N)) : C L φ S =
      if Even S.card then 0 else φ S - tensorProj S L (φ S) := by
    change φ S - R L φ S = _
    rw [hR']
    split_ifs
    · exact sub_self _
    · rfl
  have hC (L) : IsIdempotentElem (C L) := ContinuousLinearMap.ext fun φ ↦ funext fun S ↦ by
    change C L (C L φ) S = C L φ S
    rw [hC', hC']
    split_ifs
    · rfl
    · rw [map_sub, hid, sub_self, sub_zero]
  have hsC := hasSeries_ccls_inv hC hR (fun L φ ↦ sub_add_cancel φ (R L φ)) (g := _) (by
    rw [map_prod]
    refine Finset.prod_eq_one fun S _ ↦ ?_
    split_ifs
    · exact map_one _
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
        hF₀, pow_zero, mul_one]) hsR
  let P : C(ComplexLines (N + 1), KSum N →L[ℂ] KSum N) := addFam Q C
  have hP' (L φ) (S : Finset (Fin N)) : P L φ S = if Even S.card then tensorProj S L (φ S) else
        φ S - tensorProj S L (φ S) := by
    change Q L φ S + C L φ S = _
    rw [hQ', hC']
    split_ifs
    · exact add_zero _
    · exact zero_add _
  have hP (L) : IsIdempotentElem (P L) := ContinuousLinearMap.ext fun φ ↦ funext fun S ↦ by
    change P L (P L φ) S = P L φ S
    rw [hP', hP']
    split_ifs
    · exact hid _ _ _
    · rw [map_sub, hid, sub_self, sub_zero]
  refine ⟨P, hP, hP', ?_⟩
  have hsP := hsQ.cup hsC (ccls_odd hC)
  have h₁ := (ccls_add hQ hC hP (fun _ _ ↦ rfl) (fun L φ ↦ funext fun S ↦ by
    rw [hQ', hC']; split_ifs <;> simp) (fun L φ ↦ funext fun S ↦ by
    rw [hC', hQ']; split_ifs <;> simp) (N * 2)).trans (hsP N)
  rw [h₁]
  refine smul_ne_zero ?_ (cupPow_tautClass_ne_zero le_rfl)
  have h₂ : (∏ S : Finset (Fin N) with Even S.card, rescale (S.card : ℝ) F) *
      (∏ S : Finset (Fin N), if Even S.card then 1 else rescale (S.card : ℝ) F)⁻¹ =
        altProd F N := by
    rw [altProd, Finset.prod_ite, Finset.prod_const_one, one_mul]
  rw [h₂]
  have hd : N ≤ tdim N N := by
    have := (Nat.lt_two_pow_self (n := N)).trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ N + 1) N)
    rw [tdim]
    omega
  refine coeff_altProd_ne_zero hN hN' hF₀ fun m hm ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm₀
  · simp [hF₀]
  · exact coeff_inv_pow_eq hm₀ hF₀ (hasSeries_of_le (hm.trans hd) hF₁ hF)

/-- The line of the vector `(1, c)`. -/
def center (c : Fin N → ℂ) : ComplexLines (N + 1) :=
  .mk ℂ (WithLp.toLp 2 (Fin.cons 1 c)) fun h ↦ one_ne_zero (α := ℂ) (congrArg (fun v ↦ v 0) h)

/-- The coordinates of a vector relative to the vector `(1, c)`. -/
def rel (c : Fin N → ℂ) (u : ComplexEuclidean (N + 1)) (i : Fin N) : ℂ := u i.succ - c i * u 0

theorem eq_center {c : Fin N → ℂ} {u : ComplexEuclidean (N + 1)} (hu : u ≠ 0)
    (h : ∀ i, rel c u i = 0) : Projectivization.mk ℂ u hu = center c := by
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ hu _).2 ⟨u 0, PiLp.ext fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact mul_one _
  · exact (mul_comm _ _).trans (sub_eq_zero.1 (h i)).symm

theorem continuous_tens_legs (S : Finset (Fin N)) :
    Continuous fun u : ComplexEuclidean (N + 1) ↦ tens (legs S u) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_finsetProd _
    fun i _ ↦ ?_)
  unfold legs
  split_ifs <;> fun_prop

/-- **The Koszul operator of a line.** -/
theorem exists_koszul (c : Fin N → ℂ) : ∃ D : C(ComplexLines (N + 1), KSum N →L[ℂ] KSum N),
    ∀ u (hu : u ≠ 0), ‖u‖ = 1 → D (.mk ℂ u hu) = koszul (rel c u) fun S ↦ tens (legs S u) := by
  let F (u : ComplexEuclidean (N + 1)) : KSum N →L[ℂ] KSum N :=
    koszul (rel c u) fun S ↦ tens (legs S u)
  have hc : Continuous fun u : ComplexEuclidean (N + 1) ↦ rel c u := continuous_pi fun i ↦ by
    unfold rel
    fun_prop
  have hw : Continuous fun u : ComplexEuclidean (N + 1) ↦ fun S : Finset (Fin N) ↦
    tens (legs S u) := continuous_pi continuous_tens_legs
  have hF : Continuous F := (continuous_koszul (W := ComplexEuclidean (tdim N N + 1))).comp
    (f := fun u ↦ (rel c u, fun S ↦ tens (legs S u))) (hc.prodMk hw)
  refine exists_descent hF fun u a hu ha ↦ ?_
  have h : rel c (a • u) = a • rel c u := funext fun i ↦ by
    simp only [rel, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact (congrArg₂ koszul h (funext fun S ↦ tens_legs_smul S a u)).trans (koszul_smul ha _ _)

/-- **The bundle of the Koszul operators.** Let `N > 0` be even. There is an oriented bundle over
`ℂPᴺ` with a nonzero class in the top degree, and with trivializations on the complement of the line
of `(1, c)` for each `c ∈ ℂᴺ`; they are given by involutions that exchange the fibres with a fixed
subspace. -/
theorem exists_koszulBundle (hN : N ≠ 0) (hN' : Even N) :
    ∃ ξ : OrBundle (ComplexLines (N + 1)), ξ.cls (N * 2) ≠ 0 ∧ ∃ V : Submodule ℝ ξ.E, V ≠ ⊥ ∧
      ∀ c : Fin N → ℂ, ∃ U : C({L // L ≠ center c}, ξ.E →L[ℝ] ξ.E),
        ∀ L, (∀ v ∈ V, ξ.P L.1 (U L v) = U L v) ∧ (∀ z, ξ.P L.1 z = z → U L z ∈ V) ∧
          ∀ v, U L (U L v) = v := by
  obtain ⟨P, hP, hP', hcls⟩ := exists_family hN hN'
  let V : Submodule ℝ (KSum N) :=
    { carrier := {φ | ∀ S, Even S.card → φ S = 0}
      add_mem' := fun h h' S hS ↦ by rw [Pi.add_apply, h S hS, h' S hS, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun a φ h S hS ↦ by rw [Pi.smul_apply, h S hS, smul_zero] }
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have hV : V ≠ ⊥ := fun h ↦ by
    have h₁ : (Pi.single {i₀} (bas 0) : KSum N) ∈ V := fun S hS ↦ Pi.single_eq_of_ne (by
      rintro rfl
      simp at hS) _
    rw [h, Submodule.mem_bot] at h₁
    have h₂ := congrFun h₁ {i₀}
    rw [Pi.single_eq_same] at h₂
    exact one_ne_zero (α := ℂ) (by simpa using congrArg (fun v ↦ v 0) h₂)
  have key (c : Fin N → ℂ) : ∃ U : C({L // L ≠ center c}, KSum N →L[ℂ] KSum N),
      ∀ L, (∀ φ, U L (U L φ) = φ) ∧
        ∀ φ, P L.1 (U L φ) = U L (fun S ↦ if Even S.card then 0 else φ S) := by
    obtain ⟨D, hD⟩ := exists_koszul c
    obtain ⟨s, hs⟩ := exists_descent (F := fun u ↦ ∑ i, ‖rel c u i‖ ^ 2) (by
      unfold rel; fun_prop) (fun u a hu ha ↦ Finset.sum_congr rfl fun i _ ↦ by
        have : rel c (a • u) i = a * rel c u i := by
          simp only [rel, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [this, norm_mul, ha, one_mul])
    have hs₀ (L : {L // L ≠ center c}) : 0 < s L.1 := by
      obtain ⟨u, h, hu, hL⟩ := exists_unit L.1
      rw [hL, hs u h hu]
      refine lt_of_le_of_ne (by positivity) fun h₀ ↦ L.2 (hL.trans (eq_center h fun i ↦ ?_))
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 h₀.symm i
        (Finset.mem_univ i)
      simpa using this
    let E : C(ComplexLines (N + 1), KSum N →L[ℂ] KSum N) :=
      ⟨fun L ↦ ContinuousLinearMap.pi fun S ↦ (tensorProj S L).comp (ContinuousLinearMap.proj S),
        continuous_clm_apply.2 fun φ ↦ continuous_pi fun S ↦
          ((tensorProj S).continuous.clm_apply continuous_const)⟩
    refine ⟨⟨fun L ↦ (((√(s L.1))⁻¹ : ℝ) : ℂ) • D L.1 + 1 - E L.1, ?_⟩, fun L ↦ ?_⟩
    · have h₁ : Continuous fun L : {L // L ≠ center c} ↦ (((√(s L.1))⁻¹ : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp
          (s.continuous.comp continuous_subtype_val)).inv₀ fun L ↦ (Real.sqrt_pos.2 (hs₀ L)).ne')
      exact ((h₁.smul (D.continuous.comp continuous_subtype_val)).add continuous_const).sub
        (E.continuous.comp continuous_subtype_val)
    · obtain ⟨u, h, hu, hL⟩ := exists_unit L.1
      have h₁ := koszul_involution (z := rel c u) (w := fun S ↦ tens (legs S u))
        (fun S ↦ inner_tens_legs S hu) (s := (((√(s L.1))⁻¹ : ℝ) : ℂ)) (E := E L.1) (N := P L.1) ?_
        (fun φ S ↦ by
          change tensorProj S L.1 (φ S) = _
          rw [hL, tensorProj_mk S hu]) (fun φ S ↦ hP' L.1 φ S)
      · rw [← hD u h hu, ← hL] at h₁
        exact h₁
      · have h₂ : ∑ i, rel c u i * conj (rel c u i) = ((s L.1 : ℝ) : ℂ) := by
          rw [hL, hs u h hu]
          push_cast
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            simp
        rw [h₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (hs₀ L).le, inv_mul_cancel₀ (hs₀ L).ne', Complex.ofReal_one]
  -- the rank of the bundle
  have hn (c : Fin N → ℂ) (U : C({L // L ≠ center c}, KSum N →L[ℂ] KSum N))
      (hU : ∀ L, (∀ φ, U L (U L φ) = φ) ∧
        ∀ φ, P L.1 (U L φ) = U L (fun S ↦ if Even S.card then 0 else φ S)) (L) :
      (∀ v ∈ V, P L.1 (U L v) = U L v) ∧ (∀ z, P L.1 z = z → U L z ∈ V) := by
    have h (v) (hv : v ∈ V) : (fun S ↦ if Even S.card then 0 else v S) = v := funext fun S ↦ by
      split_ifs with hS
      · exact (hv S hS).symm
      · rfl
    refine ⟨fun v hv ↦ by rw [(hU L).2, h v hv], fun z hz S hS ↦ ?_⟩
    have h₁ := (hU L).2 (U L z)
    rw [(hU L).1, hz] at h₁
    have h₂ := congrArg (U L) h₁
    rw [(hU L).1] at h₂
    rw [h₂]
    exact ite_eq_left hS
  obtain ⟨L₀, hL₀⟩ : ∃ L : ComplexLines (N + 1), L ≠ center 0 := by
    refine ⟨axisLine i₀.succ, fun h ↦ ?_⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
    have h₁ := congrArg (fun v : ComplexEuclidean (N + 1) ↦ v i₀.succ) ha
    simp at h₁
  have hr₀ : finrank ℂ (P L₀ : KSum N →ₗ[ℂ] KSum N).range ≠ 0 := fun h ↦ by
    obtain ⟨v, hv, hv₀⟩ := V.exists_mem_ne_zero_of_ne_bot hV
    obtain ⟨U, hU⟩ := key 0
    have h₁ : U ⟨L₀, hL₀⟩ v ∈ (P L₀ : KSum N →ₗ[ℂ] KSum N).range :=
      ⟨_, (hn 0 U hU ⟨L₀, hL₀⟩).1 v hv⟩
    rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at h₁
    refine hv₀ ?_
    rw [← (hU ⟨L₀, hL₀⟩).1 v, h₁, map_zero]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr₀
  let ξ : OrBundle (ComplexLines (N + 1)) := .ofComplex P hP (exists_bound_of_compact _) (k := k)
    fun L ↦ (finrank_range_eq hP L L₀).trans hk
  refine ⟨ξ, ?_, V, hV, fun c ↦ ?_⟩
  · rwa [cls_eq_ccls hP (ξ := ξ) (.ofEquiv (.refl ℝ (KSum N)) fun _ _ ↦ rfl)]
  · obtain ⟨U, hU⟩ := key c
    let U' : C({L // L ≠ center c}, KSum N →L[ℝ] KSum N) := realFam U
    exact ⟨U', fun L ↦ ⟨(hn c U hU L).1, (hn c U hU L).2, (hU L).1⟩⟩

end TopComb.IndexClasses
