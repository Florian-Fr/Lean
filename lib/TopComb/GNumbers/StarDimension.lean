module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TopComb.GNumbers.Stars

/-!
# The affine stresses of a star and of a link

Let `L` be a finite complex and `σ` a face of `L` with `t ≤ d` vertices.

* `TopComb.GNumbers.finrank_stressPiece_closedStar`: **the cone lemma for dimensions**: for all `i`
  the space of affine `i`-stresses of the closed star of `σ` with `d + 2` generic linear forms and
  the space of affine `i`-stresses of the link of `σ` with `d + 2 - t` generic linear forms have the
  same dimension.
* `TopComb.GNumbers.finrank_quotientPiece_map`: the dimensions of the graded pieces of a quotient of
  a polynomial ring do not change under an extension of the field.
* `TopComb.GNumbers.elimHom_mem_iff`: the elimination of the variables of `σ` identifies the
  quotient for the star with the quotient for the link.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers

universe u v

/-! ### Extensions of the field -/

section Extension

variable {ι F E : Type*} [Field F] [Field E]

/-- The graded pieces of a quotient are spanned by the classes of the monomials. -/
theorem span_range_monomial (I : Ideal (MvPolynomial ι F)) (i : ℕ) :
    Submodule.span F (Set.range fun m : {m : ι →₀ ℕ // m.degree = i} =>
      (I.restrictScalars F).mkQ (monomial m.1 1)) = quotientPiece I i := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨m, rfl⟩
    exact ⟨_, isHomogeneous_monomial _ m.2, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have h1 : monomial m (p.coeff m) = p.coeff m • (monomial m 1 : MvPolynomial ι F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨m, not_imp_comm.mp (IsHomogeneous.coeff_eq_zero hp) (mem_support_iff.mp hm)⟩, rfl⟩)

/-- **Extension of the field**: the dimensions of the graded pieces of a quotient of a polynomial
ring do not change under an extension of the field. -/
theorem finrank_quotientPiece_map (j : F →+* E) (I : Ideal (MvPolynomial ι F)) (i : ℕ) :
    finrank E (quotientPiece (I.map (map j)) i) = finrank F (quotientPiece I i) := by
  classical
  set v : {m : ι →₀ ℕ // m.degree = i} → MvPolynomial ι F ⧸ I.restrictScalars F := fun m =>
    (I.restrictScalars F).mkQ (monomial m.1 1) with hv
  set v' : {m : ι →₀ ℕ // m.degree = i} →
    MvPolynomial ι E ⧸ (I.map (map j)).restrictScalars E := fun m =>
    ((I.map (map j)).restrictScalars E).mkQ (monomial m.1 1) with hv'
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' F v
  -- The classes over the larger field are independent.
  have hli' : LinearIndependent E (v' ∘ a) := by
    rw [linearIndependent_iff]
    intro l hl
    ext s
    obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Basis.span hli).coord s)
    have hf' (t : κ) : f (v (a t)) = if t = s then 1 else 0 := by
      have h1 : v (a t) = (Basis.span hli t : MvPolynomial ι F ⧸ I.restrictScalars F) :=
        congrArg Subtype.val (Basis.span_apply hli t).symm
      have h2 := LinearMap.congr_fun hf (Basis.span hli t)
      rw [h1]
      refine h2.trans ?_
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    have h1 : l.sum (fun t x => x • (monomial (a t).1 1 : MvPolynomial ι E)) ∈ I.map (map j) := by
      refine mkQ_eq_zero_iff.mp ?_
      rw [Finsupp.linearCombination_apply] at hl
      rw [Finsupp.sum, map_sum]
      simp only [map_smul]
      exact hl
    have h2 := extendFunctional_eq_zero (f := f ∘ₗ (I.restrictScalars F).mkQ) (j := j)
      (fun p hp => (congrArg f (mkQ_eq_zero_iff.mpr hp)).trans (map_zero f)) h1
    rw [Finsupp.sum, map_sum] at h2
    have h3 (t : κ) : extendFunctional (f ∘ₗ (I.restrictScalars F).mkQ) j
        (l t • (monomial (a t).1 1 : MvPolynomial ι E)) = if t = s then l t else 0 := by
      rw [map_smul, extendFunctional_monomial, one_mul, smul_eq_mul]
      refine (congrArg (l t * j ·) (hf' t)).trans ?_
      split_ifs
      · rw [map_one, mul_one]
      · rw [map_zero, mul_zero]
    simp only [h3] at h2
    rw [Finset.sum_ite_eq' l.support s] at h2
    by_contra h4
    rw [ite_eq_left (Finsupp.mem_support_iff.mpr h4)] at h2
    exact h4 h2
  -- They span the graded piece.
  have hspan' : Submodule.span E (Set.range (v' ∘ a)) = Submodule.span E (Set.range v') := by
    refine le_antisymm (Submodule.span_mono (Set.range_comp_subset_range a v'))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨m, rfl⟩
    have h1 : v m ∈ Submodule.span F (Set.range (v ∘ a)) :=
      hspan ▸ Submodule.subset_span ⟨m, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
    have h2 : monomial m.1 1 - ∑ t ∈ c.support, c t • (monomial (a t).1 1 : MvPolynomial ι F) ∈
        I := by
      refine mkQ_eq_zero_iff.mp ?_
      rw [map_sub, map_sum, sub_eq_zero]
      simp only [map_smul]
      exact hc.symm
    have h3 := mkQ_eq_zero_iff.mpr (Ideal.mem_map_of_mem (map j) h2)
    rw [map_sub, map_monomial, j.map_one, map_sub, sub_eq_zero] at h3
    have h4 : v' m = _ := h3
    rw [SetLike.mem_coe, h4, map_sum, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [smul_eq_C_mul, map_mul, map_C, map_monomial, j.map_one, ← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  rw [← span_range_monomial, ← span_range_monomial]
  change finrank E (Submodule.span E (Set.range v')) = finrank F (Submodule.span F (Set.range v))
  rw [← hspan, ← hspan', finrank_eq_nat_card_basis (Basis.span hli),
    finrank_eq_nat_card_basis (Basis.span hli')]

end Extension

/-! ### The quotients for the star and for the link -/

section Elimination

variable {ι κ κ' R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] [DecidableEq κ']
  [CommRing R] {σ : Finset ι} {L : PreAbstractSimplicialComplex ι}

/-- The linear forms after elimination: `x_v - ∑ b_{v,u} x_u` for `v ∈ σ` and `∑ c_{s,u} x_u`, with
the sums over `u ∉ σ`. -/
noncomputable def elimForm (σ : Finset ι) (b : ι → ι → R) (c : κ' → ι → R) :
    σ ⊕ κ' → MvPolynomial ι R :=
  Sum.elim (fun v => X v.1 - ∑ u ∈ σᶜ, C (b v.1 u) * X u) fun s => ∑ u ∈ σᶜ, C (c s u) * X u

omit [Fintype κ] [DecidableEq κ'] in
/-- The rows of the matrix `elimMatrix` are combinations of the linear forms after elimination. -/
theorem sum_elimMatrix (g : κ → ι ⊕ κ' → R) (b : ι → ι → R) (c : κ' → ι → R) (r : κ) :
    ∑ v, C (elimMatrix σ g b c r v) * X v =
      ∑ y, C (g r (Sum.map Subtype.val id y)) * elimForm σ b c y := by
  have h1 : ∑ v ∈ σ, C (elimMatrix σ g b c r v) * (X v : MvPolynomial ι R) =
      ∑ v ∈ σ, C (g r (.inl v)) * X v :=
    Finset.sum_congr rfl fun v hv => by rw [elimMatrix, ite_eq_left hv]
  have h2 : ∑ u ∈ σᶜ, C (elimMatrix σ g b c r u) * (X u : MvPolynomial ι R) =
      ∑ s, C (g r (.inr s)) * ∑ u ∈ σᶜ, C (c s u) * X u -
        ∑ v ∈ σ, C (g r (.inl v)) * ∑ u ∈ σᶜ, C (b v u) * X u := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := σ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [elimMatrix, ite_eq_right (Finset.mem_compl.mp hu), C_sub, map_sum, map_sum, sub_mul,
      Finset.sum_mul, Finset.sum_mul]
    simp only [C_mul, mul_assoc]
  rw [← Finset.sum_add_sum_compl σ, h1, h2, Fintype.sum_sum_type]
  simp only [elimForm, Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, mul_sub,
    Finset.sum_sub_distrib]
  rw [Finset.sum_coe_sort σ fun v => C (g r (.inl v)) * (X v : MvPolynomial ι R),
    Finset.sum_coe_sort σ fun v => C (g r (.inl v)) * ∑ u ∈ σᶜ, C (b v u) * X u]
  ring

/-- The substitution of zero for the variables of `σ`. -/
noncomputable def killHom (σ : Finset ι) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval fun v => if v ∈ σ then 0 else X v

omit [Fintype ι] in
theorem killHom_X_of_mem {v : ι} (hv : v ∈ σ) : killHom (R := R) σ (X v) = 0 := by
  rw [killHom, aeval_X, ite_eq_left hv]

omit [Fintype ι] in
theorem killHom_X_of_notMem {v : ι} (hv : v ∉ σ) : killHom (R := R) σ (X v) = X v := by
  rw [killHom, aeval_X, ite_eq_right hv]

theorem killHom_sum (a : ι → R) :
    killHom σ (∑ u ∈ σᶜ, C (a u) * X u) = ∑ u ∈ σᶜ, C (a u) * X u := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_mul, killHom_X_of_notMem (Finset.mem_compl.mp hu), algHom_C, algebraMap_eq]

theorem killHom_elimHom (b : ι → ι → R) (p : MvPolynomial ι R) :
    killHom σ (elimHom σ b p) = elimHom σ b p := by
  have h : (killHom σ).comp (elimHom σ b) = elimHom σ b := by
    ext v : 1
    rw [AlgHom.comp_apply]
    by_cases hv : v ∈ σ
    · rw [elimHom_X_of_mem hv, killHom_sum]
    · rw [elimHom_X_of_notMem hv, killHom_X_of_notMem hv]
  exact DFunLike.congr_fun h p

theorem elimHom_killHom (b : ι → ι → R) (p : MvPolynomial ι R) :
    elimHom σ b (killHom σ p) = killHom σ p := by
  have h : (elimHom σ b).comp (killHom σ) = killHom σ := by
    ext v : 1
    rw [AlgHom.comp_apply]
    by_cases hv : v ∈ σ
    · rw [killHom_X_of_mem hv, map_zero]
    · rw [killHom_X_of_notMem hv, elimHom_X_of_notMem hv]
  exact DFunLike.congr_fun h p

/-- The variables of `σ` are in the ideal of the link. -/
theorem sub_killHom_mem {κ : Type*} (c : κ → ι → R) (p : MvPolynomial ι R) :
    p - killHom σ p ∈ faceFormIdeal (link L σ) c := by
  have h : (Ideal.Quotient.mkₐ R (faceFormIdeal (link L σ) c)).comp (killHom σ) =
      Ideal.Quotient.mkₐ R (faceFormIdeal (link L σ) c) := by
    ext v : 1
    rw [AlgHom.comp_apply]
    by_cases hv : v ∈ σ
    · rw [killHom_X_of_mem hv, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem_faceFormIdeal fun h =>
        Finset.disjoint_singleton_left.mp (mem_link_nonempty.mp h).2.1 hv)).symm
    · rw [killHom_X_of_notMem hv]
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h p).symm

variable (σ) in
/-- The columns of the matrix `g` that belong to the elements of `σ` and of `κ'`. -/
def faceColumns (g : κ → ι ⊕ κ' → R) : Matrix κ (σ ⊕ κ') R :=
  Matrix.of fun r y => g r (Sum.map Subtype.val id y)

variable {g : κ → ι ⊕ κ' → R} {b : ι → ι → R} {c : κ' → ι → R}

/-- If the matrix `g` has a left inverse on the columns of `σ ⊕ κ'`, the linear forms after
elimination are in the ideal of the star. -/
theorem elimForm_mem {N : Matrix (σ ⊕ κ') κ R}
    (hN : N * faceColumns σ g = 1) (y : σ ⊕ κ') :
    elimForm σ b c y ∈ faceFormIdeal (closedStar L σ) (elimMatrix σ g b c) := by
  have h : elimForm σ b c y = ∑ r, C (N y r) * ∑ v, C (elimMatrix σ g b c r v) * X v := by
    simp only [sum_elimMatrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 (z : σ ⊕ κ') : ∑ r, C (N y r) * (C (g r (Sum.map Subtype.val id z)) *
        elimForm σ b c z) = C ((1 : Matrix (σ ⊕ κ') (σ ⊕ κ') R) y z) * elimForm σ b c z := by
      rw [← hN, Matrix.mul_apply, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [C_mul, mul_assoc]; rfl
    simp only [h1]
    rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [Matrix.one_apply_ne hz.symm, C_0, zero_mul]) fun h => absurd (Finset.mem_univ y) h,
      Matrix.one_apply_eq, C_1, one_mul]
  rw [h]
  exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (row_mem_faceFormIdeal r)

/-- **The quotients for the star and for the link.** If the matrix `g` has a left inverse on the
columns of `σ ⊕ κ'`, a polynomial is in the ideal of the star of `σ` if and only if the result of
the elimination of the variables of `σ` is in the ideal of the link of `σ`. -/
theorem elimHom_mem_iff (hσ : σ ∈ augFaces L) {N : Matrix (σ ⊕ κ') κ R}
    (hN : N * faceColumns σ g = 1) {p : MvPolynomial ι R} :
    elimHom σ b p ∈ faceFormIdeal (link L σ) c ↔
      p ∈ faceFormIdeal (closedStar L σ) (elimMatrix σ g b c) := by
  refine ⟨fun hp => ?_, elimHom_mem hσ⟩
  set J := faceFormIdeal (closedStar L σ) (elimMatrix σ g b c) with hJ
  have h1 : (Ideal.Quotient.mkₐ R J).comp (elimHom σ b) = Ideal.Quotient.mkₐ R J := by
    ext v : 1
    rw [AlgHom.comp_apply]
    by_cases hv : v ∈ σ
    · rw [elimHom_X_of_mem hv]
      exact (Ideal.Quotient.eq.mpr (elimForm_mem hN (.inl ⟨v, hv⟩))).symm
    · rw [elimHom_X_of_notMem hv]
  have h2 : p - elimHom σ b p ∈ J := Ideal.Quotient.eq.mp (DFunLike.congr_fun h1 p).symm
  have h3 : faceFormIdeal (link L σ) c ≤ J.comap (killHom σ) := by
    refine faceFormIdeal_le_iff.mpr ⟨fun m hm => ?_, fun s => ?_⟩
    · rw [Ideal.mem_comap, monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
      by_cases hd : Disjoint m.support σ
      · have h4 : ∏ v ∈ m.support, killHom σ (X v ^ m v) = (monomial m 1 : MvPolynomial ι R) := by
          rw [monomial_eq, C_1, one_mul, Finsupp.prod]
          exact Finset.prod_congr rfl fun v hv => by
            rw [map_pow, killHom_X_of_notMem (Finset.disjoint_left.mp hd hv)]
        rw [h4]
        refine monomial_mem_faceFormIdeal (fun h => hm ((mem_augFaces_link hσ).mpr ⟨hd, ?_⟩)) 1
        rcases h with h | h
        · rwa [h, Finset.empty_union]
        · exact .inr (mem_closedStar_nonempty.mp h).2
      · obtain ⟨v, hv, hvσ⟩ := Finset.not_disjoint_iff.mp hd
        rw [Finset.prod_eq_zero hv (by
          rw [map_pow, killHom_X_of_mem hvσ, zero_pow (Finsupp.mem_support_iff.mp hv)])]
        exact J.zero_mem
    · have h4 : killHom σ (∑ v, C (c s v) * X v) = elimForm σ b c (.inr s) := by
        rw [← Finset.sum_add_sum_compl σ, map_add, killHom_sum, map_sum,
          Finset.sum_eq_zero fun v hv => by rw [map_mul, killHom_X_of_mem hv, mul_zero], zero_add]
        rfl
      rw [Ideal.mem_comap, h4]
      exact elimForm_mem hN _
  have h4 := h3 hp
  rw [Ideal.mem_comap, killHom_elimHom] at h4
  simpa only [sub_add_cancel] using J.add_mem h2 h4

end Elimination

/-! ### The dimensions -/

section Dimension

variable {ι κ κ' E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] [DecidableEq κ']
  [Field E] {σ : Finset ι} {L : PreAbstractSimplicialComplex ι}

theorem finrank_quotientPiece_elimMatrix (hσ : σ ∈ augFaces L) {g : κ → ι ⊕ κ' → E}
    {b : ι → ι → E} {c : κ' → ι → E} {N : Matrix (σ ⊕ κ') κ E}
    (hN : N * faceColumns σ g = 1) (i : ℕ) :
    finrank E (quotientPiece (faceFormIdeal (closedStar L σ) (elimMatrix σ g b c)) i) =
      finrank E (quotientPiece (faceFormIdeal (link L σ) c) i) := by
  set J := faceFormIdeal (closedStar L σ) (elimMatrix σ g b c)
  set I := faceFormIdeal (link L σ) c
  set P := homogeneousSubmodule ι E i
  have : FiniteDimensional E P := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let α := (J.restrictScalars E).mkQ.domRestrict P
  let β := ((I.restrictScalars E).mkQ ∘ₗ (elimHom σ b).toLinearMap).domRestrict P
  have hker : LinearMap.ker α = LinearMap.ker β := by
    ext p
    exact mkQ_eq_zero_iff.trans ((elimHom_mem_iff hσ hN).symm.trans mkQ_eq_zero_iff.symm)
  have hα : LinearMap.range α = quotientPiece J i := LinearMap.range_domRestrict _ _
  have hβ : LinearMap.range β = quotientPiece I i := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      refine ⟨elimHom σ b p.1, ?_, rfl⟩
      have h1 := IsHomogeneous.aeval (n := 1) p.2
        (fun v => if v ∈ σ then ∑ u ∈ σᶜ, C (b v u) * X u else X v) fun v => by
          split_ifs
          · exact IsHomogeneous.sum _ _ _ fun u _ => isHomogeneous_C_mul_X _ _
          · exact isHomogeneous_X _ _
      rwa [one_mul] at h1
    · rintro _ ⟨p, hp, rfl⟩
      have h1 := IsHomogeneous.aeval (n := 1) hp
        (fun v => if v ∈ σ then (0 : MvPolynomial ι E) else X v) fun v => by
          split_ifs
          · exact isHomogeneous_zero _ _ _
          · exact isHomogeneous_X _ _
      rw [one_mul] at h1
      refine ⟨⟨killHom σ p, h1⟩, ?_⟩
      change (I.restrictScalars E).mkQ (elimHom σ b (killHom σ p)) = _
      rw [elimHom_killHom, eq_comm, ← sub_eq_zero, ← map_sub]
      exact mkQ_eq_zero_iff.mpr (sub_killHom_mem c p)
  have h1 := α.finrank_range_add_finrank_ker
  have h2 := β.finrank_range_add_finrank_ker
  rw [hα, hker] at h1
  rw [hβ] at h2
  omega

end Dimension

section Stress

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι]

/-- The generic square matrix of the elimination is invertible. -/
theorem exists_mul_eq_one_elimRing {n n' : ℕ} {σ : Finset ι} (h : σ.card + n' = n) :
    ∃ N : Matrix (σ ⊕ Fin (n' + 1)) (Fin (n + 1)) (FractionRing (ElimRing k ι n n')),
      N * faceColumns σ (fun r x => algebraMap (ElimRing k ι n n')
        (FractionRing (ElimRing k ι n n')) (X (.inl (r, x)))) = 1 := by
  have e : Fin (n + 1) ≃ σ ⊕ Fin (n' + 1) := Fintype.equivOfCardEq (by simp; omega)
  set M : Matrix (Fin (n + 1)) (σ ⊕ Fin (n' + 1)) (FractionRing (ElimRing k ι n n')) :=
    faceColumns σ fun r x => algebraMap (ElimRing k ι n n') _ (X (.inl (r, x)))
  let a : Fin (n + 1) × Fin (n + 1) → ElimParam ι n n' := fun p =>
    .inl (p.1, Sum.map Subtype.val id (e p.2))
  have ha : Function.Injective a := fun p q hpq => by
    have h1 := Prod.ext_iff.mp (Sum.inl_injective hpq)
    exact Prod.ext h1.1 (e.injective
      (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩ h1.2))
  let f : MvPolynomial (Fin (n + 1) × Fin (n + 1)) (GenericField k ι n') →+*
      FractionRing (ElimRing k ι n n') :=
    (algebraMap (ElimRing k ι n n') _).comp (rename a).toRingHom
  have hf : Function.Injective f :=
    (IsFractionRing.injective (ElimRing k ι n n') _).comp (rename_injective a ha)
  have h1 : M.submatrix id e = f.mapMatrix (Matrix.mvPolynomialX _ _ _) := by
    ext r s
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply]
    exact congrArg (algebraMap (ElimRing k ι n n') _) (rename_X a (r, s)).symm
  have hdet : IsUnit (M.submatrix id e).det := by
    rw [h1, ← RingHom.map_det, isUnit_iff_ne_zero, Ne, map_eq_zero_iff f hf]
    exact Matrix.det_mvPolynomialX_ne_zero _ _
  refine ⟨(M.submatrix id e)⁻¹.submatrix e.symm id, ?_⟩
  have h2 : M = (M.submatrix id e).submatrix id e.symm := by
    ext r y
    simp
  refine (congrArg ((M.submatrix id e)⁻¹.submatrix e.symm id * ·) h2).trans ?_
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ hdet]
  exact Matrix.submatrix_one_equiv e.symm

variable [Fintype ι] {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The dimensions of the quotients for the star with `n + 1` generic linear forms and for the link
with `n + 1 - t` generic linear forms are equal, for a face with `t ≤ n` vertices. -/
theorem finrank_genericIdeal_closedStar {n n' : ℕ} {σ : Finset ι} (hσ : σ ∈ augFaces L)
    (h : σ.card + n' = n) (i : ℕ) :
    finrank (GenericField k ι n) (quotientPiece (genericIdeal k (closedStar L σ) n) i) =
      finrank (GenericField k ι n') (quotientPiece (genericIdeal k (link L σ) n') i) := by
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_elimMatrix (k := k) h
  obtain ⟨N, hN⟩ := exists_mul_eq_one_elimRing (k := k) h
  let j : ElimRing k ι n n' →+* FractionRing (ElimRing k ι n n') := algebraMap _ _
  have h1 := finrank_quotientPiece_map Ψ (genericIdeal k (closedStar L σ) n) i
  have h2 := finrank_quotientPiece_map (j.comp C) (genericIdeal k (link L σ) n') i
  have h3 := (map_faceFormIdeal (L := closedStar L σ) (A := fun r v =>
    algebraMap (MvPolynomial (Fin (n + 1) × ι) k) _ (X (r, v))) Ψ).trans
      (congrArg (faceFormIdeal _) (funext fun r => funext fun w =>
        (hΨ r w).trans (map_elimMatrix σ j _ _ _ r w)))
  rw [genericIdeal, h3] at h1
  rw [genericIdeal, map_faceFormIdeal] at h2
  exact h1.symm.trans ((finrank_quotientPiece_elimMatrix hσ hN i).trans h2)

/-- **The cone lemma for dimensions.** Let `σ` be a face of the finite complex `L` with `t ≤ d`
vertices. The space of affine `i`-stresses of the closed star of `σ` for `d + 2` generic linear
forms has the same dimension as the space of affine `i`-stresses of the link of `σ` for `d + 2 - t`
generic linear forms. Compare Lemma 3.3 of arXiv:2604.16905, where stresses of a complex are lifted
to a cone. -/
theorem finrank_stressPiece_closedStar {σ : Finset ι} (hσ : σ ∈ L) (hc : σ.card ≤ d) (i : ℕ) :
    finrank (GenericField k ι (d + 1)) (stressPiece k (closedStar L σ) d i) =
      finrank (GenericField k ι (d - σ.card + 1)) (stressPiece k (link L σ) (d - σ.card) i) := by
  have h := finrank_genericIdeal_closedStar (k := k) (L := L) (n := d + 1) (n' := d - σ.card + 1)
    (.inr hσ) (by omega) i
  rwa [← stressIdeal_eq_genericIdeal, ← stressIdeal_eq_genericIdeal] at h

end Stress

end TopComb.GNumbers
