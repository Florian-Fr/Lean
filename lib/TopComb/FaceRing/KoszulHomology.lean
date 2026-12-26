module

public import TopComb.CohenMacaulay.TopHomology
public import TopComb.FaceRing.Koszul

/-!
# Koszul homology of the face ring

The Koszul homology of a module `M` for elements `x_v` of a commutative ring `A`, indexed by a finite
linearly ordered set, is written on the functions `Finset ι → M`: a chain of degree `i` vanishes on the
sets without `i` elements, and `(∂ f)(τ) = ∑ v ∉ τ, ± x_v f(τ ∪ v)`. For the variables of the
polynomial ring `S = k[x_v]` the Koszul complex of `S` resolves `k`, so that its homology with
coefficients in `M` computes `Tor_i^S(M, k)`.

* `TopComb.FaceRing.koszulHomology x M i`: the Koszul homology.
* `TopComb.FaceRing.faceCoeff K m`: the coefficient of the monomial `x^m` as a functional on the face
  ring.
* `TopComb.FaceRing.faceCoeff_koszulBoundary`: the differential preserves the fine degree
  `m + 1_τ` of the coefficient of `x^m` at `τ`.
* `TopComb.FaceRing.homologyOfCard k S j`: the reduced homology of the family `S` of faces on the
  chains with `j` vertices, where `j = 0` is allowed.
* `TopComb.FaceRing.exists_cobdry_eq_of_forall_cycle`, `exists_cochain_of_functional`: the duality of
  homology and cohomology over a field.
-/

@[expose] public section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain

namespace TopComb.FaceRing

variable {ι : Type*}

/-! ### Reduced homology by the number of vertices -/

section Chains

variable [LinearOrder ι] {k : Type*} [Field k] {S : Set (Finset ι)}

variable (k S) in
/-- The boundaries on the faces of `S` with `j` vertices. -/
noncomputable def boundariesOfCard (j : ℕ) : Submodule k (Finset ι →₀ k) :=
  (Finsupp.supported k k (faces S (j + 1))).map (bd k)

variable (k S) in
/-- The reduced homology of `S` on the chains with `j` vertices, that is, in degree `j - 1`. -/
abbrev homologyOfCard (j : ℕ) : Type _ :=
  ↥((cyclesOfCard k S j).map (boundariesOfCard k S j).mkQ)

/-- In nonnegative degrees `homologyOfCard` is the reduced homology `RedHom`. -/
theorem finrank_homologyOfCard_succ (d : ℕ) :
    Module.finrank k (homologyOfCard k S (d + 1)) = Module.finrank k (RedHom k S d) := rfl

/-- A cochain that vanishes on the cycles with `j` vertices is a coboundary on the faces with `j`
vertices. -/
theorem exists_cobdry_eq_of_forall_cycle {j : ℕ} {c : Finset ι → k}
    (hc : ∀ z ∈ cyclesOfCard k S j, Finsupp.linearCombination k c z = 0) :
    ∃ b : Finset ι → k, ∀ ρ ∈ S, ρ.card = j → c ρ = cobdry k k k b ρ := by
  let e := Finsupp.supportedEquivFinsupp (M := k) (R := k) (faces S j)
  let u : (faces S j →₀ k) →ₗ[k] (Finset ι →₀ k) :=
    (Finsupp.supported k k (faces S j)).subtype ∘ₗ e.symm.toLinearMap
  have hker : LinearMap.ker (bd k ∘ₗ u) ≤ LinearMap.ker (Finsupp.linearCombination k c ∘ₗ u) :=
    fun z hz => hc _ ⟨(e.symm z).2, hz⟩
  obtain ⟨φ, hφ⟩ : Finsupp.linearCombination k c ∘ₗ u ∈ LinearMap.range (bd k ∘ₗ u).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun z hz => hker hz
  refine ⟨fun ρ => φ (Finsupp.single ρ 1), fun ρ hρ hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : faces S j, i.1 = ρ := ⟨⟨ρ, hρ, hj⟩, rfl⟩
  have hu : u (Finsupp.single i 1) = Finsupp.single i.1 1 :=
    Finsupp.supportedEquivFinsupp_symm_single (R := k) (faces S j) i 1
  have h1 : φ (bd k (u (Finsupp.single i 1))) =
      Finsupp.linearCombination k c (u (Finsupp.single i 1)) := LinearMap.congr_fun hφ _
  rw [hu] at h1
  rw [Finsupp.linearCombination_single, one_smul, bd_single, one_smul, bdFace, map_sum] at h1
  rw [← h1, cobdry_apply]
  exact Finset.sum_congr rfl fun v _ => map_smul _ _ _

/-- A functional on the homology is given by a cocycle. -/
theorem exists_cochain_of_functional {j : ℕ} (φ : Module.Dual k (homologyOfCard k S j)) :
    ∃ c : Finset ι → k, (∀ ρ ∈ S, ρ.card = j + 1 → (∀ v ∈ ρ, ρ.erase v ∈ S) →
      cobdry k k k c ρ = 0) ∧ ∀ z : cyclesOfCard k S j,
        Finsupp.linearCombination k c z =
          φ ((boundariesOfCard k S j).mkQ.submoduleMap (cyclesOfCard k S j) z) := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    (φ ∘ₗ (boundariesOfCard k S j).mkQ.submoduleMap (cyclesOfCard k S j))
  have hc : ∀ z, Finsupp.linearCombination k (fun ρ => ψ (Finsupp.single ρ 1)) z = ψ z := by
    intro z
    have : Finsupp.linearCombination k (fun ρ => ψ (Finsupp.single ρ 1)) = ψ :=
      Finsupp.lhom_ext' fun ρ => LinearMap.ext_ring (by simp)
    rw [this]
  refine ⟨fun ρ => ψ (Finsupp.single ρ 1), fun ρ hρ hj hface => ?_, fun z => ?_⟩
  · have h1 := linearCombination_cobdry (R := k) (A := k) (fun ρ => ψ (Finsupp.single ρ 1))
      (Finsupp.single ρ 1)
    rw [Finsupp.linearCombination_single, one_smul, hc] at h1
    rw [h1]
    have hmem : bd k (Finsupp.single ρ 1) ∈ boundariesOfCard k S j :=
      ⟨_, Finsupp.single_mem_supported k 1 ⟨hρ, hj⟩, rfl⟩
    have hcyc : bd k (Finsupp.single ρ 1) ∈ cyclesOfCard k S j := by
      refine ⟨?_, bd_bd k _⟩
      rw [bd_single, one_smul, bdFace]
      refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
        (Finsupp.single_mem_supported k 1 ⟨hface v hv, ?_⟩)
      rw [Finset.card_erase_of_mem hv, hj, Nat.add_sub_cancel]
    have h2 := LinearMap.congr_fun hψ ⟨_, hcyc⟩
    have h3 : (boundariesOfCard k S j).mkQ.submoduleMap (cyclesOfCard k S j)
        ⟨bd k (Finsupp.single ρ 1), hcyc⟩ = 0 :=
      Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h3, map_zero] at h2
    exact h2
  · rw [hc]
    exact LinearMap.congr_fun hψ z

end Chains

/-! ### The Koszul homology -/

section Koszul

variable {A : Type*} [CommRing A] (x : ι → A) (M : Type*) [AddCommGroup M] [Module A M]

variable (A) in
/-- The Koszul chains of degree `i`: the functions that vanish on the sets without `i` elements. -/
def koszulChains (i : ℕ) : Submodule A (Finset ι → M) where
  carrier := {f | ∀ τ, τ.card ≠ i → f τ = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg τ hτ => by rw [Pi.add_apply, hf τ hτ, hg τ hτ, add_zero]
  smul_mem' := fun a f hf τ hτ => by rw [Pi.smul_apply, hf τ hτ, smul_zero]

variable [Fintype ι] [LinearOrder ι]

/-- The differential of the Koszul complex that lowers the degree, on all functions
`Finset ι → M`. -/
def koszulBoundary : (Finset ι → M) →ₗ[A] (Finset ι → M) :=
  LinearMap.pi fun τ => ∑ v ∈ τᶜ, (sgn A (insert v τ) v * x v) • LinearMap.proj (insert v τ)

variable {M} in
theorem koszulBoundary_apply (f : Finset ι → M) (τ : Finset ι) :
    koszulBoundary x M f τ = ∑ v ∈ τᶜ, (sgn A (insert v τ) v * x v) • f (insert v τ) := by
  simp [koszulBoundary]

/-- The Koszul cycles of degree `i`. -/
def koszulCycles (i : ℕ) : Submodule A (Finset ι → M) :=
  koszulChains A M i ⊓ LinearMap.ker (koszulBoundary x M)

/-- The Koszul boundaries of degree `i`. -/
def koszulBoundaries (i : ℕ) : Submodule A (Finset ι → M) :=
  (koszulChains A M (i + 1)).map (koszulBoundary x M)

/-- The Koszul homology of `M` in degree `i` for the elements `x_v`. -/
abbrev koszulHomology (i : ℕ) : Type _ :=
  koszulCycles x M i ⧸ (koszulBoundaries x M i).submoduleOf (koszulCycles x M i)

end Koszul

/-! ### Coefficients of elements of the face ring -/

section Coefficients

variable {k : Type*} [Field k]

open scoped Classical in
/-- The coefficient of the monomial `x^m` as a functional on the face ring; it is `0` if the support
of `m` is not a face. -/
noncomputable def faceCoeff (K : PreAbstractSimplicialComplex ι) (m : ι →₀ ℕ) :
    K.StanleyReisnerRing k →ₗ[k] k :=
  if h : m.support = ∅ ∨ m.support ∈ K then (monomialBasis k K).coord ⟨m, h⟩ else 0

variable {K : PreAbstractSimplicialComplex ι}

theorem faceCoeff_mk {m : ι →₀ ℕ} (hm : m.support ∈ augFaces K) (p : MvPolynomial ι k) :
    faceCoeff K m (stanleyReisnerMk k K.faceIdeal p) = p.coeff m := by
  classical
  have h1 : ∀ n : ι →₀ ℕ, ∀ r : k, faceCoeff K m (stanleyReisnerMk k K.faceIdeal (monomial n r)) =
      (monomial n r).coeff m := by
    intro n r
    rw [faceCoeff, dite_eq_left (mem_augFaces.mp hm), coeff_monomial,
      show (monomial n r : MvPolynomial ι k) = r • monomial n 1 by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
    by_cases hn : n.support = ∅ ∨ n.support ∈ K
    · have := monomialBasis_apply k K ⟨n, hn⟩
      dsimp only at this
      rw [← this]
      have h2 : ∀ M N : FaceExponent K, (monomialBasis k K).coord M (monomialBasis k K N) =
          if N.1 = M.1 then 1 else 0 := fun M N => by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        exact if_congr Subtype.ext_iff rfl rfl
      refine (congrArg (r • ·) (h2 ⟨m, _⟩ ⟨n, hn⟩)).trans ?_
      dsimp only
      split_ifs <;> simp
    · have h0 : stanleyReisnerMk k K.faceIdeal (monomial n (1 : k)) = 0 := by
        refine mk_eq_zero_iff_coeff.mpr fun m' hm' => ?_
        rw [coeff_monomial, ite_eq_right]
        rintro rfl
        exact hn hm'
      rw [h0, map_zero, smul_zero, ite_eq_right]
      rintro rfl
      exact hn (mem_augFaces.mp hm)
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum, coeff_sum]
  exact Finset.sum_congr rfl fun n _ => h1 n _

theorem faceCoeff_of_notMem {m : ι →₀ ℕ} (hm : m.support ∉ augFaces K) :
    faceCoeff (k := k) K m = 0 := by
  classical
  exact dite_eq_right hm

/-- An element of the face ring is determined by its coefficients. -/
theorem eq_of_forall_faceCoeff {x y : K.StanleyReisnerRing k}
    (h : ∀ m : ι →₀ ℕ, m.support ∈ augFaces K → faceCoeff K m x = faceCoeff K m y) : x = y := by
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal x
  obtain ⟨q, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal y
  rw [← sub_eq_zero, ← map_sub]
  refine mk_eq_zero_iff_coeff.mpr fun m hm => ?_
  have := h m (mem_augFaces.mpr hm)
  rwa [faceCoeff_mk (mem_augFaces.mpr hm), faceCoeff_mk (mem_augFaces.mpr hm), ← sub_eq_zero,
    ← coeff_sub] at this

/-- Finitely many coefficients can be prescribed. -/
theorem exists_faceCoeff_eq (φ : (ι →₀ ℕ) → k) (hφ : (Function.support φ).Finite) :
    ∃ x : K.StanleyReisnerRing k, ∀ m : ι →₀ ℕ, m.support ∈ augFaces K → faceCoeff K m x = φ m := by
  classical
  refine ⟨stanleyReisnerMk k K.faceIdeal (∑ n ∈ hφ.toFinset, monomial n (φ n)), fun m hm => ?_⟩
  rw [faceCoeff_mk hm, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  rw [ite_eq_left_iff]
  intro h
  rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
  exact h.symm

/-- Only finitely many coefficients are not zero. -/
theorem finite_support_faceCoeff (x : K.StanleyReisnerRing k) :
    {m : ι →₀ ℕ | m.support ∈ augFaces K ∧ faceCoeff K m x ≠ 0}.Finite := by
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal x
  refine p.support.finite_toSet.subset ?_
  rintro m ⟨hm, h⟩
  rw [faceCoeff_mk hm] at h
  exact mem_support_iff.mpr h

theorem support_tsub_single_mem {m : ι →₀ ℕ} (hm : m.support ∈ augFaces K) (v : ι) :
    (m - Finsupp.single v 1).support ∈ augFaces K :=
  augFaces_down _ hm _ Finsupp.support_tsub

end Coefficients

/-! ### The fine degree -/

section FineDegree

variable [Fintype ι] [LinearOrder ι] {k : Type*} [Field k] {K : PreAbstractSimplicialComplex ι}

/-- **The differential of the Koszul complex on coefficients.** The coefficient of `x^m` in
`(∂ f)(τ)` is the sum of `±` the coefficients of `x^m / x_v` in `f(τ ∪ v)`, for the vertices `v ∉ τ`
in the support of `m`. -/
theorem faceCoeff_koszulBoundary (f : Finset ι → K.StanleyReisnerRing k) (τ : Finset ι)
    {m : ι →₀ ℕ} (hm : m.support ∈ augFaces K) :
    faceCoeff K m (koszulBoundary (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) f τ) =
      ∑ v ∈ m.support \ τ, sgn k (insert v τ) v *
        faceCoeff K (m - Finsupp.single v 1) (f (insert v τ)) := by
  have hterm : ∀ v, faceCoeff K m ((sgn (MvPolynomial ι k) (insert v τ) v *
      (X v : MvPolynomial ι k)) • f (insert v τ)) = if v ∈ m.support then sgn k (insert v τ) v *
        faceCoeff K (m - Finsupp.single v 1) (f (insert v τ)) else 0 := by
    intro v
    obtain ⟨p, hp⟩ := stanleyReisnerMk_surjective k K.faceIdeal (f (insert v τ))
    have h1 : sgn (MvPolynomial ι k) (insert v τ) v = C (sgn k (insert v τ) v) := by
      rw [sgn, sgn, map_pow, map_neg, map_one]
    have h2 : (sgn (MvPolynomial ι k) (insert v τ) v * (X v : MvPolynomial ι k)) •
        f (insert v τ) = stanleyReisnerMk k K.faceIdeal (C (sgn k (insert v τ) v) * (X v * p)) := by
      rw [← hp, h1, ← mul_assoc, map_mul _ _ p, stanleyReisnerMk_def]
      rfl
    rw [h2, faceCoeff_mk hm, coeff_C_mul, coeff_X_mul', ← hp,
      faceCoeff_mk (support_tsub_single_mem hm v), mul_ite, mul_zero]
  rw [koszulBoundary_apply, map_sum, Finset.sum_congr rfl fun v _ => hterm v, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, and_comm]

end FineDegree

end TopComb.FaceRing
