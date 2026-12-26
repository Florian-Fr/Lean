module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TopComb.FaceRing.AcyclicLinks
public import TopComb.FaceRing.MonomialBasis

/-!
# The Koszul complex and restrictions of a complex

Let `x_v` be elements of a commutative ring `A`, indexed by a linearly ordered set, and let `M` be a
module over `A`. The Koszul complex of `M` is written on the functions `Finset ι → M`: a cochain of
degree `i` is a function that vanishes on the sets without `i` elements, and
`(δ f)(τ) = ∑ v ∈ τ, ± x_v f(τ \ v)`.

* `TopComb.FaceRing.koszulExact_of_isWeaklyRegular`: **the Koszul complex and regular sequences**: if
  the ideal of the `x_v` contains a sequence of length `r` that is weakly regular on `M`, the Koszul
  cohomology of `M` vanishes in the degrees below `r`.
* `TopComb.FaceRing.acyc_restriction_of_koszulExact`: if the Koszul cohomology of the face ring of `K`
  over a field, for the variables, vanishes in degree `i`, the reduced homology of the subcomplex of
  the faces that are disjoint from `W` vanishes on the chains with `i - |W|` vertices, for every
  finite set `W`. The part of the Koszul complex used here is that of the monomials of degree
  `x^τ / x^W`. This is one direction of the formula of M. Hochster, *Cohen–Macaulay rings,
  combinatorics, and simplicial complexes*, in: Ring Theory II, Dekker, 1977, 171–223.
-/

@[expose] public section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain RingTheory.Sequence

namespace TopComb.FaceRing

variable {ι : Type*} [LinearOrder ι]

/-! ### The Koszul complex -/

section Koszul

variable {A : Type*} [CommRing A] (x : ι → A) {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- The differential of the Koszul complex, on all functions `Finset ι → M`. -/
def koszulDiff (f : Finset ι → M) (τ : Finset ι) : M :=
  ∑ v ∈ τ, (sgn A τ v * x v) • f (τ.erase v)

theorem koszulDiff_apply (f : Finset ι → M) (τ : Finset ι) :
    koszulDiff x f τ = ∑ v ∈ τ, (sgn A τ v * x v) • f (τ.erase v) := rfl

theorem koszulDiff_sub (f g : Finset ι → M) (τ : Finset ι) :
    koszulDiff x (fun ρ => f ρ - g ρ) τ = koszulDiff x f τ - koszulDiff x g τ := by
  simp only [koszulDiff_apply, smul_sub, Finset.sum_sub_distrib]

theorem koszulDiff_add (f g : Finset ι → M) (τ : Finset ι) :
    koszulDiff x (fun ρ => f ρ + g ρ) τ = koszulDiff x f τ + koszulDiff x g τ := by
  simp only [koszulDiff_apply, smul_add, Finset.sum_add_distrib]

theorem koszulDiff_smul (a : A) (f : Finset ι → M) (τ : Finset ι) :
    koszulDiff x (fun ρ => a • f ρ) τ = a • koszulDiff x f τ := by
  simp only [koszulDiff_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => smul_comm _ _ _

theorem koszulDiff_map (φ : M →ₗ[A] N) (f : Finset ι → M) (τ : Finset ι) :
    koszulDiff x (fun ρ => φ (f ρ)) τ = φ (koszulDiff x f τ) := by
  simp only [koszulDiff_apply, map_sum, map_smul]

theorem koszulDiff_koszulDiff (f : Finset ι → M) (τ : Finset ι) :
    koszulDiff x (koszulDiff x f) τ = 0 := by
  simp only [koszulDiff_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨v, w⟩ hp
    obtain ⟨hv, hw⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
    dsimp only at hv hw hwv ⊢
    have h := sgn_mul_sgn_erase A hv hw (Ne.symm hwv)
    rw [Finset.erase_right_comm, ← add_smul]
    have h2 : sgn A τ v * x v * (sgn A (τ.erase v) w * x w) +
        sgn A τ w * x w * (sgn A (τ.erase w) v * x v) = 0 := by
      linear_combination (x v * x w) * h
    rw [h2, zero_smul]
  · rintro ⟨v, w⟩ hp _ h
    obtain ⟨-, hw⟩ := Finset.mem_sigma.mp hp
    exact (Finset.mem_erase.mp hw).1 (congrArg Sigma.fst h)
  · rintro ⟨v, w⟩ hp
    obtain ⟨hv, hw⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_sigma.mpr ⟨hw, Finset.mem_erase.mpr ⟨Ne.symm hwv, hv⟩⟩
  · exact fun _ _ => rfl

variable (M) in
/-- The Koszul cohomology of `M` vanishes in degree `i`. -/
def KoszulExact (i : ℕ) : Prop :=
  ∀ f : Finset ι → M, (∀ τ, τ.card ≠ i → f τ = 0) → (∀ τ, koszulDiff x f τ = 0) →
    ∃ g : Finset ι → M, (∀ τ, τ.card + 1 ≠ i → g τ = 0) ∧ ∀ τ, koszulDiff x g τ = f τ

/-- The elements `x_w` act as zero on the Koszul cohomology. -/
theorem exists_koszulDiff_eq_smul_var (w : ι) {i : ℕ} {f : Finset ι → M}
    (hf : ∀ τ, τ.card ≠ i → f τ = 0) (hδ : ∀ τ, koszulDiff x f τ = 0) :
    ∃ g : Finset ι → M, (∀ τ, τ.card + 1 ≠ i → g τ = 0) ∧ ∀ τ, koszulDiff x g τ = x w • f τ := by
  refine ⟨fun τ => if w ∈ τ then 0 else sgn A (insert w τ) w • f (insert w τ),
    fun τ hτ => ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs with hw
    · rfl
    · rw [hf _ (by rwa [Finset.card_insert_of_notMem hw]), smul_zero]
  rw [koszulDiff_apply]
  by_cases hw : w ∈ τ
  · rw [Finset.sum_eq_single w]
    · rw [ite_eq_right (Finset.notMem_erase w τ), Finset.insert_erase hw, smul_smul]
      congr 1
      linear_combination (x w) * sgn_sq A τ w
    · intro v _ hvw
      rw [ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm hvw, hw⟩), smul_zero]
    · exact fun h => absurd hw h
  · have h := hδ (insert w τ)
    rw [koszulDiff_apply, Finset.sum_insert hw, Finset.erase_insert hw] at h
    have h1 : ∑ v ∈ τ, (sgn A τ v * x v) • (if w ∈ τ.erase v then (0 : M) else
          sgn A (insert w (τ.erase v)) w • f (insert w (τ.erase v))) =
        -(sgn A (insert w τ) w) • ∑ v ∈ τ, (sgn A (insert w τ) v * x v) • f ((insert w τ).erase v) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvw : v ≠ w := fun h0 => hw (h0 ▸ hv)
      have he : insert w (τ.erase v) = (insert w τ).erase v :=
        (Finset.erase_insert_of_ne (Ne.symm hvw)).symm
      rw [ite_eq_right fun h0 => hw (Finset.mem_of_mem_erase h0), he, smul_smul, smul_smul]
      congr 1
      have h2 := sgn_mul_sgn_erase A (Finset.mem_insert_self w τ) (Finset.mem_insert_of_mem hv)
        (Ne.symm hvw)
      rw [Finset.erase_insert hw] at h2
      have h3 := sgn_sq A (insert w τ) w
      have h4 := sgn_sq A ((insert w τ).erase v) w
      linear_combination (x v * sgn A ((insert w τ).erase v) w * sgn A (insert w τ) w) * h2 -
        (x v * sgn A τ v * sgn A ((insert w τ).erase v) w) * h3 -
        (x v * sgn A (insert w τ) w * sgn A (insert w τ) v) * h4
    rw [h1, eq_neg_of_add_eq_zero_right h, smul_neg, neg_smul, neg_neg, smul_smul]
    congr 1
    linear_combination (x w) * sgn_sq A (insert w τ) w

/-- The ideal of the `x_v` acts as zero on the Koszul cohomology. -/
theorem exists_koszulDiff_eq_smul {a : A} (ha : a ∈ Ideal.span (Set.range x)) {i : ℕ}
    {f : Finset ι → M} (hf : ∀ τ, τ.card ≠ i → f τ = 0) (hδ : ∀ τ, koszulDiff x f τ = 0) :
    ∃ g : Finset ι → M, (∀ τ, τ.card + 1 ≠ i → g τ = 0) ∧ ∀ τ, koszulDiff x g τ = a • f τ := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, rfl⟩ := ha
    exact exists_koszulDiff_eq_smul_var x w hf hδ
  | zero => exact ⟨fun _ => 0, fun _ _ => rfl, fun τ => by simp [koszulDiff_apply]⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg, hg'⟩ := ha
    obtain ⟨h, hh, hh'⟩ := hb
    exact ⟨fun τ => g τ + h τ, fun τ hτ => by dsimp only; rw [hg τ hτ, hh τ hτ, add_zero],
      fun τ => by rw [koszulDiff_add, hg', hh', add_smul]⟩
  | smul b a _ ha =>
    obtain ⟨g, hg, hg'⟩ := ha
    exact ⟨fun τ => b • g τ, fun τ hτ => by dsimp only; rw [hg τ hτ, smul_zero],
      fun τ => by rw [koszulDiff_smul, hg', smul_eq_mul, mul_smul]⟩

/-- **The Koszul complex and regular sequences.** If the ideal of the `x_v` contains a sequence of
length `r` that is weakly regular on `M`, the Koszul cohomology of `M` vanishes in the degrees below
`r`. -/
theorem koszulExact_of_isWeaklyRegular {rs : List A} (hrs : ∀ r ∈ rs, r ∈ Ideal.span (Set.range x))
    (h : IsWeaklyRegular M rs) {i : ℕ} (hi : i < rs.length) : KoszulExact x M i := by
  induction rs generalizing M i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons r rs ih =>
    obtain ⟨hr, hreg⟩ := (isWeaklyRegular_cons_iff M r rs).mp h
    intro f hf hδ
    obtain ⟨g, hg, hgf⟩ := exists_koszulDiff_eq_smul x (hrs r List.mem_cons_self) hf hδ
    rcases i with _ | i
    · have hg0 : g = fun _ => 0 := funext fun τ => hg τ (Nat.succ_ne_zero _)
      refine ⟨fun _ => 0, fun _ _ => rfl, fun τ => hr ?_⟩
      dsimp only
      rw [← hgf τ, hg0]
      simp [koszulDiff_apply]
    -- The cochain `g` is a cocycle modulo `r`.
    let π : M →ₗ[A] QuotSMulTop r M := Submodule.mkQ _
    have hπ : ∀ m : M, π m = 0 ↔ ∃ y, r • y = m := fun m => by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_smul_pointwise_iff_exists]
      simp
    obtain ⟨e, he, heg⟩ := ih (fun a ha => hrs a (List.mem_cons_of_mem r ha)) hreg
      (Nat.lt_of_succ_lt_succ hi) (fun τ => π (g τ))
      (fun τ hτ => by rw [hg τ (fun h0 => hτ (Nat.succ_injective h0)), map_zero])
      (fun τ => by rw [koszulDiff_map, hgf]; exact (hπ _).mpr ⟨f τ, rfl⟩)
    have hlift : ∀ τ, ∃ m : M, π m = e τ ∧ (τ.card + 1 ≠ i → m = 0) := fun τ => by
      by_cases hτ : τ.card + 1 = i
      · obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (e τ)
        exact ⟨m, hm, fun h0 => absurd hτ h0⟩
      · exact ⟨0, by rw [map_zero, he τ hτ], fun _ => rfl⟩
    choose e' he' he0 using hlift
    have hdiv : ∀ τ, ∃ m : M, r • m = g τ - koszulDiff x e' τ := fun τ => by
      refine (hπ _).mp ?_
      rw [map_sub, ← koszulDiff_map, ← heg τ]
      simp only [he', sub_self]
    choose u hu using hdiv
    have hcard : ∀ τ, τ.card ≠ i → r • u τ = 0 := fun τ hτ => by
      rw [hu, hg τ (fun h0 => hτ (Nat.succ_injective h0)), zero_sub, neg_eq_zero, koszulDiff_apply]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [he0 _ (by rwa [Finset.card_erase_add_one hv]), smul_zero]
    refine ⟨u, fun τ hτ => hr ?_, fun τ => hr ?_⟩
    · dsimp only
      rw [hcard τ (fun h0 => hτ (by rw [h0])), smul_zero]
    · dsimp only
      rw [← koszulDiff_smul, ← hgf τ]
      simp only [hu]
      rw [koszulDiff_sub, koszulDiff_koszulDiff, sub_zero]

end Koszul

/-! ### The face ring -/

section FaceRing

variable {k : Type*} [Field k] {K : PreAbstractSimplicialComplex ι}

/-- The exponent of the squarefree monomial of `ρ`. -/
noncomputable def faceExp (ρ : Finset ι) : ι →₀ ℕ := Finsupp.indicator ρ fun _ _ => 1

theorem faceExp_apply (ρ : Finset ι) (v : ι) : faceExp ρ v = if v ∈ ρ then 1 else 0 := by
  classical
  rw [faceExp, Finsupp.indicator_apply]
  split_ifs <;> rfl

theorem support_faceExp (ρ : Finset ι) : (faceExp ρ).support = ρ := by
  ext v
  rw [Finsupp.mem_support_iff, faceExp_apply]
  split_ifs with h <;> simp [h]

theorem faceExp_erase_add {ρ : Finset ι} {v : ι} (hv : v ∈ ρ) :
    faceExp (ρ.erase v) + Finsupp.single v 1 = faceExp ρ := by
  ext w
  rw [Finsupp.add_apply, faceExp_apply, faceExp_apply, Finsupp.single_apply]
  by_cases h : v = w
  · subst h
    simp [hv]
  · simp [h, Ne.symm h]

variable (k) in
/-- The sign that compares the position of `v` in `ρ ∪ W` and in `ρ`. -/
def shiftSign (W : Finset ι) (v : ι) : k := (-1) ^ (W.filter (· < v)).card

theorem shiftSign_sq (W : Finset ι) (v : ι) : shiftSign k W v * shiftSign k W v = 1 := by
  rw [shiftSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

theorem sgn_union {ρ W : Finset ι} (h : Disjoint ρ W) (v : ι) :
    sgn k (ρ ∪ W) v = sgn k ρ v * shiftSign k W v := by
  rw [sgn, sgn, shiftSign, ← pow_add]
  congr 1
  unfold pos
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter h)]

/-- **Koszul cohomology and restrictions** (M. Hochster). If the Koszul cohomology of the face ring of
`K` vanishes in degree `j + |W|`, the reduced homology of the subcomplex of the faces that are
disjoint from `W` vanishes on the chains with `j` vertices. -/
theorem acyc_restriction_of_koszulExact {W : Finset ι} {j : ℕ}
    (h : KoszulExact (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) (j + W.card)) :
    Acyc k {ρ | ρ ∈ augFaces K ∧ Disjoint ρ W} j := by
  refine acyc_of_cochains fun c hc => ?_
  let ε : Finset ι → k := fun ρ => ∏ v ∈ ρ, shiftSign k W v
  have hε : ∀ {ρ : Finset ι} {v : ι}, v ∈ ρ → ε ρ = shiftSign k W v * ε (ρ.erase v) :=
    fun {ρ v} hv => (Finset.mul_prod_erase ρ _ hv).symm
  have hε2 : ∀ ρ, ε ρ * ε ρ = 1 := fun ρ => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => shiftSign_sq W v
  let π : MvPolynomial ι k →ₗ[MvPolynomial ι k] K.StanleyReisnerRing k :=
    Algebra.linearMap (MvPolynomial ι k) (K.StanleyReisnerRing k)
  have hπ : ∀ p : MvPolynomial ι k, π p = 0 ↔ ∀ ρ : ι →₀ ℕ, ρ.support ∈ augFaces K → p.coeff ρ = 0 :=
    fun p => by
      have : π p = stanleyReisnerMk k K.faceIdeal p := by rw [stanleyReisnerMk_def]; rfl
      rw [this]
      exact mk_eq_zero_iff_coeff
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  -- The cochain of the Koszul complex.
  let q : Finset ι → MvPolynomial ι k := fun τ =>
    if W ⊆ τ ∧ τ.card = j + W.card then monomial (faceExp (τ \ W)) (ε (τ \ W) * c (τ \ W)) else 0
  have hcalc : ∀ τ : Finset ι, koszulDiff (X : ι → MvPolynomial ι k) q τ =
      if W ⊆ τ ∧ τ.card = j + 1 + W.card then
        monomial (faceExp (τ \ W)) (ε (τ \ W) * cobdry k k k c (τ \ W)) else 0 := by
    intro τ
    rw [koszulDiff_apply]
    split_ifs with hτ
    · obtain ⟨hW, hcard⟩ := hτ
      have hdis : Disjoint (τ \ W) W := Finset.sdiff_disjoint
      have hsub : τ \ W ⊆ τ := Finset.sdiff_subset
      rw [← Finset.sum_subset hsub, cobdry_apply, Finset.mul_sum, map_sum]
      · refine Finset.sum_congr rfl fun v hv => ?_
        obtain ⟨hvτ, hvW⟩ := Finset.mem_sdiff.mp hv
        have he : τ.erase v \ W = (τ \ W).erase v := Finset.erase_sdiff_comm τ W v
        have h1 : q (τ.erase v) = monomial (faceExp ((τ \ W).erase v))
            (ε ((τ \ W).erase v) * c ((τ \ W).erase v)) := by
          change (if _ then _ else _) = _
          rw [ite_eq_left ⟨Finset.subset_erase.mpr ⟨hW, hvW⟩, by
            rw [Finset.card_erase_of_mem hvτ, hcard]; omega⟩, he]
        have h2 : sgn (MvPolynomial ι k) τ v = C (sgn k (τ \ W) v * shiftSign k W v) := by
          rw [← sgn_union hdis, Finset.sdiff_union_of_subset hW, sgn, sgn, map_pow, map_neg, map_one]
        rw [h1, h2, smul_eq_mul, mul_assoc, X, monomial_mul_monomial, C_mul_monomial, add_comm,
          faceExp_erase_add hv, hε hv, smul_eq_mul]
        congr 1
        ring
      · intro v hv hvs
        have hvW : v ∈ W := by
          by_contra h0
          exact hvs (Finset.mem_sdiff.mpr ⟨hv, h0⟩)
        have h1 : q (τ.erase v) = 0 :=
          ite_eq_right fun h0 => Finset.notMem_erase v τ (h0.1 hvW)
        rw [h1, smul_zero]
    · refine Finset.sum_eq_zero fun v hv => ?_
      have h1 : q (τ.erase v) = 0 := ite_eq_right fun h0 => hτ
        ⟨h0.1.trans (Finset.erase_subset v τ), by
          have := Finset.card_erase_add_one hv
          omega⟩
      rw [h1, smul_zero]
  obtain ⟨g, -, hg⟩ := h (fun τ => π (q τ)) (fun τ hτ => by
    have h1 : q τ = 0 := ite_eq_right fun h0 => hτ h0.2
    rw [h1, map_zero]) fun τ => by
      rw [koszulDiff_map, hcalc]
      split_ifs with hτ
      · refine (hπ _).mpr fun m hm => ?_
        rw [coeff_monomial]
        split_ifs with hm'
        · subst hm'
          rw [support_faceExp] at hm
          rw [hc _ ⟨hm, Finset.sdiff_disjoint⟩ (by
            rw [Finset.card_sdiff_of_subset hτ.1, hτ.2]; omega), mul_zero]
        · rfl
      · exact map_zero π
  choose p hp using fun τ => hπs (g τ)
  refine ⟨fun η => ε η * (p (η ∪ W)).coeff (faceExp η), ?_⟩
  rintro ρ ⟨hρ, hdis⟩ hcard
  have hsd : (ρ ∪ W) \ W = ρ := Finset.union_sdiff_cancel_right hdis
  have h1 : π (koszulDiff (X : ι → MvPolynomial ι k) p (ρ ∪ W) - q (ρ ∪ W)) = 0 := by
    rw [map_sub, ← koszulDiff_map, ← hg (ρ ∪ W)]
    simp only [hp, sub_self]
  have h2 := (hπ _).mp h1 (faceExp ρ) (by rwa [support_faceExp])
  have h3 : q (ρ ∪ W) = monomial (faceExp ρ) (ε ρ * c ρ) := by
    change (if _ then _ else _) = _
    rw [ite_eq_left ⟨Finset.subset_union_right, by
      rw [Finset.card_union_of_disjoint hdis, hcard]⟩, hsd]
  rw [coeff_sub, h3, coeff_monomial, ite_eq_left rfl, sub_eq_zero, koszulDiff_apply, coeff_sum] at h2
  have h4 : ∀ v ∈ ρ ∪ W, ((sgn (MvPolynomial ι k) (ρ ∪ W) v * X v) • p ((ρ ∪ W).erase v)).coeff
      (faceExp ρ) = if v ∈ ρ then sgn k ρ v * shiftSign k W v *
        (p (ρ.erase v ∪ W)).coeff (faceExp (ρ.erase v)) else 0 := by
    intro v hv
    have h5 : sgn (MvPolynomial ι k) (ρ ∪ W) v = C (sgn k ρ v * shiftSign k W v) := by
      rw [← sgn_union hdis, sgn, sgn, map_pow, map_neg, map_one]
    rw [h5, smul_eq_mul, mul_assoc, coeff_C_mul]
    split_ifs with hvρ
    · have hvW : v ∉ W := Finset.disjoint_left.mp hdis hvρ
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvW, ← faceExp_erase_add hvρ,
        add_comm, coeff_X_mul]
    · rw [coeff_X_mul', ite_eq_right (by rwa [support_faceExp]), mul_zero]
  rw [Finset.sum_congr rfl h4, Finset.sum_ite_mem, Finset.union_inter_cancel_left] at h2
  have h6 : c ρ = ε ρ * (ε ρ * c ρ) := by rw [← mul_assoc, hε2, one_mul]
  rw [h6, ← h2, cobdry_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hε hv, smul_eq_mul]
  linear_combination (ε (ρ.erase v) * sgn k ρ v *
    (p (ρ.erase v ∪ W)).coeff (faceExp (ρ.erase v))) * shiftSign_sq (k := k) W v

end FaceRing

end TopComb.FaceRing
