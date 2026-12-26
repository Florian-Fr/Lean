module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Graded algebras that are free over a polynomial ring

Let `B` be a commutative algebra over a field `k` with a grading by the natural numbers, and let
`θ_1, …, θ_n` be homogeneous elements of positive degrees that form a weakly regular sequence. Then
`B` is a free module over the polynomial ring `k[X_1, …, X_n]`, which acts through `X_i ↦ θ_i`
(`TopComb.FaceRing.free_of_isWeaklyRegular`). No finiteness is needed.

* `TopComb.FaceRing.linearIndependent_of_isWeaklyRegular`: if the variables are a weakly regular
  sequence on a module `M` over `k[X_1, …, X_n]`, a family in `M` that is linearly independent over
  `k` modulo the variables is linearly independent over `k[X_1, …, X_n]`.
* `TopComb.FaceRing.span_eq_top_of_graded`: homogeneous elements that span `B` over `k` modulo the
  `θ_i` span `B` over `k[X_1, …, X_n]`.
-/

public section

open MvPolynomial RingTheory.Sequence DirectSum

namespace TopComb.FaceRing

variable {k : Type*} [Field k] {n : ℕ}

/-! ### Linear independence -/

section Independent

variable {M : Type*} [AddCommGroup M] [Module (MvPolynomial (Fin n) k) M]

variable (k n) in
/-- The ideal of the first `t` variables. -/
noncomputable def initialIdeal (t : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (X '' {i : Fin n | i.val < t})

theorem mem_initialIdeal_iff {t : ℕ} {p : MvPolynomial (Fin n) k} :
    p ∈ initialIdeal k n t ↔ ∀ m, p.coeff m ≠ 0 → ∃ i : Fin n, i.val < t ∧ m i ≠ 0 := by
  rw [initialIdeal, mem_ideal_span_X_image]
  simp only [mem_support_iff, Set.mem_ofPred_eq]

theorem ofList_take_eq_initialIdeal (t : ℕ) :
    Ideal.ofList (((List.finRange n).map (X : Fin n → MvPolynomial (Fin n) k)).take t) =
      initialIdeal k n t := by
  rw [initialIdeal, Ideal.ofList]
  congr 1
  ext p
  rw [← List.map_take]
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  refine exists_congr fun i => and_congr_left fun _ => ?_
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.getElem_finRange, Fin.val_cast]
    omega
  · intro hi
    exact ⟨i.val, by simp [hi], by simp⟩

theorem mem_of_X_smul_mem (h : IsWeaklyRegular M
    ((List.finRange n).map (X : Fin n → MvPolynomial (Fin n) k))) (i : Fin n) {y : M}
    (hy : (X i : MvPolynomial (Fin n) k) • y ∈
      initialIdeal k n i.val • (⊤ : Submodule (MvPolynomial (Fin n) k) M)) :
    y ∈ initialIdeal k n i.val • (⊤ : Submodule (MvPolynomial (Fin n) k) M) := by
  have h1 := (isWeaklyRegular_iff_Fin M _).mp h ⟨i.val, by simp⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at h1
  have h2 := h1 y
  simp only [ofList_take_eq_initialIdeal] at h2
  exact h2 (by simpa using hy)

variable [Module k M] [IsScalarTower k (MvPolynomial (Fin n) k) M]

/-- **Independence over the polynomial ring.** Let the variables be a weakly regular sequence on the
module `M` over `k[X_1, …, X_n]`. A family in `M` that is linearly independent over `k` modulo the
variables is linearly independent over `k[X_1, …, X_n]`. -/
theorem linearIndependent_of_isWeaklyRegular {κ : Type*} {b : κ → M}
    (h : IsWeaklyRegular M ((List.finRange n).map (X : Fin n → MvPolynomial (Fin n) k)))
    (hb : ∀ a : κ →₀ k, Finsupp.linearCombination k b a ∈
      initialIdeal k n n • (⊤ : Submodule (MvPolynomial (Fin n) k) M) → a = 0) :
    LinearIndependent (MvPolynomial (Fin n) k) b := by
  let A := MvPolynomial (Fin n) k
  have key : ∀ s t : ℕ, s + t = n → ∀ c : κ →₀ A,
      Finsupp.linearCombination A b c ∈ initialIdeal k n t • (⊤ : Submodule A M) →
        ∀ j, c j ∈ initialIdeal k n t := by
    intro s
    induction s with
    | zero =>
      intro t ht c hc j
      obtain rfl : t = n := by omega
      -- Modulo all variables a polynomial is its constant term.
      let a : κ →₀ k := c.mapRange constantCoeff (map_zero _)
      have h1 : ∀ p : A, p - C (constantCoeff p) ∈ initialIdeal k t t := fun p => by
        refine mem_initialIdeal_iff.mpr fun m hm => ?_
        by_contra! hcon
        have h0 : m = 0 := Finsupp.ext fun i => hcon i i.2
        subst h0
        rw [coeff_sub, coeff_zero_C, constantCoeff_eq, sub_self] at hm
        exact hm rfl
      have h2 : Finsupp.linearCombination k b a ∈ initialIdeal k t t • (⊤ : Submodule A M) := by
        have h3 : Finsupp.linearCombination A b c - Finsupp.linearCombination k b a =
            ∑ i ∈ c.support, (c i - C (constantCoeff (c i))) • b i := by
          rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
            Finsupp.sum_mapRange_index (fun i => zero_smul k (b i)), Finsupp.sum, Finsupp.sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_smul, ← algebraMap_eq, algebraMap_smul]
        have h4 := Submodule.sum_mem (initialIdeal k t t • (⊤ : Submodule A M))
          fun i (_ : i ∈ c.support) =>
            Submodule.smul_mem_smul (h1 (c i)) (Submodule.mem_top (x := b i))
        rw [← h3] at h4
        have := Submodule.sub_mem _ hc h4
        rwa [sub_sub_cancel] at this
      have h5 : constantCoeff (c j) = 0 := by
        have := DFunLike.congr_fun (hb a h2) j
        rwa [Finsupp.mapRange_apply] at this
      have := h1 (c j)
      rwa [h5, map_zero, sub_zero] at this
    | succ s ih =>
      intro t ht
      let v : Fin n := ⟨t, by omega⟩
      -- Induction on a bound for the degrees.
      have hdeg : ∀ D : ℕ, ∀ c : κ →₀ A, (∀ j m, (c j).coeff m ≠ 0 → m.degree < D) →
          Finsupp.linearCombination A b c ∈ initialIdeal k n t • (⊤ : Submodule A M) →
            ∀ j, c j ∈ initialIdeal k n t := by
        intro D
        induction D with
        | zero =>
          exact fun c hD _ j => mem_initialIdeal_iff.mpr fun m hm =>
            absurd (hD j m hm) (Nat.not_lt_zero _)
        | succ D ihD =>
          intro c hD hc j
          have hle : initialIdeal k n t ≤ initialIdeal k n (t + 1) :=
            Ideal.span_mono (Set.image_mono fun i hi => Nat.lt_succ_of_lt hi)
          have hc1 := ih (t + 1) (by omega) c (Submodule.smul_mono_left hle hc)
          let r : κ →₀ A := c.mapRange (fun p => p.divMonomial (Finsupp.single v 1))
            (zero_divMonomial _)
          have hr : ∀ i, r i = (c i).divMonomial (Finsupp.single v 1) := fun i =>
            Finsupp.mapRange_apply
          have hrem : ∀ i, c i - X v * r i ∈ initialIdeal k n t := fun i => by
            refine mem_initialIdeal_iff.mpr fun m hm => ?_
            rw [coeff_sub, coeff_X_mul'] at hm
            split_ifs at hm with hv
            · rw [hr, coeff_divMonomial, add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr
                (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))), sub_self] at hm
              exact absurd rfl hm
            · rw [sub_zero] at hm
              obtain ⟨w, hw, hmw⟩ := mem_initialIdeal_iff.mp (hc1 i) m hm
              refine ⟨w, lt_of_le_of_ne (Nat.lt_succ_iff.mp hw) fun h0 => ?_, hmw⟩
              have : w = v := Fin.ext h0
              exact hv (Finsupp.mem_support_iff.mpr (this ▸ hmw))
          have h1 : (X v : A) • Finsupp.linearCombination A b r ∈
              initialIdeal k n t • (⊤ : Submodule A M) := by
            have h3 : Finsupp.linearCombination A b c - (X v : A) • Finsupp.linearCombination A b r =
                ∑ i ∈ c.support, (c i - X v * r i) • b i := by
              rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
                Finsupp.sum_mapRange_index (fun i => zero_smul A (b i)), Finsupp.sum, Finsupp.sum,
                Finset.smul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, mul_smul, hr]
            have h4 := Submodule.sum_mem (initialIdeal k n t • (⊤ : Submodule A M))
              fun i (_ : i ∈ c.support) =>
                Submodule.smul_mem_smul (hrem i) (Submodule.mem_top (x := b i))
            rw [← h3] at h4
            have := Submodule.sub_mem _ hc h4
            rwa [sub_sub_cancel] at this
          have h2 := ihD r (fun i m hm => by
            rw [hr, coeff_divMonomial] at hm
            have := hD i _ hm
            rw [map_add, Finsupp.degree_single] at this
            omega) (mem_of_X_smul_mem h v h1) j
          have := Ideal.add_mem _ (hrem j) (Ideal.mul_mem_left _ (X v) h2)
          rwa [sub_add_cancel] at this
      intro c
      refine hdeg ((c.support.sup fun j => (c j).support.sup fun m => m.degree) + 1) c
        fun j m hm => Nat.lt_succ_of_le ?_
      have hj : j ∈ c.support := Finsupp.mem_support_iff.mpr fun h0 => hm (by rw [h0]; rfl)
      exact (Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.degree) (mem_support_iff.mpr hm)).trans
        (Finset.le_sup (f := fun j => (c j).support.sup fun m => m.degree) hj)
  refine linearIndependent_iff.mpr fun c hc => Finsupp.ext fun j => ?_
  have h0 := key n 0 (Nat.add_zero n) c (by rw [hc]; exact Submodule.zero_mem _) j
  rw [mem_initialIdeal_iff] at h0
  ext m
  by_contra hm
  obtain ⟨i, hi, -⟩ := h0 m hm
  exact Nat.not_lt_zero _ hi

end Independent

/-! ### Graded algebras -/

variable {B : Type*} [CommRing B] [Algebra k B] [Algebra (MvPolynomial (Fin n) k) B]
  [IsScalarTower k (MvPolynomial (Fin n) k) B] (𝒜 : ℕ → Submodule k B) [GradedAlgebra 𝒜]
  {δ : Fin n → ℕ}

/-- **Spanning over the polynomial ring.** Homogeneous elements that span `B` over `k` modulo the
homogeneous elements `θ_i` of positive degrees span `B` over `k[X_1, …, X_n]`. -/
theorem span_eq_top_of_graded (hδ : ∀ i, 0 < δ i)
    (hθ : ∀ i, algebraMap (MvPolynomial (Fin n) k) B (X i) ∈ 𝒜 (δ i))
    {κ : Type*} {b : κ → B} {e : κ → ℕ} (hb : ∀ j, b j ∈ 𝒜 (e j))
    (hspan : ∀ x : B, ∃ a : κ →₀ k, x - Finsupp.linearCombination k b a ∈
      Ideal.span (Set.range fun i => algebraMap (MvPolynomial (Fin n) k) B (X i))) :
    Submodule.span (MvPolynomial (Fin n) k) (Set.range b) = ⊤ := by
  classical
  set N := Submodule.span (MvPolynomial (Fin n) k) (Set.range b)
  have hbN : ∀ j, b j ∈ N := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hkN : ∀ (a : k) (x : B), x ∈ N → a • x ∈ N := fun a x hx => by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a x]
    exact N.smul_mem _ hx
  have key : ∀ i : ℕ, ∀ x ∈ 𝒜 i, x ∈ N := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro x hx
      obtain ⟨a, ha⟩ := hspan x
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp ha
      have h1 : x = (decompose 𝒜 (Finsupp.linearCombination k b a) i : B) +
          ∑ l, (decompose 𝒜 (algebraMap (MvPolynomial (Fin n) k) B (X l) * y l) i : B) := by
        have h2 : x = Finsupp.linearCombination k b a +
            ∑ l, algebraMap (MvPolynomial (Fin n) k) B (X l) * y l := by
          simp only [smul_eq_mul, mul_comm (y _)] at hy
          rw [hy, add_sub_cancel]
        conv_lhs => rw [← decompose_of_mem_same 𝒜 hx, h2]
        rw [decompose_add, decompose_sum, DirectSum.add_apply, Submodule.coe_add,
          DFinsupp.finsetSum_apply, Submodule.coe_sum]
      rw [h1]
      refine N.add_mem ?_ (Submodule.sum_mem _ fun l _ => ?_)
      · rw [Finsupp.linearCombination_apply, Finsupp.sum, decompose_sum, DFinsupp.finsetSum_apply,
          Submodule.coe_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
        refine hkN _ _ ?_
        by_cases hj : e j = i
        · rw [decompose_of_mem_same 𝒜 (hj ▸ hb j)]
          exact hbN j
        · rw [decompose_of_mem_ne 𝒜 (hb j) hj]
          exact N.zero_mem
      · by_cases hl : δ l ≤ i
        · rw [coe_decompose_mul_of_left_mem_of_le 𝒜 (hθ l) hl, ← Algebra.smul_def]
          have := hδ l
          exact N.smul_mem _ (ih _ (by omega) _ (SetLike.coe_mem _))
        · rw [coe_decompose_mul_of_left_mem_of_not_le 𝒜 (hθ l) hl]
          exact N.zero_mem
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← sum_support_decompose 𝒜 x]
  exact Submodule.sum_mem _ fun i _ => key i _ (SetLike.coe_mem _)

/-- **Freeness over the polynomial ring of a regular sequence.** Let `B` be a commutative graded
algebra over a field `k`, and let the polynomial ring `k[X_1, …, X_n]` act on `B` through
homogeneous elements of positive degrees that form a weakly regular sequence. Then `B` is a free
module over `k[X_1, …, X_n]`. -/
theorem free_of_isWeaklyRegular (hδ : ∀ i, 0 < δ i)
    (hθ : ∀ i, algebraMap (MvPolynomial (Fin n) k) B (X i) ∈ 𝒜 (δ i))
    (h : IsWeaklyRegular B ((List.finRange n).map (X : Fin n → MvPolynomial (Fin n) k))) :
    Module.Free (MvPolynomial (Fin n) k) B := by
  classical
  set I : Ideal B := Ideal.span (Set.range fun i => algebraMap (MvPolynomial (Fin n) k) B (X i))
  -- The classes of the homogeneous elements span the quotient.
  let v : (Σ i, 𝒜 i) → B ⧸ I := fun x => Ideal.Quotient.mk I x.2
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' k v
  have hmk : ∀ c : κ →₀ k, Finsupp.linearCombination k (v ∘ a) c =
      Ideal.Quotient.mkₐ k I (Finsupp.linearCombination k (fun j => ((a j).2 : B)) c) := fun c => by
    rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
    rfl
  have hv : Submodule.span k (Set.range v) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sum_support_decompose 𝒜 x, map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨⟨i, decompose 𝒜 x i⟩, rfl⟩
  have hIle : ∀ x : B, x ∈ initialIdeal k n n • (⊤ : Submodule (MvPolynomial (Fin n) k) B) →
      x ∈ I := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun p hp y _ => ?_) fun _ _ => I.add_mem
    rw [Algebra.smul_def]
    refine I.mul_mem_right _ ?_
    have : initialIdeal k n n ≤ I.comap (algebraMap (MvPolynomial (Fin n) k) B) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, -, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩
    exact this hp
  refine Module.Free.of_basis (Module.Basis.mk (v := fun j => ((a j).2 : B))
    (linearIndependent_of_isWeaklyRegular h fun c hc => ?_)
    (span_eq_top_of_graded 𝒜 hδ hθ (e := fun j => (a j).1) (fun j => (a j).2.2) fun x => ?_).ge)
  · refine linearIndependent_iff.mp hli c ?_
    rw [hmk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIle _ hc)
  · have h1 : Ideal.Quotient.mk I x ∈ Submodule.span k (Set.range (v ∘ a)) := by
      rw [hsp, hv]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp h1
    refine ⟨c, Ideal.Quotient.eq.mp ?_⟩
    rw [← hc]
    exact hmk c

end TopComb.FaceRing
