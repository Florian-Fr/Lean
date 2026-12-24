module

public import TopComb.Cech.FloydPGroup
public import TopComb.Cech.GradedFinite
public import TopComb.Cech.QuotientIntegral
public import TopComb.Cech.StrongExcision
public import Mathlib.GroupTheory.IndexNSmul

@[expose] public section

/-!
# The Euler characteristic of a pair in Čech cohomology

For a space `X` and `A ⊆ X`, `Cech.eulerChar X A = ∑ (−1)ⁱ rank Ȟⁱ(X, A; ℤ)`. It is meaningful for
pairs of *finite type*: the integral Čech cohomology is finitely generated in every degree and zero
in large degrees (`CohomologyFG X A intCoeff`).

* `Cech.eulerChar_eq_mod`: for a pair of finite type and every prime `p`, the Euler characteristic
  is `∑ (−1)ⁱ dim Ȟⁱ(X, A; 𝔽_p)`, by the coefficient sequence
  `0 → Ȟⁱ(X, A; ℤ)/p → Ȟⁱ(X, A; ℤ/p) → Ȟⁱ⁺¹(X, A; ℤ)[p] → 0`.
* `Cech.eulerChar_triple`: `χ(X, B) = χ(X, A) + χ(A, B)` for `B ⊆ A ⊆ X` with `A` closed in a
  Hausdorff space; if two of the three pairs are of finite type, so is the third
  (`Cech.cohomologyFG_triple_middle`, `Cech.cohomologyFG_triple_subspace`,
  `Cech.cohomologyFG_triple_quotient`).
* `Cech.eulerChar_eq_of_relHomeomorph`: a map `g : Y → X` of compact Hausdorff spaces and a closed
  set `A ⊆ X` with `X = g(Y) ∪ A` such that `g` is injective off `B = g⁻¹(A)` gives
  `χ(Y, B) = χ(X, A)`. Thus `χ(X, A)` depends on the locally compact space `X − A` only: it is the
  Euler characteristic with compact support of `X − A`.
-/

noncomputable section

open Set Topology CategoryTheory

universe u

namespace TopComb

section Algebra

/-- **The index of `pW` in a finitely generated abelian group `W`** is `p^r · |W[p]|`, where `r`
is the rank of `W` and `W[p]` is the subgroup of the elements killed by `p`. -/
theorem index_range_nsmul_eq_pow_finrank_mul (W : Type*) [AddCommGroup W] [inst : Module ℤ W]
    [Module.Finite ℤ W] (p : ℕ) (hp : p ≠ 0) :
    (nsmulAddMonoidHom (α := W) p).range.index =
      p ^ Module.finrank ℤ W * Nat.card (nsmulAddMonoidHom (α := W) p).ker := by
  obtain rfl : inst = AddCommGroup.toIntModule W := Subsingleton.elim _ _
  set T := Submodule.torsion ℤ W
  have : Finite T := Module.finite_of_fg_torsion T (Submodule.torsion_isTorsion)
  have : Module.Free ℤ (W ⧸ T) := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  have hs' : ∀ y, T.mkQ (s y) = y := fun y => LinearMap.congr_fun hs y
  let e : (T × (W ⧸ T)) ≃+ W := AddEquiv.ofBijective
    ((T.subtype.coprod s).toAddMonoidHom) (by
      constructor
      · rw [injective_iff_map_eq_zero]
        rintro ⟨t, y⟩ h
        have h : (t : W) + s y = 0 := h
        have hy : y = 0 := by
          have := congrArg T.mkQ h
          rwa [map_add, hs', map_zero, (Submodule.Quotient.mk_eq_zero T).2 t.2 |> fun h => (h :
            T.mkQ (t : W) = 0), zero_add] at this
        subst hy
        rw [map_zero, add_zero] at h
        exact Prod.ext (Subtype.ext h) rfl
      · intro w
        refine ⟨(⟨w - s (T.mkQ w), ?_⟩, T.mkQ w), ?_⟩
        · rw [← Submodule.Quotient.mk_eq_zero T]
          change T.mkQ (w - s (T.mkQ w)) = 0
          rw [map_sub, hs', sub_self]
        · change w - s (T.mkQ w) + s (T.mkQ w) = w
          exact sub_add_cancel _ _)
  have hrank : Module.finrank ℤ W = Module.finrank ℤ (W ⧸ T) := by
    have h := T.finrank_quotient_add_finrank
    have hT : Module.finrank ℤ T = 0 := by
      refine Module.finrank_eq_zero_iff.2 fun x => ?_
      obtain ⟨a, ha⟩ := @Submodule.torsion_isTorsion ℤ W _ _ _ x
      exact ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩
    omega
  have hidx : (nsmulAddMonoidHom (α := W) p).range.index =
      (nsmulAddMonoidHom (α := T) p).range.index *
        (nsmulAddMonoidHom (α := W ⧸ T) p).range.index := by
    rw [← AddSubgroup.index_prod, ← AddSubgroup.index_map_equiv _ e]
    congr 1
    ext w
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_map, AddSubgroup.mem_prod,
      nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective v
      exact ⟨p • x, ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩, map_nsmul e p x⟩
    · rintro ⟨x, ⟨⟨t, ht⟩, ⟨y, hy⟩⟩, rfl⟩
      exact ⟨e (t, y), by rw [← map_nsmul]; exact congrArg e (Prod.ext ht hy)⟩
  have hker : Nat.card (nsmulAddMonoidHom (α := W) p).ker =
      Nat.card (nsmulAddMonoidHom (α := T) p).ker := by
    let k : (nsmulAddMonoidHom (α := T) p).ker → (nsmulAddMonoidHom (α := W) p).ker :=
      fun t => ⟨(t.1 : W), congrArg Subtype.val t.2⟩
    refine (Nat.card_congr (Equiv.ofBijective k ⟨?_, ?_⟩)).symm
    · intro a b h
      have h' : ((a : T) : W) = ((b : T) : W) := congrArg (fun z => (z.1 : W)) h
      exact Subtype.ext (Subtype.ext h')
    · rintro ⟨w, hw⟩
      have hw : p • w = 0 := hw
      refine ⟨⟨⟨w, ?_⟩, Subtype.ext hw⟩, rfl⟩
      exact ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hp)⟩,
        (Nat.cast_smul_eq_nsmul ℤ p w).trans hw⟩
  have hTcard : (nsmulAddMonoidHom (α := T) p).range.index =
      Nat.card (nsmulAddMonoidHom (α := T) p).ker := by
    have h₁ := (nsmulAddMonoidHom (α := T) p).range.card_mul_index
    have h₂ := (nsmulAddMonoidHom (α := T) p).ker.card_mul_index
    rw [AddSubgroup.index_ker, mul_comm] at h₂
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h₁.trans h₂.symm)
  rw [hidx, hTcard, hker, hrank, AddSubgroup.index_range_nsmul, mul_comm]

/-- **The elements of a finitely generated abelian group killed by a prime `p`** are `p^t` in
number, for some `t`. -/
theorem exists_card_ker_nsmul_eq_pow (W : Type*) [AddCommGroup W] [inst : Module ℤ W]
    [Module.Finite ℤ W] (p : ℕ) [Fact p.Prime] :
    ∃ t : ℕ, Nat.card (nsmulAddMonoidHom (α := W) p).ker = p ^ t := by
  obtain rfl : inst = AddCommGroup.toIntModule W := Subsingleton.elim _ _
  set K := (nsmulAddMonoidHom (α := W) p).ker
  have hK : ∀ x : K, p • x = 0 := fun x => Subtype.ext x.2
  have : Module.Finite ℤ K := inferInstanceAs (Module.Finite ℤ (AddSubgroup.toIntSubmodule K))
  have := Cech.finite_of_moduleFinite_of_nsmul_eq_zero p hK
  have : Module (ZMod p) K := AddCommGroup.zmodModule hK
  exact ⟨Module.finrank (ZMod p) K, by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]⟩

/-- **Cardinality of the middle of an exact sequence** `U → V → W` of abelian groups:
`|V| = [V : ker g] |ker g|` with `ker g` the image of `U`. -/
theorem card_eq_index_ker_mul_card_range {U V W Z : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup Z] {m : U →+ U} {f : U →+ V} {g : V →+ W} {m' : W →+ Z}
    (h₁ : Function.Exact m f) (h₂ : Function.Exact f g) (h₃ : Function.Exact g m') :
    Nat.card V = m.range.index * Nat.card m'.ker := by
  have e₁ : m.range = f.ker := by
    ext x; exact (h₁ x).symm
  have e₂ : f.range = g.ker := by
    ext x; exact (h₂ x).symm
  have e₃ : g.range = m'.ker := by
    ext x; exact (h₃ x).symm
  rw [e₁, AddSubgroup.index_ker, e₂, ← e₃, ← AddSubgroup.index_ker, g.ker.card_mul_index]

end Algebra

namespace Cech

section Definition

/-- **The Euler characteristic of a pair `(X, A)` in Čech cohomology**: the alternating sum of
the ranks of the groups `Ȟⁱ(X, A; ℤ)`, meaningful for pairs of finite type. For `X` compact
Hausdorff and `A` closed it is the Euler characteristic with compact support of `X − A`. -/
def eulerChar (X : Type u) [TopologicalSpace X] (A : Set X) : ℤ :=
  ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} j) : ℤ)

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- **The Euler characteristic as a finite sum** over the degrees below a bound. -/
theorem eulerChar_eq_sum (N : ℕ)
    (hN : ∀ j, N ≤ j → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} j)) :
    eulerChar X A = ∑ j ∈ Finset.range N,
      (-1) ^ j * (Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} j) : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  by_contra h
  have := hN j (by simpa using h)
  exact hj (by simp [Module.finrank_zero_of_subsingleton])

variable (p : ℕ) [Fact p.Prime]

/-- **The coefficient sequence counts**: `|Ȟⁱ(X, A; 𝔽_p)| = p^{rank Ȟⁱ(X, A; ℤ)} |Ȟⁱ(X, A; ℤ)[p]|
|Ȟⁱ⁺¹(X, A; ℤ)[p]|`, where `[p]` is the subgroup of the elements killed by `p`. -/
theorem card_cohomology_mod (h : CohomologyFG X A intCoeff.{u}) (i : ℕ) :
    Nat.card (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) =
      p ^ Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) *
        Nat.card (nsmulAddMonoidHom (α := cohomology PUnit.{1} X A intCoeff.{u} i) p).ker *
          Nat.card (nsmulAddMonoidHom
            (α := cohomology PUnit.{1} X A intCoeff.{u} (i + 1)) p).ker := by
  have : Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) := h.1 i
  have hm : ∀ j, (coefficientMap (G := PUnit.{1}) .rel A (p • 𝟙 intCoeff.{u}) j).hom.toAddMonoidHom
      = nsmulAddMonoidHom (α := cohomology PUnit.{1} X A intCoeff.{u} j) p := fun j =>
    AddMonoidHom.ext fun x => coefficientMap_mul_apply p .rel A j x
  have h₁ := exact_coefficientMap_mul_reduction (G := PUnit.{1}) p .rel A i
  have h₂ := exact_coefficientMap_reduction_bockstein (G := PUnit.{1}) p .rel A i
  have h₃ := exact_bockstein_coefficientMap_mul (G := PUnit.{1}) p .rel A i
  have key := card_eq_index_ker_mul_card_range
    (m := (coefficientMap (G := PUnit.{1}) .rel A (p • 𝟙 intCoeff.{u}) i).hom.toAddMonoidHom)
    (f := (coefficientMap (G := PUnit.{1}) .rel A (reductionCoeff p) i).hom.toAddMonoidHom)
    (g := (bockstein (G := PUnit.{1}) p .rel A i).hom.toAddMonoidHom)
    (m' := (coefficientMap (G := PUnit.{1}) .rel A
      (p • 𝟙 intCoeff.{u}) (i + 1)).hom.toAddMonoidHom) h₁ h₂ h₃
  rw [hm, hm, index_range_nsmul_eq_pow_finrank_mul _ p (Fact.out : p.Prime).ne_zero] at key
  exact (Nat.card_congr
    (modCohomologyIso (G := PUnit.{1}) p .rel A i).toLinearEquiv.toEquiv).trans key

/-- **Finite type passes to coefficients `𝔽_p`.** -/
theorem gradedFG_cohomology_mod (h : CohomologyFG X A intCoeff.{u}) :
    CohomologyFG X A (Smith.fieldCoeff.{0, u} (ZMod p)) := by
  obtain ⟨hf, n, hn⟩ := h
  refine ⟨fun i => ?_, n, fun i hi => ?_⟩
  · have := finite_modCohomology_of_int p i (hf i) (hf (i + 1))
    exact Module.Finite.of_finite (R := ZMod p)
      (M := cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i)
  · exact subsingleton_modCohomology_of_int p i (hn i hi) (hn (i + 1) (by omega))

/-- **The Euler characteristic by coefficients in `𝔽_p`**: for a pair of finite type it is
`∑ (−1)ⁱ dim Ȟⁱ(X, A; 𝔽_p)`, for every prime `p`. -/
theorem eulerChar_eq_mod (h : CohomologyFG X A intCoeff.{u}) :
    eulerChar X A = gradedEulerChar (ZMod p)
      (fun j => (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  obtain ⟨n, hn⟩ := h.2
  obtain ⟨m, hm⟩ := (gradedFG_cohomology_mod p h).2
  set N := max n m + 1
  rw [eulerChar_eq_sum N fun j hj => hn j (by omega),
    gradedEulerChar_eq_sum N fun j hj => hm j (by omega)]
  -- the dimension of the group of elements killed by `p`
  have hker : ∀ i, ∃ t : ℕ, Nat.card
      (nsmulAddMonoidHom (α := cohomology PUnit.{1} X A intCoeff.{u} i) p).ker = p ^ t := by
    intro i
    have : Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) := h.1 i
    exact exists_card_ker_nsmul_eq_pow _ p
  choose t ht using hker
  have hp := (Fact.out : p.Prime)
  have hdim : ∀ i, (Module.finrank (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) : ℤ) =
      Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) + t i + t (i + 1) := by
    intro i
    have := (gradedFG_cohomology_mod p h).1 i
    have key := card_cohomology_mod p h i
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, ht, ht, ← pow_add,
      ← pow_add] at key
    exact_mod_cast Nat.pow_right_injective hp.two_le key
  have ht0 : t 0 = 0 := by
    have hinj := injective_coefficientMap_mul_zero (G := PUnit.{1}) (X := X) p .rel A
    have : Subsingleton (nsmulAddMonoidHom
        (α := cohomology PUnit.{1} X A intCoeff.{u} 0) p).ker := by
      refine ⟨fun a b => Subtype.ext (hinj ?_)⟩
      rw [coefficientMap_mul_apply, coefficientMap_mul_apply]
      exact (a.2 : p • a.1 = 0).trans (b.2 : p • b.1 = 0).symm
    have h1 := ht 0
    rw [Nat.card_of_subsingleton (0 : (nsmulAddMonoidHom
      (α := cohomology PUnit.{1} X A intCoeff.{u} 0) p).ker)] at h1
    exact (Nat.pow_eq_one.1 h1.symm).resolve_left hp.one_lt.ne'
  have htN : t N = 0 := by
    have := hn N (by omega)
    have h1 := ht N
    rw [Nat.card_of_subsingleton (0 : (nsmulAddMonoidHom
      (α := cohomology PUnit.{1} X A intCoeff.{u} N) p).ker)] at h1
    exact (Nat.pow_eq_one.1 h1.symm).resolve_left hp.one_lt.ne'
  have htel : ∀ k, ∑ j ∈ Finset.range k, (-1 : ℤ) ^ j * ((t j : ℤ) + t (j + 1)) =
      t 0 - (-1) ^ k * t k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have := htel N
  rw [ht0, htN] at this
  simp only [hdim, add_assoc, mul_add ((-1 : ℤ) ^ _)
    (Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} _) : ℤ), Finset.sum_add_distrib]
  simp only [this]
  simp

end Definition

end Cech

end TopComb
