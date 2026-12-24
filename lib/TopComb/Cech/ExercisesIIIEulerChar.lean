module

public import TopComb.Cech.ExercisesIIIFiniteGeneration
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Euler characteristics of actions of prime order trivial on integral cohomology

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.13 (p. 169): let `X` be a
finitistic space (paracompact Hausdorff) with `Ȟ*(X; ℤ)` finitely generated, and let `G = ℤ_p`,
`p` prime, act on `X`, trivially on `Ȟ*(X; ℤ)`; then `χ(X) = χ(X^G)`.

The Euler characteristics are those of mod `p` Čech cohomology, as in Theorem III.7.10, and for
`X` (or any space with finitely generated integral cohomology) the mod `p` Euler characteristic
is the integral one `∑ (−1)ⁱ rk Ȟⁱ(X; ℤ)` (`Cech.gradedEulerChar_eq_intEulerChar`).

* For a finitely generated abelian group `H`, `[H : pH] = p^{rk H} |H[p]|`
  (`Cech.index_range_nsmul_eq`), by the structure theorem.
* With the coefficient sequence, `|Ȟⁱ(X; 𝔽_p)| = [Hⁱ : pHⁱ] |Hⁱ⁺¹[p]|` for `Hⁱ = Ȟⁱ(X; ℤ)`, so
  `dim Ȟⁱ(X; 𝔽_p) = rk Hⁱ + sᵢ + sᵢ₊₁` with `|Hⁱ[p]| = p^{sᵢ}` and `s₀ = 0`; the alternating sum
  telescopes.
* If `G` acts trivially on `Ȟ*(X; ℤ)`, then `π^* μ^* = σ^* = p` and `μ^* π^* = p`, so
  `rk Ȟⁱ(X*; ℤ) = rk Ȟⁱ(X; ℤ)`; with Exercise III.1, `χ(X*) = χ(X)`, and Theorem III.7.10 gives
  `(p − 1) χ(X^G) = (p − 1) χ(X)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction Module
open scoped Pointwise

namespace TopComb.Cech

universe u v

section Algebra

variable (p : ℕ)

/-- The index of `pH` is invariant under isomorphisms. -/
theorem index_range_nsmul_congr {H H' : Type*} [AddCommGroup H] [AddCommGroup H'] (e : H ≃+ H') :
    (nsmulAddMonoidHom (α := H) p).range.index = (nsmulAddMonoidHom (α := H') p).range.index := by
  rw [← AddEquiv.map_range_nsmulAddMonoidHom e p, AddSubgroup.index_map_equiv]

/-- The order of `H[p]` is invariant under isomorphisms. -/
theorem card_ker_nsmul_congr {H H' : Type*} [AddCommGroup H] [AddCommGroup H'] (e : H ≃+ H') :
    Nat.card (nsmulAddMonoidHom (α := H) p).ker = Nat.card (nsmulAddMonoidHom (α := H') p).ker :=
  Nat.card_congr ((e.toEquiv.subtypeEquiv fun x => by
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change _ ↔ p • e x = 0
    rw [← map_nsmul, AddEquivClass.map_eq_zero_iff])
    : (nsmulAddMonoidHom (α := H) p).ker ≃ (nsmulAddMonoidHom (α := H') p).ker)

/-- For a finite abelian group `T`, `[T : pT] = |T[p]|`. -/
theorem index_range_nsmul_of_finite {T : Type*} [AddCommGroup T] [Finite T] :
    (nsmulAddMonoidHom (α := T) p).range.index = Nat.card (nsmulAddMonoidHom (α := T) p).ker := by
  have h1 := AddSubgroup.index_mul_card (nsmulAddMonoidHom (α := T) p).range
  have h2 := AddSubgroup.card_ker_mul_card_range (nsmulAddMonoidHom (α := T) p)
  have hpos : 0 < Nat.card (nsmulAddMonoidHom (α := T) p).range := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

/-- **Index of `pH` in a finitely generated abelian group**: `[H : pH] = p^{rk H} |H[p]|`, for a
prime `p`. -/
theorem index_range_nsmul_eq [Fact p.Prime] (H : Type*) [AddCommGroup H] [Module ℤ H]
    [Module.Finite ℤ H] :
    (nsmulAddMonoidHom (α := H) p).range.index =
      p ^ finrank ℤ H * Nat.card (nsmulAddMonoidHom (α := H) p).ker := by
  obtain rfl : ‹Module ℤ H› = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have : AddGroup.FG H := (Module.Finite.iff_addGroup_fg).mp inferInstance
  obtain ⟨n, ι, _, q, hq, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  have : ∀ i, NeZero (q i ^ e i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  let T := DirectSum ι fun i => ZMod (q i ^ e i)
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hfr : finrank ℤ H = n := by
    rw [f.toIntLinearEquiv.finrank_eq]
    have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.fst ℤ (Fin n →₀ ℤ) T)
    rw [LinearMap.range_eq_top.mpr LinearMap.fst_surjective, finrank_top,
      Module.finrank_finsupp_self, Fintype.card_fin] at h
    have h0 : finrank ℤ (LinearMap.ker (LinearMap.fst ℤ (Fin n →₀ ℤ) T)) = 0 := by
      refine Module.IsTorsion.finrank_eq_zero fun x => ?_
      have hx : x.1.1 = 0 := LinearMap.mem_ker.mp x.2
      refine ⟨⟨(addOrderOf x.1.2 : ℤ), mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
      · exact_mod_cast (addOrderOf_pos x.1.2).ne'
      · refine Subtype.ext (Prod.ext ?_ ?_)
        · change ((addOrderOf x.1.2 : ℕ) : ℤ) • x.1.1 = 0
          rw [hx, smul_zero]
        · change ((addOrderOf x.1.2 : ℕ) : ℤ) • x.1.2 = 0
          rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
    rw [h0, add_zero] at h
    exact h.symm
  rw [hfr, index_range_nsmul_congr p f, card_ker_nsmul_congr p f]
  have hr : (nsmulAddMonoidHom (α := (Fin n →₀ ℤ) × T) p).range =
      (nsmulAddMonoidHom (α := Fin n →₀ ℤ) p).range.prod (nsmulAddMonoidHom (α := T) p).range := by
    rw [← AddMonoidHom.range_prodMap]
    rfl
  have hk : (nsmulAddMonoidHom (α := (Fin n →₀ ℤ) × T) p).ker =
      (nsmulAddMonoidHom (α := Fin n →₀ ℤ) p).ker.prod (nsmulAddMonoidHom (α := T) p).ker := by
    rw [← AddMonoidHom.ker_prodMap]
    rfl
  have hF : (nsmulAddMonoidHom (α := Fin n →₀ ℤ) p).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree
      (Fact.out : p.Prime).ne_zero)
  rw [hr, hk, AddSubgroup.index_prod, AddSubgroup.index_range_nsmul, Module.finrank_finsupp_self,
    Fintype.card_fin, index_range_nsmul_of_finite, hF, Nat.card_congr
      (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, AddSubgroup.card_bot, one_mul]

/-- A finite vector space over `𝔽_p` has order a power of `p`. -/
theorem exists_natCard_eq_pow [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : ∃ s, Nat.card V = p ^ s := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  rw [Nat.card_zmod] at h
  exact ⟨_, h⟩

/-- The `p`-torsion of an abelian group has order a power of `p`, when finite. -/
theorem exists_card_ker_nsmul_eq_pow [Fact p.Prime] (H : Type*) [AddCommGroup H]
    [Finite (nsmulAddMonoidHom (α := H) p).ker] :
    ∃ s, Nat.card (nsmulAddMonoidHom (α := H) p).ker = p ^ s := by
  let _ : Module (ZMod p) (nsmulAddMonoidHom (α := H) p).ker :=
    AddCommGroup.zmodModule fun x => Subtype.ext (AddMonoidHom.mem_ker.mp x.2)
  exact exists_natCard_eq_pow p _

/-- The `p`-torsion of a finitely generated abelian group is finite. -/
theorem finite_ker_nsmul (H : Type*) [AddCommGroup H] [Module ℤ H] [Module.Finite ℤ H]
    (hp : p ≠ 0) : Finite (nsmulAddMonoidHom (α := H) p).ker := by
  obtain rfl : ‹Module ℤ H› = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have : Module.Finite ℤ (nsmulAddMonoidHom (α := H) p).ker.toIntSubmodule :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite ℤ (nsmulAddMonoidHom (α := H) p).ker := this
  refine Module.finite_of_fg_torsion _ fun x => ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero
    (by exact_mod_cast hp)⟩, Subtype.ext ?_⟩
  change (p : ℤ) • (x : H) = 0
  rw [natCast_zsmul]
  exact AddMonoidHom.mem_ker.mp x.2

/-- **Ranks along maps with a quasi-inverse up to `N`**: if `g ∘ f = N` with `N ≠ 0`, then
`rk A ≤ rk B`, the kernel of `f` being torsion. -/
theorem finrank_le_of_comp_eq_nsmul {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B]
    [Module ℤ B] [Module.Finite ℤ A] [Module.Finite ℤ B] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] A)
    {N : ℕ} (hN : N ≠ 0) (h : ∀ x, g (f x) = N • x) : finrank ℤ A ≤ finrank ℤ B := by
  obtain rfl : ‹Module ℤ A› = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : ‹Module ℤ B› = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have h0 : finrank ℤ (LinearMap.ker f) = 0 := by
    refine Module.IsTorsion.finrank_eq_zero fun x => ⟨⟨(N : ℤ), mem_nonZeroDivisors_of_ne_zero
      (by exact_mod_cast hN)⟩, Subtype.ext ?_⟩
    change (N : ℤ) • (x : A) = 0
    rw [natCast_zsmul, ← h, LinearMap.mem_ker.mp x.2, map_zero]
  rw [h0, add_zero] at hr
  rw [← hr]
  exact Submodule.finrank_le _

/-- **A telescoping alternating sum**. -/
theorem sum_range_neg_one_pow_mul_add (a : ℕ → ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (-1) ^ j * (a j + a (j + 1)) = a 0 - (-1) ^ N * a N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

end Algebra

section CardIdentity

variable {Y : Type u} [TopologicalSpace Y] {B : Set Y} (q : ℕ) [Fact q.Prime]

/-- **The order of the mod `q` cohomology**: with `Hⁱ = Ȟⁱ(Y, B; ℤ)` finitely generated,
`|Ȟᵏ(Y, B; 𝔽_q)| = [Hᵏ : qHᵏ] |Hᵏ⁺¹[q]|`, by the coefficient sequence. -/
theorem natCard_cohomology_mod (k : ℕ) :
    Nat.card (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k) =
      (nsmulAddMonoidHom (α := cohomology PUnit.{1} Y B intCoeff.{u} k) q).range.index *
        Nat.card (nsmulAddMonoidHom
          (α := cohomology PUnit.{1} Y B intCoeff.{u} (k + 1)) q).ker := by
  let red := (coefficientMap (G := PUnit.{1}) .rel B (reductionCoeff q) k).hom
  let β := (bockstein (G := PUnit.{1}) q .rel B k).hom
  have hM : Nat.card (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k) =
      Nat.card (cohomology PUnit.{1} Y B (modCoeff.{u} q) k) :=
    Nat.card_congr (modCohomologyIso (G := PUnit.{1}) q .rel B k).toLinearEquiv.toEquiv
  have h1 := AddSubgroup.card_ker_mul_card_range β.toAddMonoidHom
  have hk : β.toAddMonoidHom.ker = red.toAddMonoidHom.range := AddSubgroup.ext fun x =>
    exact_coefficientMap_reduction_bockstein q .rel B k x
  have hr : β.toAddMonoidHom.range =
      (nsmulAddMonoidHom (α := cohomology PUnit.{1} Y B intCoeff.{u} (k + 1)) q).ker :=
    AddSubgroup.ext fun x => by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
        ← coefficientMap_mul_apply q .rel B (k + 1) x]
      exact (exact_bockstein_coefficientMap_mul q .rel B k x).symm
  have hk' : red.toAddMonoidHom.ker =
      (nsmulAddMonoidHom (α := cohomology PUnit.{1} Y B intCoeff.{u} k) q).range :=
    AddSubgroup.ext fun x => by
      refine (exact_coefficientMap_mul_reduction q .rel B k x).trans ?_
      refine ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩
      · rw [nsmulAddMonoidHom_apply, ← coefficientMap_mul_apply q .rel B k y]
        exact hy
      · rw [coefficientMap_mul_apply q .rel B k y]
        exact hy
  rw [hM, ← h1, hk, hr, ← AddSubgroup.index_ker, hk']

end CardIdentity

section EulerChar

variable {Y : Type u} [TopologicalSpace Y] {B : Set Y}

/-- **The integral Euler characteristic** `∑ (−1)ⁱ rk Ȟⁱ(Y, B; ℤ)` (a `finsum`; meaningful when
`Ȟ*(Y, B; ℤ)` is finitely generated). -/
def intEulerChar (Y : Type u) [TopologicalSpace Y] (B : Set Y) : ℤ :=
  ∑ᶠ j : ℕ, (-1) ^ j * (finrank ℤ (cohomology PUnit.{1} Y B intCoeff.{u} j) : ℤ)

/-- **Mod `q` and integral Euler characteristics agree** for finitely generated integral Čech
cohomology: `χ(Y, B; 𝔽_q) = ∑ (−1)ⁱ rk Ȟⁱ(Y, B; ℤ)`. -/
theorem gradedEulerChar_eq_intEulerChar (q : ℕ) [Fact q.Prime] (h : IsFGCohomology Y B) :
    gradedEulerChar (ZMod q)
        (fun j => (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) j : Type u)) =
      intEulerChar Y B := by
  obtain ⟨hf, n, hn⟩ := h
  have hq := (Fact.out : q.Prime).two_le
  -- `|Hʲ[q]| = q^{s j}`
  have hfin : ∀ j, Finite (nsmulAddMonoidHom (α := cohomology PUnit.{1} Y B intCoeff.{u} j)
      q).ker := fun j => by
    have := hf j
    exact finite_ker_nsmul q _ (Fact.out : q.Prime).ne_zero
  choose s hs using fun j => exists_card_ker_nsmul_eq_pow q
    (cohomology PUnit.{1} Y B intCoeff.{u} j)
  have hs0 : s 0 = 0 := by
    have hb : (nsmulAddMonoidHom (α := cohomology PUnit.{1} Y B intCoeff.{u} 0) q).ker = ⊥ :=
      (AddMonoidHom.ker_eq_bot_iff _).mpr fun x y hxy => by
        have := injective_coefficientMap_mul_zero (G := PUnit.{1}) q .rel B
        refine this ?_
        rw [coefficientMap_mul_apply, coefficientMap_mul_apply]
        exact hxy
    have := hs 0
    rw [hb, AddSubgroup.card_bot] at this
    exact (Nat.pow_eq_one.mp this.symm).resolve_left (by omega)
  have hsn : s (n + 1) = 0 := by
    have := hn (n + 1) (by omega)
    have h1 := hs (n + 1)
    rw [Nat.card_unique] at h1
    exact (Nat.pow_eq_one.mp h1.symm).resolve_left (by omega)
  -- `dim Ȟʲ(Y, B; 𝔽_q) = rk Hʲ + s j + s (j + 1)`
  have hd : ∀ j, (finrank (ZMod q)
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) j) : ℤ) =
      finrank ℤ (cohomology PUnit.{1} Y B intCoeff.{u} j) + s j + s (j + 1) := by
    intro j
    have := hf j
    have := hf (j + 1)
    have hfd := finiteDimensional_of_rankENat_lt_top
      (rankENat_cohomology_lt_top_of_finite (Y := Y) (B := B) q j)
    have hc := natCard_cohomology_mod (Y := Y) (B := B) q j
    rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod, index_range_nsmul_eq q, hs,
      hs, ← pow_add, ← pow_add] at hc
    exact_mod_cast Nat.pow_right_injective hq hc
  rw [gradedEulerChar_eq_sum (n + 1) fun j hj => subsingleton_cohomology_mod_of_int q j
    (hn j (by omega)) (hn (j + 1) (by omega)), intEulerChar,
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun j hj => ?_]
  · rw [Finset.sum_congr rfl fun j _ => show (-1) ^ j * (finrank (ZMod q)
        (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) j) : ℤ) =
        (-1) ^ j * (finrank ℤ (cohomology PUnit.{1} Y B intCoeff.{u} j) : ℤ) +
          (-1) ^ j * ((s j : ℤ) + s (j + 1)) by rw [hd j]; ring,
      Finset.sum_add_distrib, sum_range_neg_one_pow_mul_add (fun j => (s j : ℤ)), hs0, hsn]
    simp
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hjn
    have := hn j (by omega)
    exact hj (by simp only [Module.finrank_zero_of_subsingleton]; simp)

end EulerChar

section TrivialAction

variable {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

omit [Finite G] in
/-- **Ranks of the orbit space for actions trivial on integral cohomology**: if `G` acts
trivially on `Ȟⁱ(X, A; ℤ)` and both `Ȟⁱ(X, A; ℤ)` and `Ȟⁱ(X*, A*; ℤ)` are finitely generated,
they have the same rank, since `μ^* π^* = |G|` and `π^* μ^* = σ^* = |G|`. -/
theorem finrank_quotient_cohomology_eq [Fintype G] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
    (i : ℕ) (htriv : ∀ g : G, smulCohomologyMap intCoeff.{u} i hA g = 𝟙 _)
    [Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} i)]
    [Module.Finite ℤ (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} i)] :
    finrank ℤ (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} i) =
      finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) := by
  refine le_antisymm (finrank_le_of_comp_eq_nsmul
    (quotientProjCohomologyMap G A intCoeff.{u} i).hom (transferCohomology intCoeff.{u} i hA).hom
    (Fintype.card_ne_zero (α := G)) fun z => ?_) (finrank_le_of_comp_eq_nsmul
    (transferCohomology intCoeff.{u} i hA).hom (quotientProjCohomologyMap G A intCoeff.{u} i).hom
    (Fintype.card_ne_zero (α := G)) fun z => ?_)
  · exact congrArg (fun φ => φ.hom z)
      (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u} i hA)
  · have h := congrArg (fun φ => φ.hom z)
      (transferCohomology_comp_quotientProjCohomologyMap intCoeff.{u} i hA)
    simp only [htriv, Finset.sum_const, Finset.card_univ] at h
    exact h

/-- **Exercise III.13** (Bredon, *Introduction to Compact Transformation Groups*, p. 169): let
`X` be a finitistic space with `Ȟ*(X; ℤ)` finitely generated, and let `G` of prime order `p` act
on `X`, trivially on `Ȟ*(X; ℤ)`. Then `χ(X) = χ(X^G)`, the Euler characteristics being those of
mod `p` Čech cohomology. -/
theorem gradedEulerChar_fixedPoints_eq {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    (hX : Finitistic X) (hfg : IsFGCohomology X ∅)
    (htriv : ∀ (g : G) (i : ℕ), smulCohomologyMap intCoeff.{u} i
      (fun g : G => (Set.smul_set_empty (a := g) (β := X)).subset) g = 𝟙 _) :
    gradedEulerChar (ZMod p) (fun j =>
        (fixedPointsCohomology G X p (Smith.fieldCoeff.{0, u} (ZMod p)) ∅ j : Type u)) =
      gradedEulerChar (ZMod p)
        (fun j => (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have : Fintype G := Fintype.ofFinite G
  have hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅ := fun g => (Set.smul_set_empty (a := g) (β := X)).subset
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hfgq := isFGCohomology_quotient hX isClosed_empty hA hfg
  have hrk : intEulerChar (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' ∅) =
      intEulerChar X ∅ := finsum_congr fun i => by
    have := hfg.1 i
    have := hfgq.1 i
    rw [finrank_quotient_cohomology_eq hA i (htriv · i)]
  have h := (floyd_euler hA (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty hG hg hX
    (tsum_rankENat_lt_top_of_isFGCohomology p hfg)).2.2
  rw [gradedEulerChar_eq_intEulerChar p hfg, gradedEulerChar_eq_intEulerChar p hfgq, hrk] at h
  rw [gradedEulerChar_eq_intEulerChar p hfg]
  have hp : ((p : ℤ) - 1) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  refine mul_left_cancel₀ hp ?_
  linear_combination h

end TrivialAction

end TopComb.Cech
