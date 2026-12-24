module

public import TopComb.Cech.Floyd
public import TopComb.Cech.SmithGysinRank
public import TopComb.CechBorel.Localization

@[expose] public section

/-!
# Ranks in Čech–Borel cohomology

Let `G` be a group of prime order `p` and `A` an invariant subset of a `G`-space `X` with finite
ranks `hᵢ = rk Ȟⁱ(X, A; ℤ_p)`.

* `CechBorel.finrank_HG_le`: `rk Ȟⁿ_G(X, A; ℤ_p) ≤ ∑_{i ≤ n} hᵢ`.
* `CechBorel.finrank_HG_of_totallyNonhomologous`: equality holds if `(X, A)` is totally
  nonhomologous to zero; conversely equality in the degrees `n` and `n + 1` implies that the
  classes of degree at most `n + 1` of the fibre lift (`CechBorel.surjective_toCech_of_finrank`).
* `CechBorel.sum_finrank_fixed_eq_iff`: for a finitistic `X` and a closed invariant `A`, the total
  ranks of `Ȟ^*(X, A; ℤ_p)` and `Ȟ^*(F, A ∩ F; ℤ_p)`, `F` the fixed set, are equal exactly when
  `(X, A)` is totally nonhomologous to zero (Bredon, *Introduction to Compact Transformation
  Groups*, Theorem VII.1.6, p. 374). `CechBorel.tsum_rankENat_fixed_eq_iff` is the form with
  sums in `ℕ∞` over all degrees.
-/

noncomputable section

open CategoryTheory Finset TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

/-- **Ranks in an exact sequence** `A → B → C`: `rk B ≤ rk A + rk C`, and if equality holds,
`B → C` is onto. -/
theorem finrank_le_of_exact {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [FiniteDimensional k A]
    [FiniteDimensional k C] {f : A →ₗ[k] B} {g : B →ₗ[k] C} (h : Function.Exact f g) :
    FiniteDimensional k B ∧ finrank k B ≤ finrank k A + finrank k C ∧
      (finrank k A + finrank k C ≤ finrank k B → Function.Surjective g) := by
  have hk : LinearMap.ker g = LinearMap.range f := h.linearMap_ker_eq
  have : FiniteDimensional k (LinearMap.ker g) := hk ▸ inferInstance
  have : FiniteDimensional k (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  have hB : FiniteDimensional k B := Module.Finite.of_submodule_quotient (LinearMap.ker g)
  have h₁ := g.finrank_range_add_finrank_ker
  rw [hk] at h₁
  have h₂ := f.finrank_range_le
  have h₃ := (LinearMap.range g).finrank_le
  exact ⟨hB, by omega, fun h => LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (by omega))⟩

section Prime

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X] (A : Set X)

/-- **The rank of `Ȟⁱ(X, A; ℤ_p)`.** -/
abbrev fibreRank (i : ℕ) : ℕ :=
  finrank (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)

variable [ContinuousConstSMul G X] [T2Space X]

include hG in
/-- **The rank bounds for the coefficients `ℤ_p` and `I`**, with the lifts in case of equality. -/
theorem finrank_HG_HK [Finite G] (hA : ∀ g : G, g • A ⊆ A)
    [∀ i, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)] (n : ℕ) :
    (FiniteDimensional (ZMod p) (HG p G A n) ∧
      finrank (ZMod p) (HG p G A n) ≤ ∑ i ∈ range (n + 1), fibreRank p A i ∧
      (∑ i ∈ range (n + 1), fibreRank p A i ≤ finrank (ZMod p) (HG p G A n) → ∀ i k, i + 2 * k = n →
        Function.Surjective (toCech (G := G) A (Fp.{u} p) i).hom)) ∧
    FiniteDimensional (ZMod p) (HK p G A n) ∧
      finrank (ZMod p) (HK p G A n) ≤ ∑ i ∈ range (n + 1), fibreRank p A i ∧
      (∑ i ∈ range (n + 1), fibreRank p A i ≤ finrank (ZMod p) (HK p G A n) → ∀ i k,
        i + 2 * k + 1 = n → Function.Surjective (toCech (G := G) A (Fp.{u} p) i).hom) := by
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h0 : ∀ {V W : Type u} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W]
      [Module (ZMod p) W] (f : V →ₗ[ZMod p] W), Function.Injective f →
        Function.Exact (0 : PUnit.{u + 1} →ₗ[ZMod p] V) f := fun f hf y =>
    ⟨fun hy => ⟨0, (hf (hy.trans (map_zero f).symm)).symm⟩, fun ⟨_, hx⟩ => hx ▸ map_zero f⟩
  induction n with
  | zero =>
    obtain ⟨h₁, h₂, h₃⟩ := finrank_le_of_exact (h0 _ (injective_toCech_zero (G := G) p A hA))
    obtain ⟨h₁', h₂', -⟩ := finrank_le_of_exact (h0 _ (injective_kernelToCech_zero (G := G) p A hA))
    rw [finrank_zero_of_subsingleton (R := ZMod p) (M := PUnit.{u + 1}), zero_add] at h₂ h₃ h₂'
    rw [zero_add, sum_range_one]
    exact ⟨⟨h₁, h₂, fun h i k hi => by
      obtain rfl : i = 0 := by omega
      exact h₃ h⟩, h₁', h₂', fun _ i k hi => by omega⟩
  | succ n ih =>
    obtain ⟨⟨i₁, i₂, i₃⟩, j₁, j₂, j₃⟩ := ih
    obtain ⟨h₁, h₂, h₃⟩ := finrank_le_of_exact (exact_fromKernel_toCech p A hA hg n)
    obtain ⟨h₁', h₂', -⟩ := finrank_le_of_exact (exact_toKernel_kernelToCech (G := G) p A hA n)
    have hf : finrank (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (n + 1)) =
      fibreRank p A (n + 1) := rfl
    rw [sum_range_succ]
    refine ⟨⟨h₁, h₂.trans (Nat.add_le_add_right j₂ _), fun h i k hi => ?_⟩, h₁',
      h₂'.trans (Nat.add_le_add_right i₂ _), fun h i k hi => i₃ (by omega) i k (by omega)⟩
    cases k with
    | zero =>
      obtain rfl : i = n + 1 := by omega
      exact h₃ (by omega)
    | succ k => exact j₃ (by omega) i k (by omega)

include hG in
/-- **The rank bound** `rk Ȟⁿ_G(X, A; ℤ_p) ≤ ∑_{i ≤ n} rk Ȟⁱ(X, A; ℤ_p)` (Bredon, *Introduction to
Compact Transformation Groups*, p. 375). -/
theorem finrank_HG_le (hA : ∀ g : G, g • A ⊆ A)
    [∀ i, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)] (n : ℕ) :
    FiniteDimensional (ZMod p) (HG p G A n) ∧ finrank (ZMod p) (HG p G A n) ≤
      ∑ i ∈ range (n + 1), finrank (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) :=
  have := finite_of_card hG
  have h := (finrank_HG_HK p hG A hA n).1
  ⟨h.1, h.2.1⟩

variable {p A} in
include hG in
/-- **Freeness as a linear isomorphism**: if all classes of the fibre lift,
`Ȟⁿ_G(X, A; ℤ_p) ≅ ∏_{i ≤ n} Ȟⁱ(X, A; ℤ_p)`. -/
theorem nonempty_equiv_of_totallyNonhomologous (hA : ∀ g : G, g • A ⊆ A)
    (hT : TotallyNonhomologous (G := G) p A) (n : ℕ) :
    Nonempty ((∀ i : Fin (n + 1), Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) ≃ₗ[ZMod p]
      HG p G A n) := by
  have := finite_of_card hG
  have hw : ∀ m, ∃ w : HBG.{u} p G m, w ≠ 0 := fun m =>
    have := nontrivial_of_finrank_pos (finrank_HBG.{u} p hG m ▸ one_pos)
    exists_ne 0
  choose w hw using hw
  have hs : ∀ {V W : Type u} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W]
      [Module (ZMod p) W] (f : V →ₗ[ZMod p] W), Function.Surjective f →
        ∃ l : W →ₗ[ZMod p] V, f ∘ₗ l = LinearMap.id := fun f hf =>
    f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  choose l hl using fun i => hs (toCech (G := G) A (Fp.{u} p) i).hom (hT i)
  exact ⟨LinearEquiv.ofBijective _
    ((bijective_liftSum p A hG l (fun i x => LinearMap.congr_fun (hl i) x) hA n).1 w hw)⟩

include hG in
/-- **Equality of the ranks** if `(X, A)` is totally nonhomologous to zero. -/
theorem finrank_HG_of_totallyNonhomologous (hA : ∀ g : G, g • A ⊆ A)
    [∀ i, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)]
    (hT : TotallyNonhomologous (G := G) p A) (n : ℕ) :
    finrank (ZMod p) (HG p G A n) = ∑ i ∈ range (n + 1), fibreRank p A i := by
  obtain ⟨e⟩ := nonempty_equiv_of_totallyNonhomologous hG hA hT n
  rw [← e.finrank_eq, finrank_pi_fintype, Finset.sum_range]

variable [ParacompactSpace X]

include hG in
/-- **The cohomology of the fixed set vanishes above that of `X`**, by the inequality of Floyd
(Bredon, *Introduction to Compact Transformation Groups*, Theorem III.7.9, p. 144). -/
theorem subsingleton_fixed_of_large (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hX : Finitistic X) (m : ℕ)
    (hm : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)) (i : ℕ)
    (hi : m < i) : Subsingleton (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
      (Subtype.val ⁻¹' A) (Fp.{u} p) i) := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h := floyd_rank_inequality hA' (Fp.{u} p) hA hG hg hX le_rfl
    (Nat.le_sub_one_of_lt (Fact.out : p.Prime).one_lt) i
  have h0 : ∀ j : Set.Ici i,
      rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) j) = 0 := fun j =>
    have := hm j (lt_of_lt_of_le hi j.2)
    rankENat_eq_zero
  rw [tsum_congr h0, tsum_zero, nonpos_iff_eq_zero, add_eq_zero, tsum_eq_zero_iff] at h
  exact rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 (h.2 ⟨i, le_refl i⟩))

include hG in
/-- **The rank of `Ȟⁿ_G(X, A; ℤ_p)` in high degrees** is the total rank of `Ȟ^*(F, A ∩ F; ℤ_p)` in
the degrees up to `n`. -/
theorem finrank_HG_eq_sum_fixed (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hX : Finitistic X) (m : ℕ)
    (hm : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i))
    [∀ i, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)] (n : ℕ)
    (hn : m < n) : finrank (ZMod p) (HG p G A n) = ∑ i ∈ range (n + 1),
      fibreRank p (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) i := by
  have := finite_of_card hG
  let S : Set (fixedSub G X) := Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X)
  have hS : (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) = S :=
    Set.ext fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
  have hS' : ∀ g : G, g • S ⊆ S := by
    rintro g _ ⟨x, hx, rfl⟩
    change g • x ∈ S
    rwa [fixedSub_smul g x]
  have hT : TotallyNonhomologous (G := G) p S := fun n x => ⟨_, toCech_fromBase fixedSub_smul n x⟩
  have e : ∀ n > m, Nonempty (HG p G A n ≃ₗ[ZMod p] HG p G S n) := fun n hn =>
    ⟨(LinearEquiv.ofBijective _ (bijective_toFixed p hG A hA hA' m hm hX n hn)).trans
      (fixedIso p A n).toLinearEquiv⟩
  have hfin : ∀ i, FiniteDimensional (ZMod p)
      (Cech.cohomology PUnit.{1} (fixedSub G X) S (Fp.{u} p) i) := fun i => by
    obtain ⟨e⟩ := e (i + m + 1) (by omega)
    obtain ⟨e'⟩ := nonempty_equiv_of_totallyNonhomologous hG hS' hT (i + m + 1)
    have := (finrank_HG_le p hG A hA' (i + m + 1)).1
    exact Module.Finite.of_surjective ((LinearMap.proj (⟨i, by omega⟩ : Fin (i + m + 1 + 1))) ∘ₗ
      (e.trans e'.symm).toLinearMap) (by
        rw [LinearMap.coe_comp]
        exact (Function.surjective_eval _).comp (e.trans e'.symm).surjective)
  obtain ⟨e⟩ := e n hn
  have h₁ := e.finrank_eq
  have h₂ := finrank_HG_of_totallyNonhomologous p hG S hS' hT n
  rw [hS, h₁, h₂]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun M : ModuleCat.{u} (ZMod p) =>
    finrank (ZMod p) M) (rfl : Cech.cohomology PUnit.{1} (fixedSub G X) S (Fp.{u} p) i =
      Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X) S (Fp.{u} p) i)

include hG in
/-- **Theorem VII.1.6, (a) ⟺ (c)** (Bredon, *Introduction to Compact Transformation Groups*,
p. 374): let `X` be a finitistic `G`-space, `G` of prime order `p`, `F` the fixed set and `A ⊆ X`
closed and invariant with finite ranks `rk Ȟⁱ(X, A; ℤ_p)`, zero for `i > m`. Then
`∑ᵢ rk Ȟⁱ(F, A ∩ F; ℤ_p) = ∑ᵢ rk Ȟⁱ(X, A; ℤ_p)` if and only if `(X, A)` is totally nonhomologous
to zero. -/
theorem sum_finrank_fixed_eq_iff (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hX : Finitistic X) (m : ℕ)
    (hm : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i))
    [∀ i, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)] :
    (∑ i ∈ range (m + 1), finrank (ZMod p) (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' A) (Fp.{u} p) i) =
      ∑ i ∈ range (m + 1), finrank (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)) ↔
      TotallyNonhomologous (G := G) p A := by
  have := finite_of_card hG
  have hsum : ∀ (f : ℕ → ℕ) (n : ℕ), (∀ i > m, f i = 0) → m < n →
      ∑ i ∈ range (n + 1), f i = ∑ i ∈ range (m + 1), f i := fun f n hf hn =>
    eventually_constant_sum (fun i hi => hf i hi) (by omega)
  have ha := fun n (hn : m < n) => (finrank_HG_eq_sum_fixed p hG A hA hA' hX m hm n hn).trans
    (hsum _ n (fun i hi =>
      have := subsingleton_fixed_of_large p hG A hA hA' hX m hm i hi
      finrank_zero_of_subsingleton) hn)
  have hA₀ : ∀ i > m, fibreRank p A i = 0 := fun i hi =>
    have := hm i hi
    finrank_zero_of_subsingleton
  refine ⟨fun h n => ?_, fun hT => ?_⟩
  · by_cases hn : m < n
    · have := hm n hn
      exact fun y => ⟨0, Subsingleton.elim _ _⟩
    · have hN : m < n + 2 * (m + 1) := by omega
      exact (finrank_HG_HK p hG A hA' _).1.2.2
        (((hsum _ _ hA₀ hN).trans h.symm).trans (ha _ hN).symm).le n (m + 1) rfl
  · exact (ha (m + 1) (by omega)).symm.trans ((finrank_HG_of_totallyNonhomologous p hG A hA' hT
      _).trans (hsum _ (m + 1) hA₀ (by omega)))

include hG in
/-- **Theorem VII.1.6, (a) ⟺ (c), with sums over all degrees** (Bredon, *Introduction to Compact
Transformation Groups*, p. 374): if `∑ᵢ rk Ȟⁱ(X, A; ℤ_p) < ∞`, then
`∑ᵢ rk Ȟⁱ(X, A; ℤ_p) = ∑ᵢ rk Ȟⁱ(F, A ∩ F; ℤ_p)` if and only if `(X, A)` is totally nonhomologous
to zero. -/
theorem tsum_rankENat_fixed_eq_iff (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hX : Finitistic X)
    (hfin : ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) < ⊤) :
    ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) =
        ∑' i, rankENat (ZMod p) (fixedPointsCohomology G X p (Fp.{u} p) A i) ↔
      TotallyNonhomologous (G := G) p A := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hF := (floyd_rank_lt_top hA' (Fp.{u} p) hA hG hg hX le_rfl
    (Nat.le_sub_one_of_lt (Fact.out : p.Prime).one_lt) (n := 0)
    ((tsum_Ici_zero fun i => rankENat (ZMod p)
      (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)).trans_lt hfin)).2
  have hF' := (tsum_Ici_zero fun i => rankENat (ZMod p)
    (fixedPointsCohomology G X p (Fp.{u} p) A i)).symm.trans_lt hF
  obtain ⟨m, hm⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hfin
  have hm' : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) := fun i hi =>
    rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 (hm i hi.le))
  have hd : ∀ E : ℕ → ModuleCat.{u} (ZMod p), ∑' i, rankENat (ZMod p) (E i) < ⊤ →
      ∀ i, FiniteDimensional (ZMod p) (E i) := fun E h i =>
    finiteDimensional_of_rankENat_lt_top ((le_tsum (fun i => rankENat (ZMod p) (E i)) i).trans_lt h)
  have key : ∀ E : ℕ → ModuleCat.{u} (ZMod p), (∀ i, FiniteDimensional (ZMod p) (E i)) →
      (∀ i > m, Subsingleton (E i)) → ∑' i, rankENat (ZMod p) (E i) =
        ((∑ i ∈ range (m + 1), finrank (ZMod p) (E i) : ℕ) : ℕ∞) := fun E _ h0 => by
    rw [tsum_eq_sum (s := range (m + 1)) fun i hi =>
      have := h0 i (by simpa using hi)
      rankENat_eq_zero, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => rankENat_eq_finrank
  have hd₁ := hd _ hfin
  rw [key _ hd₁ hm', key _ (hd _ hF') (subsingleton_fixed_of_large p hG A hA hA' hX m hm'),
    Nat.cast_inj, eq_comm]
  exact sum_finrank_fixed_eq_iff p hG A hA hA' hX m hm'

end Prime

end TopComb.CechBorel
