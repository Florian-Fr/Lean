module

public import TopComb.CechBorel.OddPrimeConnecting
public import TopComb.CechBorel.OddPrimeNonhomologous

/-!
# Actions on cohomology products of two spheres that are not trivial on cohomology

Let `X` have the cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`, `0 < m`, with coefficients in `ℤ_p`, `p`
odd, and let a group of order `p` with generator `g` act on `X`. If `g^*` is not the identity, then
`n = m` is odd, and there is a class `b` of degree `n` such that `a = g^* b − b` satisfies
`g^* a = a` and `a b ≠ 0` (`CechBorel.exists_translationDiff_ne_zero`). This uses that `g^* − 1`
(`CechBorel.translationDiff`) is nilpotent.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb

namespace OddPrime

section Nilpotent

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {f : V →ₗ[k] V} {m : ℕ}

/-- The eigenvalues of a nilpotent map are zero. -/
theorem eigenvalue_eq_zero (h : ∀ x, f^[m] x = 0) {v : V} (hv : v ≠ 0) {c : k} (hc : f v = c • v) :
    c = 0 := by
  have hj : ∀ j, f^[j] v = c ^ j • v := fun j => by
    induction j with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
    | succ j ih => rw [Function.iterate_succ_apply', ih, map_smul, hc, smul_smul, pow_succ]
  exact eq_zero_of_pow_eq_zero ((smul_eq_zero.1 ((hj m).symm.trans (h v))).resolve_right hv)

/-- Nilpotent maps of spaces of dimension at most one are zero. -/
theorem eq_zero_of_finrank_le_one (h : ∀ x, f^[m] x = 0) [FiniteDimensional k V]
    (hV : finrank k V ≤ 1) (x : V) : f x = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hV
    obtain ⟨c, rfl⟩ := hv x
    have hc : c ≠ 0 := fun hc => hx (by rw [hc, zero_smul])
    obtain ⟨d, hd⟩ := hv (f (c • v))
    have h0 := eigenvalue_eq_zero h hx (c := d * c⁻¹) (by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, hd])
    rw [← hd, (mul_eq_zero.1 h0).resolve_right (inv_ne_zero hc), zero_smul]

/-- A nilpotent map that is not zero has an element `b` with `f b ≠ 0` and `f (f b) = 0`. -/
theorem exists_apply_ne_zero_apply_apply_eq_zero (h : ∀ x, f^[m] x = 0) {x : V} (hx : f x ≠ 0) :
    ∃ b, f b ≠ 0 ∧ f (f b) = 0 := by
  induction m generalizing x with
  | zero => exact absurd (h (f x)) hx
  | succ m ih =>
    by_contra hc
    push Not at hc
    have key : ∀ j, f (f^[j] x) ≠ 0 := fun j => by
      induction j with
      | zero => exact hx
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact hc _ ih
    exact key m ((Function.iterate_succ_apply' f m x).symm.trans (h x))

end Nilpotent

end OddPrime

namespace CechBorel

open TopComb.Cech OddPrime

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X]

variable (p X) in
/-- **The map `g^* − 1` on `Ȟⁿ(X; ℤ_p)`**, as the composite of the two maps of the Gysin
sequences. -/
def translationDiff (n : ℕ) :
    CohomologyGroup (ZMod p) X n →ₗ[ZMod p] CohomologyGroup (ZMod p) X n :=
  (kernelToCech (G := G) p (∅ : Set X) smul_empty_subset n).hom ∘ₗ
    (diffToKernel (p := p) (∅ : Set X) smul_empty_subset hg n).hom

theorem translationDiff_apply (n : ℕ) (x : CohomologyGroup (ZMod p) X n) :
    translationDiff p hg X n x = groupMap (continuous_const_smul g) n x - x :=
  kernelToCech_diffToKernel smul_empty_subset hg n x

theorem iterate_translationDiff (hG : Nat.card G = p) (n : ℕ) (x : CohomologyGroup (ZMod p) X n) :
    (translationDiff p hg X n)^[p] x = 0 :=
  iterate_kernelToCech_diffToKernel hG smul_empty_subset hg n x

/-- The ring homomorphism `g^*` in terms of `g^* − 1`. -/
theorem cohomologyRingMap_smul_of (n : ℕ) (x : CohomologyGroup (ZMod p) X n) :
    cohomologyRingMap (R := ZMod p) (continuous_const_smul g : Continuous (g • · : X → X))
        (DirectSum.of (CohomologyGroup (ZMod p) X) n x) =
      DirectSum.of (CohomologyGroup (ZMod p) X) n x +
        DirectSum.of (CohomologyGroup (ZMod p) X) n (translationDiff p hg X n x) := by
  rw [cohomologyRingMap_of (R := ZMod p), translationDiff_apply, map_sub]
  abel

/-- If `g^*` is the identity, then `G` acts trivially on cohomology. -/
theorem smulCohomologyMap_eq_id_of_translationDiff
    (h : ∀ n x, translationDiff p hg X n x = 0) (k : G) (n : ℕ) :
    smulCohomologyMap (Fp.{u} p) n (smul_empty_subset (X := X)) k = 𝟙 _ := by
  obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg k)
  induction m with
  | zero =>
    dsimp only
    rw [pow_zero]
    exact smulCohomologyMap_one (M := Fp.{u} p) (n := n) _
  | succ m ih =>
    dsimp only at ih ⊢
    rw [pow_succ, smulCohomologyMap_mul, ih, Category.id_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact sub_eq_zero.1 ((kernelToCech_diffToKernel smul_empty_subset hg n x).symm.trans (h n x))

variable (hG : Nat.card G = p) (hp : p ≠ 2) {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)
  (h : IsCohomologySphereProduct (ZMod p) X n m)

omit [ContinuousConstSMul G X] [T2Space X] [Finite G] [MulAction G X] [Group G] in
theorem two_ne_zero_of_ne_two (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := fun h0 => by
  have h₁ : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff 2 p).1 h₁))

include hG hp hnm hm h in
/-- **Actions that are not trivial on cohomology**: if `g^* ≠ 1`, then `n = m` is odd and there is a
class `b` of degree `n` such that `a = g^* b − b` satisfies `g^* a = a` and `a b ≠ 0`. -/
theorem exists_translationDiff_ne_zero (hne : ∃ i x, translationDiff p hg X i x ≠ 0) :
    n = m ∧ Odd n ∧ ∃ b : CohomologyGroup (ZMod p) X n,
      translationDiff p hg X n (translationDiff p hg X n b) = 0 ∧
        DirectSum.of (CohomologyGroup (ZMod p) X) n (translationDiff p hg X n b) *
          DirectSum.of (CohomologyGroup (ZMod p) X) n b ≠ 0 := by
  have h2 := two_ne_zero_of_ne_two hp
  have hfin := fun i => (h.finrank_eq i).1
  have hrk := fun i => (h.finrank_eq i).2
  have hone : ∀ i, finrank (ZMod p) (CohomologyGroup (ZMod p) X i) ≤ 1 →
      ∀ x, translationDiff p hg X i x = 0 := fun i hi x =>
    eq_zero_of_finrank_le_one (iterate_translationDiff hg hG i) hi x
  let T := cohomologyRingMap (R := ZMod p) (continuous_const_smul g : Continuous (g • · : X → X))
  have hT : ∀ i x, T (DirectSum.of (CohomologyGroup (ZMod p) X) i x) =
      DirectSum.of (CohomologyGroup (ZMod p) X) i x +
        DirectSum.of (CohomologyGroup (ZMod p) X) i (translationDiff p hg X i x) :=
    fun i x => cohomologyRingMap_smul_of hg i x
  obtain ⟨a, b, hb, ha2, hb2⟩ := h
  have hinj : ∀ {i : ℕ} {x y : CohomologyGroup (ZMod p) X i},
      DirectSum.of (CohomologyGroup (ZMod p) X) i x = DirectSum.of _ i y → x = y :=
    fun h => DirectSum.of_injective _ h
  have hsm : ∀ {i : ℕ} (c : ZMod p) (x : CohomologyGroup (ZMod p) X i),
      DirectSum.of (CohomologyGroup (ZMod p) X) i (c • x) = c • DirectSum.of _ i x :=
    fun {i} c x => map_smul (DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) X) i) c x
  set A := DirectSum.of (CohomologyGroup (ZMod p) X) n a with hA
  set B := DirectSum.of (CohomologyGroup (ZMod p) X) m b with hB
  have hind : ∀ c₀ c₁ c₂ c₃ : ZMod p, c₀ • 1 + c₁ • A + c₂ • B + c₃ • (A * B) = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := fun c₀ c₁ c₂ c₃ h => by
    have e := hb.1 (a₁ := ![c₀, c₁, c₂, c₃]) (a₂ := 0) (by
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero]
      exact h)
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩
  have hab0 : A * B ≠ 0 := fun h0 => one_ne_zero (hind 0 0 0 1 (by
    rw [h0]
    simp only [zero_smul, smul_zero, add_zero])).2.2.2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the case `n = 0`
    exfalso
    rw [ite_eq_left rfl] at ha2
    have hQ : ∀ (d : ℕ) (Q : Submodule (ZMod p) (CohomologyRing (ZMod p) X)),
        (0 = d → (1 : CohomologyRing (ZMod p) X) ∈ Q ∧ A ∈ Q) → (m = d → B ∈ Q ∧ A * B ∈ Q) →
        ∀ x, DirectSum.of (CohomologyGroup (ZMod p) X) d x ∈ Q := fun d Q h₀ h₁ x => by
      let Q' : ∀ i, Submodule (ZMod p) (CohomologyGroup (ZMod p) X i) := fun i =>
        if i = d then Q.comap (DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) X) i) else ⊤
      have hQ' : ∀ {i : ℕ} {y : CohomologyGroup (ZMod p) X i},
          (i = d → DirectSum.of (CohomologyGroup (ZMod p) X) i y ∈ Q) → y ∈ Q' i :=
        fun {i y} h => by
        by_cases hi : i = d
        · rw [show Q' i = _ from ite_eq_left hi]
          exact h hi
        · rw [show Q' i = _ from ite_eq_right hi]
          exact Submodule.mem_top
      have hx := mem_of_sphereProduct_basis hb Q' (hQ' fun h => (h₀ h).1) (hQ' fun h => (h₀ h).2)
        (hQ' fun h => (h₁ h).1) (hQ' fun h => by
          rw [← of_mul_of_eq rfl]
          exact (h₁ (by omega)).2) x
      rwa [show Q' d = _ from ite_eq_left rfl] at hx
    have ha : translationDiff p hg X 0 a = 0 := by
      obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.1 (hQ 0 (Submodule.span (ZMod p) {1, A})
        (fun _ => ⟨Submodule.subset_span (.inl rfl), Submodule.subset_span (.inr rfl)⟩)
        (fun h => by omega) (translationDiff p hg X 0 a))
      by_contra hv
      have h₁ := hT 0 (translationDiff p hg X 0 a)
      rw [← hc, map_add, map_smul, map_smul, map_one, hT 0 a, ← hc] at h₁
      have hc₁ := eigenvalue_eq_zero (iterate_translationDiff hg hG 0) hv (c := c₁) (hinj (by
        rw [hsm, ← hc]
        refine add_left_cancel (h₁.symm.trans ?_)
        rw [smul_add]
        module))
      rw [hc₁, zero_smul, add_zero] at hc
      have h₂ := map_mul T A A
      rw [ha2, hT 0 a, ← hc, ← hA] at h₂
      have h₃ := hind (c₀ - c₀ * c₀) (-(2 * c₀)) 0 0 (by
        have e : A + c₀ • 1 = A + (2 * c₀) • A + (c₀ * c₀) • 1 := by
          refine h₂.trans ?_
          simp only [add_mul, mul_add, ha2, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module
        rw [zero_smul, zero_smul, add_zero, add_zero, sub_smul, neg_smul]
        have e' := sub_eq_zero.2 e
        rw [← e']
        module)
      have hc₀ : c₀ = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h₃.2.1)).resolve_left h2
      refine hv (hinj ?_)
      rw [← hc, hc₀, zero_smul, map_zero]
    have hTA : T A = A := by
      rw [hA, hT 0 a, ha, map_zero, add_zero]
    have hb' : translationDiff p hg X m b = 0 := by
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 (hQ m (Submodule.span (ZMod p) {B, A * B})
        (fun h => by omega)
        (fun _ => ⟨Submodule.subset_span (.inl rfl), Submodule.subset_span (.inr rfl)⟩)
        (translationDiff p hg X m b))
      have hAAB : A * (A * B) = A * B := by rw [← mul_assoc, ha2]
      have hTAB : T (A * B) = A * B + (x + y) • (A * B) := by
        rw [map_mul, hTA, hB, hT m b, ← hB, ← hxy, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
          hAAB, add_smul]
      let e : CohomologyGroup (ZMod p) X m := ringCup (zero_add m) a b
      have he : DirectSum.of (CohomologyGroup (ZMod p) X) m e = A * B :=
        (of_mul_of_eq (zero_add m) a b).symm
      have h₁ : x + y = 0 := eigenvalue_eq_zero (iterate_translationDiff hg hG m) (v := e)
        (fun h0 => hab0 (by rw [← he, h0, map_zero])) (hinj (by
          rw [hsm, he]
          exact add_left_cancel (((congrArg (· + _) he).symm.trans (hT m e).symm).trans
            ((congrArg T he).trans hTAB))))
      have h₂ : x = 0 := eigenvalue_eq_zero (iterate_translationDiff hg hG m) (v := b - e)
        (fun h0 => one_ne_zero (hind 0 0 1 (-1) (by
          have := congrArg (DirectSum.of (CohomologyGroup (ZMod p) X) m) h0
          rw [map_sub, he, map_zero] at this
          rw [← this]
          module)).2.2.1) (hinj (by
          have h₃ := hT m (b - e)
          rw [map_sub, he, map_sub, hTAB, ← hB, hB, hT m b, ← hB, ← hxy, h₁] at h₃
          rw [hsm, map_sub (DirectSum.of (CohomologyGroup (ZMod p) X) m) b e, he, ← hB]
          refine add_left_cancel (h₃.symm.trans ?_)
          rw [show y = -x from (neg_eq_of_add_eq_zero_right h₁).symm]
          module))
      have h₄ : y = 0 := by rwa [h₂, zero_add] at h₁
      refine hinj ?_
      rw [← hxy, h₂, h₄, zero_smul, zero_smul, add_zero, map_zero]
    have hTB : T B = B := by
      rw [hB, hT m b, hb', map_zero, add_zero]
    have hfix : ∀ {i : ℕ} {x : CohomologyGroup (ZMod p) X i},
        T (DirectSum.of (CohomologyGroup (ZMod p) X) i x) = DirectSum.of _ i x →
          translationDiff p hg X i x = 0 := fun {i x} h => hinj (by
      rw [map_zero]
      exact left_eq_add.1 (h.symm.trans (hT i x)))
    obtain ⟨i, x, hx⟩ := hne
    refine hx (mem_of_sphereProduct_basis hb (fun i => LinearMap.ker (translationDiff p hg X i))
      (hfix (map_one T)) ha hb' (hfix ?_) x)
    rw [← of_mul_of_eq rfl, ← hA, ← hB, map_mul, hTA, hTB]
  rcases hnm.lt_or_eq with hlt | rfl
  · obtain ⟨i, x, hx⟩ := hne
    refine absurd (hone i ?_ x) hx
    rw [hrk]
    split_ifs <;> omega
  -- the middle dimension
  have hmid : ∃ x, translationDiff p hg X n x ≠ 0 := by
    obtain ⟨i, x, hx⟩ := hne
    by_cases hi : i = n
    · exact hi ▸ ⟨x, hx⟩
    · refine absurd (hone i ?_ x) hx
      rw [hrk]
      split_ifs <;> omega
  obtain ⟨x, hx⟩ := hmid
  obtain ⟨c, hc, hc'⟩ := exists_apply_ne_zero_apply_apply_eq_zero
    (iterate_translationDiff hg hG n) hx
  set d := translationDiff p hg X n c with hd
  set C := DirectSum.of (CohomologyGroup (ZMod p) X) n c with hC
  set D := DirectSum.of (CohomologyGroup (ZMod p) X) n d with hD
  have hTC : T C = C + D := hT n c
  have hTD : T D = D := (hT n d).trans (by rw [hc', map_zero, add_zero])
  have htop : ∀ x y : CohomologyGroup (ZMod p) X n, T (DirectSum.of _ n x * DirectSum.of _ n y) =
      DirectSum.of (CohomologyGroup (ZMod p) X) n x * DirectSum.of _ n y := fun x y => by
    rw [of_mul_of_eq rfl, hT, hone (n + n) (by rw [hrk]; split_ifs <;> omega), map_zero, add_zero]
  rw [ite_eq_right hn.ne'] at ha2 hb2
  have hDC : D * C ≠ 0 := fun h0 => by
    have hDD : D * D = 0 := by
      have e := htop d c
      rw [map_mul, ← hC, ← hD, hTC, hTD, mul_add, h0, zero_add] at e
      exact e
    have hli : LinearIndependent (ZMod p) ![d, c] := LinearIndependent.pair_iff.2 fun s t e => by
      have e' := congrArg (translationDiff p hg X n) e
      rw [map_add, map_smul, map_smul, hc', smul_zero, zero_add, map_zero] at e'
      have ht := (smul_eq_zero.1 e').resolve_right hc
      rw [ht, zero_smul, add_zero] at e
      exact ⟨(smul_eq_zero.1 e).resolve_right hc, ht⟩
    have hsp := hli.span_eq_top_of_card_eq_finrank' (by
      rw [hrk, Fintype.card_fin]
      split_ifs <;> omega)
    have hall : ∀ v : CohomologyGroup (ZMod p) X n, D * DirectSum.of _ n v = 0 := fun v => by
      have hv : v ∈ Submodule.span (ZMod p) (Set.range ![d, c]) := hsp ▸ Submodule.mem_top
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union] at hv
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hv
      rw [map_add, hsm, hsm, mul_add, mul_smul_comm, mul_smul_comm, ← hC, ← hD, h0, hDD, smul_zero,
        smul_zero, add_zero]
    have hQ : ∀ x : CohomologyGroup (ZMod p) X n,
        DirectSum.of (CohomologyGroup (ZMod p) X) n x ∈ Submodule.span (ZMod p) {A, B} := by
      let Q : ∀ i, Submodule (ZMod p) (CohomologyGroup (ZMod p) X i) := fun i =>
        if i = n then (Submodule.span (ZMod p) {A, B}).comap
          (DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) X) i) else ⊤
      have hQ₁ : Q n = _ := ite_eq_left rfl
      have hQ₂ : ∀ i, i ≠ n → Q i = ⊤ := fun i hi => ite_eq_right hi
      intro x
      have := mem_of_sphereProduct_basis hb Q (by rw [hQ₂ 0 (by omega)]; trivial)
        (by rw [hQ₁]; exact Submodule.subset_span (.inl rfl))
        (by rw [hQ₁]; exact Submodule.subset_span (.inr rfl))
        (by rw [hQ₂ (n + n) (by omega)]; trivial) x
      rwa [hQ₁] at this
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 (hQ d)
    have h₁ := hall b
    have h₂ := hall a
    rw [← hB, hD, ← hst, add_mul, smul_mul_assoc, smul_mul_assoc, hb2, smul_zero, add_zero] at h₁
    rw [← hA, hD, ← hst, add_mul, smul_mul_assoc, smul_mul_assoc, ha2, smul_zero, zero_add, hA, hB,
      cohomologyRing_of_mul_of_comm, ← hA, ← hB, smul_smul] at h₂
    have hs := (smul_eq_zero.1 h₁).resolve_right hab0
    have ht := (mul_eq_zero.1 ((smul_eq_zero.1 h₂).resolve_right hab0)).resolve_right
      (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    refine hc (hinj ?_)
    rw [map_zero, ← hD, hD, ← hst, hs, ht, zero_smul, zero_smul, add_zero]
  refine ⟨rfl, ?_, c, hc', hDC⟩
  by_contra ho
  have he : Even n := Nat.not_odd_iff_even.1 ho
  have hCD : C * D = D * C := by
    rw [hC, hD, cohomologyRing_of_mul_of_comm, (he.mul_right n).neg_one_pow, one_smul]
  have hDD : D * D = 0 := by
    have e := htop d c
    rw [map_mul, ← hC, ← hD, hTC, hTD, mul_add] at e
    exact left_eq_add.1 e.symm
  have e := htop c c
  rw [map_mul, ← hC, hTC, mul_add, add_mul, add_mul, hCD, hDD, add_zero, add_assoc] at e
  have e' := left_eq_add.1 e.symm
  rw [← two_smul (ZMod p)] at e'
  exact hDC ((smul_eq_zero.1 e').resolve_left h2)

end CechBorel

end TopComb
