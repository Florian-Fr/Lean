module

public import TopComb.Cech.FreeActions
import TopComb.Cech.FloydPGroup

/-!
# Fixed spheres for cyclic groups of order four

For a cyclic group of order `p²` and its order `p` subgroup `A`, the fixed points of the
residual action on `X/A` are precisely the images of the global fixed points. Comparing
Floyd's congruences on `X` and `X/A` strengthens the congruence for `X^A` to one modulo
`p²`. For `p = 2` this detects parity of the fixed sphere's dimension.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech

open MulAction Set Subgroup
open scoped Pointwise

universe u

variable {G : Type*} [Group G] [Finite G] [IsCyclic G] {X : Type u} [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousConstSMul G X] {p : ℕ} [hp : Fact p.Prime]
  (hG : Nat.card G = p ^ 2) (A : Subgroup G) [A.Normal] (hA : Nat.card A = p)

include hG hA

private theorem fixed_orbit_cyclic_square :
    Nonempty (fixedPoints G X ≃ₜ fixedPoints (G ⧸ A) (orbitRel.Quotient A X)) := by
  let π := Quotient.mk (orbitRel A X)
  have hfix (x : fixedPoints G X) : π x ∈ fixedPoints (G ⧸ A) (orbitRel.Quotient A X) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg π (x.property g)
  let f := Set.codRestrict (fun x : fixedPoints G X => π x) _ hfix
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
        (Quotient.exact (show π x.val = π y.val from congrArg Subtype.val h)))
      exact Subtype.ext (ha.symm.trans (y.property a))
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h x =>
        -- A proper stabilizer in a cyclic group of order p² is contained in A.
        have ht : stabilizer G x = ⊤ := by
          by_contra h
          have hd : Nat.card (stabilizer G x) ∣ p ^ 2 := hG ▸ (stabilizer G x).card_subgroup_dvd_card
          obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp.out).mp hd
          have hlt : j < 2 := lt_of_le_of_ne hj fun e =>
            h ((stabilizer G x).eq_top_of_card_eq (by rw [hj', e, hG]))
          have hs : stabilizer G x ≤ A := IsCyclic.subgroup_le_iff_card_dvd.mpr (by
            rw [hj', hA]
            simpa only [pow_one] using pow_dvd_pow p (show j ≤ 1 by omega))
          have he : A = ⊤ := by
            apply A.eq_top_iff'.mpr
            intro g
            obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
              (Quotient.exact (show π (g • x) = π x from hq (QuotientGroup.mk g))))
            have hm : (a : G)⁻¹ * g ∈ stabilizer G x := mem_stabilizer_iff.mpr (by
              rw [mul_smul, ← show (a : G) • x = g • x from ha, inv_smul_smul])
            simpa using A.mul_mem a.property (hs hm)
          have hcard := A.card_eq_iff_eq_top.mpr he
          rw [hG, hA, sq] at hcard
          have hlt : p < p * p := by
            simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.out.one_lt hp.out.pos
          exact hlt.ne hcard
        have hx : x ∈ fixedPoints G X := fun g => mem_stabilizer_iff.mp (ht.symm ▸ mem_top g)
        exact ⟨⟨x, hx⟩, rfl⟩
  have hc : IsClosedMap π := by
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    have : CompactSpace A := Finite.compactSpace
    have : ContinuousSMul A X :=
      ⟨continuous_prod_of_discrete_left.mpr fun c => continuous_const_smul c⟩
    exact isClosedMap_orbitRel_mk
  have hclosed : IsClosed (fixedPoints G X) := by
    rw [fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  exact ⟨(Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed
    ((continuous_quotient_mk'.comp continuous_subtype_val).codRestrict hfix)
    ((hc.comp hclosed.isClosedMap_subtype_val).codRestrict hfix)⟩

variable [ParacompactSpace X]

/-- For a cyclic group of order `p²` and its order `p` subgroup `A`,
`χ(X^A) ≡ χ(X) (mod p²)` for Čech cohomology over `𝔽_p` of finite total rank. -/
theorem floyd_cyclic_square (hX : Finitistic X) (M : ModuleCat.{u} (ZMod p))
    (hfin : ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X ∅ M j) < ⊤) :
    gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} (fixedPoints A X) ∅ M j : Type u)) ≡
      gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} X ∅ M j : Type u))
        [ZMOD (p : ℤ) ^ 2] := by
  obtain ⟨a, ha⟩ := Smith.exists_generator_of_card_eq_prime hA
  obtain ⟨-, hY, he⟩ := floyd_euler (fun c => (smul_set_empty (a := c)).subset) M
    isClosed_empty hA ha hX hfin
  have hQ : Nat.card (G ⧸ A) = p := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hG, hA, sq] at h
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos h.symm
  have : T2Space (orbitRel.Quotient A X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient A X) := paracompactSpace_orbitRel_quotient_of_finite
  obtain ⟨q, hq⟩ := Smith.exists_generator_of_card_eq_prime hQ
  rw [image_empty] at hY he
  have h1 := (floyd_pGroup (IsPGroup.of_card hG) M hX isClosed_empty
    (fun c => (smul_set_empty (a := c)).subset) hfin).2
  have h2 := floyd_euler_modEq (fun c => (smul_set_empty (a := c)).subset) M
    isClosed_empty hQ hq (finitistic_orbitRel_quotient hX) hY
  obtain ⟨e⟩ := fixed_orbit_cyclic_square (X := X) hG A hA
  simp only [fixedPointsCohomology, preimage_empty] at he h1 h2
  rw [gradedEulerChar_cohomology_homeomorph M e (A := ∅) (B := ∅) (by simp)] at h2
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h1.symm.trans h2)
  obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp (floyd_euler_modEq
    (fun c => (smul_set_empty (a := c)).subset) M isClosed_empty hA ha hX hfin)
  simp only [fixedPointsCohomology, preimage_empty] at hl
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k + l, ?_⟩
  linear_combination he + (p : ℤ) * hk + (p : ℤ) * hl

omit hG hA hp [A.Normal] in
/-- In a cyclic group of order four the involution fixes a cohomology sphere of
even codimension. In the empty case its dimension is understood to be `-1`. -/
theorem fixed_sphere_of_cyclic_four (h4 : Nat.card G = 4) (h2 : Nat.card A = 2)
    (hX : Finitistic X) {n : ℕ} (hsph : IsModCohomologySphere 2 X n) :
    (IsEmpty (fixedPoints A X) ∧ Odd n) ∨
      ∃ r ≤ n, IsModCohomologySphere 2 (fixedPoints A X) r ∧ Even (n - r) := by
  let := IsCyclic.commGroup (α := G)
  have : A.Normal := inferInstance
  have he := floyd_cyclic_square (show Nat.card G = 2 ^ 2 from h4) A h2 hX _
    (tsum_rank_lt_top_of_isModCohomologySphere hsph)
  rw [gradedEulerChar_of_isModCohomologySphere hsph, Int.modEq_iff_dvd] at he
  norm_num at he
  have hp : IsPGroup 2 A := IsPGroup.of_card (n := 1) h2
  rcases fixed_isModCohomologySphere hp hX hsph with ⟨hempty, -⟩ | ⟨r, hle, hr, -⟩
  · refine Or.inl ⟨hempty, Nat.not_even_iff_odd.mp fun hn => ?_⟩
    rw [gradedEulerChar_of_isEmpty, hn.neg_one_pow] at he
    omega
  · refine Or.inr ⟨r, hle, hr, (Nat.even_sub hle).mpr ?_⟩
    rw [gradedEulerChar_of_isModCohomologySphere hr] at he
    constructor
    · intro hn
      by_contra h
      rw [hn.neg_one_pow, (Nat.not_even_iff_odd.mp h).neg_one_pow] at he
      omega
    · intro hr'
      by_contra h
      rw [hr'.neg_one_pow, (Nat.not_even_iff_odd.mp h).neg_one_pow] at he
      omega

end TopComb.Cech
