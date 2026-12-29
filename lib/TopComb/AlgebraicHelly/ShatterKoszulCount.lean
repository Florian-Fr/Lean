module

public import TopComb.AlgebraicHelly.ShatterKoszulPageRanks
public import TopComb.AlgebraicHelly.ShatterBettiCount

/-! # Counting first-page coefficient ranks -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex Finset
open TopComb.Leray.ShatterKoszul
universe v w
namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains
variable {ι : Type w} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F] [CharP F 2]
    {J : Type w} [DecidableEq J] [Fintype J]
    {C C' : ShatterRestrictionCochains.{w,v,w} ι F}

/-- The number of exterior slots of cardinality e. -/
theorem card_exteriorSlots (J : Type w) [Fintype J] (e : ℕ) :
    Fintype.card {I : Finset J // I.card=e} = (Fintype.card J).choose e := by
  let X := (univ : Finset J).powersetCard e
  let E : {I : Finset J // I.card=e} ≃ ↥X :=
    { toFun x := ⟨x.1,mem_powersetCard.mpr ⟨subset_univ _,x.2⟩⟩
      invFun x := ⟨x.1,(mem_powersetCard.mp x.2).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr E,Fintype.card_coe,show X.card = _ from by
    rw [show X = univ.powersetCard e from rfl,card_powersetCard,card_univ]]

/-- Coarse bound on the rank of the first-page map using only
support ranks up to the relevant polynomial degree. -/
theorem firstPageSupport_rank_count_le (f : ShatterRestrictionCochains.Hom C C')
    (b : J → ι → F) (N e k : ℕ) (hN : e+k=N) (q : ℤ)
    [Module.Finite F (((C.linearKoszulBicomplex b N).filtration.spectralSequence.page 1).X (-(e : ℤ),q))]
    (hfinite : ∀ S : Finset ι, Module.Finite F
      (LinearMap.range (homologyMap (f.supportMap S) q).hom))
    (B : ℕ) (hB : ∀ S : Finset ι, S.card ≤ k →
      finrank F (LinearMap.range (homologyMap (f.supportMap S) q).hom) ≤ B) :
    finrank F (LinearMap.range (((f.linearKoszulSpectralMap b N).hom 1 zero_le_one).f
      (-(e : ℤ),q)).hom) ≤ (Fintype.card J).choose e * B * (Fintype.card ι)^k := by
  let : Fintype (RestrictionDiagram.DegreeExponent (ι := ι) k) :=
    inferInstanceAs (Fintype (TopComb.AlgebraicHelly.ShatterDegree ι k))
  let : Fintype (KoszulCoefficientIndex J ι e k) := inferInstanceAs (Fintype
    ({I : Finset J // I.card=e} × RestrictionDiagram.DegreeExponent (ι := ι) k))
  rw [firstPageSupport_rank f b N e k hN q (fun s => hfinite s.2.1.support)]
  have hh : (∑ s : KoszulCoefficientIndex J ι e k,
        finrank F (LinearMap.range (homologyMap (f.supportMap s.2.1.support) q).hom)) ≤
      ∑ _s : KoszulCoefficientIndex J ι e k, B :=
    Finset.sum_le_sum (fun s _ => hB s.2.1.support (shatterDegree_support_card_le ι s.2))
  apply hh.trans
  rw [Finset.sum_const,Finset.card_univ]
  change Fintype.card ({I : Finset J // I.card=e} × RestrictionDiagram.DegreeExponent (ι := ι) k) • B ≤ _
  rw [Nat.nsmul_eq_mul,Fintype.card_prod,card_exteriorSlots]
  have he := card_shatterDegree_le_pow ι k
  change (Fintype.card (RestrictionDiagram.DegreeExponent (ι := ι) k)) ≤ _ at he
  calc
    _ ≤ ((Fintype.card J).choose e * (Fintype.card ι)^k)*B :=
      Nat.mul_le_mul_right B (Nat.mul_le_mul_left _ he)
    _ = _ := by ac_rfl

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
