module

public import TopComb.AlgebraicHelly.ShatterCoordinateStrandTotal
public import TopComb.AlgebraicHelly.ShatterConcatKoszul
public import TopComb.AlgebraicHelly.ShatterSupportMasks
public import TopComb.AlgebraicHelly.ShatterPartialUpperWeight
public import TopComb.AlgebraicHelly.ShatterBasisVanishing
public import TopComb.Leray.ShatterAdjustedComplement

/-! # Finite-support reduction and weight bound for Vandermonde forms

A completed basis adapted to each individual support makes its complementary
action zero. The partial Koszul cohomology embeds into the corresponding
iterated total, which has bounded internal degree by the coordinate
strand contraction. The finite support filtration propagates this bound to
the full partial Koszul complex. The maximum-weight survivor then transfers
the full coordinate weight bound to the partial forms.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι F : Type} [Fintype ι] [LinearOrder ι] [Field F] [CharP F 2]
    (C : ShatterRestrictionCochains.{0,0,0} ι F)

/-- A finite linear order using the original decidable equality. -/
private noncomputable abbrev orderWithDecEq (α : Type) [Fintype α] [dec : DecidableEq α] : LinearOrder α :=
  let o := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  { o with
      toDecidableEq := dec
      compare_eq_compareOfLessAndEq := by
        intro a b
        have h := o.compare_eq_compareOfLessAndEq a b
        have he : o.toDecidableEq=dec := Subsingleton.elim _ _
        rwa [he] at h }

set_option maxHeartbeats 500000 in
/-- Each individual support has uniformly bounded partial internal degree.
This is obtained without finite-generation assumptions on the cochains. -/
theorem vandermonde_local_high_degree {a : ι → F} (ha : Function.Injective a)
    {t : ℕ} (ht : t≤Fintype.card ι) (S : Finset ι) (hS : S.card≤t) (N : ℕ) (n : ℤ)
    (hN : Fintype.card ι<N) :
    Subsingleton ((C.localTotal (vandermondeRows a t) N S).homology n) := by
  let : LinearOrder (Fin t ⊕ Fin (Fintype.card ι-t)) := orderWithDecEq _
  obtain ⟨b,hleft,hright⟩ := exists_adjustedComplement ha ht S hS
  let D := C.localSupport S
  let c : Fin (Fintype.card ι-t) → ι → F := fun j => b (Sum.inr j)
  let m := Fintype.card (Fin (Fintype.card ι-t))
  have hb : Sum.elim (vandermondeRows a t) c = fun j => b j := by
    funext j
    cases j with
    | inl i => exact (hleft i).symm
    | inr i => rfl
  have hcoord := D.coordinateTotal_high_degree_acyclic (N+m) (by omega) (-(m:ℤ)+n)
  have hfull : Subsingleton ((D.linearKoszulBicomplex (Sum.elim (vandermondeRows a t) c)
      (N+m)).total.homology (-(m:ℤ)+n)) := by
    exact D.totalHomologySubsingleton_of_basis b _ (fun j => (congrFun hb j).symm) _ _ hcoord
  let := hfull
  have hiter : Subsingleton (((D.partialKoszulGraded (vandermondeRows a t) c).bicomplex
      (N+m)).total.homology (-(m:ℤ)+n)) :=
    (D.concatIterTotalHomologyIso (vandermondeRows a t) c _ _).symm.toLinearEquiv.injective.subsingleton
  by_contra hn
  change ¬Subsingleton ((D.linearKoszulBicomplex (vandermondeRows a t) N).total.homology n) at hn
  have hz : ∀ j k, (D.partialKoszulGraded (vandermondeRows a t) c).mul j k=0 :=
    fun j k => C.localSupport_linearKoszulMul_eq_zero S (vandermondeRows a t) (c j) (hright j) k
  have H := (D.partialKoszulGraded (vandermondeRows a t) c).nontrivial_total_of_zero_mul hz N n
    (not_subsingleton_iff_nontrivial.mp hn)
  exact (not_subsingleton_iff_nontrivial.mpr H) hiter

/-- The finite support filtration propagates the local high-degree
vanishing to the complete partial Koszul total. -/
theorem vandermonde_high_degree {a : ι → F} (ha : Function.Injective a)
    {t : ℕ} (ht : t≤Fintype.card ι) (N : ℕ) (n : ℤ) (hN : Fintype.card ι<N)
    (hsupport : ∀ q S, t<S.card → Subsingleton ((C.D q).V S)) :
    Subsingleton ((C.linearKoszulBicomplex (vandermondeRows a t) N).total.homology n) :=
  C.linearKoszulTotal_exact_of_localSupports (vandermondeRows a t) N t n hsupport
    (fun S hS => C.vandermonde_local_high_degree ha ht S hS N n hN)

set_option maxHeartbeats 500000 in
/-- The weight transfer: from full coordinate Koszul vanishing
above weight d to the same partial Vandermonde bound. The premises are
only support-size and support-cohomology bounds and the full coordinate
weight statement; no finite-generation or spectral-survivor premise. -/
theorem vandermonde_weight_acyclic {a : ι → F} (ha : Function.Injective a)
    {t : ℕ} (ht : t≤Fintype.card ι) (Q d : ℤ)
    (hsupport : ∀ q S, t<S.card → Subsingleton ((C.D q).V S))
    (hQ : ∀ S q, Q<q → Subsingleton ((C.supportComplex S).homology q))
    (hcoord : ∀ (N : ℕ) (n : ℤ), d<(N:ℤ)+n →
      Subsingleton ((C.linearKoszulBicomplex RestrictionDiagram.coordinateForms N).total.homology n)) :
    ∀ (N : ℕ) (n : ℤ), d<(N:ℤ)+n →
      Subsingleton ((C.linearKoszulBicomplex (vandermondeRows a t) N).total.homology n) := by
  let : LinearOrder (Fin t ⊕ Fin (Fintype.card ι-t)) := orderWithDecEq _
  let b := vandermondeSplitBasis ha ht
  let c : Fin (Fintype.card ι-t) → ι → F := fun i => b (Sum.inr i)
  let D := C.partialKoszulGraded (vandermondeRows a t) c
  have hb : Sum.elim (vandermondeRows a t) c = fun j => b j := by
    funext j
    cases j with
    | inl i => exact (vandermondeSplitBasis_inl ha ht i).symm
    | inr i => rfl
  have hB : ∀ (N : ℕ) (n : ℤ), Nontrivial ((D.P N).homology n) → (N:ℤ)+n≤(Fintype.card ι:ℤ)+Q :=
    C.partialKoszul_upper_weight (vandermondeRows a t) (Fintype.card ι) Q
      (fun N n hN => C.vandermonde_high_degree ha ht N n hN hsupport) hQ
  have hfull (N : ℕ) (n : ℤ) (hn : d<(N:ℤ)+n) : Subsingleton ((D.bicomplex N).total.homology n) := by
    have hbasis : Subsingleton ((C.linearKoszulBicomplex (Sum.elim (vandermondeRows a t) c) N).total.homology n) := by
      exact C.totalHomologySubsingleton_of_basis b _ (fun j => (congrFun hb j).symm) N n (hcoord N n hn)
    let := hbasis
    exact (C.concatIterTotalHomologyIso (vandermondeRows a t) c N n).symm.toLinearEquiv.injective.subsingleton
  exact D.weight_bound ((Fintype.card ι:ℤ)+Q) d hB hfull

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
