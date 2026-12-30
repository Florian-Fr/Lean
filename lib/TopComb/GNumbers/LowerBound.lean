module

public import TopComb.GNumbers.SocleFunctional

/-!
# Positive g-numbers of spheres without large missing faces

Let `L` be a homology sphere of dimension `d` over a field of characteristic two, and `A` the
quotient of its face ring by `d + 2` generic linear forms.

* `TopComb.GNumbers.exists_isMissingFace_of_isSocle`: **the socle and missing faces**: a nonzero
  element of degree `i ≤ d` of the socle of `A` gives a missing face with `d + 2 - i` vertices, if
  the multiplication by the last linear form is injective in degree `i + 1`.
* `TopComb.GNumbers.IsSphereInClass.one_le_gNumber`: **`g_i ≥ 1`** for `2 i ≤ d + 1` if all missing
  faces of `L` have dimension at most `d + 1 - i`.

If `g_i = 0`, then `A_i = 0`. The last nonzero part of `A` is contained in the socle, and the socle
gives a missing face of dimension greater than `d + 1 - i`. In the paper the inequality is derived
from the equality case of the generalized lower bound theorem. Here it is a consequence of Poincaré
duality and the weak Lefschetz property.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers

universe u v

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

section Socle

variable [CharP k 2] [Fintype ι] (hL : IsGorensteinStar k L d)
include hL

/-- The products of the variables with an element of the socle are multiples of the last generic
linear form in the reduction by the other forms. -/
theorem IsSocle.exists_sub_mul_mem {i : ℕ} {y : MvPolynomial ι (GenericField k ι (d + 1))}
    (hy : IsSocle (stressIdeal k L d) i y) :
    ∃ z : ι → MvPolynomial ι (GenericField k ι (d + 1)), (∀ v, (z v).IsHomogeneous i) ∧
      ∀ v, X v * y - genericForm (genericRow k ι (d + 1)) * z v ∈ paramKernel k L d := by
  have h (v : ι) : ∃ z : MvPolynomial ι (GenericField k ι (d + 1)), z.IsHomogeneous i ∧
      X v * y - genericForm (genericRow k ι (d + 1)) * z ∈ paramKernel k L d := by
    obtain ⟨q, hq⟩ := mem_stressIdeal_iff.mp (hy.2 v)
    exact (isDegreeFunctional_degreeMap hL).exists_isHomogeneous_sub_mul_mem
      isHomogeneous_genericForm (Nat.add_comm 1 i ▸ (isHomogeneous_X _ v).mul hy.1) hq
  choose z hz h using h
  exact ⟨z, hz, h⟩

/-- **The socle and missing faces.** Let `L` be a homology sphere of dimension `d` over a field of
characteristic two, and let the multiplication by the last generic linear form be injective in
degree `i + 1` of the reduction by the other `d + 1` forms, `i ≤ d`. If the quotient by all forms
has a nonzero element of degree `i` in its socle, then `L` has a missing face of dimension
`d + 1 - i`. -/
theorem exists_isMissingFace_of_isSocle {i : ℕ} (hi : i ≤ d)
    (hinj : ∀ q : MvPolynomial ι (GenericField k ι (d + 1)), q.IsHomogeneous (i + 1) →
      genericForm (genericRow k ι (d + 1)) * q ∈ paramKernel k L d → q ∈ paramKernel k L d)
    {y : MvPolynomial ι (GenericField k ι (d + 1))} (hy : IsSocle (stressIdeal k L d) i y)
    (hy0 : y ∉ stressIdeal k L d) :
    ∃ F, Leray.IsMissingFace (augFaces L) F ∧ F.card + i = d + 2 := by
  by_contra hno
  obtain ⟨z, hz, hyz⟩ := hy.exists_sub_mul_mem hL
  refine hy0 (mem_stressIdeal_iff.mpr ?_)
  exact exists_sub_mul_mem_of_missingFaces (isDegreeFunctional_degreeMap hL) (e := d - i)
    (by omega) isHomogeneous_genericForm hy.1 hz hyz hinj
    fun F hF hc => absurd ⟨F, hF, by omega⟩ hno

/-- In the middle degree the multiplication by the last generic linear form is injective on the
reduction if the quotient by this form is zero in that degree. -/
theorem mem_paramKernel_of_stressPiece_eq_bot {i : ℕ} (hi : 2 * i = d + 1)
    (h0 : stressPiece k L d i = ⊥) {p : MvPolynomial ι (GenericField k ι (d + 1))}
    (hp : p.IsHomogeneous i)
    (h : genericForm (genericRow k ι (d + 1)) * p ∈ paramKernel k L d) :
    p ∈ paramKernel k L d := by
  have hδ := isDegreeFunctional_degreeMap hL
  refine hδ.mem_of_forall i i p (by omega) hp fun q hq => hδ.map_eq_zero _ ?_ (by
    have h1 := hq.mul hp
    rwa [show i + i = d + 1 by omega] at h1)
  obtain ⟨q', hq'⟩ := mem_stressIdeal_iff.mp (quotientPiece_eq_bot_iff.mp h0 q hq)
  have := Ideal.add_mem _ (Ideal.mul_mem_right p _ hq') (Ideal.mul_mem_left _ q' h)
  convert this using 1
  ring

end Socle

/-- **Positive g-numbers** (Corollary 2.4 of arXiv:2604.16905). Let `L` be a homology sphere of
dimension `d` over a field of characteristic two, for example the field with two elements, whose
missing faces have dimension at most `j`. If `i ≤ (d + 1) / 2` and `j ≤ d + 1 - i`, then
`g_i(L) ≥ 1`. -/
theorem IsSphereInClass.one_le_gNumber [CharP k 2] [Finite ι] {i j : ℕ}
    (h : IsSphereInClass k j d L) (hij : j + i ≤ d + 1) (hi : 2 * i ≤ d + 1) :
    1 ≤ gNumber L (d + 1) i := by
  have := Fintype.ofFinite ι
  have hL := h.isGorensteinStar
  rw [one_le_gNumber_iff hL hi]
  intro h0
  classical
  -- The first part that is zero.
  have hex : ∃ m, stressPiece k L d m = ⊥ := ⟨i, h0⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun hz => by
    have := Nat.find_spec hex
    rw [hz] at this
    exact (one_le_gNumber_iff hL (Nat.zero_le _)).mp (gNumber_zero L _).ge this
  have h1 : stressPiece k L d (m + 1) = ⊥ := hm ▸ Nat.find_spec hex
  have h2 : stressPiece k L d m ≠ ⊥ := Nat.find_min hex (by omega)
  have hmi : m + 1 ≤ i := hm ▸ Nat.find_min' hex h0
  rw [Ne, quotientPiece_eq_bot_iff] at h2
  rw [quotientPiece_eq_bot_iff] at h1
  push Not at h2
  obtain ⟨y, hy, hy0⟩ := h2
  obtain ⟨F, hF, hc⟩ := exists_isMissingFace_of_isSocle hL (i := m) (by omega) (fun q hq hlq => by
      rcases Nat.lt_or_ge (2 * (m + 1)) (d + 1) with hlt | hge
      · exact mem_paramKernel_of_genericForm_mul_mem hL hlt hq hlq
      · exact mem_paramKernel_of_stressPiece_eq_bot hL (by omega) (quotientPiece_eq_bot_iff.mpr h1)
          hq hlq)
    ⟨hy, fun v => h1 _ (Nat.add_comm 1 m ▸ (isHomogeneous_X _ v).mul hy)⟩ hy0
  have := h.card_le_of_isMissingFace F hF
  omega

end TopComb.GNumbers
