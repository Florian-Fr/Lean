module

public import TopComb.GNumbers.Duality
public import TopComb.ManifoldFaceNumbers.HomologyManifold

/-!
# The dimensions of the spaces of affine stresses, and links

Let `L` be a homology sphere of dimension `d` over a field of characteristic two, and `A_i` the part
of degree `i` of the quotient of its face ring by `d + 2` generic linear forms.

* `TopComb.GNumbers.finrank_stressPiece`: `dim A_i = g_i` for `2 i ≤ d + 1`.
* `TopComb.GNumbers.stressPiece_eq_bot`: `A_i = 0` for `2 i > d + 1`.
* `TopComb.GNumbers.stressIdeal_ne_top`: the quotient is not zero.
* `TopComb.GNumbers.quotientPiece_succ_eq_bot`: if a graded piece of a quotient of the polynomial
  ring is zero, so is the next one.
* `TopComb.GNumbers.IsSphereInClass.link`: the links of the faces with `m ≤ d` vertices of a sphere
  in the class `S(j, d)` are in the class `S(j, d - m)`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers

universe u v

/-! ### Graded pieces of quotients -/

section Pieces

variable {ι K : Type*} [Field K] {I : Ideal (MvPolynomial ι K)}

theorem mkQ_eq_zero_iff {p : MvPolynomial ι K} : (I.restrictScalars K).mkQ p = 0 ↔ p ∈ I :=
  Submodule.Quotient.mk_eq_zero _

theorem quotientPiece_eq_bot_iff {i : ℕ} : quotientPiece I i = ⊥ ↔
    ∀ p : MvPolynomial ι K, p.IsHomogeneous i → p ∈ I := by
  rw [quotientPiece, Submodule.eq_bot_iff]
  constructor
  · exact fun h p hp => mkQ_eq_zero_iff.mp (h _ ⟨p, hp, rfl⟩)
  · rintro h _ ⟨p, hp, rfl⟩
    exact mkQ_eq_zero_iff.mpr (h p hp)

/-- The quotient of the polynomial ring is generated in degree one: if a graded piece is zero, so is
the next one. -/
theorem quotientPiece_succ_eq_bot {i : ℕ} (h : quotientPiece I i = ⊥) :
    quotientPiece I (i + 1) = ⊥ := by
  rw [quotientPiece_eq_bot_iff] at h ⊢
  exact fun p hp => mem_of_forall_X_mul_mem (W := I.restrictScalars K)
    (fun v q hq => I.mul_mem_left _ (h q hq)) hp

theorem quotientPiece_eq_bot_of_le {i j : ℕ} (hij : i ≤ j) (h : quotientPiece I i = ⊥) :
    quotientPiece I j = ⊥ := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact quotientPiece_succ_eq_bot ih

instance finite_quotientPiece [Finite ι] (i : ℕ) : FiniteDimensional K (quotientPiece I i) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg _ _ i).map _)

theorem soclePiece_le_quotientPiece (i : ℕ) : soclePiece I i ≤ quotientPiece I i :=
  Submodule.map_mono fun _ hp => hp.1

instance finite_soclePiece [Finite ι] (i : ℕ) : FiniteDimensional K (soclePiece I i) :=
  Submodule.finiteDimensional_of_le (soclePiece_le_quotientPiece i)

theorem mem_soclePiece_iff {i : ℕ} {x : MvPolynomial ι K ⧸ I.restrictScalars K} :
    x ∈ soclePiece I i ↔ ∃ p, IsSocle I i p ∧ (I.restrictScalars K).mkQ p = x := Iff.rfl

end Pieces

/-! ### The dimensions -/

section Stress

variable {k : Type u} [Field k] [CharP k 2] {ι : Type v} [DecidableEq ι] [Fintype ι]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The dimension of the space of affine `i`-stresses**: for a homology sphere of dimension `d`
over a field of characteristic two the part of degree `i ≤ (d + 1) / 2` of the quotient by `d + 2`
generic linear forms has the dimension `g_i`. -/
theorem finrank_stressPiece (hL : IsGorensteinStar k L d) {i : ℕ} (hi : 2 * i ≤ d + 1) :
    (finrank (GenericField k ι (d + 1)) (stressPiece k L d i) : ℤ) = gNumber L (d + 1) i := by
  have hl : (genericForm (genericRow k ι (d + 1))).IsHomogeneous 1 := isHomogeneous_genericForm
  cases i with
  | zero =>
    exact (congrArg Nat.cast (finrank_lefschetzIdeal_zero (L := L)
      (Θ := genericMatrix k ι (d + 1)) hl)).trans (finrank_gradedPiece_genericMatrix hL 0)
  | succ i =>
    have h1 := finrank_lefschetzIdeal_succ (L := L) (Θ := genericMatrix k ι (d + 1)) hl (i := i)
      fun u hu hne => genericForm_mul_ne_zero_of_isGorensteinStar hL (by omega) hu hne
    rw [gNumber, ← finrank_gradedPiece_genericMatrix hL, ← finrank_gradedPiece_genericMatrix hL,
      ← h1]
    push_cast
    exact (add_sub_cancel_right _ _).symm

/-- **The upper half**: the parts of degree `i > (d + 1) / 2` are zero. -/
theorem stressPiece_eq_bot (hL : IsGorensteinStar k L d) {i : ℕ} (hi : d + 1 < 2 * i) :
    stressPiece k L d i = ⊥ := by
  have hδ := isDegreeFunctional_degreeMap hL
  refine quotientPiece_eq_bot_iff.mpr fun p hp => ?_
  rcases lt_or_ge (d + 1) i with h | h
  · exact paramKernel_le_stressIdeal (hδ.mem_of_lt i p h hp)
  · obtain ⟨i, rfl⟩ : ∃ e, i = e + 1 := ⟨i - 1, by omega⟩
    obtain ⟨q, -, hq⟩ := hδ.exists_sub_mul_mem isHomogeneous_genericForm (i := i)
      (j := d + 1 - (i + 1)) (by omega)
      (fun q hq h => mem_paramKernel_of_genericForm_mul_mem hL (by omega) hq h) hp
    exact mem_stressIdeal_iff.mpr ⟨q, hq⟩

/-- The dimensions of the spaces of affine stresses in all degrees. -/
theorem finrank_stressPiece_eq_ite (hL : IsGorensteinStar k L d) (i : ℕ) :
    (finrank (GenericField k ι (d + 1)) (stressPiece k L d i) : ℤ) =
      if 2 * i ≤ d + 1 then gNumber L (d + 1) i else 0 := by
  split_ifs with h
  · exact finrank_stressPiece hL h
  · rw [stressPiece_eq_bot hL (by omega), finrank_bot, Nat.cast_zero]

/-- For `2 i ≤ d + 1` the number `g_i` is positive if and only if there are nonzero affine
`i`-stresses. -/
theorem one_le_gNumber_iff (hL : IsGorensteinStar k L d) {i : ℕ} (hi : 2 * i ≤ d + 1) :
    1 ≤ gNumber L (d + 1) i ↔ stressPiece k L d i ≠ ⊥ := by
  rw [← finrank_stressPiece hL hi, Ne, ← Submodule.finrank_eq_zero]
  omega

omit [Fintype ι] [CharP k 2] [DecidableEq ι] in
theorem gNumber_zero (L : PreAbstractSimplicialComplex ι) (n : ℕ) : gNumber L n 0 = 1 :=
  hNumber_zero L n

theorem stressIdeal_ne_top (hL : IsGorensteinStar k L d) : stressIdeal k L d ≠ ⊤ := by
  intro h
  refine (one_le_gNumber_iff hL (Nat.zero_le _)).mp (gNumber_zero L _).ge ?_
  exact quotientPiece_eq_bot_iff.mpr fun p _ => h ▸ Submodule.mem_top

end Stress

/-! ### Links -/

section Links

variable {k ι : Type*} [Field k] [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {j d : ℕ}

/-- A missing face of a link that is disjoint from the face is contained in a missing face of the
complex. -/
theorem exists_isMissingFace_of_link {σ t : Finset ι} (hσ : σ ∈ augFaces L) (hdis : Disjoint t σ)
    (ht : Leray.IsMissingFace (augFaces (link L σ)) t) :
    ∃ s, Leray.IsMissingFace (augFaces L) s ∧ t ⊆ s ∧ s ⊆ t ∪ σ := by
  have h1 : t ∪ σ ∉ augFaces L := fun h => ht.1 ((mem_augFaces_link hσ).mpr ⟨hdis, h⟩)
  obtain ⟨s, hs, hsm⟩ := Leray.exists_isMissingFace_subset h1
  refine ⟨s, hsm, fun v hv => ?_, hs⟩
  by_contra hvs
  refine hsm.1 (augFaces_down _
    ((mem_augFaces_link hσ).mp (ht.2 _ (Finset.erase_ssubset hv))).2 _ fun w hw => ?_)
  rcases Finset.mem_union.mp (hs hw) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hvs (h ▸ hw), h⟩)
  · exact Finset.mem_union_right _ h

/-- The missing faces of a link are not larger than the missing faces of the complex. -/
theorem card_le_of_isMissingFace_link {σ t : Finset ι} (hσ : σ ∈ augFaces L)
    (h : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ j + 1)
    (ht : Leray.IsMissingFace (augFaces (link L σ)) t) : t.card ≤ j + 1 := by
  by_cases hdis : Disjoint t σ
  · obtain ⟨s, hs, hts, -⟩ := exists_isMissingFace_of_link hσ hdis ht
    exact (Finset.card_le_card hts).trans (h s hs)
  · obtain ⟨v, hv, hvσ⟩ := Finset.not_disjoint_iff.mp hdis
    by_contra hc
    have h1 : ({v} : Finset ι) ⊂ t := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hv, fun h => by rw [← h, Finset.card_singleton] at hc; omega⟩
    exact Finset.disjoint_singleton_left.mp ((mem_augFaces_link hσ).mp (ht.2 _ h1)).1 hvσ

/-- **Links**: the link of a face with at most `d` vertices of a sphere in the class `S(j, d)` is a
sphere without missing faces of dimension greater than `j`. -/
theorem IsSphereInClass.link [Finite ι] (h : IsSphereInClass k j d L) {σ : Finset ι} (hσ : σ ∈ L)
    (hc : σ.card ≤ d) : IsSphereInClass k j (d - σ.card) (link L σ) :=
  ⟨h.isGorensteinStar.isHomologyManifold.isGorensteinStar_link hσ (by omega), fun _ ht =>
    card_le_of_isMissingFace_link (.inr hσ) h.card_le_of_isMissingFace ht⟩

/-- The links of the vertices of a sphere in the class `S(j, d + 1)` are in the class `S(j, d)`. -/
theorem IsSphereInClass.link_vertex [Finite ι] (h : IsSphereInClass k j (d + 1) L) {v : ι}
    (hv : {v} ∈ L) : IsSphereInClass k j d (_root_.PreAbstractSimplicialComplex.link L {v}) := by
  simpa using h.link hv (by simp)

end Links

end TopComb.GNumbers
