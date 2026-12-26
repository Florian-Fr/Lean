module

public import TopComb.Smith.EdgeCondition
public import TopComb.Smith.FreeActions
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# The face numbers of the quotient by a free action

Let a finite group `G` act regularly on a finite simplicial complex `K`, such that no `g ≠ 1` fixes
a vertex. The faces of `K` over a face of `K/G` form one orbit of `|G|` elements. Hence
`f_j(K) = |G| f_j(K/G)` for `j ≥ 0` (`TopComb.SymmetricSpheres.card_mul_faceCount_quotient`), and
`|G| h_i(K/G) = h_i(K) + (-1)^i (|G| - 1) binom D i`
(`TopComb.SymmetricSpheres.card_mul_hNumber_quotient`), where `h_i` is computed for the number `D`
of the vertices of a facet.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Smith

namespace TopComb.SymmetricSpheres

variable {V : Type*} [Finite V] {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [Finite G]
  [MulAction G V] [IsRegularAction K G]

/-- **The face numbers of the quotient by a free action**: `|G| f_j(K/G) = f_j(K)`. -/
theorem card_mul_faceCount_quotient (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (j : ℕ) :
    Nat.card G * (K.quotient G).toPreAbstractSimplicialComplex.faceCount j =
      K.toPreAbstractSimplicialComplex.faceCount j := by
  classical
  have := Fintype.ofFinite G
  have hA := IsRegularAction.conditionA' (K := K) (G := G)
  have hV : Finite (MulAction.orbitRel.Quotient G V) := Quotient.finite _
  rw [PreAbstractSimplicialComplex.faceCount_eq_card_filter (Set.toFinite _),
    PreAbstractSimplicialComplex.faceCount_eq_card_filter (Set.toFinite _)]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Finset V => σ.image (orbitQuotMk G))
    (t := (Set.toFinite (K.quotient G).toPreAbstractSimplicialComplex.faces).toFinset.filter
      fun σ => σ.card = j + 1), Finset.sum_const_nat (m := Nat.card G), mul_comm]
  · intro ρ hρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρ, hc⟩ := hρ
    obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hρ
    rw [Finset.card_image_of_injOn (hA.injOn_mk hσ)] at hc
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun g _ => σ.image (g • ·)) (fun g _ => ?_) (fun g _ g' _ h => ?_)
      fun τ hτ => ?_
    · rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨IsSimplicialAction.image_smul_mem g hσ, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ (MulAction.injective g), hc]
      · rw [Finset.image_image]
        exact Finset.image_congr fun v _ => Quotient.sound ⟨g, rfl⟩
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
      have h1 : g • v ∈ σ.image (g' • ·) := h ▸ Finset.mem_image_of_mem _ hv
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h1
      have h2 : (g'⁻¹ * g) • v = w := by rw [mul_smul, ← hwv, inv_smul_smul]
      have h3 := hA (g'⁻¹ * g) hσ v hv (h2 ▸ hw)
      exact (inv_mul_eq_one.mp (hfree _ _ h3)).symm
    · rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset] at hτ
      obtain ⟨g, hg⟩ := (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq
        hσ hτ.1.1 hτ.2.symm
      exact ⟨g, Finset.mem_univ _, hg⟩
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hσ ⊢
    refine ⟨mem_quotient_iff_image.mpr ⟨σ, hσ.1, rfl⟩, ?_⟩
    rw [Finset.card_image_of_injOn (hA.injOn_mk hσ.1), hσ.2]

/-- **The `h`-numbers of the quotient by a free action**:
`|G| h_i(K/G) = h_i(K) + (-1)^i (|G| - 1) binom D i` for `i ≤ D`. -/
theorem card_mul_hNumber_quotient (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) {D i : ℕ}
    (hi : i ≤ D) :
    (Nat.card G : ℤ) * (K.quotient G).toPreAbstractSimplicialComplex.hNumber D i =
      K.toPreAbstractSimplicialComplex.hNumber D i +
        (-1) ^ i * ((Nat.card G : ℤ) - 1) * (D.choose i : ℤ) := by
  rw [hNumber_eq_sum hi, hNumber_eq_sum hi, Finset.sum_range_succ', Finset.sum_range_succ',
    mul_add, Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.range i, (Nat.card G : ℤ) * ((-1) ^ (i - (j + 1)) *
      ((D - (j + 1)).choose (i - (j + 1)) : ℤ) *
        ((K.quotient G).toPreAbstractSimplicialComplex.augFaceCount (j + 1) : ℤ)) =
      (-1) ^ (i - (j + 1)) * ((D - (j + 1)).choose (i - (j + 1)) : ℤ) *
        (K.toPreAbstractSimplicialComplex.augFaceCount (j + 1) : ℤ) := fun j _ => by
    rw [PreAbstractSimplicialComplex.augFaceCount_succ,
      PreAbstractSimplicialComplex.augFaceCount_succ, ← card_mul_faceCount_quotient hfree j]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, PreAbstractSimplicialComplex.augFaceCount_zero,
    PreAbstractSimplicialComplex.augFaceCount_zero, Nat.sub_zero, Nat.sub_zero]
  push_cast
  ring

end TopComb.SymmetricSpheres
