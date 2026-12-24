module

public import TopComb.HomotopyRepresentations.TorusJoins.OrbitCells

/-!
# Dimensions of the homogeneous spaces of a torus

For closed subgroups `K` and `L` of a torus `T`
`dim T/(K ∩ L) + dim T/KL = dim T/K + dim T/L`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb.TorusRep

variable {T : Type u} [CommGroup T] [TopologicalSpace T]

/-- The dimension of `T/K`. -/
def quotDim (K : Subgroup T) : ℕ := ((coveringDim (T ⧸ K)).unbotD 0).toNat

variable [CompactSpace T] (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

theorem quotDim_spec {K : Subgroup T} (hK : IsClosed (K : Set T)) :
    coveringDim (T ⧸ K) = quotDim K ∧ ∀ q : T ⧸ K, IsLocallyEuclideanAt q (quotDim K) := by
  obtain ⟨b, hb, h⟩ := exists_coveringDim_quotient_eq hT hK
  have : quotDim K = b := by rw [quotDim, hb]; rfl
  exact ⟨this ▸ hb, this ▸ h⟩

theorem quotDim_antitone {K L : Subgroup T} (hK : IsClosed (K : Set T))
    (hL : IsClosed (L : Set T)) (h : K ≤ L) : quotDim L ≤ quotDim K := by
  obtain ⟨b, c, hb, -, hbc, -⟩ := exists_coveringDim_quotient_eq_add hT hK hL h
  rw [(quotDim_spec hT hL).1] at hb
  rw [(quotDim_spec hT hK).1] at hbc
  have h₁ : quotDim L = b := by exact_mod_cast hb
  have h₂ : quotDim K = b + c := by exact_mod_cast hbc
  omega

omit hT in
theorem isClosed_sup [IsTopologicalGroup T] [T2Space T] {K L : Subgroup T}
    (hK : IsClosed (K : Set T)) (hL : IsClosed (L : Set T)) :
    IsClosed ((K ⊔ L : Subgroup T) : Set T) := by
  rw [Subgroup.mul_normal K L]
  exact (hK.isCompact.mul hL.isCompact).isClosed

theorem quotDim_inf_add_sup {K L : Subgroup T} (hK : IsClosed (K : Set T))
    (hL : IsClosed (L : Set T)) :
    quotDim (K ⊓ L) + quotDim (K ⊔ L) = quotDim K + quotDim L := by
  have := hT.isTopologicalGroup
  have := hT.t2Space
  have hS := isClosed_sup hK hL
  have hI : IsClosed ((K ⊓ L : Subgroup T) : Set T) := hK.inter hL
  obtain ⟨b, c, hb, hc, hbc, -⟩ := exists_coveringDim_quotient_eq_add hT hI hK inf_le_left
  obtain ⟨b', c', hb', hc', hbc', -⟩ := exists_coveringDim_quotient_eq_add hT hL hS le_sup_right
  let f : K ⧸ (K ⊓ L).subgroupOf K → (K ⊔ L : Subgroup T) ⧸ L.subgroupOf (K ⊔ L) :=
    Quotient.map' (Subgroup.inclusion le_sup_left) fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      exact h.2
  have hf : Continuous f := Continuous.quotient_map' (continuous_subtype_val.subtype_mk _) _
  have hfi : Function.Injective f := fun a b h => by
    induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    have h₁ := QuotientGroup.eq.mp h
    exact QuotientGroup.eq.mpr ⟨(a⁻¹ * b).2, h₁⟩
  have hfs : Function.Surjective f := fun q => by
    induction q using Quotient.inductionOn' with | h q =>
    obtain ⟨q, hq⟩ := q
    obtain ⟨a, ha, l, hl, rfl⟩ := Subgroup.mem_sup.mp hq
    have h : a⁻¹ * (a * l) ∈ L := by rwa [inv_mul_cancel_left]
    exact ⟨Quotient.mk'' ⟨a, ha⟩, Quotient.sound' (QuotientGroup.leftRel_apply.mpr h)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : IsClosed (L.subgroupOf (K ⊔ L) : Set (K ⊔ L : Subgroup T)) :=
    hL.preimage continuous_subtype_val
  have hh := ((hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs).coveringDim_congr
  rw [hc, hc'] at hh
  rw [(quotDim_spec hT hK).1] at hb
  rw [(quotDim_spec hT hS).1] at hb'
  rw [(quotDim_spec hT hI).1] at hbc
  rw [(quotDim_spec hT hL).1] at hbc'
  have h₁ : c = c' := by exact_mod_cast hh
  have h₂ : quotDim K = b := by exact_mod_cast hb
  have h₃ : quotDim (K ⊔ L) = b' := by exact_mod_cast hb'
  have h₄ : quotDim (K ⊓ L) = b + c := by exact_mod_cast hbc
  have h₅ : quotDim L = b' + c' := by exact_mod_cast hbc'
  omega

/-- The cells of `T/N`, with the dimension of `T/N` as the maximal dimension. -/
theorem exists_orbitCells [ConnectedSpace T] {N : Subgroup T} (hN : IsClosed (N : Set T)) :
    ∃ O : LiftedOrbitCells N, O.rank = quotDim N := by
  obtain ⟨O, hO⟩ := exists_liftedOrbitCells hT hN
  exact ⟨O, (hO ((1 : T) : T ⧸ N)).eq ((quotDim_spec hT hN).2 _)⟩

end TopComb.TorusRep
