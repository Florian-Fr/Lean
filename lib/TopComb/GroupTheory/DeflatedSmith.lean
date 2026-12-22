module

public import TopComb.GroupTheory.BorelSmith

/-!
# Deflation and restriction of Borel–Smith functions

Both operations transport sections by surjective homomorphisms. An epimorphism onto a
subgroup pulls its normal sections back to isomorphic sections and preserves the order
of the distinguished subgroup used in the cyclic and quaternionic congruences.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Subgroup
open scoped Pointwise Classical

variable {G D : Type*} [Group G] [Group D] {f : Subgroup G → ℤ}

/-- Pull a section and a subgroup of its quotient back through an epimorphism. -/
private theorem pull_section (φ : G →* D) (hφ : Function.Surjective φ)
    (N : Subgroup D) [N.Normal] (L : Subgroup (D ⧸ N)) :
    ∃ (M : Subgroup G) (_ : M.Normal),
      M = N.comap φ ∧ Nonempty ((G ⧸ M) ≃* (D ⧸ N)) ∧
        ∃ P : Subgroup (G ⧸ M), Nat.card P = Nat.card L ∧
          P.comap (QuotientGroup.mk' M) = (L.comap (QuotientGroup.mk' N)).comap φ := by
  let π := (QuotientGroup.mk' N).comp φ
  have hπ : Function.Surjective π := (QuotientGroup.mk'_surjective N).comp hφ
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  refine ⟨π.ker, inferInstance, ?_, ⟨e⟩, L.comap e.toMonoidHom, ?_, rfl⟩
  · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  · rw [comap_equiv_eq_map_symm']
    exact (Nat.card_congr (e.symm.subgroupMap L).toEquiv).symm

/-- The congruences can be tested by transporting all sections, provided conjugate
subgroups are sent to conjugate subgroups. -/
private theorem of_sections (F : Subgroup D → Subgroup G)
    (hc : ∀ ⦃A B : Subgroup D⦄, A.IsConjugate B → (F A).IsConjugate (F B))
    (hs : ∀ K : Subgroup D, ∃ φ : F K →* K, Function.Surjective φ ∧
      ∀ A : Subgroup K, (A.comap φ).map (F K).subtype = F (A.map K.subtype))
    (hf : IsBorelSmith f) : IsBorelSmith (fun H => f (F H)) := by
  constructor
  · exact fun _ _ h => hf.invariant (hc h)
  · intro K p hp π hπ
    obtain ⟨φ, hφ, he⟩ := hs K
    have h := hf.plane (F K) p (π.comp φ) (hπ.comp hφ)
    have hpre (L : Subgroup (Plane p)) : pre (π.comp φ) L = F (pre π L) :=
      he (L.comap π)
    simp_rw [hpre] at h
    exact h
  · intro K N hn hp h2
    obtain ⟨φ, hφ, he⟩ := hs K
    have h := hf.odd (F K) (N.comap φ) (by rwa [index_comap_of_surjective N hφ])
      (by rwa [index_comap_of_surjective N hφ])
    rwa [he] at h
  · intro K N hn h4 hcyc L h2
    obtain ⟨φ, hφ, he⟩ := hs K
    obtain ⟨M, hM, hm, ⟨e⟩, P, hP, hp⟩ := pull_section φ hφ N L
    have h := hf.four (F K) M ((Nat.card_congr e.toEquiv).trans h4)
      (isCyclic_of_surjective e.symm e.symm.surjective) P (hP.trans h2)
    rw [hp, he, hm, he] at h
    exact h
  · intro K N hn k hq L h2
    obtain ⟨φ, hφ, he⟩ := hs K
    obtain ⟨M, hM, hm, ⟨e⟩, P, hP, hp⟩ := pull_section φ hφ N L
    obtain ⟨u⟩ := hq
    have h := hf.quaternion (F K) M k ⟨e.trans u⟩ P (hP.trans h2)
    rw [hp, he, hm, he] at h
    exact h

/-- Pulling subgroups back along a surjection preserves Borel–Smith functions. -/
theorem isBorelSmith_comap_of_surjective (π : G →* D) (hπ : Function.Surjective π)
    (hf : IsBorelSmith f) : IsBorelSmith (fun H : Subgroup D => f (H.comap π)) := by
  refine of_sections (fun H => H.comap π) ?_ ?_ hf
  · rintro H _ ⟨g, rfl⟩
    obtain ⟨x, rfl⟩ := hπ g
    refine ⟨x, ?_⟩
    ext y
    rw [mem_pointwise_smul_iff_inv_smul_mem, mem_comap, mem_comap,
      mem_pointwise_smul_iff_inv_smul_mem]
    simp only [← map_inv, MulAut.smul_def, MulAut.conj_apply, map_mul]
  · intro K
    refine ⟨π.subgroupComap K, π.subgroupComap_surjective K hπ, ?_⟩
    intro A
    ext x
    rw [mem_comap, mem_map, mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨π.subgroupComap K y, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      have h : x ∈ K.comap π := (mem_comap.mpr (he ▸ y.property))
      refine ⟨⟨x, h⟩, mem_comap.mpr ?_, rfl⟩
      rwa [show π.subgroupComap K ⟨x, h⟩ = y from Subtype.ext he.symm]

/-- Deflation to a quotient preserves all Borel–Smith conditions. -/
theorem isBorelSmith_comap (N : Subgroup G) [N.Normal] (hf : IsBorelSmith f) :
    IsBorelSmith (fun H : Subgroup (G ⧸ N) => f (H.comap (QuotientGroup.mk' N))) :=
  isBorelSmith_comap_of_surjective _ (QuotientGroup.mk'_surjective N) hf

/-- Restriction along an injective homomorphism preserves Borel–Smith functions. -/
theorem isBorelSmith_map_of_injective (ι : D →* G) (hι : Function.Injective ι)
    (hf : IsBorelSmith f) : IsBorelSmith (fun H : Subgroup D => f (H.map ι)) := by
  refine of_sections (fun H => H.map ι) ?_ ?_ hf
  · rintro H _ ⟨g, rfl⟩
    refine ⟨ι g, ?_⟩
    change (H.map ι).map (MulAut.conj (ι g)).toMonoidHom =
      (H.map (MulAut.conj g).toMonoidHom).map ι
    rw [map_map, map_map]
    congr 1
    ext x
    change ι g * ι x * (ι g)⁻¹ = ι (g * x * g⁻¹)
    rw [map_mul, map_mul, map_inv]
  · intro K
    let e := K.equivMapOfInjective ι hι
    refine ⟨e.symm.toMonoidHom, e.symm.surjective, ?_⟩
    intro A
    rw [comap_equiv_eq_map_symm', MulEquiv.symm_symm, map_map, map_map]
    rfl

/-- Restriction to a subgroup preserves all Borel–Smith conditions. -/
theorem isBorelSmith_map_subtype (J : Subgroup G) (hf : IsBorelSmith f) :
    IsBorelSmith (fun H : Subgroup J => f (H.map J.subtype)) :=
  isBorelSmith_map_of_injective J.subtype J.subtype_injective hf

end TopComb.BorelSmith
