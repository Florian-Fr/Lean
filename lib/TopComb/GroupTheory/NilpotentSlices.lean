module

public import TopComb.GroupTheory.DeflatedSmith

/-!
# Borel–Smith functions on direct products

Fixing a subgroup in one factor yields a Borel–Smith function on the other factor by
restriction followed by deflation. For factors of coprime order the product subgroups
exhaust the subgroup lattice, so the slices determine the original function.
-/

@[expose] public section

namespace TopComb.BorelSmith

open Subgroup

variable {A B : Type*} [Group A] [Group B] {f : Subgroup (A × B) → ℤ}

/-- Fixing the second subgroup gives a Borel–Smith function on the first factor. -/
theorem isBorelSmith_prod_left (K : Subgroup B) (hf : IsBorelSmith f) :
    IsBorelSmith (fun H : Subgroup A => f (H.prod K)) := by
  let ι := (MonoidHom.id A).prodMap K.subtype
  have hι : Function.Injective ι := Function.injective_id.prodMap K.subtype_injective
  have he (H : Subgroup A) : (H.comap (MonoidHom.fst A K)).map ι = H.prod K := by
    ext x
    rw [mem_map, mem_prod]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2.property⟩
    · rintro ⟨ha, hb⟩
      exact ⟨(x.1, ⟨x.2, hb⟩), ha, rfl⟩
  have h := isBorelSmith_comap_of_surjective (MonoidHom.fst A K)
    (fun a => ⟨(a, 1), rfl⟩) (isBorelSmith_map_of_injective ι hι hf)
  simp_rw [he] at h
  exact h

/-- Fixing the first subgroup gives a Borel–Smith function on the second factor. -/
theorem isBorelSmith_prod_right (H : Subgroup A) (hf : IsBorelSmith f) :
    IsBorelSmith (fun K : Subgroup B => f (H.prod K)) := by
  let ι := H.subtype.prodMap (MonoidHom.id B)
  have hι : Function.Injective ι := H.subtype_injective.prodMap Function.injective_id
  have he (K : Subgroup B) : (K.comap (MonoidHom.snd H B)).map ι = H.prod K := by
    ext x
    rw [mem_map, mem_prod]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1.property, hy⟩
    · rintro ⟨ha, hb⟩
      exact ⟨(⟨x.1, ha⟩, x.2), hb, rfl⟩
  have h := isBorelSmith_comap_of_surjective (MonoidHom.snd H B)
    (fun b => ⟨(1, b), rfl⟩) (isBorelSmith_map_of_injective ι hι hf)
  simp_rw [he] at h
  exact h

/-- For groups of coprime order each subgroup is the product of its projections.
Both projected orders divide the subgroup order, so their product does too. -/
theorem prod_projections [Finite A] [Finite B] (hc : (Nat.card A).Coprime (Nat.card B))
    (S : Subgroup (A × B)) :
    (S.map (MonoidHom.fst A B)).prod (S.map (MonoidHom.snd A B)) = S := by
  let H := S.map (MonoidHom.fst A B)
  let K := S.map (MonoidHom.snd A B)
  have hcop : (Nat.card H).Coprime (Nat.card K) :=
    hc.of_dvd H.card_subgroup_dvd_card K.card_subgroup_dvd_card
  have hle : S ≤ H.prod K := le_prod_iff.mpr ⟨le_rfl, le_rfl⟩
  symm
  apply eq_of_le_of_card_ge hle
  rw [Nat.card_congr (H.prodEquiv K).toEquiv, Nat.card_prod]
  exact Nat.le_of_dvd Nat.card_pos
    (hcop.mul_dvd_of_dvd_of_dvd (S.card_map_dvd _) (S.card_map_dvd _))

end TopComb.BorelSmith
