module

public import TopComb.Simplicial.DegreeModTwo

/-!
# Sperner's lemma for triangulated spheres

Let the vertices of a triangulation of the sphere `Sᵈ` be colored with `d + 1` colors. The number of
`d`-dimensional faces whose vertices have all `d + 1` colors is even
(`TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere`). In particular it is not `1`, which is the
form of the lemma of E. Sperner (1928) that implies Brouwer's fixed point theorem.

The proof: the coloring is a simplicial map to the simplex with the colors as its vertices. The sum
modulo `2` of all `d`-dimensional faces is a cycle, so its image is a cycle. This image is the
number of the faces with all colors times the only `d`-dimensional face of the simplex, and the
boundary of this face is not zero, so the number is even.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 13.
-/

@[expose] public section

open Finset Function AbstractSimplicialComplex Metric TopComb.Examples TopComb.SetChain
  TopComb.SphereCycles

namespace TopComb

/-- The case of dimension at least `1`. -/
theorem even_ncard_rainbowFacets_of_homeomorph_sphere_succ {V : Type*} [Finite V] {m : ℕ}
    {K : AbstractSimplicialComplex V} (h : K.Realization ≃ₜ Sphere (m + 1)) (c : V → Fin (m + 2)) :
    Even {σ : Finset V | σ ∈ K ∧ #σ = m + 2 ∧ σ.image c = univ}.ncard := by
  classical
  have := Fintype.ofFinite V
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  set z := pushTwo c (topChain K (m + 2)) with hz
  have hcount :
      z univ = ({σ : Finset V | σ ∈ K ∧ #σ = m + 2 ∧ σ.image c = univ}.ncard : ZMod 2) := by
    rw [hz, pushTwo_apply]
    have hset : {σ : Finset V | σ ∈ K ∧ #σ = m + 2 ∧ σ.image c = univ} =
        ↑((topChain K (m + 2)).support.filter fun s => s.image c = univ ∧
          #s = #(univ : Finset (Fin (m + 2)))) := by
      ext σ
      simp [topChain_apply]
      tauto
    rw [hset, Set.ncard_coe_finset, sum_congr rfl fun s hs => (?_ : topChain K (m + 2) s = 1),
      sum_const, nsmul_eq_mul, mul_one]
    have hs := Finsupp.mem_support_iff.1 (mem_filter.1 hs).1
    rw [topChain_apply] at hs ⊢
    split_ifs at hs ⊢
    · rfl
    · exact absurd rfl hs
  have hbd : bd (ZMod 2) z = 0 := by rw [hz, bd_pushTwo, bd_topChain h, map_zero]
  -- the coefficient of the boundary of `z` at the face without the color `0`
  have h0 := DFunLike.congr_fun hbd (univ.erase 0)
  rw [BallCycles.bd_apply_zmodTwo, sum_eq_single 0 (fun v _ hv => by simp [hv]) (by simp)] at h0
  simp only [notMem_erase, ite_false, insert_erase (mem_univ _), hcount] at h0
  exact (ZMod.natCast_eq_zero_iff_even).1 h0

/-- A triangulation of the sphere `S⁰` has two vertices. -/
theorem card_vertices_eq_two_of_homeomorph_sphere_zero {V : Type*} [Finite V] {K : AbstractSimplicialComplex V}
    (h : K.Realization ≃ₜ Sphere 0) : Nat.card V = 2 := by
  classical
  have := Fintype.ofFinite V
  have hs : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  let y₀ : Sphere 0 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hy (y : Sphere 0) : y = y₀ ∨ y = -y₀ := by
    have h1 := mem_sphere_zero_iff_norm.1 y.2
    have h2 := EuclideanSpace.real_norm_sq_eq y.1
    rw [h1, Fin.sum_univ_one] at h2
    have h3 : (y.1 0 - 1) * (y.1 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · left
      ext i
      rw [Subsingleton.elim i 0]
      simp [y₀]
      linarith
    · right
      ext i
      rw [Subsingleton.elim i 0]
      simp [y₀]
      linarith
  have hne : y₀ ≠ -y₀ := by
    intro h'
    have := congrArg (fun y : Sphere 0 => y.1 0) h'
    simp [y₀] at this
    linarith
  have hcard : Fintype.card V ≤ 2 := by
    rw [← card_univ, ← card_image_of_injective univ (h.injective.comp (vertex_injective K))]
    refine (card_le_card (t := {y₀, -y₀}) fun y _ => ?_).trans card_le_two
    simpa using hy y
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm hcard (Nat.succ_le_of_lt ?_)
  by_contra hle
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (not_lt.1 hle)
  have hsub : Subsingleton K.Realization := by
    refine ⟨fun p q => Subtype.ext (Finsupp.ext fun v => ?_)⟩
    have h1 (x : K.Realization) : x.1 v = 1 := by
      have h2 := Realization.sum_eq_one K x
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_subsingleton _ v] at h2
    rw [h1, h1]
  exact hne (h.symm.injective (Subsingleton.elim _ _))

/-- **Sperner's lemma for spheres** (E. Sperner; Björner, *Topological methods*, Section 13). Let
`K` be a triangulation of the sphere `Sᵈ`, with the vertices colored with `d + 1` colors. The number
of `d`-dimensional faces whose vertices have all colors is even. -/
theorem even_ncard_rainbowFacets_of_homeomorph_sphere {V : Type*} {d : ℕ}
    {K : AbstractSimplicialComplex V} (h : K.Realization ≃ₜ Sphere d) (c : V → Fin (d + 1)) :
    Even {σ : Finset V | σ ∈ K ∧ #σ = d + 1 ∧ σ.image c = univ}.ncard := by
  classical
  have := h.symm.compactSpace
  have : Finite V := K.compactSpace_realization_iff_finite.1 inferInstance
  cases d with
  | succ m => exact even_ncard_rainbowFacets_of_homeomorph_sphere_succ h c
  | zero =>
    have hset : {σ : Finset V | σ ∈ K ∧ #σ = 0 + 1 ∧ σ.image c = univ} =
        Set.range fun v : V => ({v} : Finset V) := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_range, zero_add, card_eq_one]
      constructor
      · rintro ⟨-, ⟨v, rfl⟩, -⟩
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨K.singleton_mem v, ⟨v, rfl⟩, by
          have hs : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
          ext i
          simp only [image_singleton, mem_singleton, mem_univ, iff_true]
          exact Subsingleton.elim i (c v)⟩
    rw [hset, Set.ncard_range_of_injective singleton_injective,
      card_vertices_eq_two_of_homeomorph_sphere_zero h]
    exact even_two

end TopComb
