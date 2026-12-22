module

public import TopComb.GroupTheory.RepresentationDimensions
public import TopComb.GroupTheory.RealParity

/-!
# Borel–Smith relations for dimension functions

For a finite group, the dimension function of every virtual real representation is
a Borel–Smith function. The plane formula results from character averaging, and
the three divisibility statements use the residual representation on fixed vectors.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Module Subgroup
open scoped Pointwise Classical

variable {G : Type*} [Group G] [Fintype G]

section Plane

variable {K : Subgroup G} {p : ℕ} [Fact p.Prime] {π : K →* Plane p}
  {k : Type*} [Field k] [CharZero k]

private theorem pre_average (x : repRing k G) (hπ : Function.Surjective π)
    (L : Subgroup (Plane p)) :
    (Nat.card K : k) * dim k G x (pre π L) =
      (L.index : k) * ∑ y : K, if π y ∈ L then repRingCharacter k G x y else 0 := by
  rw [← Finset.sum_filter]
  have hs : (∑ y ∈ Finset.univ.filter (fun y : K => π y ∈ L), repRingCharacter k G x y) =
      ∑ y : L.comap π, repRingCharacter k G x (K.subtype y.val) := by
    apply Finset.sum_subtype
    intro y
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y)]
    rfl
  rw [hs, sum_character_map x K.subtype K.subtype_injective, ← mul_assoc,
    ← Nat.cast_mul, ← index_comap_of_surjective L hπ, index_mul_card]
  rfl

omit [CharZero k] in
private theorem count_line (a : k) (y : Plane p) :
    (∑ L : Line p, if y ∈ L.val then a else 0) = a + p * if y ∈ (⊥ : Subgroup _) then a else 0 := by
  by_cases hy : y = 1
  · subst y
    simp [card_line, add_mul, add_comm]
  obtain ⟨L, hL, hu⟩ := unique_line hy
  rw [Finset.sum_eq_single L, ite_eq_left hL, ite_eq_right (mt mem_bot.mp hy), mul_zero, add_zero]
  · exact fun J _ h => ite_eq_right fun he => h (hu J he)
  · simp

/-- The Borel formula for virtual representations on all elementary abelian sections of rank
two, in any characteristic-zero field. -/
theorem plane_dim (x : repRing k G) : PlaneRelation (dim k G x) := by
  intro H q hq φ hφ
  apply Int.cast_injective (α := k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, mul_add, Finset.mul_sum,
    mul_left_comm (Nat.card H : k) (q : k), ← sum_character, pre_average x hφ,
    index_bot, card_plane, Nat.cast_pow]
  simp_rw [pre_average x hφ, line_index, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [count_line, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Plane

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [Fintype G] [FiniteDimensional ℝ V] in
private theorem fixed_map (ρ : Representation ℝ G V) (H : Subgroup G) (D : Subgroup H) :
    Representation.invariants (ρ.comp (D.map H.subtype).subtype) =
      Representation.invariants ((ρ.comp H.subtype).comp D.subtype) := by
  ext v
  constructor
  · exact fun h g => h ⟨_, mem_map_of_mem _ g.property⟩
  · rintro h ⟨x, y, hy, rfl⟩
    exact h ⟨y, hy⟩

private theorem fixed_range (ρ : Representation ℝ G V) (N : Subgroup G) [N.Normal]
    (z : G ⧸ N) :
    (finrank ℝ (Representation.invariants (ρ.comp N.subtype)) : ℤ) -
      finrank ℝ (Representation.invariants
        (ρ.comp ((zpowers z).comap (QuotientGroup.mk' N)).subtype)) =
      finrank ℝ (LinearMap.range (ρ.quotientToInvariants N z - 1)) := by
  let W := Representation.invariants (ρ.comp N.subtype)
  let σ := ρ.quotientToInvariants N
  let L := (zpowers z).comap (QuotientGroup.mk' N)
  have hle : N ≤ L := by
    intro x hx
    change QuotientGroup.mk x ∈ zpowers z
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  have he : (LinearMap.ker (σ z - 1)).map W.subtype = Representation.invariants
      (ρ.comp L.subtype) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩ g
      have hz : σ z w = w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
      have hpow (n : ℕ) : σ (z ^ n) w = w := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hz, ih]
      have hm : QuotientGroup.mk g.val ∈ zpowers z := g.property
      obtain ⟨n, -, hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
      have h := hpow n
      rw [hn] at h
      exact congrArg Subtype.val h
    · intro hv
      have hv' : v ∈ W := fun g => hv ⟨g.val, hle g.property⟩
      refine ⟨⟨v, hv'⟩, LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_), rfl⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective z
      have hm : g ∈ L := show QuotientGroup.mk g ∈ zpowers z from hg.symm ▸ mem_zpowers z
      change σ z ⟨v, hv'⟩ = ⟨v, hv'⟩
      rw [← hg]
      exact Subtype.ext (hv ⟨g, hm⟩)
  have hd := LinearMap.finrank_range_add_finrank_ker (σ z - 1)
  rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker (σ z - 1)), he] at hd
  change (finrank ℝ W : ℤ) - finrank ℝ (Representation.invariants (ρ.comp L.subtype)) =
      finrank ℝ (LinearMap.range (σ z - 1))
  change _ + _ = finrank ℝ W at hd
  omega


private theorem fixed_range_gen (ρ : Representation ℝ G V) (N : Subgroup G) [N.Normal]
    (z : G ⧸ N) (hz : zpowers z = ⊤) :
    (finrank ℝ (Representation.invariants (ρ.comp N.subtype)) : ℤ) -
      finrank ℝ (Representation.invariants ρ) =
      finrank ℝ (LinearMap.range (ρ.quotientToInvariants N z - 1)) := by
  have ht : Representation.invariants (ρ.comp ((zpowers z).comap (QuotientGroup.mk' N)).subtype) =
      Representation.invariants ρ := by
    rw [hz, Subgroup.comap_top]
    ext x
    exact ⟨fun h g => h ⟨g, mem_top _⟩, fun h g => h g⟩
  rw [← fixed_range, ht]

/-- All three Borel–Smith congruences and the plane relation for a real representation. -/
theorem dim_of_mem (V : FDRep ℝ G) : dim ℝ G (SplitK0.of V) ∈ functions G := by
  constructor
  · exact fun _ _ h => dim_conjugate _ h
  · exact plane_dim _
  · intro K N hN hp hne
    rw [dim_of, dim_of, fixed_map]
    let ρ : Representation ℝ K V.V := V.ρ.comp K.subtype
    have hprime : (Nat.card (K ⧸ N)).Prime := hp
    have := Fact.mk hprime
    have : IsCyclic (K ⧸ N) := isCyclic_of_prime_card rfl
    obtain ⟨z, hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp this
    rw [fixed_range_gen ρ N z hz]
    have hn : Odd (Nat.card (K ⧸ N)) := hp.odd_of_ne_two hne
    have hh := even_range_of_odd_order (ρ.quotientToInvariants N z) hn (by
      rw [← map_pow, pow_card_eq_one', map_one])
    exact_mod_cast even_iff_two_dvd.mp hh
  · intro K N hN h4 hc L h2
    rw [dim_of, dim_of, fixed_map, fixed_map]
    let ρ : Representation ℝ K V.V := V.ρ.comp K.subtype
    obtain ⟨i, hi⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
    have ho : orderOf i = 4 := (orderOf_eq_card_of_zpowers_eq_top hi).trans h4
    have hz : orderOf (i ^ 2) = 2 := by rw [orderOf_pow, ho]; decide
    have he : zpowers (i ^ 2) = L := IsCyclic.subgroup_eq_iff_card_eq.mpr (by
      rw [Nat.card_zpowers, hz, h2])
    rw [← he, fixed_range ρ N]
    let σ := ρ.quotientToInvariants N
    have hh := even_range_of_square (σ (i ^ 2)) (σ i)
      (by rw [← map_mul, ← sq, orderOf_dvd_iff_pow_eq_one.mp hz.dvd, map_one])
      (by rw [← map_mul, sq])
    exact_mod_cast even_iff_two_dvd.mp hh
  · rintro K N hN k ⟨e⟩ L h2
    rw [dim_of, dim_of, fixed_map, fixed_map]
    let ρ : Representation ℝ K V.V := V.ρ.comp K.subtype
    obtain ⟨z, hz⟩ := L.isCyclic_iff_exists_zpowers_eq.mp (isCyclic_of_prime_card h2)
    have ho : orderOf z = 2 := by rw [← Nat.card_zpowers, hz, h2]
    obtain ⟨i, j, hi, hj, hij⟩ := quaternion_roots e z ho
    rw [← hz, fixed_range ρ N]
    let σ := ρ.quotientToInvariants N
    have hh := four_dvd_range (σ z) (σ i) (σ j)
      (by rw [← map_mul, ← sq, ← ho, pow_orderOf_eq_one, map_one])
      (by rw [← map_mul, hi]) (by rw [← map_mul, hj])
      (by rw [← map_mul, hij, map_mul, map_mul])
    exact_mod_cast hh

/-- The dimension function of a virtual real representation is Borel–Smith. -/
theorem dimensions_le_functions : dimensions ℝ G ≤ functions G := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub]
  exact (functions G).sub_mem (dim_of_mem V) (dim_of_mem W)

/-- For finite nilpotent groups the inclusion of dimension functions has full rank. -/
theorem rank_dimensions_eq_rank_functions [Group.IsNilpotent G] :
    finrank ℤ (dimensions ℝ G) = finrank ℤ (functions G) := by
  rw [rank_dimensions, rank_functions, basicClasses_eq_cyclicClasses_iff.mpr inferInstance]

end TopComb.BorelSmith
