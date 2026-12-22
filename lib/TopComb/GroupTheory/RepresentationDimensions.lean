module

public import TopComb.GroupTheory.CyclicMobius
public import TopComb.GroupTheory.BorelSmithRank
public import TauCeti.RepresentationTheory.RepresentationRing.Basic
import TopComb.BurnsideRing.CartanCharacters
import TopComb.BurnsideRing.Congruences

/-!
# Dimension functions of virtual representations

The dimension homomorphism on the representation ring sends V to the table of ranks
of its fixed spaces. Character averaging and Möbius inversion recover this table from
its values on cyclic subgroups. Conversely, linearizing virtual finite sets whose marks
are supported at single cyclic classes yields a triangular family of dimension functions.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup ArithmeticFunction
open scoped Pointwise Classical

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

private theorem card_fixed (V : FDRep k G) (H : Subgroup G) :
    ∑ x : H, V.character x =
      (Nat.card H : k) * Module.finrank k (Representation.invariants (V.ρ.comp H.subtype)) := by
  have hne : (Nat.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card H : k) := invertibleOfNonzero hne
  let ρ : Representation k H V.V := V.ρ.comp H.subtype
  change (∑ x : H, ρ.character x) = (Nat.card H : k) * Module.finrank k ρ.invariants
  rw [← ρ.card_inv_mul_sum_char_eq_finrank, mul_inv_cancel_left₀ hne]

theorem integral_average (x : repRing k G) (H : Subgroup G) :
    ∃ z : ℤ, ∑ h : H, repRingCharacter k G x h = (Nat.card H : k) * z := by
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  refine ⟨(Module.finrank k (Representation.invariants (V.ρ.comp H.subtype)) : ℤ) -
    Module.finrank k (Representation.invariants (W.ρ.comp H.subtype)), ?_⟩
  simp only [map_sub, repRingCharacter_of, Pi.sub_apply, Finset.sum_sub_distrib,
    card_fixed, Int.cast_sub, Int.cast_natCast, mul_sub]

theorem unique_average (x : repRing k G) (H : Subgroup G) {z : ℤ}
    (h : ∑ g : H, repRingCharacter k G x g = (Nat.card H : k) * z) :
    (integral_average x H).choose = z :=
  Int.cast_injective (α := k) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    ((integral_average x H).choose_spec.symm.trans h))

/-- The dimension function on the representation ring, in characteristic zero. -/
def dim (k : Type*) [Field k] [CharZero k] (G : Type*) [Group G] [Fintype G] :
    repRing k G →ₗ[ℤ] (Subgroup G → ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x H => (integral_average x H).choose
    map_zero' := by
      ext H
      apply unique_average
      simp
    map_add' := by
      intro x y
      ext H
      apply unique_average
      rw [map_add]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Int.cast_add, mul_add]
      exact congrArg₂ (· + ·) (integral_average x H).choose_spec (integral_average y H).choose_spec }

/-- The value at H for an actual representation is the dimension of its H-fixed subspace. -/
theorem dim_of (V : FDRep k G) (H : Subgroup G) :
    dim k G (SplitK0.of V) H =
      Module.finrank k (Representation.invariants (V.ρ.comp H.subtype)) := by
  apply unique_average
  rw [repRingCharacter_of, card_fixed, Int.cast_natCast]

/-- The fixed dimension is the character average on the subgroup. -/
theorem sum_character (x : repRing k G) (H : Subgroup G) :
    ∑ h : H, repRingCharacter k G x h = (Nat.card H : k) * dim k G x H :=
  (integral_average x H).choose_spec

theorem dim_conjugate (x : repRing k G) {H K : Subgroup G} (h : H.IsConjugate K) :
    dim k G x H = dim k G x K := by
  apply Int.cast_injective (α := k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  rw [← sum_character, h.card_eq, ← sum_character]
  obtain ⟨g, rfl⟩ := h
  exact Fintype.sum_equiv (Subgroup.equivSMul (MulAut.conj g) H).toEquiv _ _
    (fun y => (repRingCharacter_conj x y g).symm)

theorem sum_character_map (x : repRing k G) {J : Type*} [Group J] [Fintype J]
    (f : J →* G) (hf : Function.Injective f) (D : Subgroup J) :
    ∑ g : D, repRingCharacter k G x (f g) = (Nat.card D : k) * dim k G x (D.map f) := by
  rw [← card_map_of_injective (K := D) hf, ← sum_character]
  exact Fintype.sum_equiv (D.equivMapOfInjective f hf).toEquiv _ _ (fun _ => rfl)

/-- The Möbius formula of III(5.5), for every subgroup of the group of a virtual
representation. Each cyclic subgroup is counted separately. -/
theorem dim_moebius (x : repRing k G) (H : Subgroup G) :
    (Nat.card H : ℤ) * dim k G x H =
      ∑ C ∈ Finset.univ.filter (fun C : Subgroup H => IsCyclic C),
        ∑ D : Subgroup C, moebius D.index * (Nat.card D : ℤ) *
          dim k G x (D.map (H.subtype.comp C.subtype)) := by
  apply Int.cast_injective (α := k)
  rw [Int.cast_mul, Int.cast_natCast, ← sum_character, sum_eq_sum_cyclic_moebius, Int.cast_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have he := sum_character_map x (H.subtype.comp C.subtype)
    (H.subtype_injective.comp C.subtype_injective) D
  simp only [MonoidHom.comp_apply, coe_subtype] at he
  rw [he, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- The subgroup of dimension functions (tom Dieck's Cᵣ(G) for the real field). -/
def dimensions (k : Type*) [Field k] [CharZero k] (G : Type*) [Group G] [Fintype G] :
    Submodule ℤ (Subgroup G → ℤ) := LinearMap.range (dim k G)

theorem evaluate_cyclic_injective :
    Function.Injective (evaluate (dimensions k G) (cyclicClasses G)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  obtain ⟨x, hx⟩ := f.property
  have hz (K : Subgroup G) (hc : IsCyclic K) : dim k G x K = 0 := by
    let o : cyclicClasses G := ⟨OrbitType.mk K, (mem_cyclicClasses K).mpr hc⟩
    rw [dim_conjugate x (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out o.val).symm), hx]
    exact congrFun hf o
  refine Subtype.ext (funext fun H => ?_)
  change f.val H = 0
  rw [← hx]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  rw [mul_zero, dim_moebius]
  refine Finset.sum_eq_zero fun C hC => Finset.sum_eq_zero fun D _ => ?_
  have : IsCyclic C := (Finset.mem_filter.mp hC).2
  let φ := H.subtype.comp C.subtype
  have hcyc : IsCyclic (D.map φ) :=
    isCyclic_of_surjective _ (φ.subgroupMap_surjective D)
  rw [hz _ hcyc, mul_zero]


/-- The Möbius formula with the ambient group in the outer sum. -/
theorem dim_moebius_top (x : repRing k G) :
    (Nat.card G : ℤ) * dim k G x ⊤ =
      ∑ C ∈ Finset.univ.filter (fun C : Subgroup G => IsCyclic C),
        ∑ D : Subgroup C, moebius D.index * (Nat.card D : ℤ) * dim k G x (D.map C.subtype) := by
  apply Int.cast_injective (α := k)
  rw [Int.cast_mul, Int.cast_natCast, ← Subgroup.card_top (G := G), ← sum_character]
  have ht : ∑ g : (⊤ : Subgroup G), repRingCharacter k G x g = ∑ g, repRingCharacter k G x g :=
    Fintype.sum_equiv topEquiv.toEquiv _ _ (fun _ => rfl)
  rw [ht, sum_eq_sum_cyclic_moebius, Int.cast_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have he := sum_character_map x C.subtype C.subtype_injective D
  simp only [coe_subtype] at he
  rw [he, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- The integral mark congruences supply a virtual permutation character concentrated
on the generators of one conjugacy class of cyclic subgroups. -/
theorem exists_supported_character (k : Type*) [Field k] [CharZero k] (o : OrbitType G) :
    ∃ x : repRing k G, ∀ g : G, repRingCharacter k G x g =
      if OrbitType.mk (zpowers g) = o then (Nat.card G : k) else 0 := by
  obtain ⟨a, ha⟩ := BurnsideRing.card_smul_mem_range_ghostHom
    (fun i : OrbitType G => if i = o then (1 : ℤ) else 0)
  refine ⟨BurnsideRing.linearization k G a, fun g => ?_⟩
  rw [BurnsideRing.character_linearization, ← BurnsideRing.ghostHom_apply_mk, ha]
  simp

private theorem exists_dimension_column (k : Type*) [Field k] [CharZero k]
    (i : cyclicClasses G) : ∃ v : dimensions k G, v.val i.val.out ≠ 0 ∧
      ∀ j : cyclicClasses G, v.val j.val.out ≠ 0 → i.val ≤ j.val := by
  obtain ⟨x, hx⟩ := exists_supported_character k i.val
  refine ⟨⟨dim k G x, x, rfl⟩, ?_, ?_⟩
  · change dim k G x i.val.out ≠ 0
    intro hz
    have hs := sum_character x i.val.out
    simp only [hx, hz, Int.cast_zero, mul_zero] at hs
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
    obtain ⟨g, hg⟩ := i.val.out.isCyclic_iff_exists_zpowers_eq.mp i.property
    have hm : g ∈ i.val.out := hg ▸ mem_zpowers g
    have hmem : (Finset.univ.filter (fun y : i.val.out =>
        OrbitType.mk (zpowers (y : G)) = i.val)).Nonempty :=
      ⟨⟨g, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change OrbitType.mk (zpowers g) = _
        rw [hg, OrbitType.mk_out]⟩⟩
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hmem.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hs
  · intro j h
    by_contra hn
    change dim k G x j.val.out ≠ 0 at h
    apply h
    apply Int.cast_injective (α := k)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := j.val.out)).ne')
    rw [← sum_character, Int.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [hx, ite_eq_right]
    intro he
    apply hn
    calc
      i.val = OrbitType.mk (zpowers (g : G)) := he.symm
      _ ≤ OrbitType.mk j.val.out := OrbitType.mk_le_mk_iff.mpr
        ⟨1, by rw [map_one, one_smul]; exact zpowers_le.mpr g.property⟩
      _ = j.val := OrbitType.mk_out _

/-- The rank of the dimension group is the number of cyclic conjugacy classes (III(5.10)).
The proof works over any field of characteristic zero. -/
theorem rank_dimensions (k : Type*) [Field k] [CharZero k] :
    Module.finrank ℤ (dimensions k G) = Nat.card (cyclicClasses G) := by
  apply le_antisymm
  · have h := LinearMap.finrank_le_finrank_of_injective
      (evaluate_cyclic_injective (k := k) (G := G))
    rwa [Module.finrank_pi, ← Nat.card_eq_fintype_card] at h
  · choose v hd hs using fun i : cyclicClasses G => exists_dimension_column k i
    exact card_le_rank_of_triangular _ _ v hd hs

end TopComb.BorelSmith
