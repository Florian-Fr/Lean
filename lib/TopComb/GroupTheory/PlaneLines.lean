module

public import TopComb.GroupTheory.RealDimensions

/-!
# Line orbits in a normal elementary abelian plane

A dimension table on the lines of a normal plane is constant on every G-orbit.
The contribution of one orbit is the index of the normalizer times the value on
one line. When this accounts for the full sum, all other contributions vanish.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Subgroup TauCeti
open scoped Pointwise Classical

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {N : Subgroup G}

/-- Lines of a plane N, viewed as subgroups of the ambient group G. -/
abbrev PlaneLine (N : Subgroup G) (p : ℕ) :=
  {L : Subgroup G // L ≤ N ∧ Nat.card L = p}

/-- Change coordinates from the standard elementary abelian group. -/
def planeLines (e : N ≃* Plane p) : Line p ≃ PlaneLine N p := by
  let π := e.toMonoidHom
  have hi : Function.Injective π := e.injective
  have hs : Function.Surjective π := e.surjective
  let φ (L : Line p) : PlaneLine N p :=
    ⟨pre π L.val, map_subtype_le _, by
      unfold pre
      rw [card_map_of_injective N.subtype_injective, ← card_map_of_injective hi,
        map_comap_eq_self_of_surjective hs, L.property]⟩
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro L M h
    exact Subtype.ext (comap_injective hs (map_subtype_inj.mp (congrArg Subtype.val h)))
  · intro L
    have he := map_subgroupOf_eq_of_le L.property.1
    have hl : Nat.card ((L.val.subgroupOf N).map π) = p := by
      rw [card_map_of_injective hi, ← card_map_of_injective N.subtype_injective,
        he, L.property.2]
    refine ⟨⟨_, hl⟩, Subtype.ext ?_⟩
    change (((L.val.subgroupOf N).map π).comap π).map N.subtype = _
    rw [comap_map_eq_self (by rw [π.ker_eq_bot hi]; exact bot_le), he]

theorem plane_pre_bot (e : N ≃* Plane p) : pre e.toMonoidHom ⊥ = (⊥ : Subgroup G) := by
  change e.toMonoidHom.ker.map N.subtype = ⊥
  rw [e.toMonoidHom.ker_eq_bot e.injective, Subgroup.map_bot]

variable [Fintype G]

/-- The plane relation in the ambient subgroup lattice, indexed by actual lines. -/
theorem plane_relation_lines {f : Subgroup G → ℤ} (h : PlaneRelation f) (e : N ≃* Plane p) :
    f ⊥ + p * f N = ∑ L : PlaneLine N p, f L.val := by
  have he := h N p e.toMonoidHom e.surjective
  rw [plane_pre_bot] at he
  exact he.trans (Fintype.sum_equiv (planeLines e) _ _ fun _ => rfl)

variable [N.Normal]

/-- The orbit of L parametrized by the left cosets of its normalizer. -/
def lineOrbit (L : PlaneLine N p) (x : G ⧸ normalizer (L.val : Set G)) :
    PlaneLine N p :=
  ⟨MulAut.conj x.out • L.val, by
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      exact Normal.conj_mem a (L.property.1 ha) x.out
    · exact (Nat.card_congr (equivSMul (MulAut.conj x.out) L.val).toEquiv).symm.trans L.property.2⟩

omit [Fact p.Prime] [Fintype G] in
theorem lineOrbit_injective (L : PlaneLine N p) : Function.Injective (lineOrbit L) := by
  intro a b h
  have he : MulAut.conj a.out • L.val = MulAut.conj b.out • L.val := congrArg Subtype.val h
  have hq : (a.out : G ⧸ normalizer (L.val : Set G)) = b.out := by
    apply QuotientGroup.eq.mpr
    apply mem_normalizer_iff_map_conj_eq.mpr
    change MulAut.conj (a.out⁻¹ * b.out) • L.val = _
    rw [map_mul, map_inv, mul_smul, ← he, inv_smul_smul]
  exact (Quotient.out_eq a).symm.trans (hq.trans (Quotient.out_eq b))

omit [Fact p.Prime] in
/-- The index bound on one orbit, with equality forcing vanishing off that orbit. -/
theorem line_orbit_bound (L : PlaneLine N p) (f : Subgroup G → ℤ)
    (hc : ∀ ⦃A B : Subgroup G⦄, A.IsConjugate B → f A = f B)
    (hn : ∀ A, 0 ≤ f A) :
    (normalizer (L.val : Set G)).index * f L.val ≤ ∑ M : PlaneLine N p, f M.val ∧
    ((normalizer (L.val : Set G)).index * f L.val = ∑ M : PlaneLine N p, f M.val →
      ∀ M : PlaneLine N p, ¬ L.val.IsConjugate M.val → f M.val = 0) := by
  let s := Finset.univ.image (lineOrbit L)
  have he : (normalizer (L.val : Set G)).index * f L.val = ∑ M ∈ s, f M.val := by
    unfold s
    rw [Finset.sum_image (lineOrbit_injective L).injOn]
    have h (x : G ⧸ normalizer (L.val : Set G)) :
        f (lineOrbit L x).val = f L.val := (hc ⟨x.out, rfl⟩).symm
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, index_eq_card, Nat.card_eq_fintype_card, nsmul_eq_mul]
  rw [he]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hn _
  intro hs M hm
  have hM : M ∉ s := by
    intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact hm ⟨x.out, rfl⟩
  have hl : ∑ J ∈ insert M s, f J.val ≤ ∑ J : PlaneLine N p, f J.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hn _
  rw [Finset.sum_insert hM, hs] at hl
  exact le_antisymm (by simpa using hl) (hn _)

end TopComb.BorelSmith
