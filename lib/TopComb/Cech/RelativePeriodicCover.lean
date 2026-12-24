module

public import TopComb.Cech.PeriodicHomeomorphism

/-! # The relative Newman obstruction for one prime-period transformation -/

@[expose] public section

open Set MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

/-- If a relative cover detects the top class and this class vanishes on
proper closed subspaces, some orbit of any prime-period symmetry of the pair
escapes each member of the cover. -/
theorem prime_periodic_orbit_escapes {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {A : Set X} {p : ℕ} [Fact p.Prime] (M : ModuleCat.{u} (ZMod p))
    (hX : Finitistic X) (hAc : IsClosed A) {n : ℕ}
    (hvan : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i))
    (htop : Nonempty (cohomology PUnit.{1} X A M n ≃ₗ[ZMod p] ZMod p))
    (hres : ∀ C : Set X, IsClosed C → C ≠ univ →
      cohomologyMap (G := PUnit.{1}) .rel M n
        (continuous_subtype_val : Continuous (Subtype.val : C → X)) (fun _ _ => rfl)
        (subset_rfl : (Subtype.val ⁻¹' A : Set C) ⊆ _) = 0)
    (𝒰 : Covering X) (h𝒰 : Function.Surjective (toCohomology .rel A M n 𝒰).hom)
    (f : X ≃ₜ X) (hf : orderOf f = p) (hA : MapsTo f A A) :
    ∃ x : X, ∀ U ∈ 𝒰.sets, ∃ j : ℕ, (f ^ j) x ∉ U := by
  have hc : Nat.card (Subgroup.zpowers f) = p := (Nat.card_zpowers f).trans hf
  have ho : IsOfFinOrder f := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf f, by rw [hf]; exact (Fact.out : p.Prime).pos, pow_orderOf_eq_one f⟩
  have hpow (g : Subgroup.zpowers f) : ∃ j : ℕ, f ^ j = g.val :=
    (Submonoid.mem_powers_iff _ _).mp (ho.mem_powers_iff_mem_zpowers.mpr g.property)
  have hmap (j : ℕ) : MapsTo (f ^ j) A A := by
    induction j with
    | zero => rw [pow_zero]; exact mapsTo_id _
    | succ j hj => rw [pow_succ']; exact hA.comp hj
  have : FaithfulSMul (Subgroup.zpowers f) X :=
    ⟨fun h => Subtype.ext (Homeomorph.ext h)⟩
  by_contra! hs
  apply false_of_forall_orbit_subset M hX hAc hvan htop hres 𝒰 h𝒰 hc
  · rintro g _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := hpow g
    change g.val x ∈ A
    rw [← hj]
    exact hmap j hx
  · intro x
    obtain ⟨U, hu, h⟩ := hs x
    refine ⟨U, hu, ?_⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨j, hj⟩ := hpow g
    change g.val x ∈ U
    rw [← hj]
    exact h j

end TopComb.Cech
