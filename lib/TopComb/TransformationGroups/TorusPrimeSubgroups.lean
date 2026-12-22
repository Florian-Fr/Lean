module

public import TopComb.Cech.TorusDensity
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Large prime order subgroups of a torus acting freely off the fixed set

Simultaneously approximate every angular coordinate by a multiple of the same
reciprocal prime. This gives prime-order elements outside any finite collection
of proper closed subgroups. For a torus action the resulting cyclic group acts
freely away from the fixed set, as needed in Kushkuley and Balanov, Corollary 2.3.
-/

@[expose] public section

open Set Filter Topology MulAction

namespace TopComb

private theorem tendsto_int_floor_mul_div (a : ℝ) :
    Tendsto (fun x : ℝ => (⌊a * x⌋ : ℝ) / x) atTop (𝓝 a) := by
  have hl : Tendsto (fun x : ℝ => a - x⁻¹) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.lt_floor_add_one (a * x)]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_le_iff₀ hx).mpr (Int.floor_le _)

/-- The union of torus grids of prime order greater than any given bound is dense. -/
theorem dense_torus_large_prime_grid (k b : ℕ) :
    Dense {g : Fin k → Circle | ∃ p : ℕ, p.Prime ∧ b < p ∧ g ^ p = 1} := by
  choose p hp hp' using fun n : ℕ => Nat.exists_infinite_primes (b + 1 + n)
  have hpt : Tendsto (fun n => (p n : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono ?_ tendsto_id)
    intro i
    exact (Nat.le_add_left _ _).trans (hp i)
  intro z
  choose t ht using fun i => Circle.exp_surjective (z i)
  let a (i : Fin k) := t i / (2 * Real.pi)
  let J (n : ℕ) (i : Fin k) := ⌊a i * p n⌋
  let w (n : ℕ) (i : Fin k) := Circle.exp (2 * Real.pi * ((J n i : ℝ) / p n))
  have hw : Tendsto w atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : z i = Circle.exp (2 * Real.pi * a i) := by
      rw [← ht i, show 2 * Real.pi * a i = t i by unfold a; field_simp]
    rw [he]
    exact Circle.exp.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((tendsto_int_floor_mul_div (a i)).comp hpt))
  refine mem_closure_of_tendsto hw (Eventually.of_forall fun n => ?_)
  refine ⟨p n, hp' n, by have := hp n; omega, funext fun i => ?_⟩
  have hn : (p n : ℝ) ≠ 0 := by exact_mod_cast (hp' n).ne_zero
  rw [Pi.pow_apply, Pi.one_apply]
  unfold w
  rw [← Circle.exp_natCast_mul,
    show (p n : ℝ) * (2 * Real.pi * ((J n i : ℝ) / p n)) = 2 * Real.pi * J n i by field_simp]
  exact Circle.exp_two_pi_mul_int _

/-- On a set with only finitely many stabilizers, all proper, a torus of positive
rank admits a cyclic subgroup of arbitrarily large prime order acting freely there. -/
theorem exists_prime_subgroup_free_on {k : ℕ} (hk : 0 < k)
    {X : Type*} [TopologicalSpace X] [T1Space X]
    [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
    {A : Set X} (hfin : (stabilizer (Fin k → Circle) '' A).Finite)
    (hproper : ∀ x ∈ A, x ∉ fixedPoints (Fin k → Circle) X) (b : ℕ) :
    ∃ H : Subgroup (Fin k → Circle), (Nat.card H).Prime ∧ b < Nat.card H ∧
      ∀ x ∈ A, ∀ g : H, g • x = x → g = 1 := by
  let T := Fin k → Circle
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let K : Set (Subgroup T) := insert ⊥ (stabilizer T '' A)
  have hcl (H : Subgroup T) (hH : H ∈ K) : IsClosed (H : Set T) := by
    rcases hH with rfl | ⟨x, _, rfl⟩
    · exact isClosed_singleton
    · exact Cech.isClosed_stabilizer x
  have hne (H : Subgroup T) (hH : H ∈ K) : H ≠ ⊤ := by
    rcases hH with rfl | ⟨x, hx, rfl⟩
    · intro h
      have hm : (fun _ : Fin k => Circle.exp Real.pi) ∈ (⊥ : Subgroup T) := by
        rw [h]
        exact Subgroup.mem_top _
      exact Circle.exp_pi_ne_one (congrFun (Subgroup.mem_bot.mp hm) ⟨0, hk⟩)
    · exact fun he => hproper x hx (fun g => mem_stabilizer_iff.mp (he.symm ▸ Subgroup.mem_top g))
  obtain ⟨g, ⟨p, hp, hbp, hg⟩, havoid⟩ := Cech.exists_mem_forall_notMem_of_dense
    (dense_torus_large_prime_grid k b) (hfin.insert ⊥) hcl hne
  have hg' : g ≠ 1 := fun he => havoid ⊥ (mem_insert _ _) (Subgroup.mem_bot.mpr he)
  let H := Subgroup.zpowers g
  have hcard : Nat.card H = p := by
    rw [Nat.card_zpowers]
    exact ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hg)).resolve_left
      (mt orderOf_eq_one_iff.mp hg')
  refine ⟨H, hcard.symm ▸ hp, hcard.symm ▸ hbp, ?_⟩
  intro x hx h hh
  by_contra hne'
  have : Fact p.Prime := ⟨hp⟩
  have hle : Subgroup.zpowers h ≤ stabilizer H x := Subgroup.zpowers_le.mpr hh
  have hmem : (⟨g, Subgroup.mem_zpowers _⟩ : H) ∈ stabilizer H x :=
    hle (mem_zpowers_of_prime_card hcard hne')
  exact havoid (stabilizer T x) (mem_insert_of_mem _ (mem_image_of_mem _ hx)) hmem

end TopComb
