module

public import TopComb.Cech.TorusDensity
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Isotropy groups of circle actions with finitely many orbit types

Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma III.10.4 (p. 161): "`T`
contains a cyclic subgroup `H` containing all isotropy groups other than `T` itself", for an action
of the circle group `T` with finitely many orbit types.

* `TopComb.Cech.exists_pow_eq_one_of_isClosed_circle`: a closed subgroup of the circle other than
  the circle has bounded exponent.
* `TopComb.Cech.circleRoots N`: the subgroup of `N`-th roots of unity of the circle, finite
  (`TopComb.Cech.finite_circleRoots`) and cyclic (`TopComb.Cech.isCyclic_circleRoots`).
* `TopComb.Cech.exists_stabilizer_le_circleRoots`: for a continuous action of the circle on a
  Hausdorff space with finitely many isotropy groups, there is `N > 0` with every isotropy group
  other than the circle contained in `circleRoots N`.
-/

@[expose] public section

noncomputable section

open Set MulAction Real

namespace TopComb.Cech

/-- **Closed subgroups of the circle** other than the circle have bounded exponent: there is
`m > 0` with `z ^ m = 1` for every `z ∈ S`. -/
theorem exists_pow_eq_one_of_isClosed_circle {S : Subgroup Circle}
    (hS : IsClosed (S : Set Circle)) (hne : S ≠ ⊤) : ∃ m : ℕ, 0 < m ∧ ∀ z ∈ S, z ^ m = 1 := by
  let P : AddSubgroup ℝ :=
    { carrier := Circle.exp ⁻¹' S
      zero_mem' := by
        show Circle.exp 0 ∈ S
        rw [Circle.exp_zero]
        exact S.one_mem
      add_mem' := fun {a b} ha hb => by
        show Circle.exp (a + b) ∈ S
        rw [Circle.exp_add]
        exact S.mul_mem ha hb
      neg_mem' := fun {a} ha => by
        show Circle.exp (-a) ∈ S
        rw [Circle.exp_neg]
        exact S.inv_mem ha }
  have hPc : IsClosed (P : Set ℝ) := hS.preimage Circle.exp.continuous
  have h2π : 2 * π ∈ P := by
    show Circle.exp (2 * π) ∈ S
    rw [Circle.exp_two_pi]
    exact S.one_mem
  rcases P.dense_or_isCyclic with hd | hc
  · refine absurd (eq_top_iff.2 fun z _ => ?_) hne
    obtain ⟨r, rfl⟩ := Circle.exp_surjective z
    have hr : r ∈ (P : Set ℝ) := by
      rw [← hPc.closure_eq, hd.closure_eq]
      exact mem_univ r
    exact hr
  · obtain ⟨g, hg⟩ := hc.exists_generator
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨2 * π, h2π⟩)
    have hm' : m • (g : ℝ) = 2 * π := congrArg Subtype.val hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hm'
      exact Real.pi_pos.ne' (by linarith)
    have hpow : ∀ z ∈ S, z ^ m = 1 := fun z hz => by
      obtain ⟨r, rfl⟩ := Circle.exp_surjective z
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨r, hz⟩)
      have hk' : k • (g : ℝ) = r := congrArg Subtype.val hk
      rw [← Circle.exp_zsmul, ← hk', smul_smul, mul_comm, ← smul_smul, hm', Circle.exp_zsmul,
        Circle.exp_two_pi, one_zpow]
    refine ⟨m.natAbs, Int.natAbs_pos.2 hm0, fun z hz => ?_⟩
    rcases Int.natAbs_eq m with h | h
    · rw [← zpow_natCast, ← h]
      exact hpow z hz
    · have := hpow z hz
      rw [h, zpow_neg, inv_eq_one, zpow_natCast] at this
      exact this

/-- **The `N`-th roots of unity of the circle.** -/
def circleRoots (N : ℕ) : Subgroup Circle :=
  (powMonoidHom N : Circle →* Circle).ker

theorem mem_circleRoots {N : ℕ} {z : Circle} : z ∈ circleRoots N ↔ z ^ N = 1 :=
  Iff.rfl

theorem finite_circleRoots {N : ℕ} (hN : 0 < N) : Finite (circleRoots N) := by
  have hsub : ((↑) : Circle → ℂ) '' (circleRoots N : Set Circle) ⊆
      ((Polynomial.nthRoots N (1 : ℂ)).toFinset : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]
    exact congrArg ((↑) : Circle → ℂ) (mem_circleRoots.1 hz)
  exact Set.finite_coe_iff.2 (((Finset.finite_toSet _).subset hsub).of_finite_image
    Circle.coe_injective.injOn)

/-- The `N`-th roots of unity of the circle form a cyclic group. -/
theorem isCyclic_circleRoots {N : ℕ} (hN : 0 < N) : IsCyclic (circleRoots N) := by
  have := finite_circleRoots hN
  exact isCyclic_of_injective_ringHom (Circle.coeHom.comp (circleRoots N).subtype)
    (Circle.coe_injective.comp Subtype.val_injective)

/-- **A cyclic subgroup containing the isotropy groups** (Bredon, p. 161): for a continuous action
of the circle on a Hausdorff space with finitely many isotropy groups (finitely many orbit types,
the circle being commutative), there is `N > 0` such that every isotropy group other than the
circle lies in the cyclic group `circleRoots N`. -/
theorem exists_stabilizer_le_circleRoots {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hfin : (range fun x : X => stabilizer Circle x).Finite) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ circleRoots N := by
  classical
  let m : Subgroup Circle → ℕ := fun S =>
    if h : IsClosed (S : Set Circle) ∧ S ≠ ⊤ then
      (exists_pow_eq_one_of_isClosed_circle h.1 h.2).choose
    else 1
  have hm : ∀ S, 0 < m S := fun S => by
    simp only [m]
    split_ifs with h
    · exact (exists_pow_eq_one_of_isClosed_circle h.1 h.2).choose_spec.1
    · exact one_pos
  refine ⟨∏ S ∈ hfin.toFinset, m S, Finset.prod_pos fun S _ => hm S, fun x hx z hz => ?_⟩
  have hc : IsClosed (stabilizer Circle x : Set Circle) := isClosed_stabilizer x
  have hmx : m (stabilizer Circle x) =
      (exists_pow_eq_one_of_isClosed_circle hc hx).choose :=
    dite_eq_left_of_eq_true (eq_true ⟨hc, hx⟩)
  have hz' : z ^ m (stabilizer Circle x) = 1 := by
    rw [hmx]
    exact (exists_pow_eq_one_of_isClosed_circle hc hx).choose_spec.2 z hz
  obtain ⟨c, hc'⟩ := Finset.dvd_prod_of_mem m (hfin.mem_toFinset.2 ⟨x, rfl⟩)
  rw [mem_circleRoots, hc', pow_mul, hz', one_pow]

end TopComb.Cech
