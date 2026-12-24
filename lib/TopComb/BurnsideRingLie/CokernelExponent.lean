module

public import TopComb.BurnsideRingLie.GhostBasis
import TopComb.LieGroups.BoundedWeylGroups.WeylGroupComponents

/-!
# The exponent of the cokernel of `A(G) → C(G)` for a compact Lie group

Let `G` be a compact Lie group. The orders `|NH/H|` of the finite groups `NH/H`, for closed
subgroups `H` of `G`, are bounded, so they have a least common multiple `n ≠ 0` (`weylExponent`). By
the bases `[G/H]` of `A(G)` and `|NH/H|⁻¹ φ(G/H)` of `C(G)`, an integer `k` satisfies
`k C(G) ⊆ φ(A(G))` if and only if `n` divides `k` (`forall_smul_mem_range_ghost_iff`). Compare
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(6.15) and p. 255.
-/

@[expose] public section

noncomputable section

open TopologicalSpace

namespace TopComb.LieBurnsideRing

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The set of the orders `|NH/H|` for the classes `(H)` with finite `NH/H`. -/
def weylOrders : Set ℕ :=
  Set.range fun c : finiteWeylClasses G => Nat.card (NormalizerQuotient c.1.rep.toSubgroup)

/-- The orders of the finite groups `NH/H` form a finite set. -/
theorem finite_weylOrders : (weylOrders G).Finite := by
  obtain ⟨b, hb⟩ := exists_forall_relIndex_normalizer_le_of_isClosed hG.out
  refine (Set.finite_Iic b).subset ?_
  rintro _ ⟨c, rfl⟩
  by_cases h : Subgroup.relIndex c.1.rep.toSubgroup
      (Subgroup.normalizer (c.1.rep.toSubgroup : Set G)) = 0
  · exact (show Nat.card (NormalizerQuotient c.1.rep.toSubgroup) = 0 from h).trans_le b.zero_le
  · exact hb _ c.1.rep.isClosed_toSubgroup h

/-- The least common multiple `n` of the orders of the finite groups `NH/H`. -/
def weylExponent : ℕ := (finite_weylOrders G).toFinset.lcm id

variable {G}

/-- The defining property of the least common multiple. -/
theorem weylExponent_dvd_iff {m : ℕ} : weylExponent G ∣ m ↔
    ∀ c : finiteWeylClasses G, Nat.card (NormalizerQuotient c.1.rep.toSubgroup) ∣ m := by
  rw [weylExponent, Finset.lcm_dvd_iff]
  simp [weylOrders]

variable (G) in
/-- The least common multiple of the orders `|NH/H|` is positive. -/
theorem weylExponent_ne_zero : weylExponent G ≠ 0 := by
  rw [weylExponent, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨_, hx, h0⟩
  obtain ⟨c, rfl⟩ := (Set.Finite.mem_toFinset _).1 hx
  have := finite_normalizerQuotient_rep c
  exact Nat.card_pos.ne' h0

variable [T2Space G]

/-- The orders of `NH/H` for conjugate subgroups agree. -/
theorem card_normalizerQuotient_rep (H : SubgroupSpace G)
    (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G) :
    Nat.card (NormalizerQuotient (SubgroupClassSpace.mk H).rep.toSubgroup) =
      Nat.card (NormalizerQuotient H.toSubgroup) := by
  have := mk_mem_finiteWeylClasses_iff.1 hH
  have := finite_normalizerQuotient_rep ⟨_, hH⟩
  obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (SubgroupClassSpace.mk H).mk_rep
  have h1 : mark (SubgroupClassSpace.mk H).rep (orbit (SubgroupClassSpace.mk H).rep) =
      mark H (orbit H) := by
    rw [← hg, orbit_smul]
    exact congrArg (orbit H).1 (SubgroupClassSpace.mk_eq_mk_iff.2 ⟨g, rfl⟩)
  rw [mark_orbit, mark_orbit, fixedEulerChar_quotient_self hG.out,
    fixedEulerChar_quotient_self hG.out] at h1
  exact_mod_cast h1

/-- The number `weylExponent G` is the least common multiple of the orders of the finite groups
`NH/H`, for all closed subgroups `H`. -/
theorem weylExponent_dvd_iff_subgroup {m : ℕ} : weylExponent G ∣ m ↔
    ∀ H : SubgroupSpace G, Finite (NormalizerQuotient H.toSubgroup) →
      Nat.card (NormalizerQuotient H.toSubgroup) ∣ m := by
  rw [weylExponent_dvd_iff]
  refine ⟨fun h H hH => ?_, fun h c => h _ (finite_normalizerQuotient_rep c)⟩
  have hc : SubgroupClassSpace.mk H ∈ finiteWeylClasses G := mk_mem_finiteWeylClasses_iff.2 hH
  exact card_normalizerQuotient_rep H hc ▸ h ⟨_, hc⟩

/-- The coefficients of `φ(x)` in the basis of `C(G)` are the multiples by `|NH/H|` of the
coefficients of `x` in the basis of `A(G)`. -/
theorem ghostBasis_repr_ghost (x : LieBurnsideRing G) (c : finiteWeylClasses G) :
    (ghostBasis G).repr (ghost G x) c =
      Nat.card (NormalizerQuotient c.1.rep.toSubgroup) * (basis G).repr x c := by
  classical
  have h : (Finsupp.lapply c ∘ₗ (ghostBasis G).repr.toLinearMap) ∘ₗ
      (ghost G).toAddMonoidHom.toIntLinearMap =
        (Nat.card (NormalizerQuotient c.1.rep.toSubgroup) : ℤ) •
          (Finsupp.lapply c ∘ₗ (basis G).repr.toLinearMap) := by
    refine (basis G).ext fun d => ?_
    change (ghostBasis G).repr (ghost G (basis G d)) c =
      (Nat.card (NormalizerQuotient c.1.rep.toSubgroup) : ℤ) • (basis G).repr (basis G d) c
    rw [Module.Basis.repr_self, basis_apply, ← card_smul_ghostVector, ← ghostBasis_apply,
      map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply]
    by_cases h : d = c
    · rw [h]
    · rw [Finsupp.single_eq_of_ne' h, smul_zero, smul_zero]
  exact LinearMap.congr_fun h x

/-- **The exponent of the cokernel** of `φ : A(G) → C(G)`: an integer `k` satisfies
`k C(G) ⊆ φ(A(G))` if and only if `k` is a multiple of the least common multiple of the orders of
the finite groups `NH/H`. -/
theorem forall_smul_mem_range_ghost_iff (k : ℤ) :
    (∀ z, k • z ∈ (ghost G).range) ↔ (weylExponent G : ℤ) ∣ k := by
  rw [Int.natCast_dvd, weylExponent_dvd_iff]
  constructor
  · intro h c
    obtain ⟨x, hx⟩ := h (ghostBasis G c)
    have h1 := ghostBasis_repr_ghost x c
    rw [hx, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h1
    exact Int.natCast_dvd.1 ⟨_, h1⟩
  · intro h z
    induction (ghostBasis G).mem_span z using Submodule.span_induction with
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul a z _ hz => rw [smul_comm]; exact zsmul_mem hz a
    | mem z hz =>
      obtain ⟨c, rfl⟩ := hz
      obtain ⟨a, ha⟩ := Int.natCast_dvd.2 (h c)
      refine ⟨a • orbit c.1.rep, ?_⟩
      rw [map_zsmul, ← card_smul_ghostVector, ghostBasis_apply, ha, mul_comm, mul_smul]

end TopComb.LieBurnsideRing
