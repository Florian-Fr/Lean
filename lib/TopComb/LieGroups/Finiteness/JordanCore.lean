module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Jordan's theorem on finite subgroups: the commutator argument

Let `ρ : G → R` be a multiplicative map to a normed ring with `‖ρ g‖ ≤ 1` for all `g`, for example a
unitary representation. The commutator of two elements near the identity is nearer to the identity
(`norm_map_commutator_sub_one_le`), and an element all of whose powers are near the identity acts as
the identity (`eq_one_of_forall_norm_pow_sub_one_le`). Hence the elements near the identity of a
*finite* subgroup `H` commute with each other (`commute_of_mem_finite_of_near_one`), and they
generate a normal abelian subgroup of `H` whose index is bounded by a covering number of the unit
ball of `R` (`exists_forall_isJordanFamily`).

The argument is used with a normal subgroup `N` of finite index and a representation that need not
be faithful; it is only required that two elements of `N` near the identity commute if their images
under `ρ` commute. For faithful unitary representations this holds with `N = G`, and gives Jordan's
theorem for the unitary groups (`exists_forall_isJordanFamily_of_injective`,
`exists_isJordanFamily_unitary`). For the adjoint representation of a compact Lie group and `N` the
identity component see `TopComb.LieGroups.Finiteness.Jordan`.

References: C. Jordan (1878); J. A. Wolf, *Spaces of Constant Curvature* (1967), pp. 100–103;
T. tom Dieck, *Transformation Groups* (1987), IV(6.4).
-/

@[expose] public section

open Filter Topology
open scoped commutatorElement

namespace TopComb

/-- **Jordan families.** A map `A` from subgroups to subgroups of `G` is a Jordan family with bound
`j` if it is monotone and compatible with conjugation, and if for every finite subgroup `H` the
group `A H` is an abelian normal subgroup of `H` of index less than `j`. -/
structure IsJordanFamily {G : Type*} [Group G] (A : Subgroup G → Subgroup G) (j : ℕ) : Prop where
  /-- If `H ≤ K`, then `A H ≤ A K`. -/
  mono : Monotone A
  /-- `A (x H x⁻¹) = x (A H) x⁻¹`. -/
  map_conj : ∀ (x : G) (H : Subgroup G),
    A (H.map (MulAut.conj x).toMonoidHom) = (A H).map (MulAut.conj x).toMonoidHom
  /-- `A H` is contained in `H`. -/
  le : ∀ H, A H ≤ H
  /-- `A H` is normal in `H`. -/
  normal : ∀ H, ((A H).subgroupOf H).Normal
  /-- For finite `H` the group `A H` is abelian. -/
  comm : ∀ H : Subgroup G, Finite H → ∀ a ∈ A H, ∀ b ∈ A H, a * b = b * a
  /-- For finite `H` the index of `A H` in `H` is less than `j`. -/
  relIndex_lt : ∀ H : Subgroup G, Finite H → (A H).relIndex H < j

/-- A Jordan family with bound `j` is one with every larger bound. -/
theorem IsJordanFamily.mono_bound {G : Type*} [Group G] {A : Subgroup G → Subgroup G} {j j' : ℕ}
    (h : IsJordanFamily A j) (hj : j ≤ j') : IsJordanFamily A j' :=
  ⟨h.mono, h.map_conj, h.le, h.normal, h.comm, fun H hH => (h.relIndex_lt H hH).trans_le hj⟩

section Ring

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- **No small cyclic groups in a normed algebra.** If all powers of `a` lie in a ball of radius
`r < 1` about `1`, then `a = 1`. -/
theorem eq_one_of_forall_norm_pow_sub_one_le {a : R} {r : ℝ} (hr : r < 1)
    (h : ∀ n : ℕ, ‖a ^ n - 1‖ ≤ r) : a = 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (h 0)
  have key : ∀ k n : ℕ, ‖a ^ n - 1‖ ≤ ((1 + r) / 2) ^ k := by
    intro k
    induction k with
    | zero => intro n; simpa using (h n).trans hr.le
    | succ k ih =>
      intro n
      have h1 : (2 : ℝ) • (a ^ n - 1) = (a ^ (n + n) - 1) - (a ^ n - 1) * (a ^ n - 1) := by
        rw [pow_add, two_smul]; noncomm_ring
      have h2 : 2 * ‖a ^ n - 1‖ ≤ ((1 + r) / 2) ^ k + r * ((1 + r) / 2) ^ k := by
        calc 2 * ‖a ^ n - 1‖ = ‖(2 : ℝ) • (a ^ n - 1)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ ‖a ^ (n + n) - 1‖ + ‖a ^ n - 1‖ * ‖a ^ n - 1‖ := by
              rw [h1]
              exact (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le _ _)
          _ ≤ _ := add_le_add (ih _) (mul_le_mul (h n) (ih n) (norm_nonneg _) hr0)
      rw [pow_succ]
      linarith
  have h1 : Tendsto (fun k : ℕ => ((1 + r) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have h2 : ‖a ^ 1 - 1‖ ≤ 0 := ge_of_tendsto' h1 fun k => key k 1
  rw [pow_one] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

variable {G : Type*} [Group G]

omit [NormedAlgebra ℝ R] in
/-- **The commutator estimate**: `‖[g, h] - 1‖ ≤ 2 ‖g - 1‖ ‖h - 1‖` for elements of norm at most
`1` with inverses of norm at most `1`. -/
theorem norm_map_commutator_sub_one_le {ρ : G →* R} (hρ : ∀ g, ‖ρ g‖ ≤ 1) (g h : G) :
    ‖ρ ⁅g, h⁆ - 1‖ ≤ 2 * ‖ρ g - 1‖ * ‖ρ h - 1‖ := by
  have h1 : ρ ⁅g, h⁆ - 1 =
      ((ρ g - 1) * (ρ h - 1) - (ρ h - 1) * (ρ g - 1)) * ρ (h * g)⁻¹ := by
    have h2 : (ρ g - 1) * (ρ h - 1) - (ρ h - 1) * (ρ g - 1) = ρ (g * h) - ρ (h * g) := by
      rw [map_mul, map_mul]; noncomm_ring
    rw [h2, sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, commutatorElement_def,
      mul_inv_rev, ← mul_assoc]
  calc ‖ρ ⁅g, h⁆ - 1‖ ≤ ‖(ρ g - 1) * (ρ h - 1) - (ρ h - 1) * (ρ g - 1)‖ * 1 := by
        rw [h1]
        exact (norm_mul_le _ _).trans (by gcongr; exact hρ _)
    _ ≤ ‖ρ g - 1‖ * ‖ρ h - 1‖ + ‖ρ h - 1‖ * ‖ρ g - 1‖ := by
        rw [mul_one]
        exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * ‖ρ g - 1‖ * ‖ρ h - 1‖ := by ring

omit [NormedAlgebra ℝ R] in
/-- Conjugation does not change the distance to the identity. -/
theorem norm_map_conj_sub_one {ρ : G →* R} (hρ : ∀ g, ‖ρ g‖ ≤ 1) (x g : G) :
    ‖ρ (x * g * x⁻¹) - 1‖ = ‖ρ g - 1‖ := by
  have key : ∀ x g : G, ‖ρ (x * g * x⁻¹) - 1‖ ≤ ‖ρ g - 1‖ := fun x g => by
    have h1 : ρ (x * g * x⁻¹) - 1 = ρ x * (ρ g - 1) * ρ x⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    rw [h1]
    calc ‖ρ x * (ρ g - 1) * ρ x⁻¹‖ ≤ ‖ρ x‖ * ‖ρ g - 1‖ * ‖ρ x⁻¹‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * ‖ρ g - 1‖ * 1 := by gcongr <;> exact hρ _
      _ = ‖ρ g - 1‖ := by ring
  refine le_antisymm (key x g) ?_
  have := key x⁻¹ (x * g * x⁻¹)
  rwa [show x⁻¹ * (x * g * x⁻¹) * x⁻¹⁻¹ = g by group] at this

/-- **Commuting with a commutator.** If `g` commutes with `[g, h]` and `h` is near the identity,
then `[g, h]` acts as the identity: its powers are the commutators `[gⁿ, h]`. -/
theorem map_commutator_eq_one_of_commute {ρ : G →* R} (hρ : ∀ g, ‖ρ g‖ ≤ 1) {g h : G}
    (hh : ‖ρ h - 1‖ < 1 / 8) (hc : Commute g ⁅g, h⁆) : ρ ⁅g, h⁆ = 1 := by
  have hpow : ∀ n : ℕ, ⁅g, h⁆ ^ n = ⁅g ^ n, h⁆ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ⁅g ^ (n + 1), h⁆ = g * ⁅g ^ n, h⁆ * g⁻¹ * ⁅g, h⁆ := by
        simp only [commutatorElement_def, pow_succ']
        group
      rw [h1, ← ih, (hc.pow_right n).eq, mul_inv_cancel_right, pow_succ]
  refine eq_one_of_forall_norm_pow_sub_one_le (r := 1 / 2) (by norm_num) fun n => ?_
  rw [← map_pow, hpow]
  have h1 : ‖ρ (g ^ n) - 1‖ ≤ 2 := by
    calc ‖ρ (g ^ n) - 1‖ ≤ ‖ρ (g ^ n)‖ + ‖ρ 1‖ := by rw [map_one]; exact norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hρ _) (hρ _)
      _ = 2 := by norm_num
  refine (norm_map_commutator_sub_one_le hρ _ _).trans ?_
  nlinarith [norm_nonneg (ρ h - 1), norm_nonneg (ρ (g ^ n) - 1)]

/-- **Elements near the identity of a finite group commute.** Let `N` be a subgroup such that
two elements of `N` near the identity commute if their images under `ρ` commute. Then two elements
near the identity of `H ∩ N` commute, for every finite subgroup `H`. -/
theorem commute_of_mem_finite_of_near_one {ρ : G →* R} (hρ : ∀ g, ‖ρ g‖ ≤ 1) {ε : ℝ}
    (hε : ε ≤ 1 / 8) {N : Subgroup G}
    (hN : ∀ g ∈ N, ∀ h ∈ N, ‖ρ g - 1‖ < ε → ‖ρ h - 1‖ < ε → Commute (ρ g) (ρ h) → Commute g h)
    {H : Subgroup G} [Finite H] {g h : G} (hg : g ∈ H) (hh : h ∈ H) (hgN : g ∈ N) (hhN : h ∈ N)
    (hgε : ‖ρ g - 1‖ < ε) (hhε : ‖ρ h - 1‖ < ε) : Commute g h := by
  -- The iterated commutators `c k = [g, [g, …, [g, h]]]`.
  let c : ℕ → G := fun k => (fun x => ⁅g, x⁆)^[k] h
  have hc0 : c 0 = h := rfl
  have hcs : ∀ k, c (k + 1) = ⁅g, c k⁆ := fun k => Function.iterate_succ_apply' _ _ _
  have hcH : ∀ k, c k ∈ H := by
    intro k
    induction k with
    | zero => exact hh
    | succ k ih =>
      rw [hcs, commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem hg ih) (H.inv_mem hg)) (H.inv_mem ih)
  have hcN : ∀ k, c k ∈ N := by
    intro k
    induction k with
    | zero => exact hhN
    | succ k ih =>
      rw [hcs, commutatorElement_def]
      exact N.mul_mem (N.mul_mem (N.mul_mem hgN ih) (N.inv_mem hgN)) (N.inv_mem ih)
  have hstep : ∀ k, ‖ρ (c (k + 1)) - 1‖ ≤ 1 / 4 * ‖ρ (c k) - 1‖ := fun k => by
    rw [hcs]
    refine (norm_map_commutator_sub_one_le hρ _ _).trans ?_
    gcongr
    linarith
  have hle : ∀ i k, ‖ρ (c (i + k)) - 1‖ ≤ (1 / 4) ^ k * ‖ρ (c i) - 1‖ := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      refine (hstep _).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hcε : ∀ k, ‖ρ (c k) - 1‖ < ε := fun k => by
    have h1 := hle 0 k
    rw [zero_add, hc0] at h1
    have h2 : ((1 : ℝ) / 4) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg (ρ h - 1)]
  -- Since `H` is finite, two of them agree, so one of them acts as the identity.
  obtain ⟨i, hi⟩ : ∃ i, ρ (c i) = 1 := by
    obtain ⟨i, j, hij, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (⟨c k, hcH k⟩ : H))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    have h1 : c i = c j := congrArg Subtype.val heq
    have h2 := hle i (j - i)
    rw [Nat.add_sub_cancel' hlt.le, ← h1] at h2
    have h3 : ((1 : ℝ) / 4) ^ (j - i) ≤ 1 / 4 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    refine ⟨i, sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
    nlinarith [norm_nonneg (ρ (c i) - 1)]
  -- An iterated commutator that acts as the identity commutes with `g`.
  have hcomm : ∀ k, ρ (c k) = 1 → c (k + 1) = 1 := fun k hk => by
    rw [hcs, commutatorElement_eq_one_iff_commute]
    exact hN g hgN _ (hcN k) hgε (hcε k) (by rw [hk]; exact Commute.one_right _)
  -- Descend to the first commutator.
  have hdesc : ∀ k, c (k + 1) = 1 → c 1 = 1 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      refine ih ?_
      rw [hcs, commutatorElement_eq_one_iff_commute] at hk
      have h1 : ρ (c (k + 1)) = 1 := by
        rw [hcs] at hk ⊢
        exact map_commutator_eq_one_of_commute hρ ((hcε k).trans_le hε) hk
      rw [hcs, commutatorElement_eq_one_iff_commute]
      refine hN g hgN _ (hcN k) hgε (hcε k) ?_
      rw [hcs, commutatorElement_def] at h1
      change ρ g * ρ (c k) = ρ (c k) * ρ g
      rw [← map_mul, ← map_mul]
      calc ρ (g * c k) = ρ (g * c k * g⁻¹ * (c k)⁻¹ * (c k * g)) := by congr 1; group
        _ = ρ (c k * g) := by rw [map_mul, h1, one_mul]
  have := hdesc i (hcomm i hi)
  rwa [hcs, hc0, commutatorElement_eq_one_iff_commute] at this

end Ring

/-! ### The subgroup generated by the elements near the identity -/

section NearIdentity

variable {G : Type*} [Group G] {R : Type*} [NormedRing R]

/-- The subgroup of `G` generated by the elements `g ∈ H ∩ N` with `‖ρ g - 1‖ < ε`. -/
def nearIdentitySubgroup (ρ : G →* R) (N : Subgroup G) (ε : ℝ) (H : Subgroup G) : Subgroup G :=
  Subgroup.closure {g | g ∈ H ∧ g ∈ N ∧ ‖ρ g - 1‖ < ε}

/-- The subgroup generated by the elements near the identity is monotone in `H`. -/
theorem nearIdentitySubgroup_mono (ρ : G →* R) (N : Subgroup G) (ε : ℝ) :
    Monotone (nearIdentitySubgroup ρ N ε) :=
  fun _ _ h => Subgroup.closure_mono fun _ hg => ⟨h hg.1, hg.2⟩

/-- The subgroup generated by the elements near the identity of `H` is contained in `H`. -/
theorem nearIdentitySubgroup_le (ρ : G →* R) (N : Subgroup G) (ε : ℝ) (H : Subgroup G) :
    nearIdentitySubgroup ρ N ε H ≤ H :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

/-- The subgroup generated by the elements near the identity is compatible with conjugation. -/
theorem nearIdentitySubgroup_map_conj {ρ : G →* R} (hρ : ∀ g, ‖ρ g‖ ≤ 1) (N : Subgroup G)
    [hN : N.Normal] (ε : ℝ) (x : G) (H : Subgroup G) :
    nearIdentitySubgroup ρ N ε (H.map (MulAut.conj x).toMonoidHom) =
      (nearIdentitySubgroup ρ N ε H).map (MulAut.conj x).toMonoidHom := by
  rw [nearIdentitySubgroup, nearIdentitySubgroup, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, hgN, hgε⟩
    refine ⟨h, ⟨hh, ?_, ?_⟩, rfl⟩
    · simpa [mul_assoc] using hN.conj_mem _ hgN x⁻¹
    · exact (norm_map_conj_sub_one hρ x h).symm.trans_lt hgε
  · rintro ⟨h, ⟨hh, hhN, hhε⟩, rfl⟩
    refine ⟨⟨h, hh, rfl⟩, ?_, ?_⟩
    · simpa using hN.conj_mem _ hhN x
    · exact (norm_map_conj_sub_one hρ x h).trans_lt hhε

/-- **Covering numbers of the unit ball.** For a finite-dimensional normed algebra `R` and `ε > 0`
the unit ball is divided into finitely many classes of diameter less than `ε`. -/
theorem exists_classes_of_unit_ball (R : Type*) [NormedRing R] [ProperSpace R] {ε : ℝ}
    (hε : 0 < ε) : ∃ (m : ℕ) (f : R → Fin (m + 1)), ∀ x y : R, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → f x = f y →
      ‖x - y‖ < ε := by
  classical
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : R) 1).elim_finite_subcover_image
    (b := Set.univ) (c := fun x : R => Metric.ball x (ε / 2)) (fun _ _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion₂.2 ⟨x, trivial, Metric.mem_ball_self (half_pos hε)⟩)
  obtain ⟨htf, hcov⟩ := ht
  have := htf.to_subtype
  let e : t ≃ Fin (Nat.card t) := Finite.equivFin t
  have hch : ∀ x : R, ‖x‖ ≤ 1 → ∃ i : t, x ∈ Metric.ball i.1 (ε / 2) := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hcov (by simpa using hx : x ∈ Metric.closedBall 0 1))
    exact ⟨⟨i, hi⟩, hxi⟩
  refine ⟨Nat.card t, fun x => if hx : ‖x‖ ≤ 1 then (e (hch x hx).choose).castSucc else 0,
    fun x y hx hy hxy => ?_⟩
  simp only [hx, hy, dite_eq_left, Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq] at hxy
  have h1 := (hch x hx).choose_spec
  have h2 := (hch y hy).choose_spec
  rw [← hxy] at h2
  rw [← dist_eq_norm]
  calc dist x y ≤ dist x _ + dist y _ := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

variable [NormedAlgebra ℝ R]

/-- **The commutator argument for Jordan's theorem.** Let `R` be a finite-dimensional normed algebra
and `0 < ε ≤ 1/8`. There is a number `m` with the following property. Let `ρ : G → R` be
multiplicative with `‖ρ g‖ ≤ 1`, and let `N` be a normal subgroup of finite index such that two
elements of `N` that are `ε`-close to the identity commute if their images under `ρ` commute. Then
the subgroups generated by the elements of `H ∩ N` that are `ε`-close to the identity form a Jordan
family with bound `[G : N] m`. -/
theorem exists_forall_isJordanFamily (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [ProperSpace R]
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ m : ℕ, ∀ {G : Type*} [Group G] (ρ : G →* R), (∀ g, ‖ρ g‖ ≤ 1) →
      ∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex],
        (∀ g ∈ N, ∀ h ∈ N, ‖ρ g - 1‖ < ε → ‖ρ h - 1‖ < ε → Commute (ρ g) (ρ h) → Commute g h) →
          IsJordanFamily (nearIdentitySubgroup ρ N ε) (N.index * m) := by
  obtain ⟨m, f, hf⟩ := exists_classes_of_unit_ball R hε
  refine ⟨m + 2, fun {G} _ ρ hρ N _ _ hN => ?_⟩
  refine ⟨nearIdentitySubgroup_mono ρ N ε, nearIdentitySubgroup_map_conj hρ N ε,
    nearIdentitySubgroup_le ρ N ε, fun H => ⟨?_⟩, fun H hH => ?_, fun H hH => ?_⟩
  · rintro ⟨a, ha⟩ haA ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf] at haA ⊢
    have hxH : H.map (MulAut.conj x).toMonoidHom = H := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact H.mul_mem (H.mul_mem hx hz) (H.inv_mem hx)
      · intro hy
        exact ⟨x⁻¹ * y * x, H.mul_mem (H.mul_mem (H.inv_mem hx) hy) hx, by simp [mul_assoc]⟩
    have h1 := nearIdentitySubgroup_map_conj hρ N ε x H
    rw [hxH] at h1
    rw [h1]
    exact ⟨a, haA, by simp⟩
  · have hc : ∀ x ∈ {g | g ∈ H ∧ g ∈ N ∧ ‖ρ g - 1‖ < ε}, ∀ y ∈ {g | g ∈ H ∧ g ∈ N ∧ ‖ρ g - 1‖ < ε},
        x * y = y * x := fun x hx y hy =>
      commute_of_mem_finite_of_near_one hρ hε8 hN hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 hy.2.2
    have hcomm := Subgroup.isMulCommutative_closure (fun x hx y hy _ => hc x hx y hy)
    intro a ha b hb
    exact congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  · set A := nearIdentitySubgroup ρ N ε H
    let F : (H ⧸ A.subgroupOf H) → (G ⧸ N) × Fin (m + 1) :=
      fun q => (((q.out : H) : G), f (ρ ((q.out : H) : G)))
    have hF : Function.Injective F := by
      intro q q' h
      have h1 := QuotientGroup.eq.1 (congrArg Prod.fst h)
      have h2 := hf _ _ (hρ _) (hρ _) (congrArg Prod.snd h).symm
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      refine Subgroup.subset_closure ⟨(q.out⁻¹ * q'.out).2, h1, ?_⟩
      set x : G := ((q.out : H) : G)
      set y : G := ((q'.out : H) : G)
      change ‖ρ (x⁻¹ * y) - 1‖ < ε
      have h3 : ρ (x⁻¹ * y) - 1 = ρ x⁻¹ * (ρ y - ρ x) := by
        rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
      calc ‖ρ (x⁻¹ * y) - 1‖ ≤ ‖ρ x⁻¹‖ * ‖ρ y - ρ x‖ := by rw [h3]; exact norm_mul_le _ _
        _ ≤ 1 * ‖ρ y - ρ x‖ := by gcongr; exact hρ _
        _ < ε := by rwa [one_mul]
    have h1 : A.relIndex H ≤ N.index * (m + 1) := by
      have := Nat.card_le_card_of_injective F hF
      rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin] at this
    have h2 : 0 < N.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    refine h1.trans_lt ?_
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h2

end NearIdentity

/-! ### Jordan's theorem for unitary groups -/

section Unitary

/-- Unitary elements of a C*-ring have norm at most `1`. -/
theorem norm_le_one_of_mem_unitary {R : Type*} [NormedRing R] [StarRing R] [CStarRing R] {u : R}
    (hu : u ∈ unitary R) : ‖u‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim u 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hu).le

variable (𝕜 : Type*) [RCLike 𝕜] (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- **Jordan's theorem for groups with a faithful unitary representation.** For a finite-dimensional
inner product space `F` there is a number `j`, which depends only on `F`, such that every group `G`
with an injective homomorphism `ρ` to the operators of `F` with `‖ρ g‖ ≤ 1` for all `g` has a
Jordan family with bound `j`. -/
theorem exists_forall_isJordanFamily_of_injective :
    ∃ j : ℕ, ∀ {G : Type*} [Group G] (ρ : G →* (F →L[𝕜] F)), (∀ g, ‖ρ g‖ ≤ 1) →
      Function.Injective ρ → ∃ A : Subgroup G → Subgroup G, IsJordanFamily A j := by
  let _ : NormedAlgebra ℝ (F →L[𝕜] F) := NormedAlgebra.restrictScalars ℝ 𝕜 _
  have : ProperSpace (F →L[𝕜] F) := FiniteDimensional.proper 𝕜 _
  obtain ⟨m, hm⟩ := exists_forall_isJordanFamily (F →L[𝕜] F) (ε := 1 / 8) (by norm_num) le_rfl
  refine ⟨m, fun {G} _ ρ hρ hinj => ⟨nearIdentitySubgroup ρ ⊤ (1 / 8), ?_⟩⟩
  have := hm ρ hρ ⊤ fun g _ h _ _ _ hc => hinj (by rw [map_mul, map_mul]; exact hc)
  rwa [Subgroup.index_top, one_mul] at this

/-- **Jordan's theorem for unitary groups.** For the unitary group of a finite-dimensional inner
product space there are a number `j` and a choice of abelian normal subgroups `A H ≤ H` of index
less than `j` for the finite subgroups `H`, compatible with inclusions and conjugation. -/
theorem exists_isJordanFamily_unitary [CompleteSpace F] :
    ∃ (j : ℕ) (A : Subgroup (unitary (F →L[𝕜] F)) → Subgroup (unitary (F →L[𝕜] F))),
      IsJordanFamily A j := by
  obtain ⟨j, hj⟩ := exists_forall_isJordanFamily_of_injective 𝕜 F
  refine ⟨j, hj (unitary (F →L[𝕜] F)).subtype (fun g => ?_) Subtype.val_injective⟩
  exact norm_le_one_of_mem_unitary g.2

end Unitary

end TopComb
