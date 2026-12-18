module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.GDelta.Basic

@[expose] public section

/-!
# Elements of prime power order in tori

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.1 (p. 159) and the first
step of the proof of Theorem III.10.2 (p. 159).

* **Density** (`Cech.dense_torus_orderOf_eq_prime_pow`, Lemma III.10.1): for a prime `p`, the
  elements of `p`-power order are dense in the torus `Tᵏ = Fin k → Circle`. On the circle, the
  points `exp (2π j / pᵐ)` are dense (`Cech.dense_circle_pow_prime_pow_eq_one`); products of
  elements of `p`-power order have `p`-power order.
* **Proper subgroups of connected groups** (`Cech.interior_subgroup_eq_empty`): a proper subgroup
  of a connected topological group has empty interior, since a subgroup with an interior point
  is open, hence closed. A dense set therefore meets the complement of a finite union of proper
  closed subgroups (`Cech.exists_mem_forall_notMem_of_dense`).
* **`X^G = X^g`** (`Cech.exists_fixedPoints_eq_zpowers`): if a connected group `G` acts
  continuously on a `T₁` space `X` with finitely many isotropy groups, every dense subset of `G`
  contains an element `g` lying in no proper isotropy group, and then `X^G = X^{⟨g⟩}`. For the
  torus, `g` can be taken of `p`-power order, so that `⟨g⟩` is a finite `p`-group
  (`Cech.exists_fixedPoints_eq_zpowers_torus`).
-/

open Set Topology MulAction

namespace TopComb.Cech

section Circle

/-- **The fractions `j / pᵐ` are dense in `ℝ`** for `p > 1`. -/
theorem dense_int_div_pow {p : ℕ} (hp : 1 < p) :
    Dense {x : ℝ | ∃ (j : ℤ) (m : ℕ), x = j / (p : ℝ) ^ m} := by
  rw [dense_iff_exists_between]
  intro a b hab
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (b - a) < (p : ℝ) ^ m :=
    pow_unbounded_of_one_lt _ (by exact_mod_cast hp)
  have hpm : 0 < (p : ℝ) ^ m := by positivity
  have hba : 1 < (b - a) * (p : ℝ) ^ m := by
    rwa [div_lt_iff₀ (sub_pos.mpr hab), mul_comm] at hm
  refine ⟨((⌊a * (p : ℝ) ^ m⌋ + 1 : ℤ) : ℝ) / (p : ℝ) ^ m, ⟨_, m, rfl⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hpm]
    push_cast
    exact Int.lt_floor_add_one (a * (p : ℝ) ^ m)
  · rw [div_lt_iff₀ hpm]
    have h1 : ((⌊a * (p : ℝ) ^ m⌋ : ℤ) : ℝ) ≤ a * (p : ℝ) ^ m := Int.floor_le _
    push_cast
    nlinarith

/-- **The fractions `c j / pᵐ` are dense in `ℝ`** for `p > 1` and `c > 0`. -/
theorem dense_mul_int_div_pow {p : ℕ} (hp : 1 < p) {c : ℝ} (hc : 0 < c) :
    Dense {x : ℝ | ∃ (j : ℤ) (m : ℕ), x = c * (j / (p : ℝ) ^ m)} := by
  rw [dense_iff_exists_between]
  intro a b hab
  obtain ⟨y, ⟨j, m, rfl⟩, h1, h2⟩ := dense_iff_exists_between.mp (dense_int_div_pow hp)
    (a / c) (b / c) (div_lt_div_of_pos_right hab hc)
  exact ⟨c * (j / (p : ℝ) ^ m), ⟨j, m, rfl⟩, by rwa [div_lt_iff₀' hc] at h1,
    by rwa [lt_div_iff₀' hc] at h2⟩

/-- **The `pᵐ`-th roots of unity are dense in the circle** for `p > 1`: the points
`exp (2π j / pᵐ)` (Bredon, proof of Lemma III.10.1, p. 159). -/
theorem dense_circle_pow_prime_pow_eq_one {p : ℕ} (hp : 1 < p) :
    Dense {z : Circle | ∃ m : ℕ, z ^ p ^ m = 1} := by
  refine (Circle.exp_surjective.denseRange.dense_image Circle.exp.continuous
    (dense_mul_int_div_pow hp Real.two_pi_pos)).mono ?_
  rintro _ ⟨_, ⟨j, m, rfl⟩, rfl⟩
  refine ⟨m, ?_⟩
  have hpm : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by positivity)
  rw [← Circle.exp_natCast_mul, Nat.cast_pow,
    show (p : ℝ) ^ m * (2 * Real.pi * (j / (p : ℝ) ^ m)) = 2 * Real.pi * j by field_simp]
  exact Circle.exp_two_pi_mul_int j

/-- **Elements killed by a power of `p` have `p`-power order**, for `p` prime. -/
theorem exists_orderOf_eq_prime_pow {G : Type*} [Monoid G] {p : ℕ} (hp : p.Prime) {g : G}
    {m : ℕ} (hg : g ^ p ^ m = 1) : ∃ j : ℕ, orderOf g = p ^ j := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hg)
  exact ⟨j, hj⟩

/-- **Lemma III.10.1** (Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.1,
p. 159): for a prime `p`, the elements of `Tᵏ` of order a power of `p` are dense in `Tᵏ`. -/
theorem dense_torus_orderOf_eq_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) :
    Dense {g : Fin k → Circle | ∃ m : ℕ, orderOf g = p ^ m} := by
  refine (dense_pi univ fun _ _ => dense_circle_pow_prime_pow_eq_one hp.one_lt).mono ?_
  intro g hg
  simp only [mem_pi, mem_univ, true_implies] at hg
  choose m hm using hg
  refine exists_orderOf_eq_prime_pow hp (m := ∑ i, m i) (funext fun i => ?_)
  rw [Pi.pow_apply, Pi.one_apply]
  have hd : m i ≤ ∑ i, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' hd, pow_add, pow_mul, hm i, one_pow]

end Circle

section Subgroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]

/-- **A proper subgroup of a connected topological group has empty interior** (Bredon, proof of
Theorem III.10.2, p. 159): a subgroup with an interior point is open, hence closed. -/
theorem interior_subgroup_eq_empty (H : Subgroup G) (hH : H ≠ ⊤) :
    interior (H : Set G) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => hH ?_
  have hopen : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  exact Subgroup.coe_eq_univ.mp
    (IsClopen.eq_univ ⟨H.isClosed_of_isOpen hopen, hopen⟩ ⟨1, H.one_mem⟩)

/-- **A dense set avoids finitely many proper closed subgroups**: in a connected topological
group, a finite union of proper closed subgroups is nowhere dense, so every dense set contains
an element lying in none of them. -/
theorem exists_mem_forall_notMem_of_dense {s : Set G} (hs : Dense s) {𝓗 : Set (Subgroup G)}
    (h𝓗 : 𝓗.Finite) (hcl : ∀ H ∈ 𝓗, IsClosed (H : Set G)) (htop : ∀ H ∈ 𝓗, H ≠ ⊤) :
    ∃ g ∈ s, ∀ H ∈ 𝓗, g ∉ H := by
  have : Finite 𝓗 := h𝓗
  have hU : IsNowhereDense (⋃ H : 𝓗, (H.1 : Set G)) :=
    IsNowhereDense.iUnion fun H => (hcl H.1 H.2).isNowhereDense_iff.mpr
      (interior_subgroup_eq_empty H.1 (htop H.1 H.2))
  have hd : Dense (closure (⋃ H : 𝓗, (H.1 : Set G)))ᶜ :=
    interior_eq_empty_iff_dense_compl.mp hU
  obtain ⟨g, hgU, hgs⟩ := hs.inter_open_nonempty _ isClosed_closure.isOpen_compl hd.nonempty
  refine ⟨g, hgs, fun H hH hgH => hgU (subset_closure ?_)⟩
  exact mem_iUnion.mpr ⟨⟨H, hH⟩, hgH⟩

end Subgroups

section FixedPoints

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
  [MulAction G X]

/-- **Isotropy groups of a continuous action on a `T₁` space are closed.** -/
theorem isClosed_stabilizer [ContinuousSMul G X] [T1Space X] (x : X) :
    IsClosed (stabilizer G x : Set G) :=
  isClosed_singleton.preimage (continuous_id.smul continuous_const : Continuous fun g : G => g • x)

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- **The fixed points of `⟨g⟩` are the fixed points of `g`.** -/
theorem mem_fixedPoints_zpowers_iff {g : G} {x : X} :
    x ∈ fixedPoints (Subgroup.zpowers g) X ↔ g • x = x := by
  refine ⟨fun h => h ⟨g, Subgroup.mem_zpowers g⟩, fun h h' => ?_⟩
  have : Subgroup.zpowers g ≤ stabilizer G x := Subgroup.zpowers_le.mpr h
  exact this h'.2

/-- **`X^G = X^g`** (Bredon, proof of Theorem III.10.2, p. 159): if a connected topological
group `G` acts continuously on a `T₁` space `X` with finitely many isotropy groups, every dense
subset `s` of `G` contains an element `g` lying in no proper isotropy group, and then the fixed
point set of `G` is that of the cyclic subgroup `⟨g⟩`. -/
theorem exists_fixedPoints_eq_zpowers [IsTopologicalGroup G] [ConnectedSpace G]
    [ContinuousSMul G X] [T1Space X] (hfin : (range fun x : X => stabilizer G x).Finite)
    {s : Set G} (hs : Dense s) :
    ∃ g ∈ s, fixedPoints G X = fixedPoints (Subgroup.zpowers g) X := by
  obtain ⟨g, hgs, hg⟩ := exists_mem_forall_notMem_of_dense hs
    (hfin.subset (inter_subset_left (t := {H | H ≠ ⊤})))
    (fun H hH => by
      obtain ⟨x, rfl⟩ := hH.1
      exact isClosed_stabilizer x)
    fun H hH => hH.2
  refine ⟨g, hgs, Set.ext fun x => ?_⟩
  rw [mem_fixedPoints_zpowers_iff]
  refine ⟨fun h => h g, fun h => ?_⟩
  by_cases htop : stabilizer G x = ⊤
  · exact fun h' => (htop ▸ Subgroup.mem_top h' : h' ∈ stabilizer G x)
  · exact absurd h (hg _ ⟨⟨x, rfl⟩, htop⟩)

/-- **`X^G = X^g` for an element `g` of `p`-power order**, `G = Tᵏ` (Bredon, proof of
Theorem III.10.2, p. 159): if the torus `Tᵏ` acts continuously on a `T₁` space `X` with finitely
many isotropy groups, then `X^{Tᵏ} = X^{⟨g⟩}` for some `g` of order `pᵐ`; in particular `⟨g⟩` is a
finite `p`-group. -/
theorem exists_fixedPoints_eq_zpowers_torus {k : ℕ} {p : ℕ} (hp : p.Prime)
    [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X] [T1Space X]
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    ∃ g : Fin k → Circle, Finite (Subgroup.zpowers g) ∧ IsPGroup p (Subgroup.zpowers g) ∧
      fixedPoints (Fin k → Circle) X = fixedPoints (Subgroup.zpowers g) X := by
  obtain ⟨g, ⟨m, hm⟩, hg⟩ :=
    exists_fixedPoints_eq_zpowers hfin (dense_torus_orderOf_eq_prime_pow k hp)
  have hcard : Nat.card (Subgroup.zpowers g) = p ^ m := (Nat.card_zpowers g).trans hm
  exact ⟨g, Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero),
    IsPGroup.of_card hcard, hg⟩

end FixedPoints

end TopComb.Cech
