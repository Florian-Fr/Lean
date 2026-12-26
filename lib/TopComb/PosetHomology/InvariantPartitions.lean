module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TopComb.CohenMacaulay.Poset
public import TopComb.CohenMacaulay.TopHomology
public import TopComb.Morse.PartitionLatticeMoebius
public import TopComb.PosetHomology.CrapoComplementation

/-!
# The Möbius function of the lattice of invariant partitions

Let a finite group `G` act on a finite set `V`. The partitions of `V` that are preserved by `G` form
a lattice. Its Möbius number `μ(0, 1)` is computed by Crapo's complementation theorem for the
partition into orbits. A complement of this partition is an invariant partition `π` with two
properties: every block contains at most one element of every orbit, and `G` acts transitively on
the set of the blocks.

* `TopComb.InvariantPartition G V`: the lattice of the invariant partitions.
* `TopComb.mu_invariantPartition_eq_zero`: if the point stabilizers are not all conjugate, then
  `μ(0, 1) = 0`.
* `TopComb.mu_invariantPartition_of_free`: if the action is free with `c` orbits, then
  `μ(0, 1) = (-|G|) ^ (c - 1) (c - 1)! μ_G(1, G)`, where `μ_G` is the Möbius function of the lattice
  of the subgroups of `G`.
* `TopComb.mu_subgroup_eq_moebius`: `μ_G(1, G) = μ(|G|)` for cyclic groups, with the Möbius function
  of number theory.

For cyclic groups the formula is due to Hanlon and Stanley.

## References

* P. Hanlon, *The fixed-point partition lattices*, Pacific J. Math. 96 (1981), 319–341.
* R. P. Stanley, *Some aspects of groups acting on finite posets*, J. Combin. Theory Ser. A 32
  (1982), 132–161.
-/

@[expose] public section

noncomputable section

open Finset IncidenceAlgebra TauCeti.AbstractSimplicialComplex
open scoped Nat

namespace TopComb

/-! ### Isomorphic posets -/

private theorem coe_mem_Ioo {A B : Type*} [PartialOrder A] [PartialOrder B] {a b : A} {c d : B}
    (hab : a ≤ b) (e : Set.Icc a b ≃o Set.Icc c d) (x : Set.Ioo a b) :
    (e ⟨x.1, x.2.1.le, x.2.2.le⟩ : B) ∈ Set.Ioo c d :=
  ⟨(e ⟨a, le_rfl, hab⟩).2.1.trans_lt (e.lt_iff_lt.2 x.2.1),
    (show (e ⟨x.1, x.2.1.le, x.2.2.le⟩ : B) < e ⟨b, hab, le_rfl⟩ from
      e.lt_iff_lt.2 x.2.2).trans_le (e ⟨b, hab, le_rfl⟩).2.2⟩

private theorem eq_of_Icc_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B] {a b : A}
    {c d : B} (hab : a = b) (hcd : c ≤ d) (e : Set.Icc a b ≃o Set.Icc c d) : c = d := by
  subst hab
  have : Subsingleton (Set.Icc a a) := ⟨fun x y => Subtype.ext
    ((le_antisymm x.2.2 x.2.1).trans (le_antisymm y.2.1 y.2.2))⟩
  exact congrArg Subtype.val (e.symm.injective (Subsingleton.elim
    (e.symm ⟨c, le_rfl, hcd⟩) (e.symm ⟨d, hcd, le_rfl⟩)))

/-- Isomorphic posets have order complexes with the same reduced Euler characteristic. -/
theorem reducedEulerChar_orderComplex_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B]
    (e : A ≃o B) : (orderComplex A).reducedEulerChar = (orderComplex B).reducedEulerChar := by
  classical
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_reducedEulerChar,
    ← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_reducedEulerChar,
    ← map_orderComplex_orderIso e, reducedEulerChar_map_of_injective e.injective]

/-- Isomorphic intervals have the same Möbius number. -/
theorem mu_eq_of_Icc_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B]
    [LocallyFiniteOrder A] [LocallyFiniteOrder B] [DecidableEq A] [DecidableEq B]
    (k : Type*) [Ring k]
    {a b : A} {c d : B} (hab : a ≤ b) (hcd : c ≤ d) (e : Set.Icc a b ≃o Set.Icc c d) :
    mu k a b = mu k c d := by
  rcases hab.eq_or_lt with h | h
  · have h' := eq_of_Icc_orderIso h hcd e
    subst h
    subst h'
    rw [mu_self, mu_self]
  · have h' : c < d := hcd.lt_of_ne fun h' => h.ne (eq_of_Icc_orderIso h' hab e.symm)
    rw [AcyclicCat.mu_eq_reducedEulerChar k h, AcyclicCat.mu_eq_reducedEulerChar k h']
    refine congrArg _ (reducedEulerChar_orderComplex_orderIso ?_)
    exact
      { toFun := fun x => ⟨_, coe_mem_Ioo hab e x⟩
        invFun := fun x => ⟨_, coe_mem_Ioo hcd e.symm x⟩
        left_inv := fun x => by
          refine Subtype.ext ?_
          simp
        right_inv := fun x => by
          refine Subtype.ext ?_
          simp
        map_rel_iff' := fun {x y} => e.le_iff_le }

section Intervals

variable {A B : Type*} [PartialOrder A] [PartialOrder B] [BoundedOrder B] [LocallyFiniteOrder A]
  [LocallyFiniteOrder B] [DecidableEq A] [DecidableEq B] (k : Type*) [Ring k]

/-- The Möbius number of a lower interval that is isomorphic to `B`. -/
theorem mu_eq_mu_of_Iic_orderIso [OrderBot A] {a : A} (e : Set.Iic a ≃o B) :
    mu k ⊥ a = mu k (⊥ : B) ⊤ :=
  mu_eq_of_Icc_orderIso k bot_le bot_le ((Set.orderIsoOfEq _ _ Set.Icc_bot).trans
    (e.trans (OrderIso.Set.univ.symm.trans (Set.orderIsoOfEq _ _ Set.Icc_bot_top.symm))))

/-- The Möbius number of an upper interval that is isomorphic to `B`. -/
theorem mu_eq_mu_of_Ici_orderIso [OrderTop A] {a : A} (e : Set.Ici a ≃o B) :
    mu k a ⊤ = mu k (⊥ : B) ⊤ :=
  mu_eq_of_Icc_orderIso k le_top bot_le ((Set.orderIsoOfEq _ _ Set.Icc_top).trans
    (e.trans (OrderIso.Set.univ.symm.trans (Set.orderIsoOfEq _ _ Set.Icc_bot_top.symm))))

/-- Isomorphic posets have the same Möbius number. -/
theorem mu_bot_top_congr [BoundedOrder A] (e : A ≃o B) : mu k (⊥ : A) ⊤ = mu k (⊥ : B) ⊤ :=
  mu_eq_mu_of_Iic_orderIso k ((Set.orderIsoOfEq _ _ Set.Iic_top).trans (OrderIso.Set.univ.trans e))

end Intervals

/-! ### Subgroups of a cyclic group -/

/-- A cyclic group has a subgroup of every order that divides its order. -/
theorem exists_subgroup_card_eq_of_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G] {m : ℕ}
    (hm : m ∣ Nat.card G) : ∃ E : Subgroup G, Nat.card E = m := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.1 (inferInstance : IsCyclic G)
  have ho := orderOf_eq_card_of_zpowers_eq_top hx
  exact ⟨Subgroup.zpowers (x ^ (orderOf x / m)), (Nat.card_zpowers _).trans
    (orderOf_pow_orderOf_div (orderOf_pos x).ne' (ho ▸ hm))⟩

/-- **The Möbius function of the subgroup lattice of a cyclic group**: `μ(D, G) = μ([G : D])`. -/
theorem mu_subgroup_eq_moebius (k : Type*) [Ring k] {G : Type*} [Group G] [Finite G] [IsCyclic G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)] (D : Subgroup G) :
    mu k D ⊤ = (ArithmeticFunction.moebius D.index : k) := by
  have := Fintype.ofFinite (Subgroup G)
  -- the subgroups that contain `D` correspond to the divisors of the index
  have hbij (D : Subgroup G) : ∑ E ∈ Icc D ⊤, (ArithmeticFunction.moebius E.index : k) =
      if D = ⊤ then 1 else 0 := by
    have h₁ : ∑ E ∈ Icc D ⊤, ArithmeticFunction.moebius E.index =
        ∑ e ∈ D.index.divisors, ArithmeticFunction.moebius e := by
      refine sum_bij (fun E _ => E.index) (fun E hE => ?_) (fun E _ E' _ h => ?_) (fun e he => ?_)
        fun _ _ => rfl
      · exact Nat.mem_divisors.2 ⟨Subgroup.index_dvd_of_le (mem_Icc.1 hE).1,
          Subgroup.index_ne_zero_of_finite⟩
      · refine IsCyclic.subgroup_eq_iff_card_eq.2 (Nat.eq_of_mul_eq_mul_right
          (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := E))) ?_)
        change E.index = E'.index at h
        rw [Subgroup.card_mul_index, h, Subgroup.card_mul_index]
      · obtain ⟨j, hj⟩ := (Nat.mem_divisors.1 he).1
        have he₀ : 0 < e := Nat.pos_of_mem_divisors he
        obtain ⟨E, hE⟩ := exists_subgroup_card_eq_of_dvd (G := G) (m := Nat.card D * j)
          ⟨e, by rw [← D.card_mul_index, hj]; ring⟩
        refine ⟨E, mem_Icc.2 ⟨IsCyclic.subgroup_le_iff_card_dvd.2 (hE ▸ dvd_mul_right _ _), le_top⟩,
          ?_⟩
        have h := E.card_mul_index
        rw [← D.card_mul_index, hE, hj, mul_comm e j, ← mul_assoc] at h
        have hpos : 0 < Nat.card D * j := hE ▸ Nat.card_pos
        exact Nat.eq_of_mul_eq_mul_left hpos h
    rw [← Int.cast_sum, h₁, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    simp only [Subgroup.index_eq_one]
    split_ifs <;> simp
  induction D using WellFoundedGT.induction with
  | _ D ih =>
    have h₁ := hbij D
    rw [← sum_Icc_mu_left D ⊤, Icc_eq_cons_Ioc le_top, sum_cons, sum_cons,
      sum_congr rfl fun E hE => (ih E (mem_Ioc.1 hE).1).symm] at h₁
    exact (add_right_cancel h₁).symm

/-! ### The lattice -/

section Lattice

variable (G V : Type*) [Group G] [MulAction G V]

/-- The partitions of `V` that are preserved by the action of `G`. -/
abbrev InvariantPartition : Type _ :=
  {r : Setoid V // ∀ (g : G) (x y : V), r x y → r (g • x) (g • y)}

instance InvariantPartition.instLattice : Lattice (InvariantPartition G V) :=
  Subtype.lattice
    (fun {r s} hr hs g x y h => by
      have : r ⊔ s ≤ (r ⊔ s).comap (g • ·) := sup_le
        (fun x y h => (le_sup_left : r ≤ r ⊔ s) (hr g x y h))
        fun x y h => (le_sup_right : s ≤ r ⊔ s) (hs g x y h)
      exact this h)
    fun {r s} hr hs g x y h =>
      show r _ _ ∧ s _ _ from ⟨hr g x y h.1, hs g x y h.2⟩

instance InvariantPartition.instBoundedOrder : BoundedOrder (InvariantPartition G V) where
  bot := ⟨⊥, fun g _ _ h => congrArg (g • ·) h⟩
  bot_le r := (bot_le : ⊥ ≤ r.1)
  top := ⟨⊤, fun _ _ _ _ => trivial⟩
  le_top r := (le_top : r.1 ≤ ⊤)

/-- The partition into the orbits. -/
def orbitPartition : InvariantPartition G V :=
  ⟨MulAction.orbitRel G V, fun g x y h => by
    obtain ⟨a, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact MulAction.orbitRel_apply.2 ⟨g * a * g⁻¹, by simp [mul_smul]⟩⟩

variable {G V}

theorem InvariantPartition.smul_iff (r : InvariantPartition G V) (g : G) {x y : V} :
    r.1 (g • x) (g • y) ↔ r.1 x y :=
  ⟨fun h => by simpa using r.2 g⁻¹ _ _ h, r.2 g x y⟩

/-- **The complements of the partition into orbits** are the invariant partitions `π` such that
every block contains at most one element of every orbit and `G` acts transitively on the set of the
blocks. -/
theorem isCompl_orbitPartition_iff {r : InvariantPartition G V} :
    IsCompl r (orbitPartition G V) ↔
      (∀ (g : G) (x : V), r.1 (g • x) x → g • x = x) ∧ ∀ x y : V, ∃ g : G, r.1 (g • x) y := by
  constructor
  · refine fun h => ⟨fun g x hx => ?_, fun x y => ?_⟩
    · have h' : (r ⊓ orbitPartition G V).1 (g • x) x :=
        ⟨hx, MulAction.orbitRel_apply.2 ⟨g, rfl⟩⟩
      rw [h.inf_eq_bot] at h'
      exact h'
    · let s : InvariantPartition G V := ⟨⟨fun x y => ∃ g : G, r.1 (g • x) y,
        ⟨fun x => ⟨1, by rw [one_smul]⟩,
          fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, r.1.symm (by simpa using r.2 g⁻¹ _ _ hg)⟩,
          fun {x y z} ⟨g, hg⟩ ⟨a, ha⟩ => ⟨a * g, by
            rw [mul_smul]
            exact r.1.trans (r.2 a _ _ hg) ha⟩⟩⟩, fun a x y ⟨g, hg⟩ => ⟨a * g * a⁻¹, by
            simpa [mul_smul] using r.2 a _ _ hg⟩⟩
      have hs : r ⊔ orbitPartition G V ≤ s := by
        refine sup_le (fun x y hxy => ⟨1, by rwa [one_smul]⟩) fun x y hxy => ?_
        obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hxy
        exact ⟨g⁻¹, by simp⟩
      rw [h.sup_eq_top] at hs
      exact hs (show (⊤ : InvariantPartition G V).1 x y from trivial)
  · rintro ⟨h₁, h₂⟩
    refine IsCompl.of_eq (eq_bot_iff.2 fun x y hxy => ?_) (eq_top_iff.2 fun x y _ => ?_)
    · obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hxy.2
      exact h₁ g y hxy.1
    · obtain ⟨g, hg⟩ := h₂ x y
      refine (r ⊔ orbitPartition G V).1.trans (b := g • x) ?_
        ((le_sup_left : r ≤ r ⊔ orbitPartition G V) hg)
      exact (le_sup_right : orbitPartition G V ≤ r ⊔ orbitPartition G V)
        (MulAction.orbitRel_apply.2 ⟨g⁻¹, by simp⟩)

/-- The complements of the partition into orbits form an antichain. -/
theorem isAntichain_isCompl_orbitPartition :
    IsAntichain (· ≤ ·) {r : InvariantPartition G V | IsCompl r (orbitPartition G V)} := by
  intro r hr s hs hne hle
  refine hne (le_antisymm hle fun x y hxy => ?_)
  obtain ⟨g, hg⟩ := (isCompl_orbitPartition_iff.1 hr).2 x y
  have h := (isCompl_orbitPartition_iff.1 hs).1 g x (s.1.trans (hle hg) (s.1.symm hxy))
  rwa [h] at hg

/-- If the partition into orbits has a complement, then all point stabilizers are conjugate. -/
theorem exists_stabilizer_eq_of_isCompl {r : InvariantPartition G V}
    (h : IsCompl r (orbitPartition G V)) (x y : V) :
    ∃ g : G, MulAction.stabilizer G (g • x) = MulAction.stabilizer G y := by
  rw [isCompl_orbitPartition_iff] at h
  have key : ∀ x y : V, r.1 x y → MulAction.stabilizer G x ≤ MulAction.stabilizer G y := by
    intro x y hxy g hg
    have h' := r.2 g x y hxy
    rw [MulAction.mem_stabilizer_iff.1 hg] at h'
    exact MulAction.mem_stabilizer_iff.2 (h.1 g y (r.1.trans (r.1.symm h') hxy))
  obtain ⟨g, hg⟩ := h.2 x y
  exact ⟨g, le_antisymm (key _ _ hg) (key _ _ (r.1.symm hg))⟩

variable [LocallyFiniteOrder (InvariantPartition G V)] [DecidableEq (InvariantPartition G V)]

/-- **If the point stabilizers are not all conjugate, the Möbius number of the lattice of the
invariant partitions is zero.** -/
theorem mu_invariantPartition_eq_zero [Finite V] (k : Type*) [CommRing k] {x y : V}
    (h : ∀ g : G, MulAction.stabilizer G (g • x) ≠ MulAction.stabilizer G y) :
    mu k (⊥ : InvariantPartition G V) ⊤ = 0 := by
  have := Fintype.ofFinite (InvariantPartition G V)
  refine mu_bot_top_eq_zero_of_forall_not_isCompl (z := orbitPartition G V) k fun r hr => ?_
  obtain ⟨g, hg⟩ := exists_stabilizer_eq_of_isCompl hr x y
  exact h g hg

end Lattice

/-! ### Free actions -/

section Free

variable {G V : Type*} [Group G] [MulAction G V]

/-- An equivariant map `f : V → G` gives an invariant partition, whose blocks are the fibers. -/
def kerPartition (f : V → G) (hf : ∀ (g : G) (x : V), f (g • x) = g * f x) :
    InvariantPartition G V :=
  ⟨Setoid.ker f, fun g x y h => by
    change f (g • x) = f (g • y)
    rw [hf, hf, show f x = f y from h]⟩

theorem isCompl_kerPartition {f : V → G} (hf : ∀ (g : G) (x : V), f (g • x) = g * f x) :
    IsCompl (kerPartition f hf) (orbitPartition G V) := by
  refine isCompl_orbitPartition_iff.2 ⟨fun g x h => ?_, fun x y => ⟨f y * (f x)⁻¹, ?_⟩⟩
  · have h' : g * f x = f x := (hf g x).symm.trans h
    rw [mul_eq_right.1 h', one_smul]
  · change f ((f y * (f x)⁻¹) • x) = f y
    rw [hf, inv_mul_cancel_right]

/-- For an equivariant map `f : V → G`, the invariant partitions that contain the partition into the
fibers of `f` correspond to the subgroups of `G`. -/
def iciKerPartitionOrderIso {f : V → G} (hf : ∀ (g : G) (x : V), f (g • x) = g * f x) {x₀ : V}
    (hx₀ : f x₀ = 1) : Set.Ici (kerPartition f hf) ≃o Subgroup G where
  toFun r :=
    { carrier := {g | r.1.1 (g • x₀) x₀}
      mul_mem' := fun {a b} ha hb => by
        change r.1.1 ((a * b) • x₀) x₀
        rw [mul_smul]
        exact r.1.1.trans (r.1.2 a _ _ hb) ha
      one_mem' := by
        change r.1.1 ((1 : G) • x₀) x₀
        rw [one_smul]
      inv_mem' := fun {a} ha => r.1.1.symm (by simpa using r.1.2 a⁻¹ _ _ ha) }
  invFun H := ⟨⟨⟨fun x y => (f x)⁻¹ * f y ∈ H, ⟨fun x => by simp [H.one_mem],
      fun {x y} h => by simpa using H.inv_mem h,
      fun {x y z} h h' => by simpa [mul_assoc] using H.mul_mem h h'⟩⟩, fun g x y h => by
        change (f (g • x))⁻¹ * f (g • y) ∈ H
        rw [hf, hf]
        simpa [mul_assoc] using h⟩, fun x y h => by
          change (f x)⁻¹ * f y ∈ H
          rw [show f x = f y from h, inv_mul_cancel]
          exact H.one_mem⟩
  left_inv r := by
    refine Subtype.ext (Subtype.ext (Setoid.ext fun x y => ?_))
    change r.1.1 (((f x)⁻¹ * f y) • x₀) x₀ ↔ r.1.1 x y
    have h (z : V) : r.1.1 (f z • x₀) z := r.2 (show f (f z • x₀) = f z by rw [hf, hx₀, mul_one])
    rw [← r.1.smul_iff (f x), smul_smul, mul_inv_cancel_left]
    exact ⟨fun h' => r.1.1.symm (r.1.1.trans (r.1.1.symm (h y)) (r.1.1.trans h' (h x))),
      fun h' => r.1.1.trans (h y) (r.1.1.trans (r.1.1.symm h') (r.1.1.symm (h x)))⟩
  right_inv H := by
    refine Subgroup.ext fun g => ?_
    change (f (g • x₀))⁻¹ * f x₀ ∈ H ↔ g ∈ H
    rw [hf, hx₀, mul_one, mul_one, H.inv_mem_iff]
  map_rel_iff' {r s} := by
    refine ⟨fun h x y hxy => ?_, fun h g hg => h hg⟩
    have hs (z : V) : s.1.1 (f z • x₀) z := s.2 (show f (f z • x₀) = f z by rw [hf, hx₀, mul_one])
    have hr (z : V) : r.1.1 (f z • x₀) z := r.2 (show f (f z • x₀) = f z by rw [hf, hx₀, mul_one])
    have h₁ : r.1.1 (((f y)⁻¹ * f x) • x₀) x₀ := by
      rw [← r.1.smul_iff (f y), smul_smul, mul_inv_cancel_left]
      exact r.1.1.trans (hr x) (r.1.1.trans hxy (r.1.1.symm (hr y)))
    have h₂ : s.1.1 (((f y)⁻¹ * f x) • x₀) x₀ := h h₁
    rw [← s.1.smul_iff (f y), smul_smul, mul_inv_cancel_left] at h₂
    exact s.1.1.trans (s.1.1.symm (hs x)) (s.1.1.trans h₂ (hs y))

/-- An element is the translate by `f x` of the element `s` of its orbit with `f s = 1`. -/
theorem smul_section_eq {f : V → G} (hf : ∀ (g : G) (x : V), f (g • x) = g * f x)
    {s : MulAction.orbitRel.Quotient G V → V} (hs : ∀ q, Quotient.mk _ (s q) = q)
    (hfs : ∀ q, f (s q) = 1) (x : V) : f x • s (Quotient.mk _ x) = x := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (hs (Quotient.mk _ x)).symm)
  change g • s (Quotient.mk _ x) = x at hg
  have h : f x = g := by simpa [hf, hfs] using (congrArg f hg).symm
  rw [h, hg]

theorem rel_iff_of_le_kerPartition {f : V → G} (hf : ∀ (g : G) (x : V), f (g • x) = g * f x)
    {s : MulAction.orbitRel.Quotient G V → V} (hs : ∀ q, Quotient.mk _ (s q) = q)
    (hfs : ∀ q, f (s q) = 1) {r : InvariantPartition G V} (hr : r ≤ kerPartition f hf) (x y : V) :
    r.1 x y ↔ f x = f y ∧ r.1 (s (Quotient.mk _ x)) (s (Quotient.mk _ y)) := by
  have h (h' : f x = f y) :
      r.1 (s (Quotient.mk _ x)) (s (Quotient.mk _ y)) ↔ r.1 x y := by
    rw [← r.smul_iff (f x), smul_section_eq hf hs hfs, h', smul_section_eq hf hs hfs]
  exact ⟨fun h' => ⟨hr h', (h (hr h')).2 h'⟩, fun h' => (h h'.1).1 h'.2⟩

/-- For an equivariant map `f : V → G`, the invariant partitions that are contained in the partition
into the fibers of `f` correspond to the partitions of the set of the orbits. -/
def iicKerPartitionOrderIso {f : V → G} (hf : ∀ (g : G) (x : V), f (g • x) = g * f x)
    {s : MulAction.orbitRel.Quotient G V → V} (hs : ∀ q, Quotient.mk _ (s q) = q)
    (hfs : ∀ q, f (s q) = 1) :
    Set.Iic (kerPartition f hf) ≃o Setoid (MulAction.orbitRel.Quotient G V) where
  toFun r := r.1.1.comap s
  invFun u := ⟨⟨(kerPartition f hf).1 ⊓ u.comap (Quotient.mk _), fun g x y h => by
      refine ⟨(kerPartition f hf).2 g x y h.1, ?_⟩
      change u (Quotient.mk _ (g • x)) (Quotient.mk _ (g • y))
      have hq (z : V) : (Quotient.mk (MulAction.orbitRel G V) (g • z)) = Quotient.mk _ z :=
        Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
      rw [hq, hq]
      exact h.2⟩, fun x y h => h.1⟩
  left_inv r := Subtype.ext (Subtype.ext (Setoid.ext fun x y =>
    (rel_iff_of_le_kerPartition hf hs hfs r.2 x y).symm))
  right_inv u := by
    refine Setoid.ext fun p q => ?_
    change (f (s p) = f (s q) ∧ u (Quotient.mk _ (s p)) (Quotient.mk _ (s q))) ↔ u p q
    rw [hs, hs, hfs, hfs]
    simp
  map_rel_iff' {r t} := by
    refine ⟨fun h x y hxy => ?_, fun h p q hpq => h hpq⟩
    have h' := (rel_iff_of_le_kerPartition hf hs hfs r.2 x y).1 hxy
    exact (rel_iff_of_le_kerPartition hf hs hfs t.2 x y).2 ⟨h'.1, h h'.2⟩

/-! ### The number of complements -/

/-- For a free action, an equivariant map to `G` with given values on the representatives of the
orbits. -/
theorem exists_equivariant (hfree : ∀ (g : G) (x : V), g • x = x → g = 1)
    (t : MulAction.orbitRel.Quotient G V → G) : ∃ f : V → G,
      (∀ (g : G) (x : V), f (g • x) = g * f x) ∧
        ∀ q : MulAction.orbitRel.Quotient G V, f q.out = t q := by
  have h (x : V) : ∃ g : G, g • (Quotient.mk (MulAction.orbitRel G V) x).out = x :=
    MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq _).symm)
  choose i hi using h
  have huniq {g g' : G} {x : V} (h : g • x = g' • x) : g = g' :=
    inv_mul_eq_one.1 (hfree _ x (by rw [mul_smul, ← h, inv_smul_smul]))
  refine ⟨fun x => i x * t (Quotient.mk _ x), fun g x => ?_, fun q => ?_⟩
  · have hq : Quotient.mk (MulAction.orbitRel G V) (g • x) = Quotient.mk _ x :=
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
    have h' : i (g • x) = g * i x := huniq (x := (Quotient.mk (MulAction.orbitRel G V) x).out) (by
      have h' := hi (g • x)
      rw [hq] at h'
      rw [h', mul_smul, hi])
    simp only
    rw [h', mul_assoc, hq]
  · have h' : i q.out = 1 := hfree _ q.out (by
      have h' := hi q.out
      rwa [Quotient.out_eq] at h')
    simp only
    rw [h', one_mul, Quotient.out_eq]

/-- For a free action, the complements of the partition into orbits are the partitions into the
fibers of the equivariant maps `f : V → G` with `f x₀ = 1`, for the representative `x₀` of a given
orbit. -/
theorem exists_eq_kerPartition (hfree : ∀ (g : G) (x : V), g • x = x → g = 1)
    (q₀ : MulAction.orbitRel.Quotient G V) {r : InvariantPartition G V}
    (hr : IsCompl r (orbitPartition G V)) : ∃ (f : V → G) (hf : ∀ (g : G) (x : V),
      f (g • x) = g * f x), f q₀.out = 1 ∧ r = kerPartition f hf := by
  obtain ⟨h₁, h₂⟩ := isCompl_orbitPartition_iff.1 hr
  choose u hu using fun q : MulAction.orbitRel.Quotient G V => h₂ q.out q₀.out
  obtain ⟨f, hf, hfu⟩ := exists_equivariant hfree fun q => (u q)⁻¹
  have hu₀ : u q₀ = 1 := hfree _ _ (h₁ _ _ (hu q₀))
  refine ⟨f, hf, by rw [hfu, hu₀, inv_one], ?_⟩
  -- the elements `u q • q.out` are in the block of the element `q₀.out`
  have hs (q : MulAction.orbitRel.Quotient G V) : Quotient.mk _ (u q • q.out) = q :=
    (Quotient.sound (MulAction.orbitRel_apply.2 ⟨u q, rfl⟩)).trans q.out_eq
  have hfs (q : MulAction.orbitRel.Quotient G V) : f (u q • q.out) = 1 := by
    rw [hf, hfu, mul_inv_cancel]
  refine (isAntichain_isCompl_orbitPartition.eq (isCompl_kerPartition hf) hr fun x y h => ?_).symm
  have h' : f x = f y := h
  rw [← smul_section_eq hf hs hfs x, ← smul_section_eq hf hs hfs y, h']
  exact r.2 _ _ _ (r.1.trans (hu _) (r.1.symm (hu _)))

/-- For a free action with `c` orbits, the partition into orbits has `|G| ^ (c - 1)` complements. -/
theorem natCard_isCompl_orbitPartition [Finite V] [Nonempty V]
    (hfree : ∀ (g : G) (x : V), g • x = x → g = 1) :
    Nat.card {r : InvariantPartition G V // IsCompl r (orbitPartition G V)} =
      Nat.card G ^ (Nat.card (MulAction.orbitRel.Quotient G V) - 1) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let q₀ : MulAction.orbitRel.Quotient G V := Quotient.mk _ x₀
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G V)
  obtain ⟨ext, hext₀, hext⟩ : ∃ ext : ({q // q ≠ q₀} → G) → MulAction.orbitRel.Quotient G V → G,
      (∀ t, ext t q₀ = 1) ∧ ∀ t (q : {q // q ≠ q₀}), ext t q.1 = t q :=
    ⟨fun t q => if h : q = q₀ then 1 else t ⟨q, h⟩, fun _ => dite_eq_left rfl,
      fun _ q => dite_eq_right q.2⟩
  choose F hF hFt using fun t : {q // q ≠ q₀} → G => exists_equivariant hfree (ext t)
  let Φ : ({q // q ≠ q₀} → G) → {r : InvariantPartition G V // IsCompl r (orbitPartition G V)} :=
    fun t => ⟨kerPartition (F t) (hF t), isCompl_kerPartition (hF t)⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro t t' h
      funext q
      have h' : F t' ((t q)⁻¹ • q.1.out) = F t' q₀.out := by
        have h₀ : (kerPartition (F t) (hF t)).1 ((t q)⁻¹ • q.1.out) q₀.out := by
          change F t _ = F t _
          rw [hF, hFt, hFt, hext₀, hext, inv_mul_cancel]
        rw [show kerPartition (F t) (hF t) = kerPartition (F t') (hF t') from
          congrArg Subtype.val h] at h₀
        exact h₀
      rw [hF, hFt, hFt, hext₀, hext, inv_mul_eq_one] at h'
      exact h'
    · rintro ⟨r, hr⟩
      obtain ⟨f, hf, hf₀, rfl⟩ := exists_eq_kerPartition hfree q₀ hr
      let t : {q // q ≠ q₀} → G := fun q => f q.1.out
      have h (x : V) : F t x = f x := by
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact
          (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G V) x)).symm)
        change g • (Quotient.mk (MulAction.orbitRel G V) x).out = x at hg
        rw [← hg, hF, hf, hFt]
        congr 1
        by_cases hq : (Quotient.mk _ x : MulAction.orbitRel.Quotient G V) = q₀
        · rw [hq, hext₀, hf₀]
        · exact hext t ⟨_, hq⟩
      refine ⟨t, Subtype.ext (Subtype.ext (Setoid.ext fun x y => ?_))⟩
      change F t x = F t y ↔ f x = f y
      rw [h, h]
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_fun,
    Nat.card_eq_fintype_card (α := {q // q ≠ q₀}), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient G V)]

/-- **The Möbius number of the invariant partitions for a free action.** Let the group `G`
act freely on the finite set `V ≠ ∅` with `c` orbits. The Möbius number of the lattice of the
invariant partitions is `(-|G|) ^ (c - 1) (c - 1)!` times the Möbius number of the lattice of the
subgroups of `G`. -/
theorem mu_invariantPartition_of_free [Finite V] [Nonempty V] (k : Type*) [CommRing k]
    [LocallyFiniteOrder (InvariantPartition G V)] [DecidableEq (InvariantPartition G V)]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    (hfree : ∀ (g : G) (x : V), g • x = x → g = 1) :
    mu k (⊥ : InvariantPartition G V) ⊤ =
      (-(Nat.card G : k)) ^ (Nat.card (MulAction.orbitRel.Quotient G V) - 1) *
        ((Nat.card (MulAction.orbitRel.Quotient G V) - 1)! : k) * mu k (⊥ : Subgroup G) ⊤ := by
  classical
  have := Fintype.ofFinite (InvariantPartition G V)
  have := Fintype.ofFinite (Setoid (MulAction.orbitRel.Quotient G V))
  let := Fintype.toLocallyFiniteOrder (α := Setoid (MulAction.orbitRel.Quotient G V))
  obtain ⟨x₀⟩ := ‹Nonempty V›
  set c := Nat.card (MulAction.orbitRel.Quotient G V) with hc
  rw [mu_bot_top_eq_sum_isCompl_of_isAntichain (z := orbitPartition G V) k
    isAntichain_isCompl_orbitPartition]
  have key : ∀ r ∈ univ.filter fun r : InvariantPartition G V => IsCompl r (orbitPartition G V),
      mu k ⊥ r * mu k r ⊤ = (-1) ^ (c - 1) * ((c - 1)! : k) * mu k (⊥ : Subgroup G) ⊤ := by
    intro r hr
    let q₀ : MulAction.orbitRel.Quotient G V := Quotient.mk _ x₀
    obtain ⟨f, hf, hf₀, rfl⟩ := exists_eq_kerPartition hfree q₀ (mem_filter.1 hr).2
    have hs (q : MulAction.orbitRel.Quotient G V) :
        Quotient.mk _ ((f q.out)⁻¹ • q.out) = q :=
      (Quotient.sound (MulAction.orbitRel_apply.2 ⟨_, rfl⟩)).trans q.out_eq
    have hfs (q : MulAction.orbitRel.Quotient G V) : f ((f q.out)⁻¹ • q.out) = 1 := by
      rw [hf, inv_mul_cancel]
    rw [mu_eq_mu_of_Iic_orderIso k (iicKerPartitionOrderIso hf hs hfs),
      mu_eq_mu_of_Ici_orderIso k (iciKerPartitionOrderIso hf hf₀), mu_bot_top_setoid]
  rw [sum_congr rfl key, sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    natCard_isCompl_orbitPartition hfree, nsmul_eq_mul, neg_pow (Nat.card G : k)]
  push_cast
  ring

end Free

end TopComb
