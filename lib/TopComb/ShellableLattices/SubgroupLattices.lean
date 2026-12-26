module

public import Mathlib.Data.SetLike.Fintype
public import TopComb.CohenMacaulay.Purity
public import TopComb.CohenMacaulay.Shellable
public import TopComb.ShellableLattices.GradedPosets
public import TopComb.ShellableLattices.LeftModular
public import TopComb.SupersolvableGroups.Iwasawa

/-!
# The lattice of the subgroups of a finite group

A. Björner proved that the lattice of the subgroups of a finite group `G` is shellable if and only
if `G` is supersolvable. In this file "shellable" means that the order complex is pure and
shellable.

If `G` is supersolvable, it has a series of normal subgroups with quotients of prime order. Normal
subgroups are left modular elements of the lattice of the subgroups, so
`TopComb.ShellableLattices.IsLeftModularChain.isELLabeling` applies. Conversely, if the order
complex is shellable, or only Cohen–Macaulay over some nontrivial commutative ring, then it is pure,
and `G` is supersolvable by Iwasawa's theorem, `TopComb.isSupersolvable_iff_exists_rank`.

## Main results

* `TopComb.ShellableLattices.isLeftModular_of_normal`: normal subgroups are left modular.
* `TopComb.ShellableLattices.isShellable_subgroups`: if `G` is supersolvable, the order complex of
  the lattice of all subgroups is shellable; the dimension is the number of the prime factors of
  the order of `G`, counted with multiplicity.
* `TopComb.ShellableLattices.isShellable_properSubgroups`: the same for the subgroups different from
  `⊥` and `⊤`, where the dimension is smaller by two.
* `TopComb.ShellableLattices.isSupersolvable_iff_isPureOfRank`: **Iwasawa's theorem**, `G` is
  supersolvable if and only if all maximal chains of subgroups have the same length.
* `TopComb.ShellableLattices.isSupersolvable_iff_isShellable`,
  `TopComb.ShellableLattices.isSupersolvable_iff_isCohenMacaulay`,
  `TopComb.ShellableLattices.isSupersolvable_iff_isHomotopyCohenMacaulay`: **Björner's theorem** for
  the lattice of all subgroups.
* `TopComb.ShellableLattices.isSupersolvable_iff_isShellable_proper`,
  `TopComb.ShellableLattices.isSupersolvable_iff_isCohenMacaulay_proper`,
  `TopComb.ShellableLattices.isSupersolvable_iff_isHomotopyCohenMacaulay_proper`: the same for the
  subgroups different from `⊥` and `⊤`.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* K. Iwasawa, *Über die endlichen Gruppen und die Verbände ihrer Untergruppen*, J. Fac. Sci. Imp.
  Univ. Tokyo Sect. I 4 (1941), 171–199.
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
  TopComb.SimplicialTopology
open scoped ArithmeticFunction.Omega Pointwise

universe u

namespace TopComb.ShellableLattices

variable {G : Type u} [Group G]

/-- The poset of the subgroups of `G` that are different from `⊥` and `⊤`. -/
abbrev ProperSubgroups (G : Type u) [Group G] : Type u := {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤}

/-- **Normal subgroups are left modular** elements of the lattice of the subgroups. -/
theorem isLeftModular_of_normal (N : Subgroup G) [N.Normal] : IsLeftModular N := by
  intro A C hAC
  refine le_antisymm (fun g hg => ?_)
    (le_inf (sup_le_sup_left inf_le_left A) (sup_le hAC inf_le_right))
  obtain ⟨hg, hgC⟩ := Subgroup.mem_inf.1 hg
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hg
  obtain ⟨a, ha, n, hn, rfl⟩ := Set.mem_mul.1 hg
  exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right
    (Subgroup.mem_inf.2 ⟨hn, (C.mul_mem_cancel_left (hAC ha)).1 hgC⟩))

variable [Finite G]

/-- The lattice of the subgroups of a finite supersolvable group has a maximal chain of left modular
elements, which are normal subgroups. -/
theorem exists_isLeftModularChain (h : IsSupersolvable G) :
    ∃ (N : ℕ → Subgroup G) (n : ℕ), (∀ i, (N i).Normal) ∧ IsLeftModularChain N n := by
  obtain ⟨N, n, hN, h₀, h₁, hp⟩ := h.exists_primeSeries
  exact ⟨N, n, hN, h₀, h₁, fun i hi => covBy_of_prime_relIndex (hp i hi).1 (hp i hi).2,
    fun i _ => haveI := hN i; isLeftModular_of_normal (N i)⟩

/-! ### Purity -/

/-- If `G` is supersolvable, the lattice of the subgroups is pure. The dimension of the order
complex is the number of the prime factors of the order of `G`, counted with multiplicity. -/
theorem isPure_subgroups (h : IsSupersolvable G) :
    (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex.IsPure (Ω (Nat.card G)) := by
  obtain ⟨g, hg⟩ := exists_gradeOrder (r := fun A : Subgroup G => Ω (Nat.card A))
    fun _ _ => h.cardFactors_covBy
  have := Order.isPure_orderComplex_of_boundedOrder (P := Subgroup G)
  have h₁ : grade ℕ (⊤ : Subgroup G) = Ω (Nat.card G) := by
    rw [← Subgroup.card_top (G := G)]
    exact hg ⊤
  have h₀ : grade ℕ (⊥ : Subgroup G) = 0 := (hg ⊥).trans (by simp)
  rwa [h₁, h₀, Nat.sub_zero] at this

/-- **Iwasawa's theorem.** A finite group is supersolvable if and only if all maximal chains of
subgroups have the same length. -/
theorem isSupersolvable_iff_isPureOfRank :
    IsSupersolvable G ↔ ∃ d, IsPureOfRank (Subgroup G) d :=
  isSupersolvable_iff_exists_rank.trans exists_isPureOfRank_iff.symm

/-- In a finite supersolvable group, every maximal chain of subgroups has `n + 1` members, where `n`
is the number of the prime factors of the order of `G`, counted with multiplicity. -/
theorem isPureOfRank_subgroups (h : IsSupersolvable G) :
    IsPureOfRank (Subgroup G) (Ω (Nat.card G)) :=
  isPureOfRank_iff_isPure.2 (isPure_subgroups h)

/-- A finite group is supersolvable if the order complex of the lattice of its subgroups is pure. -/
theorem isSupersolvable_of_isPure {d : ℕ}
    (h : (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex.IsPure d) :
    IsSupersolvable G :=
  isSupersolvable_iff_isPureOfRank.2 ⟨d, isPureOfRank_iff_isPure.2 h⟩

/-- A finite group is supersolvable if the order complex of the poset of its subgroups different
from `⊥` and `⊤` is pure. -/
theorem isSupersolvable_of_isPure_proper {d : ℕ}
    (h : (orderComplex (ProperSubgroups G)).toPreAbstractSimplicialComplex.IsPure d) :
    IsSupersolvable G := by
  classical
  by_cases hne : Nonempty (ProperSubgroups G)
  · exact isSupersolvable_of_isPure (isPure_orderComplex_of_properPart
      (ι := OrderEmbedding.subtype _) (fun x => by simp) h)
  · -- there are at most two subgroups
    refine isSupersolvable_iff_exists_rank.2 ⟨fun A => if A = ⊥ then 0 else 1, fun A B hAB => ?_⟩
    have hB : B ≠ ⊥ := (bot_le.trans_lt hAB.lt).ne'
    have hA : A = ⊥ := by
      by_contra hA
      exact hne ⟨⟨A, hA, (hAB.lt.trans_le le_top).ne⟩⟩
    simp [hA, hB]

/-- If the finite supersolvable group `G` has a subgroup different from `⊥` and `⊤`, the number of
the prime factors of the order of `G` is at least two. -/
theorem two_le_cardFactors [Nonempty (ProperSubgroups G)] (h : IsSupersolvable G) :
    2 ≤ Ω (Nat.card G) := by
  classical
  obtain ⟨H⟩ := ‹Nonempty (ProperSubgroups G)›
  have hc : ({⊥, H.1, ⊤} : Finset (Subgroup G)) ∈ orderComplex (Subgroup G) := by
    refine mem_orderComplex_iff'.2 ⟨Finset.insert_nonempty _ _, ?_⟩
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp
  have := (isPure_subgroups h).card_le hc
  rw [Finset.card_insert_of_notMem, Finset.card_pair H.2.2] at this
  · omega
  · simpa using ⟨H.2.1.symm,
      fun e : (⊥ : Subgroup G) = ⊤ => H.2.1 (le_bot_iff.1 (le_top.trans e.ge))⟩

/-! ### Shellability -/

/-- **The poset of the subgroups different from `⊥` and `⊤`** of a finite supersolvable group is
shellable. If the order of `G` has `d + 2` prime factors, counted with multiplicity, the dimension
is `d`. -/
theorem isShellable_properSubgroups (h : IsSupersolvable G) {d : ℕ}
    (hd : Ω (Nat.card G) = d + 2) :
    (orderComplex (ProperSubgroups G)).toPreAbstractSimplicialComplex.IsShellable d := by
  by_cases hne : Nonempty (ProperSubgroups G)
  · have hι : ∀ x : Subgroup G, (∃ p, OrderEmbedding.subtype
        (fun H : Subgroup G => H ≠ ⊥ ∧ H ≠ ⊤) p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤ := fun x => by simp
    obtain ⟨N, n, -, hN⟩ := exists_isLeftModularChain h
    exact isShellable_iff_isNonpureShellable.2 ⟨hN.isNonpureShellable_orderComplex hι,
      isPure_properPart_of_isPure hι (hd ▸ isPure_subgroups h)⟩
  · have := not_nonempty_iff.1 hne
    exact isShellable_orderComplex_of_isEmpty

/-- **The lattice of the subgroups of a finite supersolvable group is shellable.** The dimension of
the order complex is the number of the prime factors of the order of `G`, counted with multiplicity.
-/
theorem isShellable_subgroups (h : IsSupersolvable G) :
    (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex.IsShellable (Ω (Nat.card G)) := by
  classical
  by_cases hne : Nonempty (ProperSubgroups G)
  · have hι : ∀ x : Subgroup G, (∃ p, OrderEmbedding.subtype
        (fun H : Subgroup G => H ≠ ⊥ ∧ H ≠ ⊤) p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤ := fun x => by simp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (two_le_cardFactors h)
    rw [hd]
    exact isShellable_orderComplex_of_properPart hι (isShellable_properSubgroups h hd)
  · -- the subgroups form a chain
    have hall : ∀ A : Subgroup G, A = ⊥ ∨ A = ⊤ := fun A => by
      by_contra! hA
      exact hne ⟨⟨A, hA⟩⟩
    have htot : ∀ A B : Subgroup G, A ≤ B ∨ B ≤ A := fun A B => by
      rcases hall A with rfl | rfl
      · exact .inl bot_le
      · exact .inr le_top
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Subgroup G)).ne'
    have hs := isShellable_orderComplex_of_total hd htot
    have h₁ := isPureOfRank_iff_isPure.2 hs.isPure
    have h₂ := isPureOfRank_subgroups h
    obtain ⟨C, hC, -⟩ := (IsChain.empty (r := (· ≤ ·)) (α := Subgroup G)).exists_maxChain
    have : d = Ω (Nat.card G) := by
      have := (h₁ C hC).symm.trans (h₂ C hC)
      omega
    exact this ▸ hs

/-! ### Björner's theorem -/

/-- **Björner's theorem.** The lattice of the subgroups of a finite group `G` is shellable if and
only if `G` is supersolvable. -/
theorem isSupersolvable_iff_isShellable : IsSupersolvable G ↔
    ∃ d, (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex.IsShellable d :=
  ⟨fun h => ⟨_, isShellable_subgroups h⟩, fun ⟨_, h⟩ => isSupersolvable_of_isPure h.isPure⟩

/-- **Björner's theorem for the poset of the subgroups different from `⊥` and `⊤`**: it is shellable
if and only if the finite group `G` is supersolvable. -/
theorem isSupersolvable_iff_isShellable_proper : IsSupersolvable G ↔
    ∃ d, (orderComplex (ProperSubgroups G)).toPreAbstractSimplicialComplex.IsShellable d := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => isSupersolvable_of_isPure_proper h.isPure⟩
  by_cases hne : Nonempty (ProperSubgroups G)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (two_le_cardFactors h)
    exact ⟨d, isShellable_properSubgroups h hd⟩
  · have := not_nonempty_iff.1 hne
    exact ⟨0, isShellable_orderComplex_of_isEmpty⟩

section CohenMacaulay

variable [DecidableEq (Subgroup G)]

omit [Finite G] in
/-- The number of elements of the chains of a finite poset is bounded. -/
theorem exists_isPure_of_isCohenMacaulay {R : Type*} [CommRing R] [Nontrivial R] {P : Type*}
    [PartialOrder P] [Finite P] [DecidableEq P]
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) :
    ∃ d, (orderComplex P).toPreAbstractSimplicialComplex.IsPure d := by
  have := Fintype.ofFinite P
  exact h.exists_isPure fun τ _ => τ.card_le_univ

/-- **Björner's theorem**: the lattice of the subgroups of a finite group `G` is Cohen–Macaulay over
the nontrivial commutative ring `R` if and only if `G` is supersolvable. -/
theorem isSupersolvable_iff_isCohenMacaulay (R : Type*) [CommRing R] [Nontrivial R] :
    IsSupersolvable G ↔
      IsCohenMacaulay R (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex :=
  ⟨fun h => isCohenMacaulay_of_isShellable (isShellable_subgroups h), fun h =>
    let ⟨_, hd⟩ := exists_isPure_of_isCohenMacaulay h
    isSupersolvable_of_isPure hd⟩

/-- **Björner's theorem**: the lattice of the subgroups of a finite group `G` is homotopy
Cohen–Macaulay if and only if `G` is supersolvable. -/
theorem isSupersolvable_iff_isHomotopyCohenMacaulay : IsSupersolvable G ↔
    IsHomotopyCohenMacaulay (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex :=
  ⟨fun h => isHomotopyCohenMacaulay_of_isShellable (isShellable_subgroups h),
    fun h => (isSupersolvable_iff_isCohenMacaulay ℤ).2 h.isCohenMacaulay⟩

/-- **Björner's theorem for the poset of the subgroups different from `⊥` and `⊤`**: it is
Cohen–Macaulay over the nontrivial commutative ring `R` if and only if the finite group `G` is
supersolvable. -/
theorem isSupersolvable_iff_isCohenMacaulay_proper (R : Type*) [CommRing R] [Nontrivial R] :
    IsSupersolvable G ↔
      IsCohenMacaulay R (orderComplex (ProperSubgroups G)).toPreAbstractSimplicialComplex :=
  ⟨fun h => let ⟨_, hd⟩ := isSupersolvable_iff_isShellable_proper.1 h
    isCohenMacaulay_of_isShellable hd, fun h =>
    let ⟨_, hd⟩ := exists_isPure_of_isCohenMacaulay h
    isSupersolvable_of_isPure_proper hd⟩

/-- **Björner's theorem for the poset of the subgroups different from `⊥` and `⊤`**: it is homotopy
Cohen–Macaulay if and only if the finite group `G` is supersolvable. -/
theorem isSupersolvable_iff_isHomotopyCohenMacaulay_proper : IsSupersolvable G ↔
    IsHomotopyCohenMacaulay
      (orderComplex (ProperSubgroups G)).toPreAbstractSimplicialComplex :=
  ⟨fun h => let ⟨_, hd⟩ := isSupersolvable_iff_isShellable_proper.1 h
    isHomotopyCohenMacaulay_of_isShellable hd,
    fun h => (isSupersolvable_iff_isCohenMacaulay_proper ℤ).2 h.isCohenMacaulay⟩

end CohenMacaulay

end TopComb.ShellableLattices
