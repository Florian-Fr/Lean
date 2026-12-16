module

public import TopComb.TopObstruction.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Equivariant cochains on ordered faces and the transfer

A group `G` acts on a vertex type `U`, hence on ordered faces `x : Fin k → U` pointwise. A
cochain `e : (Fin k → U) → ℤ` is *`χ`-equivariant on `H`* for a character `χ : G →* ℤˣ` and a
subgroup `H` if `e (g • x) = χ g · e x` for `g ∈ H` (`IsEqv`).

* `IsEqv.cobdry`: the coboundary of an equivariant cochain is equivariant;
* `transfer P χ e`: `x ↦ ∑_{gP ∈ G/P} χ g · e (g⁻¹ • x)`, well defined on cosets for
  `P`-equivariant `e`; it commutes with the coboundary (`cobdry_transfer`), is `G`-equivariant
  (`isEqv_transfer`), and multiplies a `G`-equivariant cochain by the index (`transfer_of_isEqv`);
* `exists_isEqv_cobdry_eq`: if for every prime `p` a `G`-equivariant cochain `c` is the coboundary
  of a cochain that is equivariant on a subgroup of index prime to `p`, then `c` is the coboundary
  of a `G`-equivariant cochain (the transfer argument of Karasev and Skopenkov, arXiv:1605.05141,
  §3.2).
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

variable {G U : Type*} [Group G] [MulAction G U]

/-- `e` is `χ`-equivariant on `H`: `e (g • x) = χ g · e x` for `g ∈ H`. -/
def IsEqv {k : ℕ} (H : Subgroup G) (χ : G →* ℤˣ) (e : (Fin k → U) → ℤ) : Prop :=
  ∀ g ∈ H, ∀ x : Fin k → U, e (fun i => g • x i) = (χ g : ℤ) * e x

theorem IsEqv.cobdry [DecidableEq U] {k : ℕ} {H : Subgroup G} {χ : G →* ℤˣ}
    {e : (Fin (k + 1) → U) → ℤ} (he : IsEqv H χ e) : IsEqv H χ (cobdry e) := by
  intro g hg x
  simp only [TopObstruction.cobdry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := he g hg (x ∘ j.succAbove)
  simp only [Function.comp_def] at this ⊢
  rw [this]
  ring

theorem IsEqv.add {k : ℕ} {H : Subgroup G} {χ : G →* ℤˣ} {e e' : (Fin k → U) → ℤ}
    (he : IsEqv H χ e) (he' : IsEqv H χ e') : IsEqv H χ (e + e') := by
  intro g hg x
  simp only [Pi.add_apply, he g hg x, he' g hg x]
  ring

theorem IsEqv.zsmul {k : ℕ} {H : Subgroup G} {χ : G →* ℤˣ} {e : (Fin k → U) → ℤ}
    (he : IsEqv H χ e) (a : ℤ) : IsEqv H χ (a • e) := by
  intro g hg x
  simp only [Pi.smul_apply, smul_eq_mul, he g hg x]
  ring

theorem IsEqv.sum {k : ℕ} {H : Subgroup G} {χ : G →* ℤˣ} {ι : Type*} (s : Finset ι)
    {e : ι → (Fin k → U) → ℤ} (he : ∀ i ∈ s, IsEqv H χ (e i)) :
    IsEqv H χ (∑ i ∈ s, e i) := by
  intro g hg x
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => he i hi g hg x

theorem IsEqv.mono {k : ℕ} {H H' : Subgroup G} {χ : G →* ℤˣ} {e : (Fin k → U) → ℤ}
    (he : IsEqv H χ e) (h : H' ≤ H) : IsEqv H' χ e :=
  fun g hg x => he g (h hg) x

theorem cobdry_add [DecidableEq U] {k : ℕ} (e e' : (Fin (k + 1) → U) → ℤ) :
    cobdry (e + e') = cobdry e + cobdry e' := by
  funext x
  simp only [TopObstruction.cobdry, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cobdry_zsmul [DecidableEq U] {k : ℕ} (a : ℤ) (e : (Fin (k + 1) → U) → ℤ) :
    cobdry (a • e) = a • cobdry e := by
  funext x
  simp only [TopObstruction.cobdry, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cobdry_sum [DecidableEq U] {k : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → (Fin (k + 1) → U) → ℤ) : cobdry (∑ i ∈ s, e i) = ∑ i ∈ s, cobdry (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext x
    simp [TopObstruction.cobdry]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cobdry_add, ih]

/-! ## The transfer -/

section Transfer

variable [Fintype G]

open scoped Classical in
/-- The transfer `x ↦ ∑_{gP ∈ G/P} χ g · e (g⁻¹ • x)`, with a representative for each coset. -/
def transfer {k : ℕ} (P : Subgroup G) (χ : G →* ℤˣ) (e : (Fin k → U) → ℤ) (x : Fin k → U) :
    ℤ :=
  ∑ q : G ⧸ P, (χ q.out : ℤ) * e (fun i => q.out⁻¹ • x i)

omit [Fintype G] in
theorem coe_chi_mul_inv (χ : G →* ℤˣ) (g : G) : (χ g : ℤ) * (χ g⁻¹ : ℤ) = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

theorem cobdry_transfer [DecidableEq U] {k : ℕ} (P : Subgroup G) (χ : G →* ℤˣ)
    (e : (Fin (k + 1) → U) → ℤ) : cobdry (transfer P χ e) = transfer P χ (cobdry e) := by
  classical
  funext x
  simp only [TopObstruction.cobdry, transfer, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_def]
  ring

theorem transfer_of_isEqv {k : ℕ} (P : Subgroup G) {χ : G →* ℤˣ} {c : (Fin k → U) → ℤ}
    (hc : IsEqv ⊤ χ c) (x : Fin k → U) : transfer P χ c x = (P.index : ℤ) * c x := by
  classical
  have h : ∀ q : G ⧸ P, (χ q.out : ℤ) * c (fun i => q.out⁻¹ • x i) = c x := by
    intro q
    rw [hc _ (Subgroup.mem_top _), ← mul_assoc, coe_chi_mul_inv, one_mul]
  simp only [transfer]
  rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]

theorem isEqv_transfer {k : ℕ} {P : Subgroup G} {χ : G →* ℤˣ} {e : (Fin k → U) → ℤ}
    (he : IsEqv P χ e) : IsEqv ⊤ χ (transfer P χ e) := by
  classical
  intro g _ x
  simp only [transfer, Finset.mul_sum]
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_).symm
  -- the representative of `g • q` is `g * q.out * h` with `h ∈ P`
  obtain ⟨⟨h, hP⟩, hout⟩ := QuotientGroup.mk_out_eq_mul P (g * q.out)
  have hq : (MulAction.toPerm g q : G ⧸ P) = QuotientGroup.mk (g * q.out) := by
    rw [MulAction.toPerm_apply]
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hx : (fun i => (g * q.out * h)⁻¹ • g • x i) = fun i => h⁻¹ • (q.out⁻¹ • x i) := by
    funext i
    simp only [mul_inv_rev, mul_smul, inv_smul_smul]
  rw [hq, hout, hx, he _ (P.inv_mem hP), map_mul, map_mul]
  push_cast
  have := coe_chi_mul_inv χ h
  linear_combination (-(χ g : ℤ) * (χ q.out : ℤ) * e (fun i => q.out⁻¹ • x i)) * this

/-- **The transfer argument.** If `G` is finite, `c` is `G`-equivariant, and for every prime `p`
there is a subgroup `P` of index prime to `p` and a `P`-equivariant cochain whose coboundary is
`c`, then `c` is the coboundary of a `G`-equivariant cochain. -/
theorem exists_isEqv_cobdry_eq [DecidableEq U] {k : ℕ} {χ : G →* ℤˣ}
    {c : (Fin (k + 2) → U) → ℤ} (hc : IsEqv ⊤ χ c)
    (hP : ∀ p : ℕ, p.Prime → ∃ P : Subgroup G, ¬ p ∣ P.index ∧
      ∃ e : (Fin (k + 1) → U) → ℤ, IsEqv P χ e ∧ cobdry e = c) :
    ∃ e : (Fin (k + 1) → U) → ℤ, IsEqv ⊤ χ e ∧ cobdry e = c := by
  classical
  choose! P hPp e he hec using hP
  let ι := {p : ℕ // p.Prime}
  let f : ι → ℤ := fun p => ((P p.1).index : ℤ)
  -- the indices generate the unit ideal
  have hI : Ideal.span (Set.range f) = ⊤ := by
    by_contra hI
    set n := Submodule.IsPrincipal.generator (Ideal.span (Set.range f)) with hn
    have hspan : Ideal.span {n} = Ideal.span (Set.range f) :=
      Submodule.IsPrincipal.span_singleton_generator _
    have hnu : ¬ IsUnit n := fun hu =>
      hI (by rw [← hspan, Ideal.span_singleton_eq_top]; exact hu)
    have hn1 : n.natAbs ≠ 1 := fun h => hnu (Int.isUnit_iff_natAbs_eq.2 h)
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hmem : f ⟨p, hp⟩ ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
    rw [← hspan, Ideal.mem_span_singleton] at hmem
    have h := (Int.natCast_dvd.2 hpn).trans hmem
    exact hPp p hp (Int.natCast_dvd_natCast.1 h)
  have h1 : (1 : ℤ) ∈ Ideal.span (Set.range f) := hI ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  refine ⟨∑ p ∈ a.support, a p • transfer (P p.1) χ (e p.1), ?_, ?_⟩
  · exact IsEqv.sum _ fun p _ => (isEqv_transfer (he p.1 p.2)).zsmul _
  · rw [cobdry_sum]
    funext x
    have hx : ∀ p ∈ a.support, (cobdry (a p • transfer (P p.1) χ (e p.1))) x =
        a p * f p * c x := by
      intro p _
      rw [cobdry_zsmul, cobdry_transfer, hec p.1 p.2]
      simp only [Pi.smul_apply, smul_eq_mul, transfer_of_isEqv _ hc, f]
      ring
    rw [Finset.sum_apply, Finset.sum_congr rfl hx, ← Finset.sum_mul]
    have : ∑ p ∈ a.support, a p * f p = 1 := by
      rw [← ha, Finsupp.sum]
      simp only [smul_eq_mul]
    rw [this, one_mul]

/-- **The transfer argument on an invariant set of ordered faces.** As
`exists_isEqv_cobdry_eq`, with the coboundary equations required only on a `G`-invariant set `T`
of ordered faces. -/
theorem exists_isEqv_cobdry_eq_on [DecidableEq U] {k : ℕ} {χ : G →* ℤˣ}
    {T : Set (Fin (k + 2) → U)} (hT : ∀ (g : G), ∀ x ∈ T, (fun i => g • x i) ∈ T)
    {c : (Fin (k + 2) → U) → ℤ} (hc : IsEqv ⊤ χ c)
    (hP : ∀ p : ℕ, p.Prime → ∃ P : Subgroup G, ¬ p ∣ P.index ∧
      ∃ e : (Fin (k + 1) → U) → ℤ, IsEqv P χ e ∧ ∀ x ∈ T, cobdry e x = c x) :
    ∃ e : (Fin (k + 1) → U) → ℤ, IsEqv ⊤ χ e ∧ ∀ x ∈ T, cobdry e x = c x := by
  classical
  choose! P hPp e he hec using hP
  let ι := {p : ℕ // p.Prime}
  let f : ι → ℤ := fun p => ((P p.1).index : ℤ)
  have hI : Ideal.span (Set.range f) = ⊤ := by
    by_contra hI
    set n := Submodule.IsPrincipal.generator (Ideal.span (Set.range f)) with hn
    have hspan : Ideal.span {n} = Ideal.span (Set.range f) :=
      Submodule.IsPrincipal.span_singleton_generator _
    have hnu : ¬ IsUnit n := fun hu =>
      hI (by rw [← hspan, Ideal.span_singleton_eq_top]; exact hu)
    have hn1 : n.natAbs ≠ 1 := fun h => hnu (Int.isUnit_iff_natAbs_eq.2 h)
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hmem : f ⟨p, hp⟩ ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
    rw [← hspan, Ideal.mem_span_singleton] at hmem
    have h := (Int.natCast_dvd.2 hpn).trans hmem
    exact hPp p hp (Int.natCast_dvd_natCast.1 h)
  have h1 : (1 : ℤ) ∈ Ideal.span (Set.range f) := hI ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  refine ⟨∑ p ∈ a.support, a p • transfer (P p.1) χ (e p.1), ?_, fun x hx => ?_⟩
  · exact IsEqv.sum _ fun p _ => (isEqv_transfer (he p.1 p.2)).zsmul _
  · rw [cobdry_sum]
    have hx' : ∀ p ∈ a.support, (cobdry (a p • transfer (P p.1) χ (e p.1))) x =
        a p * f p * c x := by
      intro p _
      rw [cobdry_zsmul, cobdry_transfer]
      have htr : transfer (P p.1) χ (cobdry (e p.1)) x = transfer (P p.1) χ c x := by
        simp only [transfer]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hec p.1 p.2 _ (hT _ x hx)]
      simp only [Pi.smul_apply, smul_eq_mul, htr, transfer_of_isEqv _ hc, f]
      ring
    rw [Finset.sum_apply, Finset.sum_congr rfl hx', ← Finset.sum_mul]
    have : ∑ p ∈ a.support, a p * f p = 1 := by
      rw [← ha, Finsupp.sum]
      simp only [smul_eq_mul]
    rw [this, one_mul]

end Transfer

end TopComb.TopObstruction
