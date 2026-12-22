module

public import TopComb.Mackey.Green
public import TopComb.Mackey.SpanAction
public import TopComb.BurnsideRing.Localization
public import TopComb.Mackey.Hyperelementary

/-!
# Chapter IV, Section 9: induction theory (finite groups)

T. tom Dieck, *Transformation Groups*, IV §9, pp. 279–283, for a finite group `G`. Mackey
functors are those of II (9.2), (9.3) on the category of finite `G`-sets
(`TopComb.MackeyFunctor G` on `Action FintypeCat G`); the book's functors on the induction
category `Ω(G)` restrict to these for finite `G` (pp. 277–278). A pairing is
`TopComb.MackeyPairing`, a Green functor `TopComb.GreenFunctor`, a module over it
`TopComb.GreenModule`.

In (9.1), (9.2) an induction system `Σ = (G/H_j | j ∈ J)` is a finite family of subgroups and
`G/G` a terminal `G`-set `P` (`TopComb.MackeyFunctor.systemInduction`, `systemRestriction`). In
(9.3)–(9.5) and (9.7) it is given as the finite `G`-set `T = ⊔_j G/H_j`: by additivity,
`⊕_j M(G/H_j) = M(T)`, the induction map `p(Σ)` is `π_* : M(T) → M(P)` and the restriction map
`i(Σ)` is `π^*`, for `π : T → P`. The orbits `G/L_α` of `T × G/H` decompose `M(T × G/H)`, and
`p(Σ, G/H)`, `i(Σ, G/H)` of (9.3), (9.4) are `pr_*`, `pr^*` for the projection
`pr : T × G/H → G/H`; (9.5) is stated for every finite `G`-set `S` in place of `G/H`.

In (9.6) and (9.9)–(9.12) the homogeneous space `G/H` is `TopComb.FinGSet.quotObj G H`. An
induction set is a finite set `E` of conjugacy classes `(H)` (`OrbitType G`) with
`⊕_{(H) ∈ E} U(G/H) → U(G/G)` onto (`TopComb.MackeyFunctor.IsInductionSet`), ordered by
`TopComb.InductionLE` (p. 281). For the universal Green functor, `U(G/G) = A(G; G/G)` is
`A(G; P)` for a one-point `G`-set `P`, identified with `A(G)` (`TopComb.BurnsideOver.pointEquiv`).
-/

@[expose] public section

open CategoryTheory Limits MulAction TopComb TopComb.BurnsideRing
open scoped Pointwise

namespace TomDieck

section Green

universe u v w

variable {G : Type u} [Group G]

/-- **IV(9.5)** for finite `G`: let the induction system `T` (with `π : T → P = G/G`) be
projective for the Green functor `U`, i.e. `p(Σ) = π_* : U(T) → U(P)` is surjective. Then for
every `U`-module `M` and every finite `G`-set `S`, the induction map
`p(Σ, S) = pr_* : M(T × S) → M(S)` is split surjective and the restriction map
`i(Σ, S) = pr^* : M(S) → M(T × S)` is split injective. -/
theorem proposition_IV_9_5 {U : GreenFunctor.{u, v, w} G} {M : MackeyFunctor.{u, v, w} G}
    (A : GreenModule U M) {T S P : Action FintypeCat.{w} G} (hP : IsTerminal P)
    (hU : Function.Surjective (U.push (hP.from T))) {c : BinaryFan T S} (hc : IsLimit c) :
    (∃ q : M.obj S →+ M.obj c.pt, (M.push c.snd).comp q = AddMonoidHom.id _) ∧
      ∃ j : M.obj c.pt →+ M.obj S, j.comp (M.pull c.snd) = AddMonoidHom.id _ :=
  A.exists_splitting hP hU hc

/-- **IV(9.7)** for finite `G`: if the induction system `T` is projective for `U`, then for every
`U`-module `M` the sequence `M(T × T) → M(T) → M(G/G) → 0`, with the maps `p₂ - p₁` (induced by
the two projections) and `p = π_*`, is exact. -/
theorem proposition_IV_9_7 {U : GreenFunctor.{u, v, w} G} {M : MackeyFunctor.{u, v, w} G}
    (A : GreenModule U M) {T P : Action FintypeCat.{w} G} (hP : IsTerminal P)
    (hU : Function.Surjective (U.push (hP.from T))) {c : BinaryFan T T} (hc : IsLimit c) :
    Function.Exact (M.push c.snd - M.push c.fst) (M.push (hP.from T)) ∧
      Function.Surjective (M.push (hP.from T)) :=
  A.exact_push hP hU hc

section Expansion

open BurnsideOver BurnsideCat
attribute [local instance] FintypeCat.fintype

variable [Finite G]

/-- **IV(9.3)** (p. 280), for finite `G`: the identity of `T × S` (here as the class of the span
`S ← T × S = T × S` in `A(G; S × (T × S))`) expands in the basis as `Σ_α n_α [α]`, the `α` being
the transitive `G`-sets `G/L_α → T × S`, and the induction map
`p(Σ, S) : (x_α) ↦ Σ_α n_α α(2)_* x_α` composed with the restrictions `x ↦ (α^* x)_α` is the
projection `pr_* : M(T × S) → M(S)`. -/
theorem definition_IV_9_3 (M : MackeyFunctor.{u, v, u} G) {T S : Action FintypeCat.{u} G}
    {c : BinaryFan T S} (_hc : IsLimit c) :
    M.push c.snd =
      ∑ o ∈ (coeff (classOver c.pt.V (pairHom (toHom c.snd) (toHom (𝟙 c.pt))))).support,
      coeff (classOver c.pt.V (pairHom (toHom c.snd) (toHom (𝟙 c.pt)))) o •
        (M.push (MackeyFunctor.repFst o)).comp (M.pull (MackeyFunctor.repSnd o)) := by
  rw [← M.spanAct_eq_sum, M.spanAct_classOver, M.pull_id, AddMonoidHom.comp_id]

/-- **IV(9.4)** (p. 280), for finite `G`: with the same expansion `Σ_α n_α [α]` of the identity
of `T × S`, the restriction map `i(Σ, S) : x ↦ (α(2)^* x)_α` followed by `(x_α) ↦ Σ_α n_α α_* x_α`
is the projection `pr^* : M(S) → M(T × S)`. -/
theorem definition_IV_9_4 (M : MackeyFunctor.{u, v, u} G) {T S : Action FintypeCat.{u} G}
    {c : BinaryFan T S} (_hc : IsLimit c) :
    M.pull c.snd =
      ∑ o ∈ (coeff (classOver c.pt.V (pairHom (toHom (𝟙 c.pt)) (toHom c.snd)))).support,
      coeff (classOver c.pt.V (pairHom (toHom (𝟙 c.pt)) (toHom c.snd))) o •
        (M.push (MackeyFunctor.repFst o)).comp (M.pull (MackeyFunctor.repSnd o)) := by
  rw [← M.spanAct_eq_sum, M.spanAct_classOver, M.push_id, AddMonoidHom.id_comp]

end Expansion

end Green

variable {G : Type*} [Group G] [Finite G]

/-- **IV(9.8)** for finite `G`, before localizing: let `N` and `M` be finite sets of subgroups and
`p` a prime such that for every `L ≤ H ∈ N` each defining group `D` of `q(L, p)`
(`q(D, p) = q(L, p)`, `p ∤ |WD|`) is subconjugate to a member of `M`. Then
`Ke(N) + Im(M)` contains an integer `n` prime to `p`: `n = x + Σ_{K ∈ M} e^G_K(y_K)` with
`r^G_H(x) = 0` for all `H ∈ N`. Hence `Ke(N) + Im(M(p)) = A(G)_(p)`. -/
theorem proposition_IV_9_8 {p : ℕ} [Fact p.Prime] (N M : Finset (Subgroup G))
    (hM : ∀ H ∈ N, ∀ L ≤ H, ∀ D : Subgroup G, ¬ p ∣ Nat.card D.WeylGroup →
      primeIdeal D p = primeIdeal L p → ∃ K ∈ M, ∃ g : G, MulAut.conj g • D ≤ K) :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∃ x : BurnsideRing G, (∀ H ∈ N, res H.subtype x = 0) ∧
      ∃ y : ∀ K : Subgroup G, BurnsideRing K, (n : BurnsideRing G) = x + ∑ K ∈ M, ind K (y K) :=
  exists_intCast_eq_add_sum_ind N M hM

section Induction

open FinGSet BurnsideOver

universe u' v'

variable {G : Type u'} [Group G] [Finite G]

/-- **IV(9.1)** (p. 279), for finite `G`: the induction map of an induction system
`Σ = (G/H_j | j ∈ J)` is `p(Σ) : ⊕_j M(G/H_j) → M(G/G)`, `(x_j) ↦ Σ_j p(H_j)_* x_j`; `Σ` is
projective for `M` if `p(Σ)` is onto. -/
theorem definition_IV_9_1 (M : MackeyFunctor.{u', v', u'} G) {P : Action FintypeCat.{u'} G}
    (hP : IsTerminal P) {J : Type*} [Fintype J] (H : J → Subgroup G)
    (x : ∀ j, M.obj (quotObj G (H j))) :
    M.systemInduction hP H x = ∑ j, M.push (hP.from (quotObj G (H j))) (x j) ∧
      (M.IsProjectiveSystem hP H ↔ Function.Surjective (M.systemInduction hP H)) :=
  ⟨M.systemInduction_apply hP H x, Iff.rfl⟩

/-- **IV(9.2)** (p. 279), for finite `G`: the restriction map of an induction system is
`i(Σ) : M(G/G) → ⊕_j M(G/H_j)`, `x ↦ (p(H_j)^* x)_j`; `Σ` is injective for `M` if `i(Σ)` is
one-to-one. -/
theorem definition_IV_9_2 (M : MackeyFunctor.{u', v', u'} G) {P : Action FintypeCat.{u'} G}
    (hP : IsTerminal P) {J : Type*} (H : J → Subgroup G) (x : M.obj P) :
    (∀ j, M.systemRestriction hP H x j = M.pull (hP.from (quotObj G (H j))) x) ∧
      (M.IsInjectiveSystem hP H ↔ Function.Injective (M.systemRestriction hP H)) :=
  ⟨fun j => M.systemRestriction_apply hP H x j, Iff.rfl⟩

/-- **IV(9.6) Proposition** for finite `G`: each Green functor `U` has a unique minimal induction
set, the defect set `D(U)`. Here: exactly one induction set `D` is an antichain of conjugacy
classes and lies below every induction set `E` (each `(H) ∈ D` is subconjugate to some
`(K) ∈ E`); the minimal induction sets are those equivalent to it. -/
theorem proposition_IV_9_6 (U : GreenFunctor.{u', v', u'} G) {P : Action FintypeCat.{u'} G}
    (hP : IsTerminal P) :
    ∃! D : Finset (OrbitType G), IsAntichain (· ≤ ·) (D : Set (OrbitType G)) ∧
      U.IsInductionSet hP D ∧ ∀ E, U.IsInductionSet hP E → InductionLE D E :=
  U.existsUnique_defectSet hP

/-- **IV(9.9) Corollary** for finite `G` and the universal Green functor, `U(G/G) = A(G; P)`
(`P` a point, `A(G; P) ≅ A(G)`): under the hypothesis of (9.8) on `N`, `M` and `p`, there are an
integer `n` prime to `p`, an `x ∈ A(G; P)` restricting to `0` on `G/H` for all `H ∈ N` and
`y_K ∈ A(G; G/K)` with `n = x + Σ_{K ∈ M} p(K)_* y_K`. Hence
`Ke(N) + Im(M(p)) = U(G/G)_(p)`. -/
theorem corollary_IV_9_9 {p : ℕ} [Fact p.Prime] (N M : Finset (Subgroup G))
    (hM : ∀ H ∈ N, ∀ L ≤ H, ∀ D : Subgroup G, ¬ p ∣ Nat.card D.WeylGroup →
      primeIdeal D p = primeIdeal L p → ∃ K ∈ M, ∃ g : G, MulAut.conj g • D ≤ K)
    (P : Type*) [MulAction G P] [Unique P] :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∃ x : BurnsideOver G P,
      (∀ H ∈ N, pull (toPoint P (G ⧸ H)) x = 0) ∧
      ∃ y : ∀ K : Subgroup G, BurnsideOver G (G ⧸ K),
        (n : BurnsideOver G P) = x + ∑ K ∈ M, push (toPoint P (G ⧸ K)) (y K) :=
  exists_intCast_eq_add_sum_push N M hM

/-- **IV(9.10) Theorem** for finite `G`: let `N`, `M` and `p` be as in (9.8) and `U` a Green
functor such that every torsion element of `U(G/G)` is nilpotent and the restriction
`U(G/G) ⊗ ℚ → Π_{H ∈ N} U(G/H) ⊗ ℚ` is injective (an element whose restrictions are torsion is
torsion). Then the induction map `⊕_{K ∈ M} U(G/K)_(p) → U(G/G)_(p)` is surjective: every `u`
has a multiple `n • u`, `p ∤ n`, induced from `M`. -/
theorem theorem_IV_9_10 (U : GreenFunctor.{u', u', u'} G) {P : Action FintypeCat.{u'} G}
    (hP : IsTerminal P) {p : ℕ} [Fact p.Prime] (N M : Finset (Subgroup G))
    (hM : ∀ H ∈ N, ∀ L ≤ H, ∀ D : Subgroup G, ¬ p ∣ Nat.card D.WeylGroup →
      primeIdeal D p = primeIdeal L p → ∃ K ∈ M, ∃ g : G, MulAut.conj g • D ≤ K)
    (hnil : letI := U.ring P; ∀ x : U.obj P, IsOfFinAddOrder x → IsNilpotent x)
    (hrat : ∀ x : U.obj P, (∀ H ∈ N, IsOfFinAddOrder (U.pull (hP.from (quotObj G H)) x)) →
      IsOfFinAddOrder x)
    (u : U.obj P) :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∃ y : ∀ K : Subgroup G, U.obj (quotObj G K),
      n • u = ∑ K ∈ M, U.push (hP.from (quotObj G K)) (y K) :=
  U.exists_zsmul_eq_sum_push hP N M hM hnil hrat u

/-- **IV(9.11) Proposition** for finite `G`: for `L` in a cyclic subgroup `C`, every defining
group `D` of `q(L, p)` (`q(D, p) = q(L, p)`, `p ∤ |WD|`) is `p`-hyperelementary (an extension of
a cyclic group of order prime to `p` by a `p`-group). So the set of `p`-hyperelementary subgroups
is a suitable set `M(p)` for the set `N` of cyclic subgroups. -/
theorem proposition_IV_9_11 {p : ℕ} [Fact p.Prime] {C L D : Subgroup G} [IsCyclic C]
    (hLC : L ≤ C) (hD : ¬ p ∣ Nat.card D.WeylGroup) (h : primeIdeal D p = primeIdeal L p) :
    IsPHyperelementary p D :=
  isPHyperelementary_of_primeIdeal_eq hLC hD h

/-- **IV(9.12) Theorem** (Hyperelementary Induction Theorem) for finite `G`: let `U` be a Green
functor with `U(G/G)` torsion free and `U(G/G) → Π_C U(G/C)` injective, `C` running over the
cyclic subgroups `⟨g⟩`. Then induction `⊕_K U(G/K) → U(G/G)` from the hyperelementary subgroups
`K` is surjective. -/
theorem theorem_IV_9_12 (U : GreenFunctor.{u', u', u'} G) {P : Action FintypeCat.{u'} G}
    (hP : IsTerminal P) (htf : ∀ x : U.obj P, IsOfFinAddOrder x → x = 0)
    (hinj : ∀ x : U.obj P,
      (∀ g : G, U.pull (hP.from (quotObj G (Subgroup.zpowers g))) x = 0) → x = 0)
    (u : U.obj P) :
    ∃ M : Finset (Subgroup G), (∀ K ∈ M, IsHyperelementary K) ∧
      ∃ y : ∀ K : Subgroup G, U.obj (quotObj G K),
        u = ∑ K ∈ M, U.push (hP.from (quotObj G K)) (y K) :=
  U.hyperelementary_induction hP htf hinj u

end Induction

end TomDieck
