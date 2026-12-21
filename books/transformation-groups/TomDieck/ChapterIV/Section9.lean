module

public import TopComb.Mackey.Green
public import TopComb.Mackey.SpanAction
public import TopComb.BurnsideRing.Localization

/-!
# Chapter IV, Section 9: induction theory (finite groups)

T. tom Dieck, *Transformation Groups*, IV §9, pp. 279–283, for a finite group `G`. Mackey
functors are those of II (9.2), (9.3) on the category of finite `G`-sets
(`TopComb.MackeyFunctor G` on `Action FintypeCat G`); the book's functors on the induction
category `Ω(G)` restrict to these for finite `G` (pp. 277–278). A pairing is
`TopComb.MackeyPairing`, a Green functor `TopComb.GreenFunctor`, a module over it
`TopComb.GreenModule`.

An induction system `Σ = (G/H_j | j ∈ J)` is given as the finite `G`-set `T = ⊔_j G/H_j`, and
`G/G` as a terminal `G`-set `P`: by additivity (9.3), `⊕_j M(G/H_j) = M(T)`, the induction map
`p(Σ)` of (9.1) is `π_* : M(T) → M(P)` and the restriction map `i(Σ)` of (9.2) is `π^*`, for
`π : T → P`. The orbits `G/L_α` of `T × G/H` decompose `M(T × G/H)`, and `p(Σ, G/H)`,
`i(Σ, G/H)` of (9.3), (9.4) are `pr_*`, `pr^*` for the projection `pr : T × G/H → G/H`; (9.5) is
stated for every finite `G`-set `S` in place of `G/H`.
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

end TomDieck
