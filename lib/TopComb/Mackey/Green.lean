module

public import TopComb.Mackey.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Green functors, modules over them, and induction theory

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (8.9), pp. 275, and IV §9,
pp. 279–282 (after Green 1971 and Dress 1973), for Mackey functors on finite `G`-sets
(`TopComb.MackeyFunctor`, II (9.2), (9.3)).

* `MackeyPairing M N L`: a pairing `M × N → L` (8.9): bilinear maps `M(S) × N(S) → L(S)` with
  `f^*(x · y) = f^*x · f^*y`, `x · f_* y = f_*(f^*x · y)` and `f_* x · y = f_*(x · f^*y)`.
* `GreenFunctor G`: a Mackey functor `U` with a pairing `U × U → U` making each `U(S)` an
  associative ring with unit, the units preserved by the `f^*`; `GreenModule U M`: a left
  `U`-module structure on a Mackey functor `M`.
* Induction theory (IV §9) for an induction system given as one finite `G`-set `T`
  (`T = ⊔ G/H_j`) and a terminal `G`-set `P = G/G`: the induction map `p = π_* : M(T) → M(P)`
  and the restriction map `i = π^*` (9.1), (9.2). If `π_* : U(T) → U(P)` is surjective, then
  for every `U`-module `M` and every finite `G`-set `S` the induction map
  `p(T, S) = pr_* : M(T × S) → M(S)` is split surjective and the restriction map
  `i(T, S) = pr^*` is split injective (`GreenModule.exists_splitting` (9.5)), and the sequence
  `M(T × T) → M(T) → M(P) → 0` with the maps `p₂_* - p₁_*` and `π_*` is exact
  (`GreenModule.exact_push` (9.7)).
-/

@[expose] public section

open CategoryTheory Limits

namespace TopComb

universe u v w

variable {G : Type u} [Group G]

/-- **tom Dieck IV (8.9)**: a pairing `M × N → L` of Mackey functors: bilinear maps
`M(S) × N(S) → L(S)`, `(x, y) ↦ x · y`, such that for every `G`-map `f : S → T`
`f^*(x · y) = f^*x · f^*y`, `x · f_*y = f_*(f^*x · y)` and `(f_*x) · y = f_*(x · f^*y)`. -/
structure MackeyPairing (M N L : MackeyFunctor.{u, v, w} G) where
  /-- The bilinear maps `M(S) × N(S) → L(S)`. -/
  mul : ∀ S : Action FintypeCat.{w} G, M.obj S →+ N.obj S →+ L.obj S
  pull_mul : ∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T) (x : M.obj T) (y : N.obj T),
    L.pull f (mul T x y) = mul S (M.pull f x) (N.pull f y)
  mul_push : ∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T) (x : M.obj T) (y : N.obj S),
    mul T x (N.push f y) = L.push f (mul S (M.pull f x) y)
  push_mul : ∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T) (x : M.obj S) (y : N.obj T),
    mul T (M.push f x) y = L.push f (mul S x (N.pull f y))

/-- **tom Dieck IV, p. 275**: a Green functor, a Mackey functor `U` with a pairing
`U × U → U` that makes each `U(S)` an associative ring with unit, such that the `f^*` preserve
the units. -/
structure GreenFunctor (G : Type u) [Group G] extends MackeyFunctor.{u, v, w} G where
  /-- The multiplication `U × U → U`. -/
  pairing : MackeyPairing toMackeyFunctor toMackeyFunctor toMackeyFunctor
  /-- The unit of `U(S)`. -/
  one : ∀ S : Action FintypeCat.{w} G, obj S
  mul_assoc : ∀ S (x y z : obj S), pairing.mul S (pairing.mul S x y) z =
    pairing.mul S x (pairing.mul S y z)
  one_mul : ∀ S (x : obj S), pairing.mul S (one S) x = x
  mul_one : ∀ S (x : obj S), pairing.mul S x (one S) = x
  pull_one : ∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T), pull f (one T) = one S

/-- **tom Dieck IV, p. 275**: a left module over a Green functor `U`: a Mackey functor `M` with a
pairing `U × M → M` making each `M(S)` a unital left `U(S)`-module. -/
structure GreenModule (U : GreenFunctor.{u, v, w} G) (M : MackeyFunctor.{u, v, w} G) where
  /-- The action `U × M → M`. -/
  act : MackeyPairing U.toMackeyFunctor M M
  one_act : ∀ S (m : M.obj S), act.mul S (U.one S) m = m
  mul_act : ∀ S (a b : U.obj S) (m : M.obj S),
    act.mul S (U.pairing.mul S a b) m = act.mul S a (act.mul S b m)

namespace GreenFunctor

/-- Every Green functor is a module over itself. -/
def selfModule (U : GreenFunctor.{u, v, w} G) : GreenModule U U.toMackeyFunctor where
  act := U.pairing
  one_act := U.one_mul
  mul_act := U.mul_assoc

end GreenFunctor

namespace GreenModule

variable {U : GreenFunctor.{u, v, w} G} {M : MackeyFunctor.{u, v, w} G} (A : GreenModule U M)

include A

/-- The key identity in the proof of (9.5): if `π_* u = 1` for `π : T → P`, `P` terminal, then
for the product `T × S` with projections `p₁ : T × S → T`, `p₂ : T × S → S`,
`p₂_*(p₁^* u · p₂^* x) = x` (Frobenius reciprocity and the Mackey axiom
`p₂_* p₁^* = π_S^* π_*`). -/
theorem push_snd_mul_pull {T S P : Action FintypeCat.{w} G} (hP : IsTerminal P)
    {c : BinaryFan T S} (hc : IsLimit c) {u : U.obj T} (hu : U.push (hP.from T) u = U.one P)
    (x : M.obj S) :
    M.push c.snd (A.act.mul c.pt (U.pull c.fst u) (M.pull c.snd x)) = x := by
  rw [← A.act.push_mul]
  have hsq := (IsPullback.of_is_product hc hP).flip
  have := DFunLike.congr_fun (U.mackey hsq) u
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
  rw [this, hu, U.pull_one, A.one_act]

/-- **tom Dieck IV (9.5)** for finite `G`-sets: let `T` be a finite `G`-set (the induction
system `⊔ G/H_j`) with `π : T → P`, `P` terminal, such that `π_* : U(T) → U(P)` is surjective
(`T` projective for the Green functor `U`). Then for every `U`-module `M` and every finite
`G`-set `S` (with `T × S` given by a limit cone `c`), the induction map `p₂_* : M(T × S) → M(S)` is
split surjective and the restriction map `p₂^* : M(S) → M(T × S)` is split injective. -/
theorem exists_splitting {T S P : Action FintypeCat.{w} G} (hP : IsTerminal P)
    (hU : Function.Surjective (U.push (hP.from T))) {c : BinaryFan T S} (hc : IsLimit c) :
    (∃ q : M.obj S →+ M.obj c.pt, (M.push c.snd).comp q = AddMonoidHom.id _) ∧
      ∃ j : M.obj c.pt →+ M.obj S, j.comp (M.pull c.snd) = AddMonoidHom.id _ := by
  obtain ⟨u, hu⟩ := hU (U.one P)
  refine ⟨⟨((A.act.mul c.pt (U.pull c.fst u)).comp (M.pull c.snd)), ?_⟩,
    ⟨(M.push c.snd).comp (A.act.mul c.pt (U.pull c.fst u)), ?_⟩⟩
  · ext x
    exact A.push_snd_mul_pull hP hc hu x
  · ext x
    exact A.push_snd_mul_pull hP hc hu x

/-- **tom Dieck IV (9.7)** for finite `G`-sets: if `π_* : U(T) → U(P)` is surjective (`P`
terminal), then for every `U`-module `M` the sequence
`M(T × T) → M(T) → M(P) → 0`, with the maps `p₂_* - p₁_*` and `π_*`, is exact. -/
theorem exact_push {T P : Action FintypeCat.{w} G} (hP : IsTerminal P)
    (hU : Function.Surjective (U.push (hP.from T))) {c : BinaryFan T T} (hc : IsLimit c) :
    Function.Exact (M.push c.snd - M.push c.fst) (M.push (hP.from T)) ∧
      Function.Surjective (M.push (hP.from T)) := by
  obtain ⟨u, hu⟩ := hU (U.one P)
  -- `π_*(u · π^* x) = x`
  have hsurj : ∀ x : M.obj P, M.push (hP.from T) (A.act.mul T u (M.pull (hP.from T) x)) = x := by
    intro x
    rw [← A.act.push_mul, hu, A.one_act]
  refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, fun x => ⟨_, hsurj x⟩⟩
  · -- the element `p₁^* u · p₂^* y` is a preimage
    refine ⟨A.act.mul c.pt (U.pull c.fst u) (M.pull c.snd y), ?_⟩
    have h1 := A.push_snd_mul_pull hP hc hu y
    have h2 : M.push c.fst (A.act.mul c.pt (U.pull c.fst u) (M.pull c.snd y)) =
        A.act.mul T u (M.pull (hP.from T) (M.push (hP.from T) y)) := by
      rw [← A.act.mul_push]
      have := DFunLike.congr_fun (M.mackey (IsPullback.of_is_product hc hP)) y
      simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
      rw [this]
    rw [AddMonoidHom.sub_apply, h1, h2, hy, map_zero, map_zero, sub_zero]
  · rintro ⟨z, rfl⟩
    rw [AddMonoidHom.sub_apply, map_sub, ← MackeyFunctor.push_comp_apply,
      ← MackeyFunctor.push_comp_apply, hP.hom_ext (c.snd ≫ hP.from T) (c.fst ≫ hP.from T),
      sub_self]

end GreenModule

end TopComb
