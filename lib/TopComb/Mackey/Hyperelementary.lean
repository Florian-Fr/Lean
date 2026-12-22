module

public import TopComb.Mackey.InductionSets
public import TopComb.Mackey.BurnsideGreen
public import TopComb.BurnsideRing.OverQuotient
public import TopComb.BurnsideRing.Localization
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Induction theorems: hyperelementary induction

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (9.9)–(9.12), for a finite group `G`,
with Green functors on finite `G`-sets (`Action FintypeCat G`) and `G/G` a terminal object `P`.

* `GreenFunctor.ring U S`: the ring `U(S)` of a Green functor (product the pairing).
* `uniqueOfIsTerminal`: a terminal finite `G`-set is a point.
* `BurnsideOver.exists_intCast_eq_add_sum_push`: IV (9.9) for the universal Green functor,
  `A(G; G/G) ≅ A(G)`: an integer `n` prime to `p` is `x + Σ_{K ∈ M} p(K)_* y_K` with `x` restricting
  to `0` on the members of `N` (from (9.8) through `A(G; G/H) ≅ A(H)`).
* `GreenFunctor.exists_zsmul_eq_sum_push`: IV (9.10): if the torsion of `U(G/G)` is nilpotent and
  `U(G/G) → Π_{H ∈ N} U(G/H)` is rationally injective, every `u ∈ U(G/G)` has a multiple `n u`,
  `p ∤ n`, induced from `M`, i.e. induction from `M` is onto after localizing at `(p)`.
* `IsPHyperelementary`, `IsHyperelementary`; `isPHyperelementary_of_primeIdeal_eq`: IV (9.11),
  the defining groups of `q(L, p)` for `L` in a cyclic subgroup are `p`-hyperelementary.
* `GreenFunctor.hyperelementary_induction`: IV (9.12), the Hyperelementary Induction Theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb

universe u v w

variable {G : Type u} [Group G]

/-! ### The ring of a Green functor -/

namespace GreenFunctor

variable (U : GreenFunctor.{u, v, w} G)

/-- The ring `U(S)` of a Green functor: the product is the pairing, the unit `U.one S`. -/
abbrev ring (S : Action FintypeCat.{w} G) : Ring (U.obj S) :=
  { U.addCommGroup S with
    mul := fun x y => U.pairing.mul S x y
    one := U.one S
    mul_assoc := U.mul_assoc S
    one_mul := U.one_mul S
    mul_one := U.mul_one S
    left_distrib := fun x y z => map_add (U.pairing.mul S x) y z
    right_distrib := fun x y z => by
      change U.pairing.mul S (x + y) z = U.pairing.mul S x z + U.pairing.mul S y z
      rw [map_add, AddMonoidHom.add_apply]
    zero_mul := fun x => by
      change U.pairing.mul S 0 x = 0
      rw [map_zero, AddMonoidHom.zero_apply]
    mul_zero := fun x => map_zero (U.pairing.mul S x) }

lemma ring_mul (S : Action FintypeCat.{w} G) (x y : U.obj S) :
    letI := U.ring S; x * y = U.pairing.mul S x y := rfl

lemma ring_one (S : Action FintypeCat.{w} G) : letI := U.ring S; (1 : U.obj S) = U.one S := rfl

end GreenFunctor

/-! ### Terminal finite `G`-sets -/

open FinGSet BurnsideOver BurnsideCat

/-- A terminal finite `G`-set is a point. -/
abbrev uniqueOfIsTerminal {P : Action FintypeCat.{u} G} (hP : IsTerminal P) : Unique P.V := by
  classical
  refine @Unique.mk' _ ⟨toHom (hP.from (finObj G PUnit.{u + 1})) PUnit.unit⟩ ⟨fun x y => ?_⟩
  let fst : finObj G (P.V × P.V) ⟶ P := homOf ⟨Prod.fst, fun _ _ => rfl⟩
  let snd : finObj G (P.V × P.V) ⟶ P := homOf ⟨Prod.snd, fun _ _ => rfl⟩
  have h := congrArg (fun f => toHom f ((x, y) : P.V × P.V)) (hP.hom_ext fst snd)
  exact h

/-! ### Induction from a finite set of subgroups -/

namespace MackeyFunctor

variable [Finite G] (M : MackeyFunctor.{u, v, u} G) {P : Action FintypeCat.{u} G}
  (hP : IsTerminal P)

/-- Induction `⊕_{K ∈ S} M(G/K) → M(G/G)`, `(y_K) ↦ Σ p(K)_* y_K`, from a finite set `S` of
subgroups. -/
def subgroupInductionMap (S : Finset (Subgroup G)) :
    (∀ K : Subgroup G, M.obj (quotObj G K)) →+ M.obj P :=
  ∑ K ∈ S, (M.push (hP.from (quotObj G K))).comp
    (Pi.evalAddMonoidHom (fun K : Subgroup G => M.obj (quotObj G K)) K)

lemma subgroupInductionMap_apply (S : Finset (Subgroup G))
    (y : ∀ K : Subgroup G, M.obj (quotObj G K)) :
    M.subgroupInductionMap hP S y = ∑ K ∈ S, M.push (hP.from (quotObj G K)) (y K) := by
  rw [subgroupInductionMap, AddMonoidHom.finsetSum_apply]
  rfl

lemma push_mem_range_subgroupInductionMap {S : Finset (Subgroup G)} {K : Subgroup G} (hK : K ∈ S)
    (z : M.obj (quotObj G K)) :
    M.push (hP.from (quotObj G K)) z ∈ (M.subgroupInductionMap hP S).range := by
  classical
  refine ⟨Pi.single K z, ?_⟩
  rw [subgroupInductionMap_apply, Finset.sum_eq_single_of_mem K hK fun K' _ hK' => ?_,
    Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hK', map_zero]

lemma range_subgroupInductionMap_mono {S S' : Finset (Subgroup G)} (h : S ⊆ S') :
    (M.subgroupInductionMap hP S).range ≤ (M.subgroupInductionMap hP S').range := by
  rintro _ ⟨y, rfl⟩
  rw [subgroupInductionMap_apply]
  exact AddSubgroup.sum_mem _ fun K hK => M.push_mem_range_subgroupInductionMap hP (h hK) _

end MackeyFunctor

namespace GreenFunctor

variable [Finite G] (U : GreenFunctor.{u, v, u} G) {P : Action FintypeCat.{u} G}
  (hP : IsTerminal P)

/-- The image of induction is a right ideal: `p_*(y) · w = p_*(y · p^* w)`. -/
theorem mul_mem_range_subgroupInductionMap {S : Finset (Subgroup G)} {m : U.obj P}
    (hm : m ∈ (U.subgroupInductionMap hP S).range) (w : U.obj P) :
    U.pairing.mul P m w ∈ (U.subgroupInductionMap hP S).range := by
  obtain ⟨y, rfl⟩ := hm
  rw [MackeyFunctor.subgroupInductionMap_apply, map_sum, AddMonoidHom.finsetSum_apply]
  refine AddSubgroup.sum_mem _ fun K hK => ?_
  rw [U.pairing.push_mul]
  exact U.toMackeyFunctor.push_mem_range_subgroupInductionMap hP hK _

end GreenFunctor

/-! ### IV (9.9): the universal Green functor -/

namespace BurnsideOver

variable [Finite G] {P : Type*} [MulAction G P] [Unique P]

/-- **tom Dieck IV (9.9)** for finite `G`, the universal Green functor `U(S) = A(G; S)`, with
`U(G/G) = A(G; P) ≅ A(G)`: under the hypothesis of (9.8) there are an integer `n` prime to `p`,
`x ∈ A(G; P)` with `π_H^* x = 0` for `H ∈ N` and `y_K ∈ A(G; G/K)` with
`n = x + Σ_{K ∈ M} π_{K*} y_K`; hence `Ke(N) + Im(M(p)) = U(G/G)_(p)`. -/
theorem exists_intCast_eq_add_sum_push {p : ℕ} [Fact p.Prime] (N M : Finset (Subgroup G))
    (hM : ∀ H ∈ N, ∀ L ≤ H, ∀ D : Subgroup G, ¬ p ∣ Nat.card D.WeylGroup →
      BurnsideRing.primeIdeal D p = BurnsideRing.primeIdeal L p →
        ∃ K ∈ M, ∃ g : G, MulAut.conj g • D ≤ K) :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∃ x : BurnsideOver G P,
      (∀ H ∈ N, pull (toPoint P (G ⧸ H)) x = 0) ∧
      ∃ y : ∀ K : Subgroup G, BurnsideOver G (G ⧸ K),
        (n : BurnsideOver G P) = x + ∑ K ∈ M, push (toPoint P (G ⧸ K)) (y K) := by
  obtain ⟨n, hn, x, hx, y, hy⟩ := BurnsideRing.exists_intCast_eq_add_sum_ind N M hM
  refine ⟨n, hn, (pointEquiv P).symm x, fun H hH => ?_, fun K => (quotientEquiv K).symm (y K), ?_⟩
  · apply (quotientEquiv H).injective
    rw [quotientEquiv_pull, RingEquiv.apply_symm_apply, hx H hH, map_zero]
  · apply (pointEquiv P).injective
    rw [map_intCast, map_add, RingEquiv.apply_symm_apply, map_sum, hy]
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [pointEquiv_push, RingEquiv.apply_symm_apply]

end BurnsideOver

/-! ### IV (9.10) -/

namespace GreenFunctor

variable [Finite G] (U : GreenFunctor.{u, u, u} G) {P : Action FintypeCat.{u} G}
  (hP : IsTerminal P)

/-- **tom Dieck IV (9.10)** for finite `G`: let `N`, `M` and the prime `p` be as in (9.8). If every
torsion element of `U(G/G)` is nilpotent and the restriction `U(G/G) ⊗ ℚ → Π_{H ∈ N} U(G/H) ⊗ ℚ`
is injective (an element whose restrictions are torsion is torsion), then the induction map
`⊕_{K ∈ M} U(G/K) → U(G/G)` is onto after localizing at `(p)`: every `u` has a multiple `n • u`,
`p ∤ n`, in its image. -/
theorem exists_zsmul_eq_sum_push {p : ℕ} [hp : Fact p.Prime] (N M : Finset (Subgroup G))
    (hM : ∀ H ∈ N, ∀ L ≤ H, ∀ D : Subgroup G, ¬ p ∣ Nat.card D.WeylGroup →
      BurnsideRing.primeIdeal D p = BurnsideRing.primeIdeal L p →
        ∃ K ∈ M, ∃ g : G, MulAut.conj g • D ≤ K)
    (hnil : letI := U.ring P; ∀ x : U.obj P, IsOfFinAddOrder x → IsNilpotent x)
    (hrat : ∀ x : U.obj P, (∀ H ∈ N, IsOfFinAddOrder (U.pull (hP.from (quotObj G H)) x)) →
      IsOfFinAddOrder x)
    (u : U.obj P) :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∃ y : ∀ K : Subgroup G, U.obj (quotObj G K),
      n • u = ∑ K ∈ M, U.push (hP.from (quotObj G K)) (y K) := by
  let _ := uniqueOfIsTerminal hP
  let _ := U.ring P
  obtain ⟨n, hn, a, ha, b, hab⟩ :=
    BurnsideOver.exists_intCast_eq_add_sum_push (P := P.V) (p := p) N M hM
  -- `G/K` and the object `quotObj G K`
  let e : ∀ K : Subgroup G, G ⧸ K →[G] (quotObj G K).V := fun _ => ⟨fun y => y, fun _ _ => rfl⟩
  let e' : ∀ K : Subgroup G, (quotObj G K).V →[G] G ⧸ K := fun _ => ⟨fun y => y, fun _ _ => rfl⟩
  have hπ : ∀ K : Subgroup G, (toHom (hP.from (quotObj G K))).comp (e K) =
      toPoint P.V (G ⧸ K) := fun K => MulActionHom.ext fun _ => Subsingleton.elim _ _
  have hπ' : ∀ K : Subgroup G, toHom (hP.from (quotObj G K)) =
      (toPoint P.V (G ⧸ K)).comp (e' K) := fun K => MulActionHom.ext fun _ => Subsingleton.elim _ _
  -- the image of `n` in `U(G/G)` is `h(a)` plus an induced element
  have h1 : (n : U.obj P) - U.unitMap P a ∈ (U.subgroupInductionMap hP M).range := by
    have hb : ∀ K, U.push (hP.from (quotObj G K)) (U.unitMap _ (push (e K) (b K))) =
        U.unitMap P (push (toPoint P.V (G ⧸ K)) (b K)) := fun K => by
      rw [U.push_unitMap, ← push_comp', hπ]
    refine ⟨fun K => U.unitMap (quotObj G K) (push (e K) (b K)), ?_⟩
    rw [MackeyFunctor.subgroupInductionMap_apply, Finset.sum_congr rfl fun K _ => hb K,
      ← map_sum, eq_sub_iff_add_eq, ← map_add, add_comm, ← hab, ← zsmul_one n, map_zsmul,
      U.unitMap_one, ← ring_one, zsmul_one]
  -- `h(a)` restricts to zero on `N`, so it is nilpotent
  have hw : IsNilpotent (U.unitMap P a) := by
    refine hnil _ (hrat _ fun H hH => ?_)
    rw [U.pull_unitMap, hπ' H, pull_comp', ha H hH, map_zero, map_zero]
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
  obtain ⟨k, hk⟩ := hw
  -- `n ^ k = (n - h(a)) · Σ nⁱ h(a)^(k-1-i)` is induced
  have h2 : ((n ^ k : ℤ) : U.obj P) ∈ (U.subgroupInductionMap hP M).range := by
    have hgeom := (Int.cast_commute n (U.unitMap P a)).mul_geom_sum₂ k
    rw [hk, sub_zero, ← Int.cast_pow] at hgeom
    rw [← hgeom, ring_mul]
    exact U.mul_mem_range_subgroupInductionMap hP h1 _
  have h3 := U.mul_mem_range_subgroupInductionMap hP h2 u
  rw [← ring_mul, ← zsmul_eq_mul] at h3
  obtain ⟨y, hy⟩ := h3
  refine ⟨n ^ k, fun hdvd => hn ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hdvd), y, ?_⟩
  rw [← hy, MackeyFunctor.subgroupInductionMap_apply]

end GreenFunctor

/-! ### IV (9.11): hyperelementary groups -/

/-- `K` is **`p`-hyperelementary** (tom Dieck p. 284, for finite `G`): it has a normal cyclic
subgroup `S` of order prime to `p` such that `K/S` is a `p`-group (every element of `K` has a
`p`-power power in `S`). -/
def IsPHyperelementary (p : ℕ) (K : Subgroup G) : Prop :=
  ∃ S : Subgroup G, S ≤ K ∧ K ≤ Subgroup.normalizer (S : Set G) ∧ IsCyclic S ∧
    ¬ p ∣ Nat.card S ∧ ∀ x ∈ K, ∃ n : ℕ, x ^ p ^ n ∈ S

/-- `K` is **hyperelementary** if it is `p`-hyperelementary for some prime `p`. -/
def IsHyperelementary (K : Subgroup G) : Prop :=
  ∃ p : ℕ, p.Prime ∧ IsPHyperelementary p K

section Hyperelementary

variable [Finite G]

/-- A cyclic subgroup generated by elements of order prime to `p` has order prime to `p`. -/
lemma not_dvd_card_pResidual {p : ℕ} [hp : Fact p.Prime] {D : Subgroup G}
    [hS : IsCyclic (pResidual p D)] : ¬ p ∣ Nat.card (pResidual p D) := by
  set S := pResidual p D
  set m := Nat.card S
  have hm0 : m ≠ 0 := Nat.card_pos.ne'
  set m' := ordCompl[p] m
  let _ : CommGroup S := IsCyclic.commGroup
  -- every element of `S` satisfies `x ^ m' = 1`
  have hpow : ∀ x ∈ S, x ^ m' = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      have hxS : x ∈ S := Subgroup.subset_closure hx
      have hdvd : orderOf x ∣ m := Subgroup.orderOf_dvd_natCard S hxS
      have hcop : Nat.Coprime (orderOf x) (ordProj[p] m) :=
        Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr
          hx.2))
      rw [← Nat.ordProj_mul_ordCompl_eq_self m p] at hdvd
      exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_left hdvd)
    | one => exact one_pow _
    | mul x y hx hy ihx ihy =>
      have hc : Commute x y := by
        have := mul_comm (⟨x, hx⟩ : S) ⟨y, hy⟩
        exact congrArg Subtype.val this
      rw [hc.mul_pow, ihx, ihy, one_mul]
    | inv x _ ih => rw [inv_pow, ih, inv_one]
  obtain ⟨t, ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
  have ht' : orderOf t = m := ht
  have htm : m ∣ m' := by
    rw [← ht']
    refine orderOf_dvd_of_pow_eq_one (Subtype.ext ?_)
    rw [Subgroup.coe_pow, hpow _ t.2]
    rfl
  have heq : m' = m := Nat.dvd_antisymm (Nat.ordCompl_dvd m p) htm
  rw [← heq]
  exact Nat.not_dvd_ordCompl hp.out hm0

/-- **tom Dieck IV (9.11)** for finite `G`: let `L` be a subgroup of a cyclic subgroup `C` and
`D` a defining group of `q(L, p)` (`q(D, p) = q(L, p)`, `p ∤ |WD|`). Then `D` is
`p`-hyperelementary, with `S = O^p(D)`. So the `p`-hyperelementary subgroups are a suitable set
`M(p)` for the set `N` of cyclic subgroups in (9.8)–(9.10). -/
theorem isPHyperelementary_of_primeIdeal_eq {p : ℕ} [hp : Fact p.Prime] {C L D : Subgroup G}
    [IsCyclic C] (hLC : L ≤ C) (hD : ¬ p ∣ Nat.card D.WeylGroup)
    (h : BurnsideRing.primeIdeal D p = BurnsideRing.primeIdeal L p) :
    IsPHyperelementary p D := by
  obtain ⟨h₁, -⟩ := (BurnsideRing.primeIdeal_eq_iff hD L).mp h
  obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.mp h₁
  -- `O^p(D)` embeds into `C` by conjugation
  have hcyc : IsCyclic (pResidual p D) := by
    let f : pResidual p D →* C :=
      { toFun := fun s => ⟨MulAut.conj g • (s : G),
          hLC (hg (Subgroup.smul_mem_pointwise_smul (s : G) (MulAut.conj g) _ s.2))⟩
        map_one' := Subtype.ext (smul_one _)
        map_mul' := fun a b => Subtype.ext (smul_mul' (MulAut.conj g) (a : G) (b : G)) }
    refine isCyclic_of_injective f fun a b hab => Subtype.ext ?_
    exact MulAction.injective (MulAut.conj g) (congrArg Subtype.val hab)
  exact ⟨pResidual p D, pResidual_le D, le_normalizer_pResidual D, hcyc,
    not_dvd_card_pResidual, fun x hx => exists_pow_mem_pResidual hx⟩

end Hyperelementary

/-! ### IV (9.12): the Hyperelementary Induction Theorem -/

namespace GreenFunctor

variable [Finite G] (U : GreenFunctor.{u, u, u} G) {P : Action FintypeCat.{u} G}
  (hP : IsTerminal P)

/-- **The Hyperelementary Induction Theorem** (tom Dieck IV (9.12)) for finite `G`: if `U(G/G)` is
torsion free and the restriction `U(G/G) → Π U(G/C)` to the cyclic subgroups `C = ⟨g⟩` is
injective, then induction from the hyperelementary subgroups `⊕ U(G/K) → U(G/G)` is onto. -/
theorem hyperelementary_induction (htf : ∀ x : U.obj P, IsOfFinAddOrder x → x = 0)
    (hinj : ∀ x : U.obj P,
      (∀ g : G, U.pull (hP.from (quotObj G (Subgroup.zpowers g))) x = 0) → x = 0)
    (u : U.obj P) :
    ∃ M : Finset (Subgroup G), (∀ K ∈ M, IsHyperelementary K) ∧
      ∃ y : ∀ K : Subgroup G, U.obj (quotObj G K),
        u = ∑ K ∈ M, U.push (hP.from (quotObj G K)) (y K) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := U.ring P
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let Mall : Finset (Subgroup G) := (Set.toFinite {K : Subgroup G | IsHyperelementary K}).toFinset
  let Mp : ℕ → Finset (Subgroup G) := fun p =>
    (Set.toFinite {K : Subgroup G | IsPHyperelementary p K}).toFinset
  let N : Finset (Subgroup G) := Finset.univ.image fun g : G => Subgroup.zpowers g
  set I := (U.subgroupInductionMap hP Mall).range
  -- rational injectivity on the cyclic subgroups
  have hrat : ∀ x : U.obj P, (∀ H ∈ N, IsOfFinAddOrder (U.pull (hP.from (quotObj G H)) x)) →
      IsOfFinAddOrder x := by
    intro x hx
    have hx' : ∀ g : G, ∃ k : ℕ, 0 < k ∧
        k • U.pull (hP.from (quotObj G (Subgroup.zpowers g))) x = 0 := fun g =>
      isOfFinAddOrder_iff_nsmul_eq_zero.mp (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)))
    choose k hk0 hk using hx'
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨∏ g, k g, Finset.prod_pos fun g _ => hk0 g,
      hinj _ fun g => ?_⟩
    rw [map_nsmul]
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ g)
    rw [hc, mul_nsmul, hk, nsmul_zero]
  -- for each prime `p`, a multiple of `1` prime to `p` is induced
  have hp : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ n • U.one P ∈ I := by
    intro p hpp
    have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨n, hn, y, hy⟩ := U.exists_zsmul_eq_sum_push hP N (Mp p)
      (fun H hH L hLH D hD hDL => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hH
        refine ⟨D, (Set.Finite.mem_toFinset _).mpr
          (isPHyperelementary_of_primeIdeal_eq (C := Subgroup.zpowers g) hLH hD hDL), 1, ?_⟩
        simp)
      (fun x hx => by rw [htf x hx]; exact IsNilpotent.zero) hrat (U.one P)
    refine ⟨n, hn, U.toMackeyFunctor.range_subgroupInductionMap_mono hP (fun K hK => ?_)
      ⟨y, by rw [MackeyFunctor.subgroupInductionMap_apply, hy]⟩⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨p, hpp, (Set.Finite.mem_toFinset _).mp hK⟩
  -- the integers `n` with `n • 1` induced form an ideal containing `1`
  let J : Ideal ℤ :=
    { carrier := {n | n • U.one P ∈ I}
      add_mem' := fun {a b} ha hb => by
        change (a + b) • U.one P ∈ I
        rw [add_smul]
        exact I.add_mem ha hb
      zero_mem' := by
        change (0 : ℤ) • U.one P ∈ I
        rw [zero_smul]
        exact I.zero_mem
      smul_mem' := fun c n hn => by
        change (c • n) • U.one P ∈ I
        rw [smul_eq_mul, mul_zsmul]
        exact I.zsmul_mem hn c }
  have hJ : (1 : ℤ) ∈ J := by
    set d := Submodule.IsPrincipal.generator J
    have hdvd : ∀ n ∈ J, d ∣ n := fun n hn => by
      rw [← Submodule.IsPrincipal.span_singleton_generator J] at hn
      exact Ideal.mem_span_singleton.mp hn
    have hd : d.natAbs = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Int.exists_prime_and_dvd hne
      obtain ⟨n, hn, hnI⟩ := hp q.natAbs (Int.prime_iff_natAbs_prime.mp hq)
      exact hn (Int.natAbs_dvd.mpr (hqd.trans (hdvd n hnI)))
    have hJtop : J = ⊤ := by
      rw [← Submodule.IsPrincipal.span_singleton_generator J]
      exact Ideal.span_singleton_eq_top.mpr (Int.isUnit_iff_natAbs_eq.mpr hd)
    rw [hJtop]
    exact Submodule.mem_top
  have h1 : U.one P ∈ I := by
    have h := hJ
    change (1 : ℤ) • U.one P ∈ I at h
    rwa [one_smul] at h
  obtain ⟨y, hy⟩ := U.mul_mem_range_subgroupInductionMap hP h1 u
  refine ⟨Mall, fun K hK => (Set.Finite.mem_toFinset _).mp hK, y, ?_⟩
  rw [← MackeyFunctor.subgroupInductionMap_apply, hy, U.one_mul]

end GreenFunctor

end TopComb
