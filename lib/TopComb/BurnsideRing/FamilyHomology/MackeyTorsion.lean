module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TopComb.Mackey.StableNaturality

/-!
# Torsion in the values of Mackey functors

Let `M` be a Mackey functor for the finite group `G` and `D` a multiplicative subset of the Burnside
ring `A(G)`. The elements of `M(S)` which are annihilated by an element of `D` form a submodule
`M.torsionPart D S`; it is the kernel of `M(S) → D⁻¹M(S)`. If it is the whole group, we say that `M`
is `D`-torsion at `S` (`TopComb.MackeyFunctor.IsTorsionAt`).

* `isTorsionAt_of_mark_eq_zero`: if the mark `φ_K(y)` is zero for an element `y ∈ D` and `M` is
  `D`-torsion at `G/L` for all `L` which are conjugate to a proper subgroup of `K`, then `M` is
  `D`-torsion at `G/K`. Indeed, on `M(G/K)` the element `y` acts through its restriction to `A(K)`,
  which is a combination of the classes `[K/L]` with `L ≠ K`.
* `isTorsionAt_of_family`: the same for all finite `G`-sets with isotropy groups in a family.

This replaces the reduction to adjacent families in the proof of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, IV.(10.3), p. 286.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.MackeyFunctor

open FinGSet BurnsideRing BurnsideOver BurnsideCat

universe u

variable {G : Type u} [Group G] [Finite G]

/-- The elements of `M(S)` which are annihilated by an element of `D`. -/
def torsionPart (M : MackeyFunctor.{u, u, u} G) (D : Submonoid (BurnsideRing G))
    (S : Action FintypeCat.{u} G) : Submodule (BurnsideRing G) (M.obj S) :=
  Submodule.torsion' _ _ D

variable {M : MackeyFunctor.{u, u, u} G} {D : Submonoid (BurnsideRing G)}

theorem mem_torsionPart {S : Action FintypeCat.{u} G} {x : M.obj S} :
    x ∈ M.torsionPart D S ↔ ∃ d ∈ D, d • x = 0 :=
  ⟨fun ⟨d, h⟩ ↦ ⟨d, d.2, h⟩, fun ⟨d, hd, h⟩ ↦ ⟨⟨d, hd⟩, h⟩⟩

/-- `M` is `D`-torsion at `S`: each element of `M(S)` is annihilated by an element of `D`. -/
def IsTorsionAt (M : MackeyFunctor.{u, u, u} G) (D : Submonoid (BurnsideRing G))
    (S : Action FintypeCat.{u} G) : Prop := ∀ x : M.obj S, x ∈ M.torsionPart D S

variable {S T : Action FintypeCat.{u} G}

theorem push_mem_torsionPart (f : S ⟶ T) {x : M.obj S} (hx : x ∈ M.torsionPart D S) :
    M.push f x ∈ M.torsionPart D T := by
  obtain ⟨d, hd, h⟩ := mem_torsionPart.1 hx
  exact mem_torsionPart.2 ⟨d, hd, by rw [← push_smul, h, map_zero]⟩

theorem mem_torsionPart_of_smul {x : M.obj S} {d : BurnsideRing G} (hd : d ∈ D)
    (h : d • x ∈ M.torsionPart D S) : x ∈ M.torsionPart D S := by
  obtain ⟨d', hd', h'⟩ := mem_torsionPart.1 h
  exact mem_torsionPart.2 ⟨d' * d, D.mul_mem hd' hd, by rw [mul_smul, h']⟩

theorem Hom.map_mem_torsionPart {N : MackeyFunctor.{u, u, u} G} (φ : Hom M N) {x : M.obj S}
    (hx : x ∈ M.torsionPart D S) : φ.app S x ∈ N.torsionPart D S := by
  obtain ⟨d, hd, h⟩ := mem_torsionPart.1 hx
  exact mem_torsionPart.2 ⟨d, hd, ((φ.linear S).map_smul d x).symm.trans
    ((congrArg (φ.app S) h).trans (map_zero _))⟩

/-- The action of an element `a` of `A(G; S)` on `M(S)`: if `M` is `D`-torsion at the orbits which
occur in `a`, then `a • x` is `D`-torsion. -/
theorem burnsideAct_mem_torsionPart (a : BurnsideOver G S.V) (x : M.obj S)
    (h : ∀ o : OverType G S.V, coeff a o ≠ 0 → M.IsTorsionAt D (quotObj G o.out.sub)) :
    M.burnsideAct S a x ∈ M.torsionPart D S := by
  have h1 : a = ∑ o ∈ (coeff a).support, coeff a o • basisElt o := by
    conv_lhs => rw [← (basis (G := G) (X := S.V)).linearCombination_repr a,
      Finsupp.linearCombination_apply]
    rfl
  rw [h1, map_sum, AddMonoidHom.finsetSum_apply]
  refine Submodule.sum_mem _ fun o ho ↦ ?_
  rw [map_zsmul, AddMonoidHom.zsmul_apply, basisElt_eq_classOver1, burnsideAct_classOver]
  exact zsmul_mem (push_mem_torsionPart _ (h o (Finsupp.mem_support_iff.1 ho) _)) _

/-- If `M` is `D`-torsion at the orbits of `S`, then at `S`. -/
theorem isTorsionAt_of_isotropy
    (h : ∀ p : OverPoint G S.V, M.IsTorsionAt D (quotObj G p.sub)) : M.IsTorsionAt D S := fun x ↦ by
  have h1 := burnsideAct_mem_torsionPart (D := D) (1 : BurnsideOver G S.V) x fun o _ ↦ h o.out
  rwa [show M.burnsideAct S 1 x = x from M.burnsideModule.one_act S x] at h1

omit [Finite G] in
/-- A pair `(L, x)` over `G/K` with `|K| ≤ |L|` belongs to the class of the identity of `G/K`. -/
theorem overPoint_eq_smul {K : Subgroup G} [Finite K] (p : OverPoint G (G ⧸ K))
    (hp : Nat.card K ≤ Nat.card p.sub) : ∃ g : G, p.sub = MulAut.conj g • K ∧
      p.pt = g • ((1 : G) : G ⧸ K) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.pt
  have h1 : p.pt = g • ((1 : G) : G ⧸ K) := by
    rw [← hg]
    exact congrArg QuotientGroup.mk (mul_one g).symm
  have h2 : p.sub ≤ MulAut.conj g • K := fun h hh ↦ by
    have h3 := p.smul_pt h hh
    rw [h1, smul_smul, ← inv_smul_eq_iff, smul_smul] at h3
    have h4 := QuotientGroup.eq.1 h3
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    refine ⟨g⁻¹ * h * g, ?_, by simp [MulAut.smul_def, mul_assoc]⟩
    have h5 := K.inv_mem h4
    simpa [mul_assoc] using h5
  have h3 : Nat.card (MulAut.conj g • K : Subgroup G) = Nat.card K :=
    (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) K).toEquiv).symm
  have : Finite (MulAut.conj g • K : Subgroup G) :=
    Finite.of_equiv _ (Subgroup.equivSMul (MulAut.conj g) K).toEquiv
  exact ⟨g, Subgroup.eq_of_le_of_card_ge h2 (h3.trans_le hp), h1⟩

/-- **The inductive step.** Let `y ∈ D` be an element with mark `φ_K(y) = 0`. If `M` is `D`-torsion
at `G/L` for all subgroups `L` with `|L| < |K|` which are subconjugate to `K`, then `M` is
`D`-torsion at `G/K`. -/
theorem isTorsionAt_of_mark_eq_zero {K : Subgroup G} {y : BurnsideRing G} (hy : y ∈ D)
    (hK : mark K y = 0)
    (h : ∀ L : Subgroup G, Nat.card L < Nat.card K → OrbitType.mk L ≤ OrbitType.mk K →
      M.IsTorsionAt D (quotObj G L)) : M.IsTorsionAt D (quotObj G K) := fun x ↦ by
  refine mem_torsionPart_of_smul hy ?_
  let a : BurnsideOver G (G ⧸ K) := scalarsAt (quotObj G K) y
  let c : OverPoint G (G ⧸ K) := ⟨K, ((1 : G) : G ⧸ K), fun k hk ↦
    QuotientGroup.eq.2 (by simpa using K.inv_mem hk)⟩
  -- the pairs `(L, x)` with `|K| ≤ |L|` form one class
  have hc : ∀ p : OverPoint G (G ⧸ K), Nat.card K ≤ Nat.card p.sub →
      (Quotient.mk (orbitRel G _) p : OverType G (G ⧸ K)) = Quotient.mk _ c := fun p hp ↦ by
    obtain ⟨g, h1, h2⟩ := overPoint_eq_smul p hp
    exact Quotient.sound ⟨g, OverPoint.ext' h1.symm h2.symm⟩
  have hsub : ∀ p : OverPoint G (G ⧸ K), OrbitType.mk p.sub ≤ OrbitType.mk K := fun p ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.pt
    refine OrbitType.mk_le_mk_iff.2 ⟨g⁻¹, fun h hh ↦ ?_⟩
    have h1 := p.smul_pt _ (mem_conj_smul_iff.1 hh)
    rw [← hg] at h1
    have h2 : ((g⁻¹⁻¹ * h * g⁻¹) * g)⁻¹ * g ∈ K := QuotientGroup.eq.1 h1
    simpa [mul_assoc] using K.inv_mem h2
  -- the mark at `(K, 1K)` is the coefficient of this class
  have hmark : markOver K ((1 : G) : G ⧸ K) a = 0 := by
    let := uniqueOfIsTerminal (terminalIsTerminal : IsTerminal (point G))
    refine (markOver_pull _ K (mem_fixedPointsSet_iff'.2 fun k hk ↦ c.smul_pt k hk) _).trans ?_
    rw [← mark_pointEquiv]
    exact (congrArg (mark K) (RingEquiv.apply_symm_apply _ y)).trans hK
  have hzero : ∀ o : OverType G (G ⧸ K), o ≠ Quotient.mk _ c →
      o.out.mark K ((1 : G) : G ⧸ K) = 0 := fun o ho ↦ by
    refine Nat.card_eq_zero.2 (.inl ⟨fun z ↦ ?_⟩)
    obtain ⟨z, hz, -⟩ := z
    refine (?_ : ¬ Nat.card K ≤ Nat.card o.out.sub) ?_
    · intro hle
      have h1 := hc o.out hle
      rw [Quotient.out_eq] at h1
      exact ho h1
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    have h1 : K ≤ MulAut.conj g • o.out.sub := fun k hk ↦ by
      have h2 : (k * g)⁻¹ * g ∈ o.out.sub := QuotientGroup.eq.1 (mem_fixedPointsSet_iff'.1 hz k hk)
      exact mem_conj_smul_iff.2 (by simpa [mul_assoc] using o.out.sub.inv_mem h2)
    exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h1)).trans_eq
      (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) o.out.sub).toEquiv).symm
  have hcoeff : coeff a (Quotient.mk _ c) = 0 := by
    rw [markOver_apply] at hmark
    by_contra h0
    rw [Finset.sum_eq_single (Quotient.mk _ c) (fun o _ ho ↦ by rw [hzero o ho]; simp)
      (fun h ↦ (h0 (Finsupp.notMem_support_iff.1 h)).elim), mark_out] at hmark
    rcases mul_eq_zero.1 hmark with h | h
    · exact h0 h
    · exact (OverPoint.mark_pos c).ne' (by exact_mod_cast h)
  refine burnsideAct_mem_torsionPart (S := quotObj G K) a x fun o ho ↦ h _ ?_ (hsub _)
  by_contra hlt
  refine ho ?_
  exact (congrArg (coeff a) ((Quotient.out_eq _).symm.trans (hc o.out (not_lt.1 hlt)))).trans hcoeff

/-- **Families.** Let `𝔉` be a set of subgroups which contains with `K` all subgroups which are
subconjugate to `K`. Suppose that for each `K ∈ 𝔉` either `M` is `D`-torsion at `G/K` or there is an
element `y ∈ D` with `φ_K(y) = 0`. Then `M` is `D`-torsion at `G/K` for all `K ∈ 𝔉`. -/
theorem isTorsionAt_quotObj_of_family {𝔉 : Set (Subgroup G)}
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉)
    (h : ∀ K ∈ 𝔉, M.IsTorsionAt D (quotObj G K) ∨ ∃ y ∈ D, mark K y = 0) {K : Subgroup G}
    (hK : K ∈ 𝔉) : M.IsTorsionAt D (quotObj G K) := by
  induction hn : Nat.card K using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    rcases h K hK with h | ⟨y, hy, h⟩
    · exact h
    · exact isTorsionAt_of_mark_eq_zero hy h fun L hL hLK ↦ ih _ (hn ▸ hL) (h𝔉 hLK hK) rfl

/-- The result for all finite `G`-sets `S` with isotropy groups in the family `𝔉`. -/
theorem isTorsionAt_of_family {𝔉 : Set (Subgroup G)}
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉)
    (h : ∀ K ∈ 𝔉, M.IsTorsionAt D (quotObj G K) ∨ ∃ y ∈ D, mark K y = 0)
    (hS : ∀ s : S.V, stabilizer G s ∈ 𝔉) : M.IsTorsionAt D S :=
  isTorsionAt_of_isotropy fun p ↦ isTorsionAt_quotObj_of_family h𝔉 h
    (h𝔉 (mk_le_mk_of_le fun g hg ↦ p.smul_pt g hg) (hS p.pt))

end TopComb.MackeyFunctor
