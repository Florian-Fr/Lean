module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TopComb.Algebra.LineAdditiveFunctions
public import TopComb.GraphConfiguration.Realization

/-!
# Flows on trivalent graphs

This file contains Theorem 3 of arXiv:2611.20240. Let `f` be a flow on a trivalent graph with values
in `K²` for a number field `K`, and let `ν` be the valuation of a prime ideal of the ring of
integers that divides `2`. Every vertex `v` has the determinant `A v` of two of the three vectors at
`v`. Then the sum of all `A v` of the smallest valuation `m` has a valuation larger than `m`.

An oriented edge of the graph `Γ : Multigraph V E` is a pair `(e, b)` of an edge and a boolean
value; its source is the end `Γ.ends e b`, and `(e, !b)` is the opposite oriented edge.

## Main results

* `SteinEquidissection.IsFlow`: flows on a graph.
* `SteinEquidissection.IsVertexDet`: the numbers `A v`, with arbitrary signs.
* `SteinEquidissection.order`: the valuation of a prime ideal with values in `ℤ ∪ {∞}`.
* `SteinEquidissection.theorem_3`: Theorem 3.
* `SteinEquidissection.theorem_3_valuation`: the same for every discrete valuation with a residue
  field of characteristic `2`, as in Remark 11.

## References

* D. Krachun, *A proof of Stein's equidissection conjecture*, arXiv:2611.20240.
* D. Rudenko, *A property of trivalent graphs related to equidissections*, arXiv:1411.0285.
-/

@[expose] public section

open TopComb IsLocalRing IsDedekindDomain NumberField

namespace SteinEquidissection

variable {V E A K : Type*}

open scoped Classical in
/-- **A flow on the graph `Γ`** with values in the abelian group `A`: the values of opposite
oriented edges add up to zero, and for every vertex the values of the oriented edges with this
source add up to zero. -/
structure IsFlow [Fintype E] [AddCommGroup A] (Γ : Multigraph V E) (f : E × Bool → A) : Prop where
  opposite (e : E) (b : Bool) : f (e, b) + f (e, !b) = 0
  sum_eq_zero (v : V) : ∑ x with Γ.ends x.1 x.2 = v, f x = 0

/-- **The numbers `A v`**: for every vertex `v` the number `A v` is the determinant of the values of
`f` at two different oriented edges with the source `v`. The order of the two oriented edges is
arbitrary, so the sign of `A v` is arbitrary. -/
def IsVertexDet [CommRing K] (Γ : Multigraph V E) (f : E × Bool → K × K) (A : V → K) : Prop :=
  ∀ v, ∃ x y, x ≠ y ∧ Γ.ends x.1 x.2 = v ∧ Γ.ends y.1 y.2 = v ∧ A v = lineAdditivePlaneDet (f x) (f y)

open scoped Classical in
/-- **Theorem 3 of arXiv:2611.20240 for discrete valuations.** Let `ν` be a valuation, written
multiplicatively, on a field `K` whose valuation ring is a discrete valuation ring, and let
`ν 2 < 1`. Let `M ≠ 0` be the largest value of the numbers `A v` for a flow on a trivalent graph
with values in `K²`. Then the sum of all `A v` with `ν (A v) = M` has a value smaller than `M`. -/
theorem theorem_3_valuation [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (ν : Valuation K Γ₀) [IsDiscreteValuationRing ν.valuationSubring] (h2 : ν 2 < 1) [Fintype V]
    [Fintype E] {Γ : Multigraph V E} (hΓ : ∀ v, Γ.degree v = 3) {f : E × Bool → K × K}
    (hf : IsFlow Γ f) {A : V → K} (hA : IsVertexDet Γ f A) {M : Γ₀} (hM0 : M ≠ 0)
    (hM : IsGreatest (Set.range fun v => ν (A v)) M) :
    ν (∑ v with ν (A v) = M, A v) < M := by
  let O := ν.valuationSubring
  have hmem {a : K} : a ∈ O ↔ ν a ≤ 1 := ν.mem_valuationSubring_iff a
  have hres {a : O} : residue O a = 0 ↔ ν (a : K) < 1 := by
    rw [residue_eq_zero_iff, ν.mem_maximalIdeal_iff]
  -- scale the flow to the valuation ring
  obtain ⟨d, hd0, hd⟩ : ∃ d : K, d ≠ 0 ∧ ∀ x, ν (d * (f x).1) ≤ 1 ∧ ν (d * (f x).2) ≤ 1 := by
    let S : Finset K := insert 1 ((Finset.univ.image fun x => (f x).1) ∪
      Finset.univ.image fun x => (f x).2)
    obtain ⟨c, -, hc⟩ := S.exists_max_image ν ⟨1, Finset.mem_insert_self _ _⟩
    have hc0 : ν c ≠ 0 := fun h => by
      have h1 := hc 1 (Finset.mem_insert_self _ _)
      rw [h, map_one] at h1
      exact one_ne_zero (le_zero_iff.1 h1)
    have hc1 : c ≠ 0 := fun h => hc0 (by rw [h, map_zero])
    have key {a : K} (ha : a ∈ S) : ν (c⁻¹ * a) ≤ 1 := by
      rw [map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 hc0)]
      exact hc a ha
    exact ⟨c⁻¹, inv_ne_zero hc1, fun x => ⟨key (by simp [S]), key (by simp [S])⟩⟩
  have hνd : ν d ≠ 0 := (map_ne_zero ν).2 hd0
  let g (x : E × Bool) : O × O := (⟨_, hmem.2 (hd x).1⟩, ⟨_, hmem.2 (hd x).2⟩)
  let F : O × O →+ K × K := O.subtype.toAddMonoidHom.prodMap O.subtype.toAddMonoidHom
  have hF : Function.Injective F :=
    Subtype.val_injective.prodMap Subtype.val_injective
  have hg (x) : F (g x) = d • f x := rfl
  have hdet (x y) : ((lineAdditivePlaneDet (g x) (g y) : O) : K) = d ^ 2 * lineAdditivePlaneDet (f x) (f y) := by
    simp [lineAdditivePlaneDet, g]
    ring
  choose x y hxy hx hy hAv using hA
  let a (v : V) : O := lineAdditivePlaneDet (g (x v)) (g (y v))
  have ha (v : V) : (a v : K) = d ^ 2 * A v := by rw [hdet, hAv]
  obtain ⟨⟨v₀, hv₀ : ν (A v₀) = M⟩, hmax⟩ := hM
  have hM0' : ν (A v₀) ≠ 0 := hv₀ ▸ hM0
  have hν₀ : ν (d ^ 2 * A v₀) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hνd) hM0'
  have ha₀ : a v₀ ≠ 0 := fun h => hν₀ (by rw [← ha, h, ZeroMemClass.coe_zero, map_zero])
  -- the numbers `A v` are multiples of the largest one
  let r (v : V) : O := ⟨A v / A v₀, hmem.2 (by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hM0')]
    exact (hmax ⟨v, rfl⟩).trans_eq hv₀.symm)⟩
  have hA₀ : A v₀ ≠ 0 := fun h => hM0 (by rw [← hv₀, h, map_zero])
  have hr (v : V) : a v = a v₀ * r v := Subtype.ext (by
    rw [MulMemClass.coe_mul, ha, ha]
    simp only [r]
    field_simp)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha₀ hπ
  -- the three oriented edges at a vertex
  have hdeg (v : V) : Nat.card {z : E × Bool // Γ.ends z.1 z.2 = v} = 3 := hΓ v
  have hequiv (v : V) : ∃ e : Fin 3 ≃ {z : E × Bool // Γ.ends z.1 z.2 = v},
      (e 0).1 = x v ∧ (e 1).1 = y v := by
    obtain ⟨e⟩ : Nonempty (Fin 3 ≃ {z : E × Bool // Γ.ends z.1 z.2 = v}) :=
      ⟨(Finite.equivFinOfCardEq (hdeg v)).symm⟩
    let i := e.symm ⟨x v, hx v⟩
    let j := e.symm ⟨y v, hy v⟩
    have hij : i ≠ j := fun h => hxy v (congrArg Subtype.val (e.symm.injective h))
    obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
      have : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by decide
      exact this i j hij
    exact ⟨σ.trans e, by simp [h0, i], by simp [h1, j]⟩
  choose e he0 he1 using hequiv
  let Φ : V × Fin 3 ≃ E × Bool := (Equiv.sigmaEquivProd V (Fin 3)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv fun z : E × Bool => Γ.ends z.1 z.2))
  have hΦ (v : V) (j : Fin 3) : Φ (v, j) = (e v j).1 := rfl
  have hres2 : (2 : ResidueField O) = 0 := by
    rw [← map_ofNat (residue O) 2, hres]
    exact h2
  have hsum := sum_residue_eq_zero hπ hres2 (v := fun v j => g (Φ (v, j))) (m := m)
    (t := fun v => (ε : O) * r v) (fun v => ?_) (fun v => ?_) fun u _ => ?_
  · -- only the vertices of the smallest weight contribute
    simp only [map_mul, ← Finset.mul_sum] at hsum
    have h3 := (mul_eq_zero.1 hsum).resolve_left ((residue_ne_zero_iff_isUnit _).2 ε.isUnit)
    have h4 (v : V) (hv : ¬ ν (A v) = M) : residue O (r v) = 0 := by
      rw [hres]
      change ν (A v / A v₀) < 1
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hM0'), hv₀]
      exact lt_of_le_of_ne (hmax ⟨v, rfl⟩) hv
    have h5 : residue O (∑ v with ν (A v) = M, r v) = 0 := by
      rw [map_sum, ← h3]
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h4 v ?_
      simpa using hv
    rw [hres] at h5
    have h6 : ((∑ v with ν (A v) = M, r v : O) : K) = (∑ v with ν (A v) = M, A v) / A v₀ := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_div]
    rwa [h6, map_div₀, div_lt_one₀ (zero_lt_iff.2 hM0'), hv₀] at h5
  · refine hF ?_
    simp only [map_sum, map_zero, hg, hΦ, ← Finset.smul_sum]
    rw [Equiv.sum_comp (e v) fun z => f z.1, ← Finset.sum_subtype (Finset.univ.filter
      fun z : E × Bool => Γ.ends z.1 z.2 = v) (by simp) f, hf.sum_eq_zero v, smul_zero]
  · rw [hΦ, hΦ, he0, he1]
    change a v = _
    rw [hr, hε]
    ring
  · -- opposite oriented edges cancel
    rw [Finset.sum_filter, Equiv.sum_comp Φ fun z => if lineAdditivePlaneDet u (g z) = 0 then g z else 0,
      Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h3 : g (e, true) = -g (e, false) := hF (by
      rw [map_neg, hg, hg, ← smul_neg, eq_neg_of_add_eq_zero_left (hf.opposite e true)]
      rfl)
    simp only [Fintype.sum_bool, h3, planeDet_neg_right, neg_eq_zero]
    split_ifs <;> simp

/-- **The valuation `ν_𝔭 : K → ℤ ∪ {∞}`** of a prime ideal `𝔭` of the ring of integers of `K`: the
value of `x ≠ 0` is the exponent of `𝔭` in the factorization of the fractional ideal `(x)`, and the
value of `0` is `∞`. In Mathlib the valuation is written multiplicatively. -/
noncomputable def order [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (x : K) :
    WithTop ℤ :=
  open scoped Classical in if x = 0 then ⊤ else ((-(𝔭.valuation K x).log : ℤ) : WithTop ℤ)

section Order

variable [Field K] [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {x y : K}

theorem order_zero : order 𝔭 (0 : K) = ⊤ := ite_eq_left rfl

theorem order_of_ne_zero (hx : x ≠ 0) :
    order 𝔭 x = ((-(𝔭.valuation K x).log : ℤ) : WithTop ℤ) := ite_eq_right hx

theorem order_eq_top_iff : order 𝔭 x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx, order_zero]
  · simp [hx, order_of_ne_zero]

/-- The two ways to write the valuation have opposite orders. -/
theorem order_le_order_iff : order 𝔭 x ≤ order 𝔭 y ↔ 𝔭.valuation K y ≤ 𝔭.valuation K x := by
  by_cases hy : y = 0
  · simp [hy, order_zero]
  have hy' : 𝔭.valuation K y ≠ 0 := (map_ne_zero _).2 hy
  by_cases hx : x = 0
  · rw [hx, order_zero, map_zero, top_le_iff, order_eq_top_iff, le_zero_iff, map_eq_zero]
  rw [order_of_ne_zero hx, order_of_ne_zero hy, WithTop.coe_le_coe, neg_le_neg_iff,
    WithZero.log_le_log hy' ((map_ne_zero _).2 hx)]

theorem order_lt_order_iff : order 𝔭 x < order 𝔭 y ↔ 𝔭.valuation K y < 𝔭.valuation K x := by
  rw [← not_le, ← not_le, order_le_order_iff]

end Order

open scoped Classical in
/-- **Theorem 3 of arXiv:2611.20240.** Let `f` be a flow with values in `K²` on a trivalent graph,
where `K` is a number field, and let `𝔭` be a prime ideal of the ring of integers of `K` that
divides `2`. Let `m < ∞` be the smallest of the valuations of the numbers `A v`. Then the sum of all
`A v` with the valuation `m` has a valuation larger than `m`. -/
theorem theorem_3 [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∈ 𝔭.asIdeal) [Fintype V] [Fintype E] {Γ : Multigraph V E}
    (hΓ : ∀ v, Γ.degree v = 3) {f : E × Bool → K × K} (hf : IsFlow Γ f) {A : V → K}
    (hA : IsVertexDet Γ f A) {m : WithTop ℤ} (hm : m = Finset.univ.inf fun v => order 𝔭 (A v))
    (hm0 : m < ⊤) : m < order 𝔭 (∑ v with order 𝔭 (A v) = m, A v) := by
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [hm, Finset.univ_eq_empty, Finset.inf_empty] at hm0
    exact lt_irrefl _ hm0
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset V) Finset.univ_nonempty
    fun v => order 𝔭 (A v)
  rw [← hm] at hv₀
  have hmin (v : V) : m ≤ order 𝔭 (A v) := hm ▸ Finset.inf_le (Finset.mem_univ v)
  have hA₀ : A v₀ ≠ 0 := fun h => by
    rw [hv₀, h, order_zero] at hm0
    exact lt_irrefl _ hm0
  have hiff (v : V) : order 𝔭 (A v) = m ↔ 𝔭.valuation K (A v) = 𝔭.valuation K (A v₀) := by
    rw [hv₀, le_antisymm_iff, order_le_order_iff, order_le_order_iff, and_comm, ← le_antisymm_iff]
  have h3 : 𝔭.valuation K (2 : K) < 1 := by
    have h4 := (𝔭.valuation_lt_one_iff_mem (K := K) 2).2 h2
    have h5 : algebraMap (𝓞 K) K 2 = 2 := map_ofNat _ 2
    exact h5 ▸ h4
  have h5 := theorem_3_valuation (𝔭.valuation K) h3 hΓ hf hA (M := 𝔭.valuation K (A v₀))
    ((map_ne_zero _).2 hA₀) ⟨⟨v₀, rfl⟩, by
      rintro _ ⟨v, rfl⟩
      exact order_le_order_iff.1 (hv₀ ▸ hmin v)⟩
  simp only [hiff]
  rw [hv₀]
  exact order_lt_order_iff.2 h5

end SteinEquidissection
