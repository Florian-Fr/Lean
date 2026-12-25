module

public import KushkuleyBalanov.Chapter3.DegreeCorollaries
public import TopComb.EquivariantHopf.ManifoldClassification.CodimensionOne
public import TopComb.EquivariantHopf.ManifoldClassification.Realization

/-!
# Chapter 5, Corollary 5.4 for finite abelian groups

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 109–110. Let a finite abelian group `A` act on a closed manifold `M` and orthogonally on `V`,
let `S` be the unit sphere of `V`, let the orbit types `(K)` of `M` with `dim M^K = dim S^K` form a
chain `H 0 > H 1 > … > H n`, and let `S` have a fixed point `y` of `A`.

* `corollary_5_4`, parts (a) and (b): there are integers `a l = α(H l, H (l + 1))`, which do not
  depend on the maps, such that the degrees of the equivariant maps `Φ : M → S` on the sets
  `M^{H i}` are the numbers `∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`, for all families of integers
  `b j`. The numbers `a l` are unique modulo `|H l / H (l + 1)|`.
* `corollary_5_4_c`, part (c): `Φ` is equivariantly homotopic to the constant map with the value `y`
  if and only if all `b j` are zero.

The assumptions are those of `corollary_3_10`. The book states that the condition (5.25) holds for
abelian groups, see `TopComb.OrbitDegree.topDegreeCondition_of_isNilpotent`. In part (b) the
integers `a l` can be chosen independently of the given family `b`. In part (c) the fixed sets
`M^K` are connected and the spheres `S^K` have positive dimension for all isotropy groups `K` of
`M`, as in `theorem_5_5_d`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree

namespace KushkuleyBalanov

section Degrees

variable {A : Type*} [CommGroup A] [Finite A] {M V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction A M] [ContinuousConstSMul A M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : A →* (V ≃ₗᵢ[ℝ] V)} [MulAction A (sphere (0 : V) 1)]

/-- **Corollary 5.4(a), (b)** (p. 109) for finite groups. Let the finite abelian group `A` act
locally linearly on the closed manifold `M` and orthogonally on the unit sphere `S` of `V`, and let
`y` be a point of `S` which is fixed by `A`. Let `dim M^J ≤ dim S^J` for the isotropy groups `J` of
the points of `M`. Let the orbit types in `O_*(M, S)` be those of a chain of subgroups
`H 0 > H 1 > … > H n` as in `corollary_3_10`. There are integers `a 0, …, a (n - 1)`, which depend
only on the actions, such that

(a) for each equivariant map `Φ : M → S` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|` for all `i`;

(b) for all integers `b 0, …, b n` there is an equivariant map `Φ : M → S` with these degrees.

The number `a l` is unique modulo `|H l / H (l + 1)|` as in `corollary_3_10`. -/
theorem corollary_5_4
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hM : IsLocallyLinear A M) {y : sphere (0 : V) 1} (hy : ∀ g : A, g • y = y)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1)))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup A) =
      range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropy M (sphere (0 : V) 1) (H j) (H 0))
    (r : ∀ i, FixedRow ρ M (H i)) (hr : ∀ i, (r i).NormalizerConcordant) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x),
        ∃ b : Fin (n + 1) → ℤ, ∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) =
          ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
            (H j).index) ∧
      (∀ b : Fin (n + 1) → ℤ, ∃ (Φ : C(M, sphere (0 : V) 1))
        (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x), ∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) =
          ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
            (H j).index) ∧
      ∀ (l : Fin n) (X : NormalMap ρ M (H l.castSucc)),
        a l ≡ alpha X (r l.castSucc) * alpha X (r l.succ)
          [ZMOD (H l.succ).relIndex (H l.castSucc)] := by
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨a, ha, hmod⟩ := corollary_3_10 hρ hM hd H hH hO hcmp r hr
  have hc (g : A) (x : M) :
      ContinuousMap.const M y (g • x) = g • ContinuousMap.const M y x := (hy g).symm
  have ha' (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x) :
      ∃ b : Fin (n + 1) → ℤ, ∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) =
        ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
          (H j).index := by
    obtain ⟨b, hb⟩ := ha Φ (ContinuousMap.const M y) hΦ hc
    exact ⟨b, fun i => by rw [← hb i, FixedRow.deg_const, sub_zero]⟩
  refine ⟨a, ha', fun b => ?_, hmod⟩
  have hst (j : Fin (n + 1)) : ∃ x : M, stabilizer A x = H j :=
    ((mem_equalDimensionTypes_iff M _).mp (hO ▸ mem_range_self j)).2.1
  -- normal maps
  have hX (j : Fin (n + 1)) : Nonempty (NormalMap ρ M (H j)) := by
    obtain ⟨x, hx⟩ := hst j
    obtain ⟨T, _, _, _, τ, hτ⟩ := hM x
    have h₁ : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer A x)) := by
      have := r j
      rw [← hx] at this
      exact finrank_fix_add_one this τ
    obtain ⟨D⟩ := exists_normalModel_of_dimLE hM isClosed_empty
      (fun z _ => dimLE_of_coveringDim_le hρ (hd z)) (notMem_empty x) τ hτ h₁
    exact hx ▸ ⟨{ a := x, T := T, tube := τ, model := D }⟩
  let X (j : Fin (n + 1)) : NormalMap ρ M (H j) := (hX j).some
  -- realization with the coefficients of these normal maps
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun i j => fixedCosetSum (X j) (r i)
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun i j => if j ≤ i then
    (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * (H j).index else 0
  have hreal (c : Fin (n + 1) → ℤ) : ∃ (Φ : C(M, sphere (0 : V) 1))
      (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x), ∀ i,
        (r i).deg Φ (isEquiv_of_smul hρ hΦ) = P.mulVec c i := by
    obtain ⟨Φ, hΦ, -, h⟩ := exists_change_sum hM isClosed_empty (fun _ _ h => h.elim)
      (fun j => (X j).model) (fun j => isPreconnected_of_row (r j))
      (fun j => by rw [(r j).fact.out]; exact Nat.le_add_left _ _) (fun j => by
        obtain ⟨x, hx⟩ := hst j
        exact ⟨x, notMem_empty x, congrArg OrbitType.mk hx⟩)
      (isEquiv_of_smul hρ hc) c
    refine ⟨Φ, fun g x => Subtype.ext ((hΦ g x).trans (hρ g (Φ x)).symm), fun i => ?_⟩
    have h₁ := h _ (r i)
    rw [FixedRow.deg_const, sub_zero] at h₁
    refine h₁.trans ?_
    change _ = ∑ j, fixedCosetSum (X j) (r i) * c j
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ (c : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : Q.mulVec c i =
      ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * c j *
        (H j).index := by
    rw [Finset.sum_filter]
    change ∑ j, Q i j * c j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if j ≤ i then _ else _) * c j = _
    split_ifs
    · ring
    · rw [zero_mul]
  choose Φ' hΦ' hdeg using fun j : Fin (n + 1) => hreal (Pi.single j 1)
  choose U hU using fun j => ha' (Φ' j) (hΦ' j)
  have hPQ : P = Q * (Matrix.of U).transpose := by
    ext i j
    have h₁ := (hdeg j i).symm.trans ((hU j i).trans (hQ (U j) i).symm)
    rw [Matrix.mulVec_single_one] at h₁
    exact h₁
  have hself (i : Fin (n + 1)) : Q i i = (H i).index := by
    change (if i ≤ i then _ else _) = _
    rw [ite_eq_left le_rfl, Finset.filter_false_of_mem fun l _ h => (h.1.trans_lt h.2).false,
      Finset.prod_empty, one_mul]
  have hP (i j : Fin (n + 1)) (hij : i < j) : P i j = 0 := by
    refine (r i).orbitCoeff_eq_zero (X j).model fun g hg => hij.not_ge (hH.le_iff_ge.mp ?_)
    intro h hh
    simpa using hg h hh
  have hdiag (i : Fin (n + 1)) : P i i = Q i i ∨ P i i = -Q i i := by
    have h₁ : P i i = alpha (X i) (r i) * (H i).index := by
      change fixedCosetSum (X i) (r i) = _
      rw [fixedCosetSum_self (X i) (r i) (hr i), card_normalizerCosets,
        Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right]
    rw [h₁, hself]
    rcases alpha_self (X i) (r i) with h | h <;> rw [h]
    · exact Or.inl (one_mul _)
    · exact Or.inr (neg_one_mul _)
  have hne (i : Fin (n + 1)) : Q i i ≠ 0 := by
    rw [hself]
    exact_mod_cast Subgroup.index_ne_zero_of_finite
  obtain ⟨c, hc'⟩ := exists_mulVec_eq_of_lowerTriangular hPQ hP
    (fun i j hij => ite_eq_right hij.not_ge) hdiag hne b
  obtain ⟨Φ, hΦ, h⟩ := hreal c
  exact ⟨Φ, hΦ, fun i => by rw [h i, hc', hQ]⟩

end Degrees

section Classification

variable {A : Type} [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction A M]
  [ContinuousSMul A M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : A →* (V ≃ₗᵢ[ℝ] V)} [MulAction A (sphere (0 : V) 1)] [ContinuousSMul A (sphere (0 : V) 1)]

/-- **Corollary 5.4(c)** (pp. 109–110) for finite groups. Under the assumptions of `corollary_5_4`
let the fixed sets `M^K` be connected and let the spheres `S^K` have positive dimension for the
isotropy groups `K` of the points of `M`. Let `Φ : M → S` be an equivariant map, and let
`b 0, …, b n` be integers with

`deg(Φ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|` for all `i`.

Then `Φ` is equivariantly homotopic to the constant map with the value `y` if and only if `b j = 0`
for all `j`. An equivariant cell structure `K` of `M` exists for smooth actions by
`TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_smooth`. -/
theorem corollary_5_4_c
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (K : RelGCWComplex.{0, 0} A (univ : Set M) ∅) (hM : IsLocallyLinear A M)
    {y : sphere (0 : V) 1} (hy : ∀ g : A, g • y = y)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1)))
    (hconn : ∀ x : M, IsPreconnected (fixedSubMulAction (stabilizer A x) M : Set M))
    (h2 : ∀ x : M, 2 ≤ finrank ℝ (fixedVec ρ (stabilizer A x)))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup A) =
      range fun j => OrbitType.mk (H j))
    (r : ∀ i, FixedRow ρ M (H i)) (hr : ∀ i, (r i).NormalizerConcordant) (a : Fin n → ℤ)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x) (b : Fin (n + 1) → ℤ)
    (hb : ∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) =
      ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
        (H j).index) :
    IsGHomotopic A Φ (ContinuousMap.const M y) ↔ ∀ j, b j = 0 := by
  let Ψ : GMap A M (sphere (0 : V) 1) := ⟨ContinuousMap.const M y, fun g _ => (hy g).symm⟩
  let Φ' : GMap A M (sphere (0 : V) 1) := ⟨Φ, hΦ⟩
  have h2' : ∀ L ∈ isotropyTypesOff A (∅ : Set M), 2 ≤ finrank ℝ (fixedVec ρ L) := by
    rintro _ ⟨x, -, rfl⟩
    exact h2 x
  have hS (L : Subgroup A) (hL : L ∈ isotropyTypesOff A (∅ : Set M)) :
      coveringDim (fixedSubMulAction L (sphere (0 : V) 1)) =
        (finrank ℝ (fixedVec ρ L) - 1 : ℕ) :=
    coveringDim_fixedSphere hρ (Nat.sub_add_cancel ((h2' L hL).trans' one_le_two)).symm
  have hF (L : Subgroup A) : coveringDim (fixedPoints L M) = coveringDim (fixedSubMulAction L M) :=
    (fixedPointsEquivFixedSubMulAction M L).coveringDim_congr
  have hchain (L : Subgroup A) (hL : L ∈ isotropyTypesOff A (∅ : Set M))
      (h : coveringDim (fixedPoints L M) = (finrank ℝ (fixedVec ρ L) - 1 : ℕ)) :
      ∃ j, H j = L := by
    have h₁ : OrbitType.mk L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup A) := by
      rw [mem_equalDimensionTypes_iff]
      obtain ⟨x, -, hx⟩ := hL
      exact ⟨orbitType_mk_mono bot_le, ⟨x, hx⟩, by rw [← hF, h, hS L ⟨x, notMem_empty x, hx⟩]⟩
    rw [hO] at h₁
    obtain ⟨j, hj⟩ := h₁
    refine ⟨j, ?_⟩
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hj
    rw [← hg]
    ext h
    refine ⟨fun hh => ⟨h, hh, by simp⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    simpa using hk
  let R (L : Subgroup A) (hL : L ∈ isotropyTypesOff A (∅ : Set M))
      (h : coveringDim (fixedPoints L M) = (finrank ℝ (fixedVec ρ L) - 1 : ℕ)) :
      FixedRow ρ M L := (hchain L hL h).choose_spec ▸ r (hchain L hL h).choose
  have hR {L L' : Subgroup A} (e : L = L') (s : FixedRow ρ M L) : ((e ▸ s : FixedRow ρ M L').mapDeg
      hρ (Φ'.fixed L') = (e ▸ s : FixedRow ρ M L').mapDeg hρ (Ψ.fixed L')) ↔
        s.deg Φ (isEquiv_of_smul hρ hΦ) = 0 := by
    subst e
    exact (Eq.congr_right (s.deg_const y (isEquiv_of_smul hρ Ψ.2))).trans Iff.rfl
  have key := isGHomotopic_iff_deg_eq (f₁ := Φ') (f₂ := Ψ) hρ K hM isClosed_empty
    (fun _ _ h => h.elim) (by rintro _ ⟨x, -, rfl⟩; exact hconn x) h2'
    (fun L hL => by
      rw [hF, ← hS L hL]
      obtain ⟨x, -, rfl⟩ := hL
      exact hd x) R
    (fun L hL h => by
      obtain ⟨j, rfl⟩ := hchain L hL h
      exact topDegreeCondition_of_isNilpotent hρ K hM (r j) (hr j))
    (fun _ h => h.elim)
  refine key.trans ?_
  have h₁ : (∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) = 0) ↔ ∀ j, b j = 0 := by
    have h₂ := forall_sum_mul_eq_zero_iff (ι := (Fin (n + 1))ᵒᵈ)
      (fun j i => if j.ofDual ≤ i.ofDual then
        (∏ l : Fin n with j.ofDual ≤ l.castSucc ∧ l.castSucc < i.ofDual, a l) *
          ((H j.ofDual).index : ℤ) else 0)
      (fun j i h => by
        by_contra h₃
        exact h (ite_eq_right h₃)) (fun j => by
        rw [ite_eq_left le_rfl, Finset.filter_false_of_mem fun l _ h => (h.1.trans_lt h.2).false,
          Finset.prod_empty, one_mul]
        exact_mod_cast Subgroup.index_ne_zero_of_finite) (fun j => b j.ofDual)
    refine Iff.trans (forall_congr' fun i => ?_) h₂
    rw [hb i, Finset.sum_filter]
    refine Eq.congr_left (Finset.sum_congr rfl fun j _ => ?_)
    change (if j ≤ i then (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
      ((H j).index : ℤ) else 0) = b j * (if j ≤ i then
        (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * ((H j).index : ℤ) else 0)
    split_ifs
    · ring
    · rw [mul_zero]
  rw [← h₁]
  constructor
  · intro h i
    obtain ⟨-, ⟨x, hx⟩, hdim⟩ := (mem_equalDimensionTypes_iff M _).mp
      (hO ▸ mem_range_self (f := fun j => OrbitType.mk (H j)) i)
    have hL : H i ∈ isotropyTypesOff A (∅ : Set M) := ⟨x, notMem_empty x, hx⟩
    have hdim' : coveringDim (fixedPoints (H i) M) =
        (finrank ℝ (fixedVec ρ (H i)) - 1 : ℕ) := by rw [hF, hdim, hS _ hL]
    have h₃ := (hR _ _).mp (h (H i) hL hdim')
    have h₄ : (hchain (H i) hL hdim').choose = i :=
      hH.injective (hchain (H i) hL hdim').choose_spec
    rwa [h₄] at h₃
  · intro h L hL h'
    exact (hR _ _).mpr (h _)

end Classification

end KushkuleyBalanov
