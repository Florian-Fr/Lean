module

public import TopComb.Index.DegreeFactorization
public import TopComb.Index.EquivHopf.OrbitTypeComparison

/-!
# Chapter 5. Existence of equivariant maps

Section 5.4 (pp. 116–117). Let a finite group `G` act on a closed connected oriented manifold `M` of
dimension `n`. The properties `(Γ)` and `(Γ′)` ask for an equivariant map from `M` to a sphere of
dimension `n` whose degree is prime to `|G|`, or to the greatest common divisor `α(G)` of the sizes
of the orbits of `M`. They imply lower bounds for the dimension of the spaces to which `M` can be
mapped equivariantly.

* `PropertyGamma`, `PropertyGammaPrime`: the two definitions.
* `theorem_5_6`: a metric `G`-space `N` with an equivariant map `M → N` has `Hₙ(N; ℤ) ≠ 0`, and
  `n ≤ dim N`.
* `proposition_5_6`: the case of free actions and manifolds, a theorem of J. Daccach.

As in Theorem 1.3, the conditions on the fixed sets `S^H` are stated for Euclidean neighborhood
retracts: `S^H` is a Euclidean neighborhood retract and is connected below a bound `d` for the
dimension of the set of the points of orbit type `(H)`. With `d = n_i + 1` this is the global
connectivity in the dimensions `0, …, n_i`. The dimension of a space is its covering dimension, and
the dimension of the manifold `M` is positive.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval TopComb
  TopComb.EquivHopf

namespace KushkuleyBalanov

section Alpha

variable (G M : Type*) [Group G] [Finite G] [MulAction G M]

open scoped Classical in
/-- The number `α(G)` of Section 5.4: the greatest common divisor of the indices `|G / H|` of the
isotropy groups `H` of the points of `M`. -/
def orbitGcd : ℕ :=
  (toFinite (range fun x : M => stabilizer G x)).toFinset.gcd Subgroup.index

theorem dvd_orbitGcd_iff {d : ℕ} : d ∣ orbitGcd G M ↔ ∀ x : M, d ∣ (stabilizer G x).index := by
  classical
  simp [orbitGcd, Finset.dvd_gcd_iff]

theorem orbitGcd_dvd (x : M) : orbitGcd G M ∣ (stabilizer G x).index :=
  (dvd_orbitGcd_iff G M).mp dvd_rfl x

/-- For a free action on a nonempty space `α(G)` is the order of the group. -/
theorem orbitGcd_of_free [Nonempty M] (h : ∀ x : M, stabilizer G x = ⊥) :
    orbitGcd G M = Nat.card G := by
  refine Nat.dvd_antisymm ?_ ((dvd_orbitGcd_iff G M).mpr fun x => by rw [h x, Subgroup.index_bot])
  obtain ⟨x⟩ := ‹Nonempty M›
  simpa [h x] using orbitGcd_dvd G M x

end Alpha

/-- The condition which relates the orbit types of a `G`-space `X` to the fixed sets of a
`G`-space `S`: for every orbit type `(H)` of `X` there is a bound `d(H)` for the dimension of the
set of the points of type `(H)` such that `S^H` is a Euclidean neighborhood retract which is
connected below `d(H)`. -/
def FixedSetsConnected (G X S : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace S] [MulAction G S] : Prop :=
  ∃ d : OrbitType G → ℕ, ∀ x : X,
    HasCoveringDimLE (pointsOfType G (stabilizer G x) : Set X) (d (orbitTypeOf G x)) ∧
    IsENR (fixedSubMulAction (stabilizer G x) S) ∧
    IsConnBelow (d (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) S)

/-- For a free action on a space of dimension at most `n` the condition on the fixed sets of a
sphere of dimension at least `n` holds. -/
theorem fixedSetsConnected_of_free {G X V : Type*} [Group G] [TopologicalSpace X]
    [MetrizableSpace X] [MulAction G X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MulAction G (sphere (0 : V) 1)] (hf : ∀ x : X, stabilizer G x = ⊥) {n : ℕ}
    (hd : HasCoveringDimLE X n) (hn : n < finrank ℝ V) :
    FixedSetsConnected G X (sphere (0 : V) 1) := by
  let e := fixedSubMulActionBotHomeomorph G (sphere (0 : V) 1)
  refine ⟨fun _ => n, fun x => ⟨IsEmbedding.subtypeVal.hasCoveringDimLE hd, ?_⟩⟩
  rw [hf x]
  exact ⟨IsENR.of_homeomorph (Or.inr (isEuclideanNeighborhoodRetract_sphere V (by omega))) e.symm,
    (IsConnBelow.homeomorph_iff e _).mpr (isConnBelow_sphere_of_finrank hn)⟩

section Properties

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}
  (G : Type*) [Group G] [Finite G] [MulAction G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)

/-- **Property `(Γ)`** (p. 116) of a closed connected oriented manifold `M` of dimension `m + 1`
with a free action of a nontrivial finite group `G`: there are a free action of `G` on the sphere of
the same dimension and an equivariant map from `M` to the sphere whose degree is prime to the order
of `G`. -/
def PropertyGamma : Prop :=
  Nontrivial G ∧ (∀ x : M, stabilizer G x = ⊥) ∧
  ∃ (_ : MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))
    (_ : ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (Ψ : C(M, sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)),
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1, stabilizer G x = ⊥) ∧
    (∀ (g : G) x, Ψ (g • x) = g • Ψ x) ∧ IsCoprime (o.degree oS hE Ψ) (Nat.card G : ℤ)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = m + 1 + 1)] [MulAction G (sphere (0 : V) 1)]

/-- The conditions 1) and 2) in the definition of the property `(Γ′)`, for a given action of `G` on
a sphere `S(V)` of the same dimension as `M`: the fixed sets of the isotropy groups of `M` satisfy
the condition on connectivity, and there is an equivariant map `Ψ : M → S(V)` whose degree is prime
to `α(G)`. -/
def IsGammaPrimeSphere
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    Prop :=
  FixedSetsConnected G M (sphere (0 : V) 1) ∧
  ∃ Ψ : C(M, sphere (0 : V) 1), (∀ (g : G) x, Ψ (g • x) = g • Ψ x) ∧
    IsCoprime (o.degree oS hE Ψ) (orbitGcd G M : ℤ)

omit [MulAction G (sphere (0 : V) 1)] in
/-- **Property `(Γ′)`** (p. 117) of a closed connected oriented manifold `M` of dimension `m + 1`
with an action of a nontrivial finite group `G`: there is an action of `G` on the sphere of the same
dimension which satisfies the conditions 1) and 2). -/
def PropertyGammaPrime : Prop :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  Nontrivial G ∧
  ∃ (_ : MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))
    (_ : ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)),
    IsGammaPrimeSphere G o hE oS

variable {G}

/-- For a free action the condition of property `(Γ)` on a sphere implies the conditions of property
`(Γ′)`. -/
theorem isGammaPrimeSphere_of_free
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hM : ∀ x : M, stabilizer G x = ⊥) (Ψ : C(M, sphere (0 : V) 1))
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (hc : IsCoprime (o.degree oS hE Ψ) (Nat.card G : ℤ)) : IsGammaPrimeSphere G o hE oS := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  have hd : HasCoveringDimLE M (m + 1) :=
    coveringDim_le_iff.mp ((coveringDim_eq_of_chartedSpace (X := M) (E := E)).trans
      (congrArg Nat.cast hE)).le
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  exact ⟨fixedSetsConnected_of_free hM hd (by omega), Ψ, hΨ, by rwa [orbitGcd_of_free G M hM]⟩

omit [MulAction G (sphere (0 : V) 1)] in
/-- A manifold with property `(Γ)` has property `(Γ′)`. -/
theorem PropertyGamma.propertyGammaPrime (h : PropertyGamma G o hE) :
    PropertyGammaPrime G o hE := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨h₁, h₂, i₁, i₂, oS, Ψ, -, hΨ, hc⟩ := h
  exact ⟨h₁, i₁, i₂, oS, isGammaPrimeSphere_of_free o hE oS h₂ Ψ hΨ hc⟩

variable [ContinuousConstSMul G M] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  {N : Type} [TopologicalSpace N] [MetrizableSpace N] [MulAction G N] [ContinuousConstSMul G N]

/-- **Theorem 5.6** (p. 117). Let `M` be a closed connected oriented manifold of dimension
`n = m + 1` with property `(Γ′)` for the action of `G` on the sphere `S(V)`, and let `α(G) > 1`. Let
`N` be a metric `G`-space such that for every orbit type `(D)` of `N` the set of the points of this
type has dimension at most `d(D)` and `S(V)^D` is a Euclidean neighborhood retract connected below
`d(D)`. If there is an equivariant map `f : M → N`, then `Hₙ(N; ℤ) ≠ 0` and `n ≤ dim N`. -/
theorem theorem_5_6 (hM : IsGammaPrimeSphere G o hE oS) (hα : 1 < orbitGcd G M)
    (hN : FixedSetsConnected G N (sphere (0 : V) 1)) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) ∧
      ((m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim N := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  obtain ⟨⟨d, hd⟩, Ψ, hΨ, hc⟩ := hM
  obtain ⟨n, hn⟩ := hN
  obtain ⟨ψ, hψ⟩ := exists_equivariant_map_of_orbitTypes (G := G) (X := N)
    (Y := sphere (0 : V) 1) n (fun x => (hn x).1) (fun x => (hn x).2)
  -- the degree of `ψ ∘ f` is not zero
  have hne : o.degree oS hE (ψ.comp f) ≠ 0 := by
    intro h0
    have h := degree_modEq_of_dvd_index (G := G) o hE oS (ψ.comp f) Ψ
      (fun g x => by simp [hf, hψ]) hΨ isClosed_empty (fun _ _ h => h.elim)
      ⟨fun x => x.1.2.elim, continuous_of_discreteTopology⟩
      (fun _ x => x.2.elim) (fun x => x.2.elim) (fun x => x.2.elim) d
      (fun x _ => (IsEmbedding.inclusion sdiff_subset).hasCoveringDimLE (hd x).1)
      (fun x _ => (hd x).2)
      (orbitGcd G M) (fun x _ => orbitGcd_dvd G M x)
    rw [h0] at h
    have hdvd : (orbitGcd G M : ℤ) ∣ o.degree oS hE Ψ := by simpa using h.dvd
    exact hα.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp (hc.isUnit_of_dvd' hdvd dvd_rfl)))
  constructor
  · rw [← not_subsingleton_iff_nontrivial]
    exact fun hs => hne (degree_comp_eq_zero_of_subsingleton_homology o hE oS
      finrank_euclideanSpace_fin hs ψ f)
  · by_contra hlt
    exact hne (degree_comp_eq_zero_of_hasCoveringDimLE o hE oS
      (coveringDim_lt_iff.mp (not_le.mp hlt)) (Nat.lt_succ_self m) ψ f)

/-- **Theorem 5.6 for a manifold with property `(Γ′)`**: there is an action of `G` on the sphere of
the same dimension `n` as `M` which satisfies the conditions 1) and 2) of the definition, and every
metric `G`-space `N` which satisfies the condition on the fixed sets of this sphere and admits an
equivariant map `M → N` has `Hₙ(N; ℤ) ≠ 0` and `n ≤ dim N`. -/
theorem theorem_5_6_of_property (hM : PropertyGammaPrime G o hE) (hα : 1 < orbitGcd G M) :
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∃ (_ : MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)),
      (∃ oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)
        (EuclideanSpace ℝ (Fin (m + 1))) (m + 1), IsGammaPrimeSphere G o hE oS) ∧
      ∀ (N : Type) [TopologicalSpace N] [MetrizableSpace N] [MulAction G N]
        [ContinuousConstSMul G N],
        FixedSetsConnected G N (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) →
        ∀ f : C(M, N), (∀ (g : G) x, f (g • x) = g • f x) →
        Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) ∧
          ((m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim N := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨-, i₁, i₂, oS, hS⟩ := hM
  exact ⟨i₁, ⟨oS, hS⟩, fun N _ _ _ _ hN f hf => theorem_5_6 o hE oS hS hα hN f hf⟩

/-- **Proposition 5.6** (Daccach, p. 116). Let `M` be a closed connected oriented manifold of
dimension `m + 1` with property `(Γ)`, and let `N` be a manifold of dimension `n` on which `G` acts
freely. If there is an equivariant map `M → N`, then `m + 1 ≤ n`. -/
theorem proposition_5_6 (hM : PropertyGamma G o hE) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {N : Type} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace F N] {n : ℕ} (hF : finrank ℝ F = n) [MulAction G N]
    [ContinuousConstSMul G N] (hN : ∀ x : N, stabilizer G x = ⊥) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) : m + 1 ≤ n := by
  by_contra hlt
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  have : MetrizableSpace N := metrizableSpace_of_t3_secondCountable N
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have : Nonempty N := ⟨f x⟩
  have hd : coveringDim N = n := by rw [coveringDim_eq_of_chartedSpace (E := F), hF]
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hG, hfree, i₁, i₂, oS, Ψ, -, hΨ, hc⟩ := hM
  have h := (theorem_5_6 o hE oS (isGammaPrimeSphere_of_free o hE oS hfree Ψ hΨ hc)
    (by rw [orbitGcd_of_free G M hfree]; exact Finite.one_lt_card)
    (fixedSetsConnected_of_free hN (coveringDim_le_iff.mp hd.le)
      (by rw [finrank_euclideanSpace_fin]; omega)) f hf).2
  rw [hd] at h
  exact hlt (by exact_mod_cast h)

end Properties

end KushkuleyBalanov
