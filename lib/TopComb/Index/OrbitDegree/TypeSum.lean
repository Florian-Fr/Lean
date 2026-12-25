module

public import TopComb.Index.OrbitDegree.OrbitInduction
public import TopComb.Index.OrbitDegree.CoefficientTransport
public import TopComb.Index.OrbitDegree.NormalModelExists

/-!
# The difference of the degrees as a sum over orbit types

Let a finite group `G` act on a compact space `M` with linear tubes at all points, and let `V` be an
orthogonal representation of `G`. Let `φ` and `ψ` be equivariant maps from `M` to the unit sphere of
`V` which are related by an equivariant homotopy on a closed invariant set `N`, and suppose that for
the isotropy groups `K` of the points outside `N` the dimension of `M^K` is at most that of the unit
sphere of `V^K`. For each orbit type `(K)` outside `N` for which the two dimensions are equal,
choose a normal model. There are integers `b(K)` such that for all subgroups `H` for which `M^H` and
the unit sphere of `V^H` are oriented manifolds of the same positive dimension

`deg ψ^H - deg φ^H = ∑_(K) b(K) ∑_(g K ∈ (G/K)^H) α(K, g⁻¹ H g)`,

where `α(K, g⁻¹ H g)` is the local degree of the normal model on the `H`-fixed directions at the
point `g K` of the orbit. This is Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps* (p. 48), for finite groups, under the stated inequality of the
dimensions. The action need not be smooth.

* `TopComb.OrbitDegree.IsLocallyLinear G M`: actions with linear tubes at all points;
* `TopComb.OrbitDegree.exists_degree_sub_eq_sum_types`: the formula;
* `TopComb.OrbitDegree.exists_normalModel_of_dimLE`: under the inequality of the dimensions there
  are normal models for all orbit types with equal dimensions. -/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

/-- **Locally linear actions** (locally smooth actions in the sense of Bredon, *Introduction to
Compact Transformation Groups*, IV.1): at each point there is a linear tube, given by an orthogonal
representation of the isotropy group. -/
def IsLocallyLinear (G M : Type*) [Group G] [TopologicalSpace M] [MulAction G M] : Prop :=
  ∀ a : M, ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T)
    (_ : FiniteDimensional ℝ T) (τ : LinearTube M T (stabilizer G a) a), τ.IsTube

section Restrict

variable {G : Type*} [Group G] {M T : Type*} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The restriction of a linear chart to a smaller group. -/
def LinearTube.restrict {K L : Subgroup G} {a : M} (τ : LinearTube M T L a) (h : K ≤ L) :
    LinearTube M T K a where
  rep := τ.rep.comp (Subgroup.inclusion h)
  e := τ.e
  isOpenEmbedding := τ.isOpenEmbedding
  apply_zero := τ.apply_zero
  apply_smul k t := τ.apply_smul (Subgroup.inclusion h k) t

/-- Two normed spaces with open embeddings into one space with a common value have the same
dimension. -/
theorem finrank_eq_of_isOpenEmbedding_of_eq {X A B : Type*} [TopologicalSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] {j : A → X} {k : B → X} (hj : IsOpenEmbedding j)
    (hk : IsOpenEmbedding k) {u : A} {v : B} (h : j u = k v) : finrank ℝ A = finrank ℝ B := by
  let U : Set A := j ⁻¹' range k
  have hU : IsOpen U := hk.isOpen_range.preimage hj.continuous
  have : Nonempty U := ⟨⟨u, v, h.symm⟩⟩
  have h₁ : IsOpenEmbedding (fun x : U => (⟨j x, x.2⟩ : range k)) := by
    refine .of_comp _ hk.isOpen_range.isOpenEmbedding_subtypeVal ?_
    exact hj.comp hU.isOpenEmbedding_subtypeVal
  exact hU.isOpenEmbedding_subtypeVal.finrank_eq
    (hk.isEmbedding.toHomeomorph.symm.isOpenEmbedding.comp h₁)

end Restrict

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

variable (ρ) in
/-- The dimension of the fixed set of the isotropy group `K` of `a` near `a` is at most the
dimension of the unit sphere of `V^K`. -/
def DimLE (a : M) : Prop :=
  ∀ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T)
    (τ : LinearTube M T (stabilizer G a) a),
    finrank ℝ τ.fix + 1 ≤ finrank ℝ (fixedVec ρ (stabilizer G a))

variable (ρ) in
/-- The dimension of the fixed set of the isotropy group `K` of `a` near `a` is equal to the
dimension of the unit sphere of `V^K`. -/
def DimEq (a : M) : Prop :=
  ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T)
    (τ : LinearTube M T (stabilizer G a) a),
    finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G a))

variable [FiniteDimensional ℝ V]

/-- **Normal models under the inequality of the dimensions.** If the inequality holds outside a
closed set `N`, there is a normal model at every point outside `N` for which the dimensions are
equal. -/
theorem exists_normalModel_of_dimLE [Finite G] (hM : IsLocallyLinear G M) {N : Set M}
    (hN : IsClosed N) (hd : ∀ x ∉ N, DimLE ρ x) {a : M} (ha : a ∉ N) {T : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (τ : LinearTube M T (stabilizer G a) a) (hτ : τ.IsTube)
    (h : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G a))) :
    Nonempty (NormalModel τ ρ) := by
  refine exists_normalModel τ h fun t L hL => ?_
  -- a point near `a` with the isotropy group `L`
  obtain ⟨δ, hδ, hy⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.e (δ • t) ∉ N := by
    have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, τ.e (δ • t) ∈ Nᶜ := by
      refine (by fun_prop : Continuous fun δ : ℝ => τ.e (δ • t)).continuousAt.eventually_mem
        (hN.isOpen_compl.mem_nhds ?_)
      rwa [zero_smul, τ.apply_zero]
    have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, τ.e (δ • t) ∈ Nᶜ := h₁.filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, h₂, h₃⟩ := (h₂.and self_mem_nhdsWithin).exists
    exact ⟨δ, h₃, h₂⟩
  have hst (g : G) : g ∈ stabilizer G (τ.e (δ • t)) ↔ ∃ h : g ∈ stabilizer G a, ⟨g, h⟩ ∈ L := by
    have h₁ (k : stabilizer G a) : (k : G) • τ.e (δ • t) = τ.e (δ • t) ↔ k ∈ L := by
      rw [← τ.apply_smul, τ.isOpenEmbedding.injective.eq_iff, map_smul,
        (smul_right_injective T hδ.ne').eq_iff, hL]
    constructor
    · intro hg
      have h₂ := hτ g _ _ hg
      exact ⟨h₂, (h₁ ⟨g, h₂⟩).mp hg⟩
    · rintro ⟨h₂, h₃⟩
      exact (h₁ ⟨g, h₂⟩).mpr h₃
  obtain ⟨S, i₁, i₂, i₃, χ, -⟩ := hM (τ.e (δ • t))
  have h₁ := hd _ hy S i₁ i₂ i₃ χ
  have h₂ : fixedVec (ρ.comp (stabilizer G a).subtype) L =
      fixedVec ρ (stabilizer G (τ.e (δ • t))) := by
    ext v
    constructor
    · intro hv g hg
      obtain ⟨h₂, h₃⟩ := (hst g).mp hg
      exact hv ⟨g, h₂⟩ h₃
    · exact fun hv k hk => hv k ((hst k).mpr ⟨k.2, hk⟩)
  have hg : ∀ h ∈ stabilizer G (τ.e (δ • t)), (1 : G)⁻¹ * h * 1 ∈ stabilizer G a := fun g hg => by
    simpa using ((hst g).mp hg).1
  have h₃ : fixedVec τ.rep L = τ.fixAt (stabilizer G (τ.e (δ • t))) 1 := by
    ext v
    constructor
    · intro hv k hk
      have hk' : (1 : G) * k * 1⁻¹ ∈ stabilizer G (τ.e (δ • t)) := hk
      rw [one_mul, inv_one, mul_one] at hk'
      exact hv k ((hst k).mp hk').2
    · refine fun hv k hk => hv k ?_
      change (1 : G) * k * 1⁻¹ ∈ stabilizer G (τ.e (δ • t))
      rw [one_mul, inv_one, mul_one]
      exact (hst k).mpr ⟨k.2, hk⟩
  have h₄ : δ • t ∈ τ.fixAt (stabilizer G (τ.e (δ • t))) 1 := by
    rw [← h₃]
    exact fun k hk => by rw [map_smul, (hL k).mp hk]
  have h₅ : finrank ℝ (τ.fixAt (stabilizer G (τ.e (δ • t))) 1) = finrank ℝ χ.fix :=
    finrank_eq_of_isOpenEmbedding_of_eq (τ.isOpenEmbedding_fixAt hg) χ.isOpenEmbedding_fix
      (u := ⟨δ • t, h₄⟩) (v := 0) (Subtype.ext ((one_smul G _).trans χ.apply_zero.symm))
  rw [h₂, h₃, h₅]
  exact h₁

variable [CompactSpace M]

/-- The coefficients of a point of the orbit type of a given normal model are those of the model, up
to one sign. -/
theorem NormalModel.hasOrbitCoeff [Finite G] (hM : IsLocallyLinear G M) {K : Subgroup G} {a : M}
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {τ : LinearTube M T K a} (D : NormalModel τ ρ)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) {y : M} (hy : stabilizer G y = K) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ HasOrbitCoeff ρ y fun _ r => ε * r.orbitCoeff D := by
  subst hy
  obtain ⟨S, i₁, i₂, i₃, χ, hχ⟩ := hM y
  obtain ⟨D', ε, hε, h⟩ := exists_normalModel_of_isConnected hK (fun x hx => by
    obtain ⟨S, i₁, i₂, i₃, χ, -⟩ := hM x
    exact ⟨S, i₁, i₂, i₃, ⟨χ.restrict fun k hk => hx k hk⟩⟩) D χ
  refine ⟨ε, hε, S, i₁, i₂, i₃, inferInstance, χ, hχ, Or.inr ⟨D', ?_⟩⟩
  funext H r
  exact (r.orbitCoeff_eq_mul (h H · r)).symm

/-- **The degrees of equivariant maps on the fixed sets**, Theorem 3.1 of Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps* (p. 48), for finite groups. Let the action
of `G` on `M` be locally linear, let `φ` and `ψ` be equivariant maps to the unit sphere of `V` which
are related on the closed invariant set `N`, and let `dim M^K ≤ dim S(V^K)` hold for the isotropy
groups of the points outside `N`. Let normal models `D i` be given for finitely many groups `K i`
with connected fixed sets, among them groups of all orbit types outside `N` for which the two
dimensions are equal. There are integers `b i` such that, for all subgroups `H` at once, the
difference of the degrees of `ψ` and `φ` on the `H`-fixed points is the sum of the products of `b i`
and of the coefficient of the `i`-th orbit type. -/
theorem exists_degree_sub_eq_sum_types [Finite G] (hM : IsLocallyLinear G M)
    {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ) {N : Set M}
    (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (h : Related ρ N φ ψ)
    (hd : ∀ x ∉ N, DimLE ρ x) {ι : Type*} [Fintype ι] {K : ι → Subgroup G} {a : ι → M}
    {T : ι → Type} [∀ i, NormedAddCommGroup (T i)] [∀ i, InnerProductSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] {τ : ∀ i, LinearTube M (T i) (K i) (a i)}
    (D : ∀ i, NormalModel (τ i) ρ) (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ x ∉ N, DimEq ρ x → ∃ i, orbitTypeOf G x = OrbitType.mk (K i)) :
    ∃ b : ι → ℤ, ∀ (H : Subgroup G) (r : FixedRow ρ M H),
      r.deg ψ hψ - r.deg φ hφ = ∑ i, b i * r.orbitCoeff (D i) := by
  classical
  have key (x : M) : ∃ w : ι → ℤ, x ∉ N →
      ∃ g : G, HasOrbitCoeff ρ (g • x) fun _ r => ∑ i, w i * r.orbitCoeff (D i) := by
    by_cases hx : x ∈ N
    · exact ⟨0, fun h => (h hx).elim⟩
    by_cases he : DimEq ρ x
    · obtain ⟨i, hi⟩ := hcov x hx he
      obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hi
      have hy : stabilizer G (g • x) = K i :=
        (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg
      obtain ⟨ε, -, h₁⟩ := (D i).hasOrbitCoeff hM (hK i) hy
      refine ⟨Pi.single i ε, fun _ => ⟨g, ?_⟩⟩
      convert h₁ using 3 with H r
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        fun h => (h (Finset.mem_univ i)).elim, Pi.single_eq_same]
    · refine ⟨0, fun _ => ⟨1, ?_⟩⟩
      rw [one_smul]
      obtain ⟨S, i₁, i₂, i₃, χ, hχ⟩ := hM x
      refine ⟨S, i₁, i₂, i₃, inferInstance, χ, hχ, Or.inl ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_ne (hd x hx S i₁ i₂ i₃ χ) fun h => he ⟨S, i₁, i₂, i₃, χ, h⟩
      · funext H r
        simp
  choose w hw using key
  obtain ⟨c, -, hc⟩ := exists_degree_sub_eq_sum_orbits hφ hψ hN hNi h
    (fun x _ r => ∑ i, w x i * r.orbitCoeff (D i)) hw
  refine ⟨fun i => c.sum fun x n => n * w x i, fun H r => ?_⟩
  rw [hc, Finsupp.sum]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

end TopComb.OrbitDegree
