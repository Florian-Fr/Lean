module

public import KushkuleyBalanov.Chapter2.MixedPartition
public import KushkuleyBalanov.Chapter2.OrbitModulus
public import KushkuleyBalanov.Chapter2.OrbitPieces
public import TopComb.Dimension.ManifoldDimension
public import TopComb.TransformationGroups.CylinderData
public import TopComb.TransformationGroups.HomotopyDimension

/-!
# Chapter 2, §2.1. Degree comparison for finite groups

The cylinder has one extra dimension on each fixed set. An extension avoiding
the origin on all slice boundaries yields a coset partition of its zero set.
Its signed contributions group by orbit type, yielding both the linear
combination and the congruence forms of the comparison theorem.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval TopComb
open TopComb.EquivHopf

namespace KushkuleyBalanov

attribute [local instance] homotopyAction

/-- The dimension bound on an H-fixed set increases by one on the cylinder. -/
theorem hasCoveringDimLE_fixed_cylinder {G X : Type*} [Group G] [TopologicalSpace X]
    [MetrizableSpace X] [MulAction G X] {n : ℕ} {L : Subgroup G}
    (hd : HasCoveringDimLE (fixedSubMulAction L X) n) :
    HasCoveringDimLE (fixedSubMulAction L (X × I)) (n + 1) := by
  let j : fixedSubMulAction L (X × I) → fixedSubMulAction L X × I :=
    fun p => (⟨p.val.1, fun g hg => congrArg Prod.fst (p.2 g hg)⟩, p.val.2)
  have hj : IsEmbedding j :=
    (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).1
      IsEmbedding.subtypeVal
  have : MetrizableSpace (fixedSubMulAction L X) := IsEmbedding.subtypeVal.metrizableSpace
  exact hj.hasCoveringDimLE (hd.prod_Icc_of_paracompact 0 1)

/-- For a finite action by homeomorphisms the points whose orbit size is
not divisible by d form a closed set. In a neighbourhood of x every
stabilizer is contained in that of x. -/
theorem isClosed_not_dvd_index {G X : Type*} [Group G] [Finite G] [TopologicalSpace X]
    [T2Space X] [MulAction G X] [ContinuousConstSMul G X] (d : ℕ) :
    IsClosed {x : X | ¬ d ∣ (stabilizer G x).index} := by
  suffices IsOpen {x : X | d ∣ (stabilizer G x).index} from this.isClosed_compl
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let U (g : {g : G // g • x ≠ x}) := {y : X | g.val • y = y}ᶜ
  have ho : IsOpen (⋂ g, U g) := isOpen_iInter_of_finite fun g =>
    (isClosed_eq (continuous_const_smul g.val) continuous_id).isOpen_compl
  refine Filter.mem_of_superset (ho.mem_nhds (mem_iInter.mpr fun g => g.property)) ?_
  intro y hy
  refine Dvd.dvd.trans hx (Subgroup.index_dvd_of_le ?_)
  intro g hg
  by_contra hn
  exact mem_iInter.mp hy ⟨g, hn⟩ hg

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  {G : Type*} [Group G] [Finite G] [MulAction G M] [ContinuousConstSMul G M]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (hE : finrank ℝ E = m + 1)
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)

variable (o : HomologicalOrientation M E (m + 1))
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (hc : IsClosed N) (n : Subgroup G → ℕ)
  (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L M) (n L))
  (hy : ∀ x ∉ N, let L := stabilizer G x
    IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
    IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1)))

include hφ hψ hH h₀ h₁ hc hd hy

omit [T2Space M] in
/-- **Lemma 2.2** (pp. 33–35) for ENR fixed sets. The ball extension agrees
with the homotopy on the side, and each family of compact pieces is indexed by
the cosets of a stabilizer in the complement of the side. -/
theorem lemma_2_2_mixed [MetrizableSpace M] :
    ∃ (F : C(M × I, V)) (k : ℕ) (L : Fin k → Subgroup G) (K : ∀ i, G ⧸ L i → Set (M × I)),
      (∀ p, ‖F p‖ ≤ 1) ∧ (∀ x, F (x, 0) = (φ x : V)) ∧ (∀ x, F (x, 1) = (ψ x : V)) ∧
      (∀ (x : N) t, F (x, t) = (H (x,t) : V)) ∧
      (∀ (g : G) x t, F (g • x, t) = radialHomeomorph (Homeomorph.smul g) (F (x,t))) ∧
      (∀ i, ∃ x ∉ N, stabilizer G x = L i) ∧ (∀ i q, IsCompact (K i q)) ∧
      (∀ i q, K i q ⊆ F ⁻¹' {0}) ∧
      (∀ i (g : G) x t, (g • x, t) ∈ K i ↑g ↔ (x,t) ∈ K i ↑(1 : G)) ∧
      ∀ p, F p = 0 → ∃! b : Σ i, G ⧸ L i, p ∈ K b.1 b.2 := by
  have : ContinuousConstSMul G (M × I) := ⟨fun g =>
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨f, fe, f0, f1, fN⟩ := exists_cylinder_data hc hN φ ψ hφ hψ H hH h₀ h₁
  have hy' (p : M × I) (hp : p ∉ cylinderDataSet N) :
      let L := stabilizer G p
      IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
      IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1)) := by
    rw [stabilizer_homotopyAction]
    exact hy p.1 (fun h => hp (Or.inl h))
  obtain ⟨F, k, a, K, hB, hF, he, ha, hK, hs, hq, hp⟩ :=
    exists_ball_map_mixed_partition n (fun L => hasCoveringDimLE_fixed_cylinder (hd L))
      (isClosed_cylinderDataSet hc) (cylinderDataSet_invariant hN) hy' f fe
  refine ⟨F, k, fun i => stabilizer G (a i), K, hB,
    fun x => (hF ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (congrArg Subtype.val (f0 x)),
    fun x => (hF ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (congrArg Subtype.val (f1 x)),
    fun x t => (hF ⟨(x.val, t), Or.inl x.2⟩).trans (congrArg Subtype.val (fN x t)),
    fun g x t => he g (x,t), ?_, hK, hs, fun i g x t => hq i g (x,t), hp⟩
  exact fun i => ⟨(a i).1, fun h => ha i (Or.inl h), (stabilizer_homotopyAction G _).symm⟩

variable [ConnectedSpace M]

include hE

/-- **Theorem 2.1′** (p. 32). The degree difference is a linear combination
of orbit sizes, with one coefficient per orbit type in the complement of N. -/
theorem theorem_2_1_prime_mixed :
    ∃ c : OrbitType G → ℤ, o.degree oS hE ψ - o.degree oS hE φ =
      ∑ L ∈ orbitTypesOff G N, c L * (orbitSize L : ℤ) := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  obtain ⟨F, k, L, K, -, h0, h1, -, he, hL, hK, hs, hq, hp⟩ :=
    lemma_2_2_mixed φ ψ hφ hψ hN H hH h₀ h₁ hc n hd hy
  let D (i : Fin k) (q : G ⧸ L i) := cylι M ⁻¹' K i q
  have hD (i : Fin k) (q : G ⧸ L i) : IsCompact (D i q) := by
    apply (isOpenEmbedding_cylι M).isInducing.isCompact_preimage' (hK i q)
    rintro ⟨x,t⟩ hx
    have hz : F (x,t) = 0 := hs i q hx
    have nz (v : sphere (0 : V) 1) : (v : V) ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; exact one_pos)
    rw [mem_range_cylι]
    exact ⟨fun ht => nz (φ x) ((h0 x).symm.trans (by rwa [show t = 0 from Subtype.ext ht] at hz)),
      fun ht => nz (ψ x) ((h1 x).symm.trans (by rwa [show t = 1 from Subtype.ext ht] at hz))⟩
  obtain ⟨c, h⟩ := theorem_2_1_prime_of_partition_homeomorph o hE oS
    (MulAction.toPermHom G M) (fun g => continuous_const_smul g)
    (fun g => radialHomeomorph (Homeomorph.smul g)) (fun _ => radialHomeomorph_zero _)
    φ ψ F h0 h1 he L D hD (fun i g x t => hq i g x _) (fun p => hp (cylι M p))
  obtain ⟨a, ha⟩ := exists_sum_orbitTypesOff L hL c
  exact ⟨a, h.trans ha⟩

/-- **Theorem 2.1** (p. 32). Comparison modulo the gcd of the sizes of
orbits in the complement of the prescribed invariant set. -/
theorem theorem_2_1_mixed :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (orbitModulus G N : ℤ)] := by
  obtain ⟨c, h⟩ := theorem_2_1_prime_mixed hE φ ψ hφ hψ hN H hH h₀ h₁ o oS hc n hd hy
  rw [Int.modEq_iff_dvd, h]
  exact Finset.dvd_sum fun L hL =>
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hL)) _

/-- Comparison modulo any common divisor of the orbit sizes. -/
theorem theorem_2_1_mixed_dvd (d : ℕ) (hdiv : ∀ x ∉ N, d ∣ (stabilizer G x).index) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (d : ℤ)] :=
  (theorem_2_1_mixed hE φ ψ hφ hψ hN H hH h₀ h₁ o oS hc n hd hy).of_dvd
    (Int.natCast_dvd_natCast.mpr (dvd_orbitModulus_iff.mpr hdiv))

omit hc hy in
/-- **Theorem 2.1** for a possibly nonclosed homotopy set. In this version
the target condition is imposed at every orbit whose size is a multiple of
the modulus. One can then restrict the homotopy to the closed set of all
remaining orbits. -/
theorem theorem_2_1_mixed_of_dvd_index
    (hs : ∀ x : M, orbitModulus G N ∣ (stabilizer G x).index → let L := stabilizer G x
      IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
      IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1))) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (orbitModulus G N : ℤ)] := by
  let d := orbitModulus G N
  let A := {x : M | ¬ d ∣ (stabilizer G x).index}
  have ha : A ⊆ N := fun x hx => Classical.byContradiction fun h => hx (orbitModulus_dvd G h)
  have hi (g : G) (x : M) (hx : x ∈ A) : g • x ∈ A := by
    have he : (stabilizer G (g • x)).index = (stabilizer G x).index := by
      rw [← orbitSize_mk, ← orbitSize_mk (stabilizer G x)]
      exact congrArg orbitSize (orbitTypeOf_smul G g x)
    exact fun h => hx (he ▸ h)
  let H' := H.comp (⟨Prod.map (inclusion ha) id, (continuous_inclusion _).prodMap continuous_id⟩ :
    C(A × I, N × I))
  exact theorem_2_1_mixed_dvd hE φ ψ hφ hψ hi H' (fun g x => hH g (inclusion ha x))
    (fun x => h₀ (inclusion ha x)) (fun x => h₁ (inclusion ha x)) o oS
    (isClosed_not_dvd_index d) n hd (fun x hx => hs x (not_not.mp hx)) d
    (fun _ hx => not_not.mp hx)

end KushkuleyBalanov
