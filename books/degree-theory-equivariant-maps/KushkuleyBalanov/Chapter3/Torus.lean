module

public import KushkuleyBalanov.Chapter2.Orthogonal
public import KushkuleyBalanov.Chapter2.TorusComparison
public import TopComb.TransformationGroups.DenseChains

/-!
# Chapter 3, §3.1. Fixed sets and degree comparison for tori

The fixed sets of a dense increasing family stabilize on compact locally smooth
spaces of a commutative Lie group. For finite p-subgroups, congruences modulo
the gcd of orbit sizes off the fixed set then imply equality over the integers.

For a torus acting on a manifold and an orthogonal sphere, the strict inequality
between the dimensions of the fixed manifold and the fixed sphere gives a
homotopy on the fixed set. Corollary 2.3 then gives equality without hypotheses
on the other fixed sets.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval TopComb

namespace KushkuleyBalanov

/-- **Proposition 3.1(a)** (p. 47). Both fixed sets stabilize. The subgroups
can form any increasing family of dense union, and the two compact spaces
need only carry locally smooth actions. -/
theorem proposition_3_1_a {T M S ι : Type*} [CommGroup T] [TopologicalSpace T]
    [CompactSpace T] [TopologicalSpace M] [T1Space M] [CompactSpace M] [MulAction T M]
    [ContinuousSMul T M] [TopologicalSpace S] [T1Space S] [CompactSpace S]
    [MulAction T S] [ContinuousSMul T S] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) (hM : IsLocallySmooth T M)
    (hS : IsLocallySmooth T S) {P : ι → Subgroup T}
    (hm : Monotone P) (hd : Dense (⋃ i, (P i : Set T))) :
    ∃ i, ∀ j ≥ i, fixedPoints (P j) M = fixedPoints T M ∧
      fixedPoints (P j) S = fixedPoints T S := by
  apply eventually_atTop.1
  exact (eventually_fixedPoints_eq_of_dense_iUnion hm hd
    (finite_range_stabilizer_of_locallySmooth hT hM)).and
    (eventually_fixedPoints_eq_of_dense_iUnion hm hd
      (finite_range_stabilizer_of_locallySmooth hT hS))

section Chain

variable {G ι : Type*} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
  [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {P : ι → Subgroup G}
  [∀ i, Finite (P i)] {p : ℕ} [Fact p.Prime] (hp : ∀ i, IsPGroup p (P i))
  (hm : Monotone P) (hd : Dense (⋃ i, (P i : Set G)))

include hp hm hd

/-- For finite p-subgroups of a connected group, eventual congruence modulo
the orbit gcd outside N implies equality if N contains all fixed points. -/
theorem eq_of_eventually_modEq_orbitModulus {X : Type*} [TopologicalSpace X] [T1Space X]
    [MulAction G X] [ContinuousSMul G X] {N : Set X} (hfix : fixedPoints G X ⊆ N)
    (hf : (stabilizer G '' Nᶜ).Finite) {a b : ℤ}
    (h : ∀ᶠ i in atTop, a ≡ b [ZMOD (orbitModulus (P i) N : ℤ)]) :
    a = b := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (b - a).natAbs (Fact.out (p := p.Prime)).one_lt
  have hdvd := eventually_pow_dvd_index_stabilizer_of_dense_iUnion hm hd hp hf
    (fun _ hx h => hx (hfix h)) r
  obtain ⟨i, hi, hi'⟩ := (h.and hdvd).exists
  have hpow : p ^ r ∣ orbitModulus (P i) N := dvd_orbitModulus_iff.mpr hi'
  have hdiv := (Int.natCast_dvd_natCast.mpr hpow).trans (Int.modEq_iff_dvd.mp hi)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hr))).symm

end Chain

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- Degree comparison along a dense chain of finite p-groups. Only the
subgroups far enough along the chain need satisfy the fixed-set hypotheses
of the finite comparison theorem. -/
theorem degree_eq_of_dense_pGroup_chain {G ι : Type*} [Group G] [TopologicalSpace G]
    [PreconnectedSpace G] [MulAction G M] [ContinuousSMul G M]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {P : ι → Subgroup G}
    [∀ i, Finite (P i)] {p : ℕ} [Fact p.Prime] (hp : ∀ i, IsPGroup p (P i))
    (hm : Monotone P) (hd : Dense (⋃ i, (P i : Set G)))
    (φ ψ : C(M, sphere (0 : V) 1))
    (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
    {N : Set M} (hi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (hc : IsClosed N)
    (hfix : fixedPoints G M ⊆ N) (hf : (stabilizer G '' Nᶜ).Finite)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hi g x x.2⟩, t) = g • H (x, t))
    (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
    (hbound : ∀ᶠ i in atTop, ∃ n : Subgroup (P i) → ℕ,
      (∀ L, HasCoveringDimLE (fixedSubMulAction L M) (n L)) ∧
      ∀ x ∉ N, let L := stabilizer (P i) x
        IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
        IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1))) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  refine eq_of_eventually_modEq_orbitModulus hp hm hd hfix hf ?_
  filter_upwards [hbound] with i h
  obtain ⟨n, hn, hy⟩ := h
  exact theorem_2_1_mixed (G := P i) hE φ ψ (fun g => hφ g) (fun g => hψ g)
    (fun g => hi g) H (fun g => hH g) h₀ h₁ o oS hc n hn hy

private theorem exists_homotopy_of_dim {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] {d : ℕ}
    (hd : HasCoveringDimLE X d) (he : IsENR Y) (hy : IsConnBelow (d + 1) Y)
    (f g : C(X, Y)) :
    ∃ F : C(X × I, Y), (∀ x, F (x, 0) = f x) ∧ ∀ x, F (x, 1) = g x := by
  classical
  have : Nonempty Y := hy.1
  let B (t : I) := {z : X × I | z.2 = t}
  have hb (t) : IsClosed (B t) := isClosed_singleton.preimage continuous_snd
  let u (z : X × I) := if z.2 = 0 then f z.1 else g z.1
  have hu : ContinuousOn u (B 0 ∪ B 1) := by
    have h₀ : ContinuousOn u (B 0) :=
      (f.continuous.comp continuous_fst).continuousOn.congr fun _ hz => ite_eq_left hz
    have h₁ : ContinuousOn u (B 1) :=
      (g.continuous.comp continuous_fst).continuousOn.congr fun z hz =>
        ite_eq_right (show z.2 ≠ 0 by rw [show z.2 = 1 from hz]; exact one_ne_zero)
    exact h₀.union_of_isClosed h₁ (hb 0) (hb 1)
  obtain ⟨F, hF⟩ := exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract
    (hd.prod_Icc_of_paracompact 0 1) (isENR_iff.mp he) hy ((hb 0).union (hb 1))
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hu⟩
  exact ⟨F, fun x => (hF ⟨(x, 0), Or.inl rfl⟩).trans (ite_eq_left rfl),
    fun x => (hF ⟨(x, 1), Or.inr rfl⟩).trans (ite_eq_right one_ne_zero)⟩

section Torus

variable {k : ℕ}

local notation "T" d => (Fin d → Circle)

variable [MulAction (T k) M] [ContinuousSMul (T k) M] [MulAction (T k) (sphere (0 : V) 1)]
  [ContinuousConstSMul (T k) (sphere (0 : V) 1)]
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : (T k)) x, φ (g • x) = g • φ x) (hψ : ∀ (g : (T k)) x, ψ (g • x) = g • ψ x)
  (hf : (stabilizer (T k) '' (fixedPoints (T k) M)ᶜ).Finite)

include hφ hψ hf

/-- **Corollary 3.3(a)** (p. 49), when the fixed target is a compact ENR
connected through the dimension of the fixed source. The action on the
sphere may be nonlinear. -/
theorem corollary_3_3_a_of_connectivity {d : ℕ} (hd : HasCoveringDimLE (fixedPoints (T k) M) d)
    (hy : IsENR (fixedSubMulAction (⊤ : Subgroup (T k)) (sphere (0 : V) 1)))
    (hc : IsConnBelow (d + 1) (fixedSubMulAction (⊤ : Subgroup (T k)) (sphere (0 : V) 1))) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  let N := fixedPoints (T k) M
  let Y := fixedSubMulAction (⊤ : Subgroup (T k)) (sphere (0 : V) 1)
  have : CompactSpace Y := compactSpace_fixedSubMulAction _ _
  have : CompactSpace N := isCompact_iff_compactSpace.mp (by
    have he : N = fixedPoints (⊤ : Subgroup (T k)) M :=
      Set.ext fun _ => ⟨fun h g => h g, fun h g => h ⟨g, Subgroup.mem_top _⟩⟩
    rw [he]
    exact (isClosed_fixedPoints_subgroup _).isCompact)
  have hi (g : (T k)) (x : M) (hx : x ∈ N) : g • x ∈ N := by rwa [hx g]
  let f : C(N, Y) := ⟨fun x => ⟨φ x, fun g _ =>
    (hφ g x).symm.trans (congrArg φ (x.2 g))⟩, by fun_prop⟩
  let g : C(N, Y) := ⟨fun x => ⟨ψ x, fun g _ =>
    (hψ g x).symm.trans (congrArg ψ (x.2 g))⟩, by fun_prop⟩
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_dim hd hy hc f g
  refine corollary_2_3 o hE oS φ ψ hφ hψ hi
    ⟨fun z => (H z).val, continuous_subtype_val.comp H.continuous⟩ ?_
    (fun x => congrArg Subtype.val (h₀ x)) (fun x => congrArg Subtype.val (h₁ x))
    Subset.rfl hf
  intro a x t
  have hax : (⟨a • x.val, hi a x x.2⟩ : N) = x := Subtype.ext (x.2 a)
  exact (congrArg (fun z : N => (H (z, t)).val) hax).trans
    ((H (x, t)).2 a (Subgroup.mem_top _)).symm

/-- **Corollary 3.3(a)**, orthogonal sphere and strict dimension inequality
`dim Mᵀ < dim Sᵀ`. The rank bound concerns only the global fixed subspace. -/
theorem corollary_3_3_a_of_dim (ρ : (T k) →* (V ≃L[ℝ] V))
    (hρ : ∀ (g : (T k)) (x : sphere (0 : V) 1), (g • x).val = ρ g x)
    {d : ℕ} (hd : HasCoveringDimLE (fixedPoints (T k) M) d)
    (hr : d + 1 < finrank ℝ (representationFixed ρ ⊤)) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  obtain ⟨hy, hc⟩ := fixed_sphere_of_lt_finrank ρ ⊤ hρ hr
  exact corollary_3_3_a_of_connectivity o hE oS φ ψ hφ hψ hf hd hy hc

end Torus

open scoped IsMulCommutative in
/-- **Corollary 3.5** (p. 50), equality when no isotropy group has
maximal rank. Indeed, any torus lying in no stabilizer suffices. -/
theorem corollary_3_5_of_no_maximalRank {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MulAction G M] [ContinuousSMul G M]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
    {T : Subgroup G} (hT : TauCeti.Lie.IsTorus T) (hfree : ∀ x : M, ¬ T ≤ stabilizer G x)
    (φ ψ : C(M, sphere (0 : V) 1))
    (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  have := hG.t2Space
  have := hT.isMulCommutative
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed
  have hfin := finite_range_stabilizer_of_locallySmooth hL (hM.subgroup hG T hT.isClosed)
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hL
  let f := e.symm.toMulEquiv.toMonoidHom
  let : MulAction (Fin d → Circle) M := MulAction.compHom M f
  let : MulAction (Fin d → Circle) (sphere (0 : V) 1) := MulAction.compHom _ f
  have : ContinuousSMul (Fin d → Circle) M :=
    MulAction.continuousSMul_compHom (f := f) e.symm.continuous
  have : ContinuousConstSMul (Fin d → Circle) (sphere (0 : V) 1) :=
    ⟨fun g => continuous_const_smul (f g).val⟩
  refine corollary_2_3 (k := d) o hE oS φ ψ (fun g => hφ (f g)) (fun g => hψ (f g))
    (N := ∅) (fun _ _ hx => hx.elim) ⟨isEmptyElim, continuous_of_discreteTopology⟩
    (fun _ x => x.2.elim) (fun x => x.2.elim) (fun x => x.2.elim) ?_ ?_
  · intro x hx
    apply (hfree x ?_).elim
    intro g hg
    obtain ⟨u, hu⟩ := e.symm.surjective ⟨g, hg⟩
    exact mem_stabilizer_iff.mpr (by
      change (⟨g, hg⟩ : T) • x = x
      rw [← hu]
      exact hx u)
  · refine (hfin.image (Subgroup.comap f)).subset ?_
    rintro _ ⟨x, _, rfl⟩
    exact ⟨_, mem_range_self x, rfl⟩

end KushkuleyBalanov
