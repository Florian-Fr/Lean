module

public import TopComb.TransformationGroups.OrthogonalOrbitTypes
public import TopComb.TransformationGroups.OrbitTypeSets

/-!
# Principal orbits

Section IV.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 179–181, and Exercise IV.1 (p. 222).

## Main definitions

* `IsPrincipalOrbit G x`: the isotropy group `G_x` is a principal isotropy group
  (`IsPrincipalIsotropy`);
* `IsExceptionalOrbit G x`: `G(x)` is not principal and `G_x/H` is finite for a principal
  isotropy group `H ⊆ G_x`;
* `IsSingularOrbit G x`: `G_x/H` is infinite for a principal isotropy group `H ⊆ G_x`;
* `LinearPrincipalOrbits K m`: the conclusion of the principal orbit theorem for every
  continuous orthogonal representation of `K` on `ℝᵐ`.

## Main results

* `exists_isPrincipalIsotropy_of_isLocallySmooth`: Theorem IV.3.1, the principal orbit
  theorem;
* `linearPrincipalOrbits`: the principal orbit theorem for orthogonal representations;
* `finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy`, `isExceptionalOrbit_iff`,
  `isSingularOrbit_iff`, `IsPrincipalIsotropy.trichotomy`: the finiteness of `G_x/H` does not
  depend on the choice of the principal isotropy group `H ⊆ G_x`, and every orbit is of exactly
  one of the three kinds;
* `isPrincipalOrbit_coe_symm_iff`, `isExceptionalOrbit_coe_symm_iff`,
  `isSingularOrbit_coe_symm_iff`: Theorem IV.3.2 (i);
* `isPrincipalIsotropy_slice`: Theorem IV.3.2 (ii);
* `isPrincipalOrbit_iff_forall_smul_eq`: Theorem IV.3.2 (iii);
* `univ_smul_inter_pointsOfType_stabilizer`, `univ_smul_inter_pointsOfType_map_subtype`:
  Theorem IV.3.2 (iv) and (v);
* `IsPrincipalIsotropy.eq_bot_of_commute`, `isPrincipalIsotropy_bot_of_commute`: Exercise IV.1
  for effective actions.

## Proof of the principal orbit theorem

The book argues by induction on the dimension of the manifold. Here the induction runs over the
dimension `m` of orthogonal representations, for all compact Lie groups at once
(`linearPrincipalOrbits`), and the passage from local to global is a statement about spaces with
slices (`exists_isPrincipalIsotropy_of_local`); no dimension theory and no charts are used.

* From local to global: suppose every point has an invariant open neighbourhood `U` and a closed
  subgroup `H` such that all orbit types in `U` are at most `G/H`, the points of `U` of type
  `G/H` are dense in `U`, and their orbits form a preconnected subset of `X/G`. The points of `U`
  of type `G/H` form an open set (`isOpen_inter_pointsOfType`, by the slice theorem and the
  antisymmetry of orbit types), so the type `G/H` is locally constant on `X/G`; for `X/G`
  connected it is a single type, the principal one, and the connectedness of `X_(H)/G` follows
  from the local preconnectedness by a clopen argument.
* Local data: a linear slice `S ≅ ℝᵐ` at `x`, `K = G_x`, gives the tube `G(S)`, in which the
  isotropy group of `e⁻¹(v)` is `K_v` (`stabilizer_coe_symm`). A principal orbit type `K/H` on
  `ℝᵐ` gives the type `G/H` on `G(S)` (`coe_symm_mem_pointsOfType_iff`), and the orbits of type
  `G/H` in `G(S)` form the image of `ℝᵐ_(H)/K` in `X/G`.
* Orthogonal representations: if `K` acts trivially, `H = K`. Otherwise the unit sphere
  `S^{m-1}` is locally smooth with linear slices of dimension less than `m`
  (`exists_isLinearSliceOfDim_orthogonalSphere`) and `S^{m-1}/K` is connected
  (`preconnectedSpace_sphere_quotient`; for `m = 1` the two unit vectors are exchanged), so the
  step from local to global on the sphere gives a principal isotropy group `H`. Orbit types are
  constant along rays, `ℝᵐ/K` is the open cone on `S^{m-1}/K`
  (`IsLinearIsometricAction.coneHomeomorph`), and `ℝᵐ_(H)/K` is the open cone on
  `S^{m-1}_(H)/K` less its vertex.

For Theorem IV.3.2 (ii), a principal isotropy group `H` of finite index in `K` acts trivially on
`ℝᵐ` (`smul_eq_of_isPrincipalIsotropy_of_finiteIndex`): the points of type `K/H` are dense and lie
in the union of the fixed subspaces of the finitely many conjugates of `H`, one of which has
interior points by Baire's theorem. The finiteness of `G_x/H` does not depend on the choice of `H`
since a closed subgroup of a compact Lie group has finite index iff it contains the identity
component (`finiteIndex_iff_connectedComponentOfOne_le`).
-/

@[expose] public section

noncomputable section

open Set MulAction Topology Function Pointwise NNReal

open scoped RealInnerProductSpace

universe u

namespace TopComb

/-! ### Principal, exceptional and singular orbits -/

section Definitions

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- **Principal orbit** (Bredon, *Introduction to Compact Transformation Groups*, p. 180). The
orbit `G(x)` is principal: its type `G/G_x` is the maximum orbit type, that is, `G_x` is a
principal isotropy group. -/
def IsPrincipalOrbit (x : X) : Prop := IsPrincipalIsotropy G X (stabilizer G x)

/-- **Exceptional orbit** (Bredon, *Introduction to Compact Transformation Groups*, p. 181). The
orbit `G(x)` is not principal, and `G_x` contains a principal isotropy group `H` with `G_x/H`
finite. -/
def IsExceptionalOrbit (x : X) : Prop :=
  ¬IsPrincipalOrbit G x ∧ ∃ H : Subgroup G, IsPrincipalIsotropy G X H ∧ H ≤ stabilizer G x ∧
    (H.subgroupOf (stabilizer G x)).FiniteIndex

/-- **Singular orbit** (Bredon, *Introduction to Compact Transformation Groups*, p. 181). The
isotropy group `G_x` contains a principal isotropy group `H` with `G_x/H` infinite. -/
def IsSingularOrbit (x : X) : Prop :=
  ∃ H : Subgroup G, IsPrincipalIsotropy G X H ∧ H ≤ stabilizer G x ∧
    ¬(H.subgroupOf (stabilizer G x)).FiniteIndex

end Definitions

/-! ### From local to global -/

section Conj

variable {G : Type*} [Group G]

/-- Two subgroups of the same orbit type: a conjugate of one lies in `K` if a conjugate of the
other does. -/
theorem exists_map_conj_le_of_mk_eq {H H' K : Subgroup G}
    (hHH' : OrbitType.mk H = OrbitType.mk H')
    (h : ∃ g : G, H'.map (MulAut.conj g).toMonoidHom ≤ K) :
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom ≤ K := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hHH'
  obtain ⟨g, hg⟩ := h
  refine ⟨g * a, ?_⟩
  rw [← map_conj_map_conj, ha]
  exact hg

end Conj


section LocalToGlobal

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T1Space X] in
/-- Near a point with a slice, orbit types are at most the type of the point in the book's order:
the isotropy groups of the points of `G(S)` are conjugate to subgroups of `G_x`. -/
theorem orbitTypeOf_le_of_mem_isSlice {x : X} {S : Set X} (hS : IsSlice G x S) {y : X}
    (hy : y ∈ (univ : Set G) • S) : orbitTypeOf G y ≤ orbitTypeOf G x := by
  obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hy
  rw [← orbitTypeOf_smul G g⁻¹ y]
  refine orbitType_mk_mono fun k hk => hS.mem_stabilizer hg ?_
  rw [show k • g⁻¹ • y = g⁻¹ • y from hk]
  exact hg

/-- **Points of maximal type form an open set.** If every point of an open set `U` has type at
most `G/H` (in the book's order), `H` closed, and every point has a slice, then the points of `U`
of type `G/H` form an open set. -/
theorem isOpen_inter_pointsOfType (hslice : ∀ x : X, ∃ S : Set X, IsSlice G x S) {U : Set X}
    (hU : IsOpen U) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hle : ∀ y ∈ U, OrbitType.mk H ≤ orbitTypeOf G y) : IsOpen (U ∩ pointsOfType G H) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨hzU, hz⟩
  obtain ⟨S, hS⟩ := hslice z
  refine ⟨U ∩ (univ : Set G) • S, fun w hw => ⟨hw.1, ?_⟩,
    hU.inter ((isSlice_iff hS.mem).1 hS).2.1, hzU, subset_saturation _ hS.mem⟩
  have h1 := orbitTypeOf_le_of_mem_isSlice hS hw.2
  rw [show orbitTypeOf G z = OrbitType.mk H from hz] at h1
  exact (orbitType_mk_eq_of_le_of_le hH (hle w hw.1) h1).symm

/-- **The principal orbit type from local data** (the global step of the proof of Theorem IV.3.1
of Bredon, *Introduction to Compact Transformation Groups*, p. 180). Let `X/G` be connected and
`X` nonempty, with a slice at every point. Suppose every point `x` has an invariant open
neighbourhood `U` and a closed subgroup `H` such that every point of `U` has type at most `G/H`,
the points of `U` of type `G/H` are dense in `U`, and their orbits form a preconnected subset of
`X/G`. Then there is a principal isotropy group `H`, and `X_(H)` is open and dense with connected
image in `X/G`. -/
theorem exists_isPrincipalIsotropy_of_local [PreconnectedSpace (orbitRel.Quotient G X)]
    [Nonempty X] (hslice : ∀ x : X, ∃ S : Set X, IsSlice G x S)
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∀ (g : G), ∀ y ∈ U, g • y ∈ U) ∧
      ∃ H : Subgroup G, IsClosed (H : Set G) ∧ (∀ y ∈ U, OrbitType.mk H ≤ orbitTypeOf G y) ∧
        U ⊆ closure (U ∩ pointsOfType G H) ∧
        IsPreconnected (Quotient.mk (orbitRel G X) '' (U ∩ pointsOfType G H))) :
    ∃ H : Subgroup G, IsPrincipalIsotropy G X H ∧ IsOpen (pointsOfType G H : Set X) ∧
      Dense (pointsOfType G H : Set X) ∧
      IsConnected (Quotient.mk (orbitRel G X) '' pointsOfType G H) := by
  choose U hU hxU hUinv H hH hHle hdense hconn using hloc
  have hopen : ∀ x, IsOpen (U x ∩ pointsOfType G (H x)) := fun x =>
    isOpen_inter_pointsOfType hslice (hU x) (hH x) (hHle x)
  -- nonempty open subsets of `U x` meet the points of type `G/H x`
  have hmeet : ∀ x (O : Set X), IsOpen O → O ⊆ U x → O.Nonempty →
      (O ∩ pointsOfType G (H x)).Nonempty := by
    rintro x O hO hOU ⟨y, hy⟩
    obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 (hdense x (hOU hy)) O hO hy
    exact ⟨z, hzO, hz.2⟩
  -- the type `G/H x` is locally constant
  have hloc_const : ∀ x, ∀ y ∈ U x, OrbitType.mk (H y) = OrbitType.mk (H x) := by
    intro x y hy
    obtain ⟨z, ⟨hzx, hzy⟩, hz⟩ := hmeet y (U x ∩ U y) ((hU x).inter (hU y))
      inter_subset_right ⟨y, hy, hxU y⟩
    obtain ⟨w, ⟨-, -, hw⟩, hw'⟩ := hmeet x (U x ∩ (U y ∩ pointsOfType G (H y)))
      ((hU x).inter (hopen y)) inter_subset_left ⟨z, hzx, hzy, hz⟩
    exact hw.symm.trans hw'
  -- the type `G/H x` is constant on the connected space `X/G`
  let τ : orbitRel.Quotient G X → OrbitType G :=
    Quotient.lift (fun x => OrbitType.mk (H x)) fun a b hab => by
      obtain ⟨g, rfl⟩ := hab
      exact hloc_const b _ (hUinv b g b (hxU b))
  have hτ : IsLocallyConstant τ := by
    refine (IsLocallyConstant.iff_isOpen_fiber).2 fun t => ?_
    refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
    refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨U x, fun y hy => ?_, hU x, hxU x⟩
    change OrbitType.mk (H y) = t
    rw [hloc_const x y hy]
    exact hx
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z₀, -, hz₀⟩ := hmeet x₀ (U x₀) (hU x₀) subset_rfl ⟨x₀, hxU x₀⟩
  set H₀ := stabilizer G z₀ with hH₀def
  have hall : ∀ x, OrbitType.mk (H x) = OrbitType.mk H₀ := fun x =>
    (hτ.apply_eq_of_preconnectedSpace (Quotient.mk _ x) (Quotient.mk _ x₀)).trans hz₀.symm
  have hpts : ∀ x, (pointsOfType G (H x) : Set X) = pointsOfType G H₀ := fun x => by
    ext y
    change orbitTypeOf G y = _ ↔ orbitTypeOf G y = _
    rw [hall x]
  have hz₀' : z₀ ∈ (pointsOfType G H₀ : Set X) := rfl
  have hunion : (pointsOfType G H₀ : Set X) = ⋃ x, U x ∩ pointsOfType G (H x) := by
    ext y
    refine ⟨fun hy => mem_iUnion.2 ⟨y, hxU y, (hpts y).symm ▸ hy⟩, fun hy => ?_⟩
    obtain ⟨x, -, hx⟩ := mem_iUnion.1 hy
    exact hpts x ▸ hx
  have hXopen : IsOpen (pointsOfType G H₀ : Set X) := by
    rw [hunion]
    exact isOpen_iUnion hopen
  have hXdense : Dense (pointsOfType G H₀ : Set X) := fun y =>
    closure_mono (fun w hw => (hpts y) ▸ hw.2) (hdense y (hxU y))
  refine ⟨H₀, ⟨⟨z₀, rfl⟩, fun y => ?_⟩, hXopen, hXdense, ⟨⟨_, z₀, hz₀', rfl⟩, ?_⟩⟩
  · have := hHle y y (hxU y)
    rw [hall y] at this
    exact orbitType_mk_le_mk_iff.1 this
  -- `M*_(H)` is preconnected
  set A := Quotient.mk (orbitRel G X) '' (pointsOfType G H₀ : Set X) with hAdef
  have hAdense : Dense A :=
    (Quotient.mk_surjective.denseRange).dense_image continuous_quotient_mk' hXdense
  have hpiece : ∀ x, Quotient.mk (orbitRel G X) '' U x ∩ A =
      Quotient.mk (orbitRel G X) '' (U x ∩ pointsOfType G (H x)) := by
    intro x
    refine Subset.antisymm ?_ fun p ⟨y, hy, hyp⟩ =>
      ⟨⟨y, hy.1, hyp⟩, y, (hpts x) ▸ hy.2, hyp⟩
    rintro p ⟨⟨y, hy, rfl⟩, z, hz, hzy⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hzy
    exact ⟨g • y, ⟨hUinv x g y hy, (hpts x).symm ▸ hz⟩, quotient_mk_orbitRel_smul g y⟩
  intro u v hu hv hAuv ⟨p, hpA, hpu⟩ ⟨q, hqA, hqv⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint (closure (A ∩ u)) (closure (A ∩ v)) := by
    rw [Set.disjoint_left]
    intro r hru hrv
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective r
    have hO : IsOpen (Quotient.mk (orbitRel G X) '' U x) := isOpenMap_quotient_mk'_mul _ (hU x)
    have hrO : Quotient.mk (orbitRel G X) x ∈ Quotient.mk (orbitRel G X) '' U x :=
      ⟨x, hxU x, rfl⟩
    obtain ⟨a, haO, haA, hau⟩ := mem_closure_iff.1 hru _ hO hrO
    obtain ⟨b, hbO, hbA, hbv⟩ := mem_closure_iff.1 hrv _ hO hrO
    have hc := hconn x
    rw [← hpiece x] at hc
    obtain ⟨c, hc, hcu, hcv⟩ := hc u v hu hv (fun c hc => hAuv hc.2) ⟨a, ⟨haO, haA⟩, hau⟩
      ⟨b, ⟨hbO, hbA⟩, hbv⟩
    have : c ∈ A ∩ (u ∩ v) := ⟨hc.2, hcu, hcv⟩
    rw [hne] at this
    exact this
  have hcover : closure (A ∩ u) ∪ closure (A ∩ v) = univ := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hAuv, hAdense.closure_eq]
  have hcompl : (closure (A ∩ u))ᶜ = closure (A ∩ v) := by
    refine Subset.antisymm (fun r hr => ?_) (fun r hr hr' => Set.disjoint_left.1 hdisj hr' hr)
    have : r ∈ closure (A ∩ u) ∪ closure (A ∩ v) := hcover ▸ mem_univ r
    exact this.resolve_left hr
  have hclopen : IsClopen (closure (A ∩ u)) := by
    refine ⟨isClosed_closure, ?_⟩
    rw [← compl_compl (closure (A ∩ u)), hcompl]
    exact isClosed_closure.isOpen_compl
  rcases isClopen_iff.1 hclopen with h0 | h1
  · rw [h0] at hcompl
    exact (eq_empty_iff_forall_notMem.1 h0) p (subset_closure ⟨hpA, hpu⟩)
  · have : closure (A ∩ v) = ∅ := by
      rw [← hcompl, h1, compl_univ]
    exact (eq_empty_iff_forall_notMem.1 this) q (subset_closure ⟨hqA, hqv⟩)

end LocalToGlobal

/-! ### Local data from linear slices -/

section LinearSlice

/-- **The principal orbit theorem for an orthogonal action**, in the form used in the induction:
for every continuous orthogonal representation `ρ` of `K` on `ℝᵐ` there is a closed subgroup `H`
of `K` such that every point of `ℝᵐ` has type at most `K/H` (in the book's order), the points of
type `K/H` are dense, and their orbits form a preconnected subset of `ℝᵐ/K`. -/
def LinearPrincipalOrbits (K : Type*) [Group K] [TopologicalSpace K] (m : ℕ) : Prop :=
  ∀ ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ, Continuous ρ →
    letI := orthogonalMulAction ρ
    ∃ H : Subgroup K, IsClosed (H : Set K) ∧
      (∀ v : EuclideanSpace ℝ (Fin m), OrbitType.mk H ≤ orbitTypeOf K v) ∧
      Dense (pointsOfType K H : Set (EuclideanSpace ℝ (Fin m))) ∧
      IsPreconnected (Quotient.mk (orbitRel K (EuclideanSpace ℝ (Fin m))) '' pointsOfType K H)

section Conj

variable {G : Type*} [Group G]

/-- Conjugation by `1` fixes every subgroup. -/
theorem map_conj_one (H : Subgroup G) : H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  ext g
  simp

/-- Conjugating a subgroup `L` of `K` by `k ∈ K` and then mapping it to `G` is conjugating its
image in `G` by `k`. -/
theorem map_subtype_map_conj (K : Subgroup G) (L : Subgroup K) (k : K) :
    (L.map (MulAut.conj k).toMonoidHom).map K.subtype =
      (L.map K.subtype).map (MulAut.conj (k : G)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

end Conj

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]

section Tube

/-! The tube `G(S)` over a slice `S` at `x` identified `G_x`-equivariantly with a `G_x`-space
`V` by a homeomorphism `e : S ≃ V`. -/

variable {x : X} {S : Set X} {V : Type*} [TopologicalSpace V] [MulAction (stabilizer G x) V]
  (e : S ≃ₜ V)

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T1Space X] in
/-- **Isotropy groups in a slice** (Bredon, *Introduction to Compact Transformation Groups*,
p. 181): for `v ∈ V`, the isotropy group of the corresponding point of `S` is `K_v`, `K = G_x`. -/
theorem stabilizer_coe_symm (hS : IsSlice G x S)
    (he : ∀ (k : stabilizer G x) (v : V), (e.symm (k • v) : X) = (k : G) • (e.symm v : X))
    (v : V) :
    stabilizer G (e.symm v : X) = (stabilizer (stabilizer G x) v).map (stabilizer G x).subtype := by
  ext g
  constructor
  · intro hg
    have hgK : g ∈ stabilizer G x := hS.mem_stabilizer (e.symm v).2
      (by rw [show g • (e.symm v : X) = e.symm v from hg]; exact (e.symm v).2)
    refine ⟨⟨g, hgK⟩, ?_, rfl⟩
    change (⟨g, hgK⟩ : stabilizer G x) • v = v
    apply e.symm.injective
    apply Subtype.ext
    exact (he ⟨g, hgK⟩ v).trans hg
  · rintro ⟨k, hk, rfl⟩
    change (k : G) • (e.symm v : X) = e.symm v
    rw [← he k v, show k • v = v from hk]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
  [T1Space X] in
/-- Every point of the tube `G(S)` is a translate of a point `e⁻¹(v)` of `S`. -/
theorem exists_eq_smul_coe_symm {y : X} (hy : y ∈ (univ : Set G) • S) :
    ∃ (g : G) (v : V), y = g • (e.symm v : X) := by
  obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hy
  exact ⟨g, e ⟨g⁻¹ • y, hg⟩, by simp⟩

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T1Space X] in
/-- If every orbit type of `K = G_x` on `V` is at most `K/H'`, then the orbit types on the tube
`G(S)` are at most `G/H'`. -/
theorem mk_map_subtype_le_orbitTypeOf (hS : IsSlice G x S)
    (he : ∀ (k : stabilizer G x) (v : V), (e.symm (k • v) : X) = (k : G) • (e.symm v : X))
    {H' : Subgroup (stabilizer G x)} (hle : ∀ v : V, OrbitType.mk H' ≤ orbitTypeOf _ v)
    {y : X} (hy : y ∈ (univ : Set G) • S) :
    OrbitType.mk (H'.map (stabilizer G x).subtype) ≤ orbitTypeOf G y := by
  obtain ⟨g, v, rfl⟩ := exists_eq_smul_coe_symm (G := G) e hy
  rw [orbitTypeOf_smul]
  obtain ⟨k, hk⟩ := orbitType_mk_le_mk_iff.1 (hle v)
  refine orbitType_mk_le_mk_iff.2 ⟨k, ?_⟩
  rw [stabilizer_coe_symm e hS he v, ← map_subtype_map_conj]
  exact Subgroup.map_mono hk

/-- **Orbit types in a slice.** If every orbit type of `K = G_x` on `V` is at most `K/H'`, `H'`
closed, then `e⁻¹(v)` has type `G/H'` for `G` iff `v` has type `K/H'` for `K`. -/
theorem coe_symm_mem_pointsOfType_iff (hS : IsSlice G x S)
    (he : ∀ (k : stabilizer G x) (v : V), (e.symm (k • v) : X) = (k : G) • (e.symm v : X))
    {H' : Subgroup (stabilizer G x)} (hH' : IsClosed (H' : Set (stabilizer G x)))
    (hle : ∀ v : V, OrbitType.mk H' ≤ orbitTypeOf _ v) (v : V) :
    (e.symm v : X) ∈ (pointsOfType G (H'.map (stabilizer G x).subtype) : Set X) ↔
      v ∈ (pointsOfType (stabilizer G x) H' : Set V) := by
  have hHcl : IsClosed ((H'.map (stabilizer G x).subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact (isClosed_stabilizer_of_continuousSMul x).isClosedEmbedding_subtypeVal.isClosedMap _
      hH'
  have hstab := stabilizer_coe_symm e hS he v
  constructor
  · intro hv
    obtain ⟨k, hk⟩ := orbitType_mk_le_mk_iff.1 (hle v)
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (show orbitTypeOf G (e.symm v : X) =
      OrbitType.mk (H'.map (stabilizer G x).subtype) from hv)
    have hle' : (H'.map (stabilizer G x).subtype).map (MulAut.conj (k : G)).toMonoidHom ≤
        stabilizer G (e.symm v : X) := by
      rw [hstab, ← map_subtype_map_conj]
      exact Subgroup.map_mono hk
    have heq := eq_of_le_of_map_conj_eq (isClosed_map_conj hHcl (k : G)) hle'
      (a := (k : G) * a) (by rw [← map_conj_map_conj, ha])
    rw [hstab, ← map_subtype_map_conj] at heq
    have := Subgroup.map_injective (stabilizer G x).subtype_injective heq
    change OrbitType.mk (stabilizer (stabilizer G x) v) = OrbitType.mk H'
    rw [this]
    exact orbitType_mk_eq_mk_iff.2 ⟨k⁻¹, by rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]⟩
  · intro hv
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (show OrbitType.mk H' = OrbitType.mk
      (stabilizer (stabilizer G x) v) from hv.symm)
    change OrbitType.mk (stabilizer G (e.symm v : X)) = _
    rw [hstab, ← ha, map_subtype_map_conj]
    exact orbitType_mk_eq_mk_iff.2 ⟨(a : G)⁻¹, by rw [map_conj_map_conj, inv_mul_cancel,
      map_conj_one]⟩

end Tube

/-- **Local data at a point with a linear slice** (the local step of the proof of Theorem IV.3.1
of Bredon, *Introduction to Compact Transformation Groups*, p. 180). If `x` has a linear slice of
dimension `m` and the principal orbit theorem holds for the orthogonal actions of `G_x` on `ℝᵐ`,
then `G(S)` is an invariant open neighbourhood of `x` with a closed subgroup `H` such that every
point of `G(S)` has type at most `G/H`, the points of type `G/H` are dense in `G(S)`, and their
orbits form a preconnected subset of `X/G`. -/
theorem exists_local_of_isLinearSliceOfDim {x : X} {S : Set X} {m : ℕ}
    (hS : IsLinearSliceOfDim G x S m) (hQ : LinearPrincipalOrbits (stabilizer G x) m) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∀ (g : G), ∀ y ∈ U, g • y ∈ U) ∧
      ∃ H : Subgroup G, IsClosed (H : Set G) ∧ (∀ y ∈ U, OrbitType.mk H ≤ orbitTypeOf G y) ∧
        U ⊆ closure (U ∩ pointsOfType G H) ∧
        IsPreconnected (Quotient.mk (orbitRel G X) '' (U ∩ pointsOfType G H)) := by
  set K := stabilizer G x with hKdef
  obtain ⟨hsl, ρ, e, hρ, he⟩ := hS
  let _ := orthogonalMulAction ρ
  obtain ⟨H', hH'cl, hH'le, hH'dense, hH'conn⟩ := hQ ρ hρ
  have he' : ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), (e.symm (k • v) : X) = (k : G) • e.symm v :=
    he
  set H := H'.map K.subtype with hHdef
  have hHcl : IsClosed (H : Set G) := by
    rw [hHdef, Subgroup.coe_map]
    exact (isClosed_stabilizer_of_continuousSMul x).isClosedEmbedding_subtypeVal.isClosedMap _
      hH'cl
  set f : EuclideanSpace ℝ (Fin m) → X := fun v => (e.symm v : X) with hfdef
  have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
  have htype := coe_symm_mem_pointsOfType_iff e hsl he' hH'cl hH'le
  obtain ⟨-, hUopen, -, -⟩ := (isSlice_iff hsl.mem).1 hsl
  set U := (univ : Set G) • S with hUdef
  have hUinv : ∀ (g : G), ∀ y ∈ U, g • y ∈ U := fun g y hy => (saturation G S).smul_mem g hy
  have hfU : ∀ v, f v ∈ U := fun v => subset_saturation S (e.symm v).2
  have hsub : f '' (pointsOfType K H' : Set (EuclideanSpace ℝ (Fin m))) ⊆
      U ∩ pointsOfType G H := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hfU v, (htype v).2 hv⟩
  have hinvA : ∀ (g : G), ∀ y ∈ U ∩ (pointsOfType G H : Set X),
      g • y ∈ U ∩ (pointsOfType G H : Set X) := fun g y hy =>
    ⟨hUinv g y hy.1, smul_mem_pointsOfType g hy.2⟩
  refine ⟨U, hUopen, subset_saturation S hsl.mem, hUinv, H, hHcl,
    fun y hy => mk_map_subtype_le_orbitTypeOf e hsl he' hH'le hy, ?_, ?_⟩
  · intro y hy
    obtain ⟨g, v, rfl⟩ := exists_eq_smul_coe_symm (G := G) e hy
    have h1 : f v ∈ closure (U ∩ (pointsOfType G H : Set X)) :=
      closure_mono hsub (image_closure_subset_closure_image hf ⟨v, hH'dense v, rfl⟩)
    have h2 : g • f v ∈ g • closure (U ∩ (pointsOfType G H : Set X)) := smul_mem_smul_set h1
    rw [← closure_smul] at h2
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hinvA g w hw) h2
  · let φ : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) → orbitRel.Quotient G X :=
      Quotient.lift (fun v => Quotient.mk (orbitRel G X) (f v)) fun a b hab => by
        obtain ⟨k, rfl⟩ := hab
        change Quotient.mk _ (f (k • b)) = _
        rw [hfdef]
        dsimp only
        rw [he', quotient_mk_orbitRel_smul]
    have hφ : Continuous φ := (continuous_quotient_mk'.comp hf).quotient_lift _
    have heq : Quotient.mk (orbitRel G X) '' (U ∩ pointsOfType G H) =
        φ '' (Quotient.mk _ '' (pointsOfType K H' : Set (EuclideanSpace ℝ (Fin m)))) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, ⟨hyU, hyH⟩, rfl⟩
        obtain ⟨g, v, rfl⟩ := exists_eq_smul_coe_symm (G := G) e hyU
        refine ⟨Quotient.mk _ v, ⟨v, (htype v).1 ?_, rfl⟩, ?_⟩
        · have := smul_mem_pointsOfType g⁻¹ hyH
          rwa [inv_smul_smul] at this
        · exact (quotient_mk_orbitRel_smul g (f v)).symm
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨f v, hsub ⟨v, hv, rfl⟩, rfl⟩
    rw [heq]
    exact hH'conn.image φ hφ.continuousOn

end LinearSlice

/-! ### The principal orbit theorem for orthogonal representations -/

section Orthogonal

/-- Two unit vectors of `ℝ¹` agree up to sign. -/
theorem eq_or_eq_neg_of_norm_eq_one {u w : EuclideanSpace ℝ (Fin 1)} (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) : w = u ∨ w = -u := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [key] at hu hw
  rcases abs_eq_abs.1 (hw.trans hu.symm) with h | h
  · left
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  · right
    ext i
    rw [Subsingleton.elim i 0, PiLp.neg_apply]
    exact h

/-- Conjugates of `⊤` are `⊤`. -/
theorem map_conj_top {G : Type*} [Group G] (g : G) :
    (⊤ : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊤ :=
  Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective

variable {K : Type*} [Group K]

/-- **The unit sphere modulo a nontrivial orthogonal action is connected.** For `m ≥ 2` the unit
sphere of `ℝᵐ` is connected; for `m = 1` a nontrivial orthogonal action exchanges the two unit
vectors. -/
theorem preconnectedSpace_sphere_quotient {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) :
    letI := orthogonalMulAction ρ
    ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
      PreconnectedSpace
        (orbitRel.Quotient K (isLinearIsometricAction_orthogonalMulAction ρ).sphere) := by
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro k v hkv
  have hv : v ≠ 0 := fun hv => hkv (by rw [hv, h.smul_zero])
  rcases lt_or_ge 1 m with hm | hm
  · have : PreconnectedSpace h.sphere := Subtype.preconnectedSpace (isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hm) 0 1)
    exact Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact absurd (by ext i; exact i.elim0) hv
  set s : EuclideanSpace ℝ (Fin 1) := ‖v‖⁻¹ • v with hsdef
  have hs : ‖s‖ = 1 := h.mem_sphere_iff.1 (h.inv_norm_smul_mem_sphere hv)
  have : Nonempty h.sphere := ⟨⟨s, h.inv_norm_smul_mem_sphere hv⟩⟩
  have hks : k • s = -s := by
    refine (eq_or_eq_neg_of_norm_eq_one hs ((h.norm_smul_eq k s).trans hs)).resolve_left
      fun hks => hkv ?_
    rw [← h.norm_smul_sphereProj v, h.coe_sphereProj hv, h.smul_real_smul, ← hsdef, hks]
  have hks' : k • (-s) = s := by
    rw [← neg_one_smul ℝ s, h.smul_real_smul, hks, neg_one_smul, neg_neg]
  have : Subsingleton (orbitRel.Quotient K h.sphere) := ⟨fun a b => by
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    refine Quotient.sound (orbitRel_apply.2 ?_)
    rcases eq_or_eq_neg_of_norm_eq_one hs (h.norm_coe_sphere a) with ha | ha <;>
      rcases eq_or_eq_neg_of_norm_eq_one hs (h.norm_coe_sphere b) with hb | hb
    · exact ⟨1, Subtype.ext (by rw [SubMulAction.val_smul, one_smul, ha, hb])⟩
    · exact ⟨k, Subtype.ext (by rw [SubMulAction.val_smul, ha, hb, hks'])⟩
    · exact ⟨k, Subtype.ext (by rw [SubMulAction.val_smul, ha, hb, hks])⟩
    · exact ⟨1, Subtype.ext (by rw [SubMulAction.val_smul, one_smul, ha, hb])⟩⟩
  exact ⟨(Set.subsingleton_of_subsingleton).isPreconnected⟩

end Orthogonal

/-- **The principal orbit theorem for orthogonal representations.** For a compact Lie group `K`
and a continuous orthogonal representation of `K` on `ℝᵐ` there is a closed subgroup `H` of `K`
such that every point has type at most `K/H`, the points of type `K/H` are dense, and their
orbits form a preconnected subset of `ℝᵐ/K`. The proof is by induction on `m`: for a nontrivial
action the unit sphere is locally smooth with linear slices of smaller dimension, so the
principal orbit theorem holds on the sphere, and it extends along the rays. -/
theorem linearPrincipalOrbits : ∀ (m : ℕ) (K : Type u) [Group K] [TopologicalSpace K]
    [CompactSpace K], TopologicalGroup.IsFiniteDimRealLieGroup K → LinearPrincipalOrbits K m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro K _ _ _ hK ρ hρ
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ with hh
  by_cases htriv : ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v = v
  · have hstab : ∀ v : EuclideanSpace ℝ (Fin m), stabilizer K v = ⊤ := fun v =>
      eq_top_iff.2 fun k _ => htriv k v
    have hpts : (pointsOfType K (⊤ : Subgroup K) : Set (EuclideanSpace ℝ (Fin m))) = univ :=
      eq_univ_of_forall fun v => show OrbitType.mk _ = _ by rw [hstab v]
    refine ⟨⊤, by rw [Subgroup.coe_top]; exact isClosed_univ, fun v => ?_, ?_, ?_⟩
    · exact orbitType_mk_mono (hstab v).ge
    · rw [hpts]
      exact dense_univ
    · rw [hpts]
      exact isPreconnected_univ.image _ continuous_quotient_mk'.continuousOn
  push Not at htriv
  obtain ⟨k₀, v₀, hk₀⟩ := htriv
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨v₀, 0, hv₀⟩⟩
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have := preconnectedSpace_sphere_quotient ρ k₀ v₀ hk₀
  -- the principal orbit theorem on the unit sphere
  obtain ⟨H, hHpr, -, hHdense, hHconn⟩ := exists_isPrincipalIsotropy_of_local (G := K)
    (X := h.sphere)
    (fun s => let ⟨S, _, _, hS⟩ := exists_isLinearSliceOfDim_orthogonalSphere ρ hK hρ s
      ⟨S, hS.1⟩)
    (fun s => by
      obtain ⟨S, k, hk, hS⟩ := exists_isLinearSliceOfDim_orthogonalSphere ρ hK hρ s
      have := compactSpace_stabilizer (G := K) s
      exact exists_local_of_isLinearSliceOfDim hS
        (IH k hk _ (isFiniteDimRealLieGroup_stabilizer hK s)))
  obtain ⟨z, hz⟩ := hHpr.1
  have hHcl : IsClosed (H : Set K) := hz ▸ isClosed_stabilizer_of_continuousSMul z
  have hstab0 : stabilizer K (0 : EuclideanSpace ℝ (Fin m)) = ⊤ :=
    eq_top_iff.2 fun k _ => h.smul_zero k
  have key : ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 →
      (v ∈ (pointsOfType K H : Set (EuclideanSpace ℝ (Fin m))) ↔
        h.sphereProj v ∈ (pointsOfType K H : Set h.sphere)) := by
    intro v hv
    change OrbitType.mk _ = _ ↔ OrbitType.mk _ = _
    rw [h.stabilizer_sphereProj hv]
  have hle : ∀ v : EuclideanSpace ℝ (Fin m), OrbitType.mk H ≤ orbitTypeOf K v := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · change _ ≤ OrbitType.mk _
      rw [hstab0]
      exact orbitType_mk_mono le_top
    · obtain ⟨g, hg⟩ := hHpr.2 (h.sphereProj v)
      rw [h.stabilizer_sphereProj hv] at hg
      exact orbitType_mk_le_mk_iff.2 ⟨g, hg⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ (pointsOfType K H : Set _) := by
    intro h0
    have hmk : OrbitType.mk (⊤ : Subgroup K) = OrbitType.mk H := by
      rw [← hstab0]
      exact h0
    have := hle v₀
    rw [← hmk] at this
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.1 this
    rw [map_conj_top] at hg
    exact hk₀ (hg (Subgroup.mem_top k₀))
  have hray : ∀ (s : h.sphere) {r : ℝ}, 0 < r → s ∈ (pointsOfType K H : Set h.sphere) →
      r • (s : EuclideanSpace ℝ (Fin m)) ∈ (pointsOfType K H : Set _) := by
    intro s r hr hs
    have hne : r • (s : EuclideanSpace ℝ (Fin m)) ≠ 0 :=
      smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [h.norm_coe_sphere]; exact one_ne_zero))
    rw [key _ hne, h.sphereProj_coe_smul s hr]
    exact hs
  refine ⟨H, hHcl, hle, ?_, ?_⟩
  · -- density
    have hcl : ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 →
        v ∈ closure (pointsOfType K H : Set (EuclideanSpace ℝ (Fin m))) := by
      intro v hv
      have hc : Continuous fun s : h.sphere => ‖v‖ • (s : EuclideanSpace ℝ (Fin m)) :=
        continuous_subtype_val.const_smul ‖v‖
      have hsub : (fun s : h.sphere => ‖v‖ • (s : EuclideanSpace ℝ (Fin m))) ''
          (pointsOfType K H : Set h.sphere) ⊆ pointsOfType K H := by
        rintro _ ⟨s, hs, rfl⟩
        exact hray s (norm_pos_iff.2 hv) hs
      have := image_closure_subset_closure_image hc
        ⟨h.sphereProj v, hHdense (h.sphereProj v), rfl⟩
      have hv' : (fun s : h.sphere => ‖v‖ • (s : EuclideanSpace ℝ (Fin m))) (h.sphereProj v) =
          v := h.norm_smul_sphereProj v
      rw [hv'] at this
      exact closure_mono hsub this
    exact dense_closure.1 ((dense_compl_singleton (0 : EuclideanSpace ℝ (Fin m))).mono
      fun v hv => hcl v hv)
  · -- connectedness, through the cone structure of `ℝᵐ/K`
    have heq : h.coneHomeomorph '' (Quotient.mk (orbitRel K (EuclideanSpace ℝ (Fin m))) ''
        pointsOfType K H) = (fun p => OpenCone.mk p.1 p.2) ''
          ((Quotient.mk (orbitRel K h.sphere) '' pointsOfType K H) ×ˢ Ioi (0 : ℝ≥0)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hv0 : v ≠ 0 := fun hv0 => h0 (hv0 ▸ hv)
        rw [IsLinearIsometricAction.coneHomeomorph_mk]
        exact ⟨(Quotient.mk _ (h.sphereProj v), ‖v‖₊),
          ⟨⟨h.sphereProj v, (key v hv0).1 hv, rfl⟩, nnNorm_pos.2 hv0⟩, rfl⟩
      · rintro _ ⟨⟨_, r⟩, ⟨⟨s, hs, rfl⟩, hr⟩, rfl⟩
        exact ⟨Quotient.mk _ ((r : ℝ) • (s : EuclideanSpace ℝ (Fin m))),
          ⟨_, hray s (NNReal.coe_pos.2 hr) hs, rfl⟩, h.coneFun_coe_smul s r⟩
    rw [← h.coneHomeomorph.isPreconnected_image, heq]
    exact (hHconn.isPreconnected.prod isPreconnected_Ioi).image _
      OpenCone.continuous_mk.continuousOn

/-! ### The principal orbit theorem -/

section Theorem

variable {G : Type u} {X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **The principal orbit theorem** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.3.1 (p. 179)). Let a compact Lie group `G` act locally smoothly on `X` with `X/G`
connected and `X` nonempty. Then there is a maximum orbit type `G/H`: `H` is the isotropy group
of a point and a conjugate of `H` lies in every isotropy group. The union `X_(H)` of the orbits
of type `G/H` is open and dense in `X`, and its image in `X/G` is connected. -/
theorem exists_isPrincipalIsotropy_of_isLocallySmooth
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] [Nonempty X] :
    ∃ H : Subgroup G, IsPrincipalIsotropy G X H ∧ IsOpen (pointsOfType G H : Set X) ∧
      Dense (pointsOfType G H : Set X) ∧
      IsConnected (Quotient.mk (orbitRel G X) '' pointsOfType G H) := by
  have := hG.isTopologicalGroup
  refine exists_isPrincipalIsotropy_of_local (fun x => ?_) fun x => ?_
  · obtain ⟨S, hS⟩ := hX x
    exact ⟨S, hS.1⟩
  · obtain ⟨S, hS⟩ := hX x
    obtain ⟨m, hS⟩ := isLinearSlice_iff_exists_isLinearSliceOfDim.1 hS
    have := compactSpace_stabilizer (G := G) x
    exact exists_local_of_isLinearSliceOfDim hS
      (linearPrincipalOrbits m _ (isFiniteDimRealLieGroup_stabilizer hG x))

end Theorem

/-! ### Principal isotropy groups -/

section Principal

variable {G X : Type*} [Group G] [MulAction G X]

/-- `H` is a principal isotropy group iff it is an isotropy group and every orbit type is at most
`G/H` in the book's order. -/
theorem isPrincipalIsotropy_iff {H : Subgroup G} :
    IsPrincipalIsotropy G X H ↔
      (∃ x : X, stabilizer G x = H) ∧ ∀ x : X, OrbitType.mk H ≤ orbitTypeOf G x :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun x => orbitType_mk_le_mk_iff.2 (h2 x)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun x => orbitType_mk_le_mk_iff.1 (h2 x)⟩⟩

/-- A conjugate of a principal isotropy group is a principal isotropy group. -/
theorem IsPrincipalIsotropy.map_conj {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) (g : G) :
    IsPrincipalIsotropy G X (H.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨⟨x, hx⟩, h2⟩ := isPrincipalIsotropy_iff.1 hH
  have hmk : OrbitType.mk (H.map (MulAut.conj g).toMonoidHom) = OrbitType.mk H :=
    (orbitType_mk_eq_mk_iff.2 ⟨g⁻¹, by rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]⟩)
  refine isPrincipalIsotropy_iff.2 ⟨⟨g • x, ?_⟩, fun y => hmk ▸ h2 y⟩
  rw [stabilizer_smul_eq_stabilizer_map_conj, hx]

/-- Every isotropy group contains a principal isotropy group, if there is one. -/
theorem IsPrincipalIsotropy.exists_le {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) (x : X) :
    ∃ H' : Subgroup G, IsPrincipalIsotropy G X H' ∧ H' ≤ stabilizer G x :=
  let ⟨g, hg⟩ := hH.2 x
  ⟨_, hH.map_conj g, hg⟩

variable [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] [T1Space X]

/-- Principal isotropy groups are closed. -/
theorem IsPrincipalIsotropy.isClosed {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) :
    IsClosed (H : Set G) := by
  obtain ⟨x, rfl⟩ := hH.1
  exact isClosed_stabilizer_of_continuousSMul x

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Principal isotropy groups are conjugate**: they define the same orbit type. -/
theorem IsPrincipalIsotropy.mk_eq {H H' : Subgroup G} (hH : IsPrincipalIsotropy G X H)
    (hH' : IsPrincipalIsotropy G X H') : OrbitType.mk H = OrbitType.mk H' := by
  obtain ⟨⟨x, hx⟩, h2⟩ := isPrincipalIsotropy_iff.1 hH
  obtain ⟨⟨x', hx'⟩, h2'⟩ := isPrincipalIsotropy_iff.1 hH'
  refine orbitType_mk_eq_of_le_of_le hH.isClosed ?_ ?_
  · have := h2 x'
    rwa [orbitTypeOf, hx'] at this
  · have := h2' x
    rwa [orbitTypeOf, hx] at this

/-- **Principal orbits are the orbits of principal type**: if `H` is a principal isotropy group,
`G(x)` is principal iff it has type `G/H`. -/
theorem isPrincipalOrbit_iff_mem_pointsOfType {H : Subgroup G} (hH : IsPrincipalIsotropy G X H)
    {x : X} : IsPrincipalOrbit G x ↔ x ∈ pointsOfType G H := by
  refine ⟨fun hx => (hx.mk_eq hH :), fun hx => isPrincipalIsotropy_iff.2 ⟨⟨x, rfl⟩, fun y => ?_⟩⟩
  have : OrbitType.mk (stabilizer G x) = OrbitType.mk H := hx
  rw [this]
  exact (isPrincipalIsotropy_iff.1 hH).2 y

/-- If a principal isotropy group `H` lies in `G_x`, then `G(x)` is principal iff `H = G_x`. -/
theorem isPrincipalOrbit_iff_eq {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) {x : X}
    (hle : H ≤ stabilizer G x) : IsPrincipalOrbit G x ↔ H = stabilizer G x := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  swap
  · change IsPrincipalIsotropy G X _
    rw [← hx]
    exact hH
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hx.mk_eq hH)
  exact (eq_of_le_of_map_conj_eq hH.isClosed hle ha).symm

end Principal

/-! ### Finiteness of `K/H` -/

section FiniteIndex

/-- A Lie group is locally connected. -/
theorem locallyConnectedSpace_of_isFiniteDimRealLieGroup {L : Type*} [Group L] [TopologicalSpace L]
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) : LocallyConnectedSpace L := by
  obtain ⟨-, d, cs, -⟩ := hL
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) L

/-- **Closed subgroups of finite index.** In a compact, locally connected group `L`, a closed
subgroup has finite index iff it contains the identity component. -/
theorem finiteIndex_iff_connectedComponentOfOne_le {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [CompactSpace L] [LocallyConnectedSpace L] {H : Subgroup L}
    (hH : IsClosed (H : Set L)) : H.FiniteIndex ↔ Subgroup.connectedComponentOfOne L ≤ H := by
  constructor
  · intro _
    exact fun g hg => IsClopen.connectedComponent_subset
      ⟨hH, Subgroup.isOpen_of_isClosed_of_finiteIndex H hH⟩ H.one_mem hg
  · intro hle
    have := Subgroup.quotient_finite_of_isOpen H
      (Subgroup.isOpen_mono hle isOpen_connectedComponent)
    exact Subgroup.finiteIndex_of_finite_quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Finiteness of `K/H` within a conjugacy class.** Let `K`, `H` be closed subgroups
of a compact Lie group `G` with `gHg⁻¹ ⊆ K`. If `K/(H ∩ K)` is finite, so is `K/gHg⁻¹`:
`H` contains the identity component `K₀` of `K`, so `gHg⁻¹` contains `gK₀g⁻¹`, a connected
subgroup of `K`; hence `gK₀g⁻¹ ⊆ K₀`, and equality holds by compactness. -/
theorem finiteIndex_subgroupOf_map_conj (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K H : Subgroup G} (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G)) (g : G)
    (hgHK : H.map (MulAut.conj g).toMonoidHom ≤ K) (hfin : (H.subgroupOf K).FiniteIndex) :
    ((H.map (MulAut.conj g).toMonoidHom).subgroupOf K).FiniteIndex := by
  have := hG.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK)
  set C := (Subgroup.connectedComponentOfOne K).map K.subtype with hCdef
  have hCcl : IsClosed (C : Set G) := by
    rw [hCdef, Subgroup.coe_map]
    exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hCH : C ≤ H := by
    rintro _ ⟨c, hc, rfl⟩
    exact (finiteIndex_iff_connectedComponentOfOne_le
      (hH.preimage continuous_subtype_val)).1 hfin hc
  have hCK : C.map (MulAut.conj g).toMonoidHom ≤ K := (Subgroup.map_mono hCH).trans hgHK
  -- `gK₀g⁻¹ ⊆ K₀`
  have hconj : C.map (MulAut.conj g).toMonoidHom ≤ C := by
    set T : Set K := Subtype.val ⁻¹' (C.map (MulAut.conj g).toMonoidHom : Set G) with hT
    have himT : Subtype.val '' T = (C.map (MulAut.conj g).toMonoidHom : Set G) :=
      image_preimage_eq_of_subset fun y hy => ⟨⟨y, hCK hy⟩, rfl⟩
    have himC : (C.map (MulAut.conj g).toMonoidHom : Set G) =
        (fun k : K => g * (k : G) * g⁻¹) '' connectedComponent 1 := by
      rw [hCdef, Subgroup.coe_map, Subgroup.coe_map, image_image]
      rfl
    have hTc : IsPreconnected T := by
      have : IsPreconnected (Subtype.val '' T) := by
        rw [himT, himC]
        exact isPreconnected_connectedComponent.image _ (by fun_prop)
      exact IsInducing.subtypeVal.isPreconnected_image.1 this
    have h1T : (1 : K) ∈ T := by
      change ((1 : K) : G) ∈ C.map (MulAut.conj g).toMonoidHom
      exact Subgroup.one_mem _
    intro y hy
    exact ⟨⟨y, hCK hy⟩, hTc.subset_connectedComponent h1T hy, rfl⟩
  have heq := eq_of_le_of_map_conj_eq (isClosed_map_conj hCcl g) hconj (a := g) rfl
  refine (finiteIndex_iff_connectedComponentOfOne_le
    ((isClosed_map_conj hH g).preimage continuous_subtype_val)).2 fun c hc => ?_
  rw [Subgroup.mem_subgroupOf]
  have : (c : G) ∈ C := ⟨c, hc, rfl⟩
  rw [heq] at this
  exact Subgroup.map_mono hCH this

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **The quotient `G_x/H` is finite for one principal isotropy group `H ⊆ G_x` iff it is for
every other.** This makes the definitions of exceptional and singular orbits independent of the
choice of `H`. -/
theorem finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H H' : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hH' : IsPrincipalIsotropy G X H') {x : X}
    (hle : H ≤ stabilizer G x) (hle' : H' ≤ stabilizer G x) :
    (H.subgroupOf (stabilizer G x)).FiniteIndex ↔ (H'.subgroupOf (stabilizer G x)).FiniteIndex := by
  have := hG.isTopologicalGroup
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hH.mk_eq hH')
  have ha' : H'.map (MulAut.conj a⁻¹).toMonoidHom = H := by
    rw [← ha, map_conj_map_conj, inv_mul_cancel, map_conj_one]
  have hcl := isClosed_stabilizer_of_continuousSMul (G := G) x
  constructor
  · intro h
    have := finiteIndex_subgroupOf_map_conj hG hcl hH.isClosed a (ha ▸ hle') h
    rwa [ha] at this
  · intro h
    have := finiteIndex_subgroupOf_map_conj hG hcl hH'.isClosed a⁻¹ (ha' ▸ hle) h
    rwa [ha'] at this

/-- **Exceptional orbits** in terms of any principal isotropy group `H ⊆ G_x`: `G(x)` is
exceptional iff it is not principal and `G_x/H` is finite. -/
theorem isExceptionalOrbit_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) {x : X} (hle : H ≤ stabilizer G x) :
    IsExceptionalOrbit G x ↔
      ¬IsPrincipalOrbit G x ∧ (H.subgroupOf (stabilizer G x)).FiniteIndex :=
  ⟨fun ⟨hnp, _, hH', hle', hfin⟩ =>
    ⟨hnp, (finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy hG hH hH' hle hle').2 hfin⟩,
    fun ⟨hnp, hfin⟩ => ⟨hnp, H, hH, hle, hfin⟩⟩

/-- **Singular orbits** in terms of any principal isotropy group `H ⊆ G_x`: `G(x)` is singular iff
`G_x/H` is infinite. -/
theorem isSingularOrbit_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) {x : X} (hle : H ≤ stabilizer G x) :
    IsSingularOrbit G x ↔ ¬(H.subgroupOf (stabilizer G x)).FiniteIndex :=
  ⟨fun ⟨_, hH', hle', hfin⟩ hfin' =>
    hfin ((finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy hG hH hH' hle hle').1 hfin'),
    fun hfin => ⟨H, hH, hle, hfin⟩⟩

/-- **Every orbit is principal, exceptional or singular**, and exactly one of these, if there
is a principal isotropy group. -/
theorem IsPrincipalIsotropy.trichotomy (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) (x : X) :
    (IsPrincipalOrbit G x ∧ ¬IsExceptionalOrbit G x ∧ ¬IsSingularOrbit G x) ∨
      (¬IsPrincipalOrbit G x ∧ IsExceptionalOrbit G x ∧ ¬IsSingularOrbit G x) ∨
      (¬IsPrincipalOrbit G x ∧ ¬IsExceptionalOrbit G x ∧ IsSingularOrbit G x) := by
  have := hG.isTopologicalGroup
  obtain ⟨H', hH', hle⟩ := hH.exists_le x
  rw [isExceptionalOrbit_iff hG hH' hle, isSingularOrbit_iff hG hH' hle]
  by_cases hp : IsPrincipalOrbit G x
  · have hfin : (H'.subgroupOf (stabilizer G x)).FiniteIndex := by
      rw [(isPrincipalOrbit_iff_eq hH' hle).1 hp, Subgroup.subgroupOf_self]
      infer_instance
    exact Or.inl ⟨hp, fun h => h.1 hp, not_not.2 hfin⟩
  · by_cases hfin : (H'.subgroupOf (stabilizer G x)).FiniteIndex
    · exact Or.inr (Or.inl ⟨hp, ⟨hp, hfin⟩, not_not.2 hfin⟩)
    · exact Or.inr (Or.inr ⟨hp, fun h => hfin h.2, hfin⟩)

end FiniteIndex

/-! ### Principal isotropy groups in slices -/

section SliceGroups

/-- The image of `⊤ ≤ K` in `G` is `K`. -/
theorem map_subtype_top {G : Type*} [Group G] (K : Subgroup G) :
    (⊤ : Subgroup K).map K.subtype = K := by
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- A subgroup `H` of `K`, mapped to `G` and pulled back to `K`, is `H`. -/
theorem subgroupOf_map_subtype_self {G : Type*} [Group G] (K : Subgroup G) (H : Subgroup K) :
    (H.map K.subtype).subgroupOf K = H :=
  Subgroup.comap_map_eq_self_of_injective K.subtype_injective H

/-- For subgroups `A`, `B` of `K`, `B/(A ∩ B)` is finite iff the same holds for their images
in `G`. -/
theorem finiteIndex_subgroupOf_map_subtype_iff {G : Type*} [Group G] (K : Subgroup G)
    (A B : Subgroup K) :
    ((A.map K.subtype).subgroupOf (B.map K.subtype)).FiniteIndex ↔
      (A.subgroupOf B).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.finiteIndex_iff]
  change (A.map K.subtype).relIndex (B.map K.subtype) ≠ 0 ↔ A.relIndex B ≠ 0
  rw [Subgroup.relIndex_map_map_of_injective A B K.subtype_injective]

variable {K : Type u} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **Principal isotropy groups of orthogonal representations.** A continuous orthogonal
representation of a compact Lie group `K` on `ℝᵐ` has a principal isotropy group `H`, and the
points of type `K/H` are dense. -/
theorem exists_isPrincipalIsotropy_orthogonal (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∃ H : Subgroup K, IsPrincipalIsotropy K (EuclideanSpace ℝ (Fin m)) H ∧
      Dense (pointsOfType K H : Set (EuclideanSpace ℝ (Fin m))) := by
  let _ := orthogonalMulAction ρ
  obtain ⟨H, -, hle, hdense, -⟩ := linearPrincipalOrbits m K hK ρ hρ
  obtain ⟨w, hw⟩ := hdense.nonempty
  have hw' : OrbitType.mk (stabilizer K w) = OrbitType.mk H := hw
  refine ⟨stabilizer K w, isPrincipalIsotropy_iff.2 ⟨⟨w, rfl⟩, fun v => hw' ▸ hle v⟩, ?_⟩
  have : (pointsOfType K (stabilizer K w) : Set (EuclideanSpace ℝ (Fin m))) =
      pointsOfType K H := by
    ext v
    change _ = _ ↔ _ = _
    rw [hw']
  rwa [this]

/-- **A principal isotropy group of finite index acts trivially** (part of Theorem IV.3.2 (ii) of
Bredon, *Introduction to Compact Transformation Groups*, p. 181). If a principal isotropy group
`H` of a continuous orthogonal representation of a compact Lie group `K` on `ℝᵐ` has finite index,
then `H` acts trivially. The points of type `K/H` are dense and lie in the union of the fixed
subspaces of the finitely many conjugates of `H`; by Baire, one of these subspaces has interior,
so it is all of `ℝᵐ`. -/
theorem smul_eq_of_isPrincipalIsotropy_of_finiteIndex
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∀ H : Subgroup K, IsPrincipalIsotropy K (EuclideanSpace ℝ (Fin m)) H → H.FiniteIndex →
      ∀ h ∈ H, ∀ v : EuclideanSpace ℝ (Fin m), h • v = v := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set hl := isLinearIsometricAction_orthogonalMulAction ρ
  intro H hH hfin
  obtain ⟨H₁, hH₁, hd⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  have hpts : (pointsOfType K H : Set (EuclideanSpace ℝ (Fin m))) = pointsOfType K H₁ := by
    ext v
    change _ = _ ↔ _ = _
    rw [hH.mk_eq hH₁]
  rw [← hpts] at hd
  -- the fixed subspaces of the conjugates of `H`
  let c : K ⧸ H → K := fun q => q.out
  let F : K ⧸ H → Submodule ℝ (EuclideanSpace ℝ (Fin m)) := fun q =>
    { carrier := {v | ∀ h ∈ H, (c q * h * (c q)⁻¹) • v = v}
      add_mem' := fun ha hb h hh => by
        rw [orthogonalMulAction_smul_add ρ, ha h hh, hb h hh]
      zero_mem' := fun h _ => hl.smul_zero _
      smul_mem' := fun r v hv h hh => by
        rw [hl.smul_real_smul, hv h hh] }
  have hFcl : ∀ q, IsClosed (F q : Set (EuclideanSpace ℝ (Fin m))) := fun q =>
    Submodule.isClosed_of_finiteDimensional (F q)
  have hsub : (pointsOfType K H : Set (EuclideanSpace ℝ (Fin m))) ⊆ ⋃ q, (F q : Set _) := by
    intro y hy
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
      (show OrbitType.mk (stabilizer K y) = OrbitType.mk H from hy)
    obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk_out_eq_mul H a⁻¹
    refine mem_iUnion.2 ⟨QuotientGroup.mk a⁻¹, fun h hh => ?_⟩
    change ((QuotientGroup.mk a⁻¹ : K ⧸ H).out * h * (QuotientGroup.mk a⁻¹ : K ⧸ H).out⁻¹) • y = y
    rw [hh₀]
    have hmem : (h₀ : K) * h * (h₀ : K)⁻¹ ∈ H := H.mul_mem (H.mul_mem h₀.2 hh) (H.inv_mem h₀.2)
    have hmem' : (h₀ : K) * h * (h₀ : K)⁻¹ ∈
        (stabilizer K y).map (MulAut.conj a).toMonoidHom := by
      rw [ha]
      exact hmem
    obtain ⟨t, ht, hteq⟩ := hmem'
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hteq
    have : a⁻¹ * (h₀ : K) * h * (a⁻¹ * h₀)⁻¹ = t := by
      rw [show t = a⁻¹ * (a * t * a⁻¹) * a by group, hteq]
      group
    rw [this]
    exact ht
  have hU : ⋃ q, (F q : Set (EuclideanSpace ℝ (Fin m))) = univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← hd.closure_eq]
    exact closure_minimal hsub (isClosed_iUnion_of_finite hFcl)
  obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed hFcl hU
  have hFtop := (F q).eq_top_of_nonempty_interior' hq
  intro h hh v
  have hmem : c q • v ∈ F q := by
    rw [hFtop]
    exact Submodule.mem_top
  have hu := hmem h hh
  rw [mul_smul, mul_smul, inv_smul_smul] at hu
  exact (smul_left_cancel_iff _).1 hu

end SliceGroups

section SliceTransfer

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **Principal isotropy groups in a slice are principal** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.2 (ii), p. 181). Let `X` have a slice at every point and a
principal isotropy group `H₀` with `X_(H₀)` dense. If `S` is a slice at `x` identified
`G_x`-equivariantly with a `G_x`-space `V`, every principal isotropy group `H` of `G_x` on `V` is
principal for `G` on `X`: `G(e⁻¹(V_(H)))` is open, so it meets `X_(H₀)`. -/
theorem IsPrincipalIsotropy.map_subtype_of_isSlice (hslice : ∀ x : X, ∃ S : Set X, IsSlice G x S)
    {H₀ : Subgroup G} (hH₀ : IsPrincipalIsotropy G X H₀) (hd : Dense (pointsOfType G H₀ : Set X))
    {x : X} {S : Set X} {V : Type*} [TopologicalSpace V] [MulAction (stabilizer G x) V]
    [T1Space V] [ContinuousSMul (stabilizer G x) V] (e : S ≃ₜ V) (hS : IsSlice G x S)
    (he : ∀ (k : stabilizer G x) (v : V), (e.symm (k • v) : X) = (k : G) • (e.symm v : X))
    {H : Subgroup (stabilizer G x)} (hH : IsPrincipalIsotropy (stabilizer G x) V H) :
    IsPrincipalIsotropy G X (H.map (stabilizer G x).subtype) := by
  have hcl : IsClosed ((H.map (stabilizer G x).subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact (isClosed_stabilizer_of_continuousSMul x).isClosedEmbedding_subtypeVal.isClosedMap _
      hH.isClosed
  have hle := (isPrincipalIsotropy_iff.1 hH).2
  obtain ⟨w, hw⟩ := hH.1
  have hwX : stabilizer G (e.symm w : X) = H.map (stabilizer G x).subtype := by
    rw [stabilizer_coe_symm e hS he w, hw]
  obtain ⟨-, hUopen, -, -⟩ := (isSlice_iff hS.mem).1 hS
  have hopen := isOpen_inter_pointsOfType hslice hUopen hcl
    fun y hy => mk_map_subtype_le_orbitTypeOf e hS he hle hy
  obtain ⟨y, ⟨-, hyH⟩, hyX₀⟩ := hd.inter_open_nonempty _ hopen
    ⟨_, subset_saturation S (e.symm w).2, show OrbitType.mk _ = _ by rw [hwX]⟩
  have hmk : OrbitType.mk (H.map (stabilizer G x).subtype) = OrbitType.mk H₀ :=
    (show orbitTypeOf G y = _ from hyH).symm.trans hyX₀
  refine isPrincipalIsotropy_iff.2 ⟨⟨_, hwX⟩, fun z => ?_⟩
  rw [hmk]
  exact (isPrincipalIsotropy_iff.1 hH₀).2 z

end SliceTransfer

/-! ### Theorem IV.3.2 -/

section Theorem32

variable {G : Type u} {X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]
  {x : X} {S : Set X} {m : ℕ} (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
  (e : S ≃ₜ EuclideanSpace ℝ (Fin m))

/-- In a linear slice, every principal isotropy group of `K = G_x` on `ℝᵐ` is principal for
`G` on `X` (the first assertion of Theorem IV.3.2 (ii) of Bredon, *Introduction to Compact
Transformation Groups*, p. 181). -/
theorem isPrincipalIsotropy_map_subtype_of_isLinearSlice
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∀ H : Subgroup (stabilizer G x),
      IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H →
        IsPrincipalIsotropy G X (H.map (stabilizer G x).subtype) := by
  let _ := orthogonalMulAction ρ
  intro H hH
  have := hG.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  have : Nonempty X := ⟨x⟩
  obtain ⟨H₀, hH₀, -, hd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hX
  exact IsPrincipalIsotropy.map_subtype_of_isSlice (fun y => let ⟨S, hS⟩ := hX y; ⟨S, hS.1⟩)
    hH₀ hd e hS he hH

/-- A principal isotropy group `H ⊆ K_v` of `K = G_x` on a linear slice, with `H ⊆ G_{e⁻¹(v)}`
principal for `G` on `X`. -/
theorem exists_isPrincipalIsotropy_le_of_isLinearSlice
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∀ v : EuclideanSpace ℝ (Fin m), ∃ H : Subgroup (stabilizer G x),
      IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H ∧
      H ≤ stabilizer (stabilizer G x) v ∧
      IsPrincipalIsotropy G X (H.map (stabilizer G x).subtype) ∧
      H.map (stabilizer G x).subtype ≤ stabilizer G (e.symm v : X) := by
  let _ := orthogonalMulAction ρ
  intro v
  have := hG.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  obtain ⟨H₁, hH₁, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  obtain ⟨H, hH, hle⟩ := hH₁.exists_le v
  refine ⟨H, hH, hle, isPrincipalIsotropy_map_subtype_of_isLinearSlice ρ e hG hX hS hρ he H hH, ?_⟩
  rw [stabilizer_coe_symm e hS he v]
  exact Subgroup.map_mono hle

/-- **Principal orbits in a linear slice** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.3.2 (i), p. 181). Let a compact Lie group `G` act locally smoothly on `X`
with `X/G` connected, let `S` be a linear slice at `x`, identified with `ℝᵐ` with the orthogonal
action of `K = G_x`, and let `v ∈ ℝᵐ`. Then `K(v)` is principal for `K` on `ℝᵐ` iff `G(v)` is
principal for `G` on `X`. -/
theorem isPrincipalOrbit_coe_symm_iff
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∀ v : EuclideanSpace ℝ (Fin m),
      IsPrincipalOrbit (stabilizer G x) v ↔ IsPrincipalOrbit G (e.symm v : X) := by
  let _ := orthogonalMulAction ρ
  intro v
  have := hG.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) x
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨H, hH, hle, hHG, hleG⟩ :=
    exists_isPrincipalIsotropy_le_of_isLinearSlice ρ e hG hX hS hρ he v
  rw [isPrincipalOrbit_iff_eq hH hle, isPrincipalOrbit_iff_eq hHG hleG,
    stabilizer_coe_symm e hS he v]
  exact (Subgroup.map_injective (stabilizer G x).subtype_injective).eq_iff.symm

/-- **Exceptional orbits in a linear slice** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.3.2 (i), p. 181). In the setting of `isPrincipalOrbit_coe_symm_iff`, `K(v)` is
exceptional for `K` on `ℝᵐ` iff `G(v)` is exceptional for `G` on `X`. -/
theorem isExceptionalOrbit_coe_symm_iff
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∀ v : EuclideanSpace ℝ (Fin m),
      IsExceptionalOrbit (stabilizer G x) v ↔ IsExceptionalOrbit G (e.symm v : X) := by
  let _ := orthogonalMulAction ρ
  intro v
  have := hG.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) x
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  obtain ⟨H, hH, hle, hHG, hleG⟩ :=
    exists_isPrincipalIsotropy_le_of_isLinearSlice ρ e hG hX hS hρ he v
  rw [isExceptionalOrbit_iff hK hH hle, isExceptionalOrbit_iff hG hHG hleG,
    ← isPrincipalOrbit_coe_symm_iff ρ e hG hX hS hρ he v, stabilizer_coe_symm e hS he v,
    finiteIndex_subgroupOf_map_subtype_iff]

/-- **Singular orbits in a linear slice** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.3.2 (i), p. 181). In the setting of `isPrincipalOrbit_coe_symm_iff`, `K(v)` is
singular for `K` on `ℝᵐ` iff `G(v)` is singular for `G` on `X`. -/
theorem isSingularOrbit_coe_symm_iff
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∀ v : EuclideanSpace ℝ (Fin m),
      IsSingularOrbit (stabilizer G x) v ↔ IsSingularOrbit G (e.symm v : X) := by
  let _ := orthogonalMulAction ρ
  intro v
  have := hG.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) x
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  obtain ⟨H, hH, hle, hHG, hleG⟩ :=
    exists_isPrincipalIsotropy_le_of_isLinearSlice ρ e hG hX hS hρ he v
  rw [isSingularOrbit_iff hK hH hle, isSingularOrbit_iff hG hHG hleG,
    stabilizer_coe_symm e hS he v, finiteIndex_subgroupOf_map_subtype_iff]

/-- **Nonsingular orbits and the principal isotropy group of a slice** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem IV.3.2 (ii), p. 181). In the setting of
`isPrincipalOrbit_coe_symm_iff`, let `H ⊆ K = G_x` be a principal isotropy group for `K` on `ℝᵐ`.
Then `H` is principal for `G` on `X`; `G(x)` is nonsingular iff `K/H` is finite; and in this case
`H` is normal in `K` and is the kernel of the action of `K` on `ℝᵐ`. -/
theorem isPrincipalIsotropy_slice
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∀ H : Subgroup (stabilizer G x),
      IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H →
        IsPrincipalIsotropy G X (H.map (stabilizer G x).subtype) ∧
        (¬IsSingularOrbit G x ↔ H.FiniteIndex) ∧
        (H.FiniteIndex → H.Normal ∧
          ∀ k : stabilizer G x, k ∈ H ↔ ∀ v : EuclideanSpace ℝ (Fin m), k • v = v) := by
  let _ := orthogonalMulAction ρ
  intro H hH
  have := hG.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  have hHG := isPrincipalIsotropy_map_subtype_of_isLinearSlice ρ e hG hX hS hρ he H hH
  refine ⟨hHG, ?_, fun hfin => ?_⟩
  · rw [isSingularOrbit_iff hG hHG (Subgroup.map_subtype_le H), subgroupOf_map_subtype_self,
      not_not]
  · have hker := smul_eq_of_isPrincipalIsotropy_of_finiteIndex ρ hK hρ H hH hfin
    have hiff : ∀ k : stabilizer G x, k ∈ H ↔ ∀ v : EuclideanSpace ℝ (Fin m), k • v = v := by
      intro k
      refine ⟨fun hk => hker k hk, fun hk => ?_⟩
      obtain ⟨w, hw⟩ := hH.1
      rw [← hw]
      exact hk w
    refine ⟨⟨fun n hn g => (hiff _).2 fun v => ?_⟩, hiff⟩
    rw [mul_smul, mul_smul, hker n hn, smul_inv_smul]

/-- **Principal orbits and trivial slice actions** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.2 (iii), p. 181). In the setting of
`isPrincipalOrbit_coe_symm_iff`, `G(x)` is principal iff `K = G_x` acts trivially on the slice
`ℝᵐ`. -/
theorem isPrincipalOrbit_iff_forall_smul_eq
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    IsPrincipalOrbit G x ↔
      ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)), k • v = v := by
  let _ := orthogonalMulAction ρ
  set v₀ := e ⟨x, hS.mem⟩
  have hx : (e.symm v₀ : X) = x := by simp [v₀]
  have hstab0 : stabilizer (stabilizer G x) v₀ = ⊤ := by
    refine eq_top_iff.2 fun k _ => ?_
    apply e.symm.injective
    apply Subtype.ext
    rw [show ((e.symm (k • v₀) : S) : X) = (k : G) • (e.symm v₀ : X) from he k v₀, hx]
    exact k.2
  have h1 := isPrincipalOrbit_coe_symm_iff ρ e hG hX hS hρ he v₀
  rw [hx] at h1
  rw [← h1]
  constructor
  · intro hP k v
    obtain ⟨g, hg⟩ := hP.2 v
    rw [hstab0, map_conj_top] at hg
    exact hg (Subgroup.mem_top k)
  · intro htriv
    refine ⟨⟨v₀, rfl⟩, fun v => ⟨1, ?_⟩⟩
    rw [hstab0, map_conj_top]
    exact fun k _ => htriv k v

/-- **Points of the type of `G(x)` in a tube** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.3.2 (iv), p. 181). In the setting of `isPrincipalOrbit_coe_symm_iff`, the
points of the tube `G(S)` of type `G/K`, `K = G_x`, are the translates of the points of `S`
corresponding to the fixed points `(ℝᵐ)^K`. -/
theorem univ_smul_inter_pointsOfType_stabilizer (hS : IsSlice G x S)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) [IsTopologicalGroup G] :
    letI := orthogonalMulAction ρ
    (univ : Set G) • S ∩ pointsOfType G (stabilizer G x) =
      (univ : Set G) • ((fun v => (e.symm v : X)) ''
        {v : EuclideanSpace ℝ (Fin m) | ∀ k : stabilizer G x, k • v = v}) := by
  let _ := orthogonalMulAction ρ
  have key : ∀ v : EuclideanSpace ℝ (Fin m), (e.symm v : X) ∈ pointsOfType G (stabilizer G x) ↔
      ∀ k : stabilizer G x, k • v = v := by
    intro v
    have hstab := stabilizer_coe_symm e hS he v
    constructor
    · intro hv k
      obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
        (show OrbitType.mk (stabilizer G (e.symm v : X)) = OrbitType.mk (stabilizer G x)
          from hv).symm
      have hle : stabilizer G (e.symm v : X) ≤ stabilizer G x := by
        rw [hstab]
        exact Subgroup.map_subtype_le _
      have heq := eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul _) hle ha
      have hk : ((k : G) : G) ∈ stabilizer G (e.symm v : X) := heq ▸ k.2
      rw [hstab] at hk
      exact (Subgroup.mem_map_iff_mem (stabilizer G x).subtype_injective).1 hk
    · intro hv
      have hv' : stabilizer (stabilizer G x) v = ⊤ := eq_top_iff.2 fun k _ => hv k
      change OrbitType.mk (stabilizer G (e.symm v : X)) = _
      rw [hstab, hv', map_subtype_top]
  ext y
  constructor
  · rintro ⟨hyU, hyK⟩
    obtain ⟨g, v, rfl⟩ := exists_eq_smul_coe_symm (G := G) e hyU
    have hv := smul_mem_pointsOfType g⁻¹ hyK
    rw [inv_smul_smul] at hv
    exact Set.smul_mem_smul (mem_univ g) ⟨v, (key v).1 hv, rfl⟩
  · rintro ⟨g, -, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨Set.smul_mem_smul (mem_univ g) (e.symm v).2,
      smul_mem_pointsOfType g ((key v).2 hv)⟩

/-- **Principal points of a tube** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.3.2 (v), p. 181). In the setting of `isPrincipalOrbit_coe_symm_iff`, if `H ⊆ K = G_x`
is a principal isotropy group for `K` on `ℝᵐ`, then the points of the tube `G(S)` of type `G/H`
are the translates of the points of `S` corresponding to `(ℝᵐ)_(H)`. -/
theorem univ_smul_inter_pointsOfType_map_subtype (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) [IsTopologicalGroup G] :
    letI := orthogonalMulAction ρ
    ∀ H : Subgroup (stabilizer G x),
      IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H →
        (univ : Set G) • S ∩ pointsOfType G (H.map (stabilizer G x).subtype) =
          (univ : Set G) • ((fun v => (e.symm v : X)) ''
            (pointsOfType (stabilizer G x) H : Set (EuclideanSpace ℝ (Fin m)))) := by
  let _ := orthogonalMulAction ρ
  intro H hH
  have := continuousSMul_orthogonalMulAction ρ hρ
  have key := coe_symm_mem_pointsOfType_iff e hS he hH.isClosed (isPrincipalIsotropy_iff.1 hH).2
  ext y
  constructor
  · rintro ⟨hyU, hyK⟩
    obtain ⟨g, v, rfl⟩ := exists_eq_smul_coe_symm (G := G) e hyU
    have hv := smul_mem_pointsOfType g⁻¹ hyK
    rw [inv_smul_smul] at hv
    exact Set.smul_mem_smul (mem_univ g) ⟨v, (key v).1 hv, rfl⟩
  · rintro ⟨g, -, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨Set.smul_mem_smul (mem_univ g) (e.symm v).2,
      smul_mem_pointsOfType g ((key v).2 hv)⟩

end Theorem32

/-! ### Abelian groups -/

section Abelian

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Principal isotropy groups of abelian groups act trivially.** If `G` is commutative, a
principal isotropy group `H` lies in every isotropy group. -/
theorem IsPrincipalIsotropy.le_stabilizer_of_commute (hcomm : ∀ a b : G, a * b = b * a)
    {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) (x : X) : H ≤ stabilizer G x := by
  obtain ⟨g, hg⟩ := hH.2 x
  intro h hh
  have := hg ⟨h, hh, rfl⟩
  simpa [MulAut.conj_apply, hcomm g h, mul_assoc] using this

/-- **Effective actions of abelian groups** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise IV.1 (p. 222), for effective actions). If `G` is commutative and acts
effectively, the only possible principal isotropy group is trivial. -/
theorem IsPrincipalIsotropy.eq_bot_of_commute [FaithfulSMul G X]
    (hcomm : ∀ a b : G, a * b = b * a) {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) :
    H = ⊥ := by
  refine eq_bot_iff.2 fun h hh => ?_
  rw [Subgroup.mem_bot]
  exact eq_of_smul_eq_smul fun x => by
    rw [one_smul]
    exact hH.le_stabilizer_of_commute hcomm x hh

/-- **Exercise IV.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 222), for
effective actions. If a commutative compact Lie group `G` acts locally smoothly and effectively on
`X` with `X/G` connected and `X` nonempty, then the principal isotropy group is trivial. -/
theorem isPrincipalIsotropy_bot_of_commute {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]
    [FaithfulSMul G X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] [Nonempty X]
    (hcomm : ∀ a b : G, a * b = b * a) : IsPrincipalIsotropy G X ⊥ := by
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hX
  rwa [← hH.eq_bot_of_commute hcomm]

end Abelian

end TopComb
