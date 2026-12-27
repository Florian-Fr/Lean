module

public import TopComb.ClosedComplements.Cohomology
public import TopComb.ConfigurationCoincidences.Coincidence

/-!
# The dimension of the set of coincidences

Let `G` be a finite elementary abelian `p`-group with `p ^ k` elements, `k ≥ 1`, and let `M` be a
path connected `m`-manifold without boundary with an action of `G`, such that the representations of
`G` on `H^i(M; 𝔽_p)` are filtered induced for `1 ≤ i ≤ N = (d - 1) (p ^ k - p ^ (k - 1))`. Then for
every continuous map `f : M → ℝᵈ` the covering dimension of the set

`{x ∈ M | f x = f (g x) for some g ≠ 1}`

is at least `m - N - 1` (`le_coveringDim_coincidenceSet`). This is the second coincidence theorem in
Section 8.4 of P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of
configuration spaces*, J. Topology 8 (2015), 414–456. The case of groups of prime order goes back to
F. R. Cohen and L. Lusk, *Coincidence point results for spaces with free ℤ_p-actions*, Proc. Amer.
Math. Soc. 49 (1975).

* The manifold has to be connected, as in the theorem on the existence of coincidences. It only has
  to be a normal Hausdorff space, for example compact, or paracompact.
* The action does not have to be free: fixed points of elements `g ≠ 1` are coincidences. All
  dimensions `d` and all `k ≥ 1` are allowed.
* There is a form for the elements `g ≠ 1` of a given subgroup `H ≠ 1`, with `|G| - |G/H|` in place
  of `p ^ k - p ^ (k - 1)` (`le_coveringDim_coincidenceSetOf`).

Proof: the set `A` of coincidences is closed, but in general not invariant under `G`. The union `B`
of its finitely many translates is closed and invariant and has the same dimension. If this
dimension is at most `m - N - 2`, then `M ∖ B` is path connected and `H^i(M) → H^i(M ∖ B)` is an
equivariant isomorphism for `i ≤ N`. So there is a coincidence in `M ∖ B`, which is absurd.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TauCeti TopComb.JoinBorel TopComb.ClosedComplements

namespace TopComb.ConfigurationCoincidences

section Sets

variable {G M V : Type*} [Group G] [MulAction G M]

/-- The set of the points `x` with `f x = f (g x)` for some element `g ≠ 1` of the subgroup `H`. -/
def coincidenceSetOf (H : Subgroup G) (f : M → V) : Set M :=
  {x | ∃ g ∈ H, g ≠ 1 ∧ f x = f (g • x)}

variable (G) in
/-- The set of the points `x` with `f x = f (g x)` for some element `g ≠ 1` of `G`. -/
def coincidenceSet (f : M → V) : Set M :=
  {x | ∃ g : G, g ≠ 1 ∧ f x = f (g • x)}

@[simp]
theorem mem_coincidenceSetOf {H : Subgroup G} {f : M → V} {x : M} :
    x ∈ coincidenceSetOf H f ↔ ∃ g ∈ H, g ≠ 1 ∧ f x = f (g • x) := Iff.rfl

@[simp]
theorem mem_coincidenceSet {f : M → V} {x : M} :
    x ∈ coincidenceSet G f ↔ ∃ g : G, g ≠ 1 ∧ f x = f (g • x) := Iff.rfl

theorem coincidenceSetOf_top (f : M → V) :
    coincidenceSetOf (⊤ : Subgroup G) f = coincidenceSet G f :=
  ext fun _ ↦ exists_congr fun _ ↦ and_iff_right trivial

variable [Finite G] [TopologicalSpace M] [ContinuousConstSMul G M] [TopologicalSpace V] [T2Space V]

/-- The set of coincidences is closed. -/
theorem isClosed_coincidenceSetOf (H : Subgroup G) {f : M → V} (hf : Continuous f) :
    IsClosed (coincidenceSetOf H f) := by
  have h : coincidenceSetOf H f = ⋃ g : {g : G // g ∈ H ∧ g ≠ 1}, {x | f x = f (g.1 • x)} := by
    ext x
    simp [and_assoc]
  rw [h]
  exact isClosed_iUnion_of_finite fun g ↦ isClosed_eq hf (hf.comp (continuous_const_smul g.1))

/-- The set of coincidences is closed. -/
theorem isClosed_coincidenceSet {f : M → V} (hf : Continuous f) :
    IsClosed (coincidenceSet G f) :=
  coincidenceSetOf_top (G := G) f ▸ isClosed_coincidenceSetOf ⊤ hf

end Sets

section Saturation

variable (G : Type*) {M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]

/-- The union of the translates of a set `A` under the group `G`. -/
def translates (A : Set M) : Set M := ⋃ g : G, (fun x ↦ g • x) ⁻¹' A

variable {G}

omit [TopologicalSpace M] in
theorem mem_translates {A : Set M} {x : M} : x ∈ translates G A ↔ ∃ g : G, g • x ∈ A := mem_iUnion

omit [TopologicalSpace M] in
theorem smul_mem_translates_iff {A : Set M} (g : G) {x : M} :
    g • x ∈ translates G A ↔ x ∈ translates G A := by
  rw [mem_translates, mem_translates]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩, fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, ?_⟩⟩
  rwa [mul_smul, inv_smul_smul]

variable [Finite G] [ContinuousConstSMul G M]

theorem isClosed_translates {A : Set M} (hA : IsClosed A) : IsClosed (translates G A) :=
  isClosed_iUnion_of_finite fun g ↦ hA.preimage (continuous_const_smul g)

/-- In a normal space the union of the translates of a closed set under a finite group does not have
a larger covering dimension. -/
theorem hasCoveringDimLE_translates [NormalSpace M] {A : Set M} (hA : IsClosed A) {e : ℕ}
    (hdim : HasCoveringDimLE A e) : HasCoveringDimLE (translates G A) e := by
  have : NormalSpace (translates G A) :=
    (isClosed_translates hA).isClosedEmbedding_subtypeVal.normalSpace
  refine hasCoveringDimLE_of_countable_isClosed_cover (X := translates G A)
    (F := fun g : G ↦ {x | g • x.1 ∈ A})
    (fun g ↦ hA.preimage ((continuous_const_smul g).comp continuous_subtype_val))
    (eq_univ_of_forall fun x ↦ mem_iUnion.2 (mem_translates.1 x.2)) fun g ↦ ?_
  let φ : {x : translates G A | g • x.1 ∈ A} → A := fun x ↦ ⟨g • x.1.1, x.2⟩
  have hφ : IsClosedEmbedding φ := by
    refine (hA.isClosedEmbedding_subtypeVal.of_comp_iff (f := φ)).1 ?_
    exact (Homeomorph.smul g).isClosedEmbedding.comp
      ((isClosed_translates hA).isClosedEmbedding_subtypeVal.comp
        (hA.preimage ((continuous_const_smul g).comp
          continuous_subtype_val)).isClosedEmbedding_subtypeVal)
  exact hφ.hasCoveringDimLE hdim

end Saturation

section Manifold

variable {p k d m : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Finite G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M E : Type} [TopologicalSpace M] [T2Space M] [NormalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [PathConnectedSpace M] [MulAction G M] [ContinuousConstSMul G M]

omit [Finite G] [NormalSpace M] [PathConnectedSpace M] [Fact p.Prime] in
/-- The restriction to the complement of an invariant closed set of small dimension does not change
the representation of the group on the cohomology in small degrees. -/
theorem isFilteredInduced_compl (hm : Module.finrank ℝ E = m) {B : Set M} (hB : IsClosed B)
    {e i : ℕ} (hdim : HasCoveringDimLE B e) (hi : i + e + 2 ≤ m) [MulAction G (Bᶜ : Set M)]
    [ContinuousConstSMul G (Bᶜ : Set M)] (hsmul : ∀ (g : G) (x : (Bᶜ : Set M)),
      ((g • x : (Bᶜ : Set M)) : M) = g • (x : M))
    (h : IsFilteredInduced (cohomologyRepresentation G (ZMod p) M i)) :
    IsFilteredInduced (cohomologyRepresentation G (ZMod p) (Bᶜ : Set M) i) := by
  refine h.congr (LinearEquiv.ofBijective (cohomologyMap (K := ZMod p) (complIncl B) i)
    (bijective_singularCohomologyMap_compl (ZMod p) (ZMod p) _ hm hB hdim hi)) fun g u ↦ ?_
  change cohomologyMap (complIncl B) i (cohomologyMap _ i u) =
    cohomologyMap _ i (cohomologyMap (complIncl B) i u)
  rw [← cohomologyMap_comp, ← cohomologyMap_comp]
  congr 2
  exact TopCat.ext fun x ↦ (hsmul g⁻¹ x).symm

/-- **The dimension of the set of coincidences on the orbits of a subgroup.** Let `G` be a finite
elementary abelian `p`-group, `H ≠ 1` a subgroup and `V` a real vector space of dimension `d`. Let
`M` be a path connected normal Hausdorff `m`-manifold without boundary with an action of `G`, such
that the representations of `G` on `H^i(M; 𝔽_p)` are filtered induced for
`1 ≤ i ≤ N = (d - 1) (|G| - |G/H|)`. Then for every continuous map `f : M → V` the set of the points
`x` with `f x = f (g x)` for some `g ∈ H`, `g ≠ 1`, has covering dimension at least `m - N - 1`. -/
theorem le_coveringDim_coincidenceSetOf (hexp : ∀ g : G, g ^ p = 1) {H : Subgroup G} (hH : H ≠ ⊥)
    (hV : Module.finrank ℝ V = d) (hm : Module.finrank ℝ E = m)
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (Nat.card G - H.index) →
      IsFilteredInduced (cohomologyRepresentation G (ZMod p) M i))
    {f : M → V} (hf : Continuous f) :
    (m : WithBot ℕ∞) ≤
      coveringDim (coincidenceSetOf H f) + ((d - 1) * (Nat.card G - H.index) + 1 : ℕ) := by
  by_contra! hlt
  rcases eq_empty_or_exists_hasCoveringDimLE hlt with h | ⟨e, he, hq⟩
  · obtain ⟨x, hx⟩ := exists_coincidence_mem hexp hH hV hX hf
    exact h.subset (show x ∈ coincidenceSetOf H f from hx)
  have hA := isClosed_coincidenceSetOf H hf
  have hB := isClosed_translates (G := G) hA
  have hdim := hasCoveringDimLE_translates (G := G) hA he
  let B : Set M := translates G (coincidenceSetOf H f)
  let _ : MulAction G (Bᶜ : Set M) :=
    { smul g x := ⟨g • x.1, fun h ↦ x.2 ((smul_mem_translates_iff g).1 h)⟩
      one_smul x := Subtype.ext (one_smul G x.1)
      mul_smul g h x := Subtype.ext (mul_smul g h x.1) }
  have : ContinuousConstSMul G (Bᶜ : Set M) :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have : PathConnectedSpace (Bᶜ : Set M) := pathConnectedSpace_compl hm hB hdim (by omega)
  obtain ⟨x, hx⟩ := exists_coincidence_mem (X := (Bᶜ : Set M)) hexp hH hV
    (fun i hi hi' ↦ isFilteredInduced_compl hm hB hdim (by omega) (fun _ _ ↦ rfl) (hX i hi hi'))
    (hf.comp continuous_subtype_val)
  exact x.2 (mem_translates.2 ⟨1, (one_smul G x.1).symm ▸ hx⟩)

/-- **The second coincidence theorem** (P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant
topology of configuration spaces*, J. Topology 8 (2015), Section 8.4). Let `G` be an elementary
abelian group with `p ^ k` elements, `k ≥ 1`, and let `V` be a real vector space of dimension `d`.
Let `M` be a path connected normal Hausdorff `m`-manifold without boundary with an action of `G`,
such that the representations of `G` on `H^i(M; 𝔽_p)` are filtered induced for
`1 ≤ i ≤ N = (d - 1) (p ^ k - p ^ (k - 1))`. Then for every continuous map `f : M → V` the set of
the points `x` with `f x = f (g x)` for some `g ≠ 1` has covering dimension at least `m - N - 1`. -/
theorem le_coveringDim_coincidenceSet (hexp : ∀ g : G, g ^ p = 1) (hG : Nat.card G = p ^ k)
    (hk : 0 < k) (hV : Module.finrank ℝ V = d) (hm : Module.finrank ℝ E = m)
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (p ^ k - p ^ (k - 1)) →
      IsFilteredInduced (cohomologyRepresentation G (ZMod p) M i))
    {f : M → V} (hf : Continuous f) :
    (m : WithBot ℕ∞) ≤
      coveringDim (coincidenceSet G f) + ((d - 1) * (p ^ k - p ^ (k - 1)) + 1 : ℕ) := by
  obtain ⟨H, hH, hH'⟩ := exists_subgroup_index_eq hG hk
  rw [← hH', ← hG] at hX ⊢
  have h := le_coveringDim_coincidenceSetOf hexp hH hV hm hX hf
  have hs : coincidenceSetOf H f ⊆ coincidenceSet G f := fun _ ⟨g, _, hg⟩ ↦ ⟨g, hg⟩
  have hc : IsClosedEmbedding (inclusion hs) :=
    ((isClosed_coincidenceSet hf).isClosedEmbedding_subtypeVal.of_comp_iff).1
      (isClosed_coincidenceSetOf H hf).isClosedEmbedding_subtypeVal
  exact h.trans (add_le_add_left hc.coveringDim_le _)

/-- The second coincidence theorem for natural numbers `e` with `dim A ≤ e`, `A` the set of the
points `x` with `f x = f (g x)` for some `g ≠ 1`: then `m ≤ e + N + 1`. -/
theorem le_of_hasCoveringDimLE_coincidenceSet (hexp : ∀ g : G, g ^ p = 1)
    (hG : Nat.card G = p ^ k) (hk : 0 < k) (hV : Module.finrank ℝ V = d)
    (hm : Module.finrank ℝ E = m)
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (p ^ k - p ^ (k - 1)) →
      IsFilteredInduced (cohomologyRepresentation G (ZMod p) M i))
    {f : M → V} (hf : Continuous f) {e : ℕ} (he : HasCoveringDimLE (coincidenceSet G f) e) :
    m ≤ e + (d - 1) * (p ^ k - p ^ (k - 1)) + 1 := by
  have h := (le_coveringDim_coincidenceSet hexp hG hk hV hm hX hf).trans
    (add_le_add_left (coveringDim_le_iff.2 he) _)
  rw [add_assoc]
  exact_mod_cast h

end Manifold

end TopComb.ConfigurationCoincidences
