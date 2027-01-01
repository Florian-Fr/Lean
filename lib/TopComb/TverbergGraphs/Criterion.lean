module

public import Mathlib.GroupTheory.PGroup
public import TopComb.TverbergCounts.BoxCriterion
public import TopComb.TverbergCounts.LargestPrimePower
public import TopComb.TverbergGraphs.TverbergGraph

/-!
# Elementary abelian groups with orbits of equal size, and a criterion for Tverberg graphs

Let `q = p^α` be a prime power that divides `r`. The group `𝔽_p^α` acts on `r` labels such that all
orbits have `q` elements (Lemma 2.2 of arXiv:2611.41670). For this group the sets `U ∩ Q_j` given by
a `G`-box `U` are nonempty unions of parts of a partition of the labels into parts with `q`
elements. Therefore the `G`-box criterion shows that a graph `H` on the vertices of `Δ_n` is a
Tverberg graph for affine maps if its degrees are at most `r - 1` and its complexes of partial
proper list colorings for such lists are sufficiently connected.

* `TopComb.TverbergGraphs.exists_subgroup_card_orbit_eq` and
  `TopComb.TverbergGraphs.exists_card_orbit_le_largestPrimePower`: **Lemma 2.2 of
  arXiv:2611.41670**;
* `TopComb.TverbergGraphs.IsUnionOfParts`: unions of parts of a partition of the colors;
* `TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex` and
  `TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex_of_continuousOn`: Tverberg faces
  in the coloring complex of a graph;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isAcyclicBelow`: the criterion for affine
  maps;
* `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isAcyclicBelow`: the criterion for
  continuous maps if `r` is a prime power.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TverbergGraphs

open TverbergCounts

variable {n d r p α : ℕ}

/-! ### Groups with orbits of equal size -/

/-- **Lemma 2.2(A) of arXiv:2611.41670.** If `p^α` divides `r ≥ 1`, there is a subgroup of `𝔖_r`
isomorphic to `(ℤ/p)^α` all of whose orbits have exactly `p^α` elements. -/
theorem exists_subgroup_card_orbit_eq [Fact p.Prime] (hr : 1 ≤ r) (h : p ^ α ∣ r) :
    ∃ G : Subgroup (Equiv.Perm (Fin r)), Nonempty (G ≃* Multiplicative (Fin α → ZMod p)) ∧
      ∀ c : Fin r, Nat.card (MulAction.orbit G c) = p ^ α := by
  classical
  obtain ⟨k, hk⟩ := h
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  let e : Fin r ≃ (Fin α → ZMod p) × Fin k := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      hk])).symm
  let t (g : Fin α → ZMod p) : Equiv.Perm (Fin r) :=
    e.trans (((Equiv.addLeft g).prodCongr (Equiv.refl _)).trans e.symm)
  have ht (g : Fin α → ZMod p) (c : Fin r) : t g c = e.symm (g + (e c).1, (e c).2) := rfl
  let φ : Multiplicative (Fin α → ZMod p) →* Equiv.Perm (Fin r) :=
    MonoidHom.mk' (fun g => t g.toAdd) fun g h => Equiv.ext fun c => by
      rw [Equiv.Perm.mul_apply, ht, ht, ht, Equiv.apply_symm_apply, toAdd_mul, add_assoc]
  have hφ (g : Multiplicative (Fin α → ZMod p)) (c : Fin r) :
      φ g c = e.symm (g.toAdd + (e c).1, (e c).2) := rfl
  have hfree {g h : Multiplicative (Fin α → ZMod p)} {c : Fin r} (hgh : φ g c = φ h c) : g = h := by
    rw [hφ, hφ, e.symm.injective.eq_iff, Prod.mk.injEq] at hgh
    exact Multiplicative.toAdd.injective (add_right_cancel hgh.1)
  have hinj : Function.Injective φ := fun g h hgh =>
    hfree (c := e.symm (0, ⟨0, hk0⟩)) (by rw [hgh])
  refine ⟨φ.range, ⟨(MonoidHom.ofInjective hinj).symm⟩, fun c => ?_⟩
  have horb : MulAction.orbit φ.range c = Set.range fun g => φ g c := by
    ext x
    constructor
    · rintro ⟨⟨_, g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨_, g, rfl⟩, rfl⟩
  rw [horb, Nat.card_congr (Equiv.ofInjective _ fun g h => hfree).symm, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Lemma 2.2(B) of arXiv:2611.41670.** Every elementary abelian subgroup of `𝔖_r`, `r ≥ 1`, has
an orbit with at most `b(r)` elements, where `b(r)` is the largest prime power that divides `r`. -/
theorem exists_card_orbit_le_largestPrimePower [Fact p.Prime] (hr : 2 ≤ r)
    (G : Subgroup (Equiv.Perm (Fin r))) (e : G ≃* Multiplicative (Fin α → ZMod p)) :
    ∃ c : Fin r, Nat.card (MulAction.orbit G c) ≤ largestPrimePower r := by
  classical
  have hG : IsPGroup p G := fun g => ⟨1, by rw [pow_one]; exact (mul_comm_and_pow_eq_one e).2 g⟩
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : Fin r => Nat.card (MulAction.orbit G c)
  refine ⟨c, ?_⟩
  obtain ⟨γ, hγ⟩ := hG.card_orbit c
  have hdvd (x : Fin r) : p ^ γ ∣ Nat.card (MulAction.orbit G x) := by
    obtain ⟨δ, hδ⟩ := hG.card_orbit x
    have := hc x
    rw [hγ, hδ, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at this
    rw [hδ]
    exact pow_dvd_pow p this
  have hr' : p ^ γ ∣ r := by
    have h1 := Nat.card_congr (MulAction.selfEquivSigmaOrbits G (Fin r))
    rw [Nat.card_sigma, Nat.card_fin] at h1
    rw [h1]
    refine dvd_sum fun ω _ => ?_
    exact hdvd _
  have hb := largestPrimePower_spec hr
  rw [hγ]
  rcases Nat.eq_zero_or_pos γ with rfl | h0
  · exact hb.1.one_lt.le
  · exact le_largestPrimePower (by omega) ((Fact.out : p.Prime).isPrimePow.pow h0.ne') hr'

/-! ### The criterion -/

/-- Let `π` assign to every color its part in a partition of the colors. The set `S` of colors is a
**union of parts** if it contains with every color its whole part. -/
def IsUnionOfParts {κ ι : Type*} (π : κ → ι) (S : Finset κ) : Prop :=
  ∀ c c', π c = π c' → c ∈ S → c' ∈ S

variable {H : SimpleGraph (Fin (n + 1))}

/-- The coloring complex is invariant under permutations of the colors. -/
theorem map_smul_mem_coloringComplex {G : Type*} [Group G] [MulAction G (Fin r)] (g : G)
    {σ : Finset (Vertex n (Fin r))} (hσ : σ ∈ coloringComplex (Fin r) H) :
    σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ coloringComplex (Fin r) H := by
  refine ⟨hσ.1.map, fun _ _ => mem_univ _, fun v hv w hw h => ?_, fun v hv w hw h => ?_⟩
  · obtain ⟨v₀, hv₀, rfl⟩ := mem_map.1 hv
    obtain ⟨w₀, hw₀, rfl⟩ := mem_map.1 hw
    exact congrArg (g • ·) (hσ.2.2.1 v₀ hv₀ w₀ hw₀ h)
  · obtain ⟨v₀, hv₀, rfl⟩ := mem_map.1 hv
    obtain ⟨w₀, hw₀, rfl⟩ := mem_map.1 hw
    exact fun h' => hσ.2.2.2 v₀ hv₀ w₀ hw₀ h (MulAction.injective g h')

/-- **Tverberg faces in coloring complexes, affine maps.** Let `d ≥ 1`, `r ≥ 2`, `N = (d + 1)(r -
1)`, let `p^α` divide `r`, and let `H` be a graph on the vertices of `Δ_n`. If the coloring complex
of `H` is homologically `(N - 1)`-connected over `𝔽_p` and for every partition of the colors into
parts with `p^α` elements the complexes of partial proper list colorings of `H`, with nonempty
unions of parts as lists, are homologically `(N - 2)`-connected over `𝔽_p`, then the coloring
complex contains a Tverberg face of every affine map. -/
theorem exists_isTverbergFace_mem_coloringComplex [Fact p.Prime] (hd : 1 ≤ d) (hr : 2 ≤ r)
    (h : p ^ α ∣ r)
    (hH : IsAcyclicBelow (ZMod p) (coloringComplex (Fin r) H) ((d + 1) * (r - 1) + 1))
    (hbox : ∀ (ι : Type) [DecidableEq ι] (π : Fin r → ι), (∀ c, #{c' | π c' = π c} = p ^ α) →
      ∀ L : Fin (n + 1) → Finset (Fin r), (∀ v, (L v).Nonempty) → (∀ v, IsUnionOfParts π (L v)) →
        IsAcyclicBelow (ZMod p) (listColoringComplex H L) ((d + 1) * (r - 1)))
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ σ ∈ coloringComplex (Fin r) H, IsTverbergFace a σ := by
  classical
  obtain ⟨G, ⟨e⟩, hG⟩ := exists_subgroup_card_orbit_eq (by omega) h
  obtain ⟨hcomm, hexp⟩ := mul_comm_and_pow_eq_one e
  refine exists_isTverbergFace_of_boxes (p := p) (G := G) hd (by simpa) hcomm hexp a
    (fun g σ hσ => map_smul_mem_coloringComplex g hσ) ?_ fun U hU => ?_
  · rwa [Fintype.card_fin]
  · rw [Fintype.card_fin, fullSub_coloringComplex]
    refine hbox (MulAction.orbitRel.Quotient G (Fin r)) (Quotient.mk _) (fun c => ?_) _
      (fun v => ?_) fun v c c' hcc' hc => ?_
    · rw [← hG c, Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1
      ext c'
      rw [mem_filter, Set.mem_toFinset, and_iff_right (mem_univ _), Quotient.eq]
      rfl
    · obtain ⟨c, hc⟩ := (hU v).1
      exact ⟨c, mem_boxLists.2 hc⟩
    · obtain ⟨g, rfl⟩ : c' ∈ MulAction.orbit G c :=
        MulAction.orbitRel_apply.1 (Quotient.eq.1 hcc'.symm)
      exact mem_boxLists.2 ((hU v).2 g c (mem_boxLists.1 hc))

/-- **Tverberg faces in coloring complexes, continuous maps.** Let `d ≥ 1`, let `r = p^α ≥ 2` be a
prime power, `N = (d + 1)(r - 1)`, and let `H` be a graph on the vertices of `Δ_n`. If the coloring
complex of `H` is homologically `(N - 1)`-connected over `𝔽_p`, it contains a Tverberg face of every
continuous map `Δ_n → ℝ^d`. -/
theorem exists_isTverbergFace_mem_coloringComplex_of_continuousOn [Fact p.Prime] (hd : 1 ≤ d)
    (hr : 2 ≤ r) (h : r = p ^ α)
    (hH : IsAcyclicBelow (ZMod p) (coloringComplex (Fin r) H) ((d + 1) * (r - 1) + 1))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) :
    ∃ σ ∈ coloringComplex (Fin r) H, IsTverbergFace f σ := by
  classical
  obtain ⟨G, ⟨e⟩, hG⟩ := exists_subgroup_card_orbit_eq (p := p) (α := α) (by omega) h.symm.dvd
  obtain ⟨hcomm, hexp⟩ := mul_comm_and_pow_eq_one e
  have : MulAction.IsPretransitive G (Fin r) := by
    refine ⟨fun c c' => ?_⟩
    have h1 : MulAction.orbit G c = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
      rw [Set.ncard_univ, Nat.card_fin, ← Nat.card_coe_set_eq, hG c, ← h]
    exact MulAction.mem_orbit_iff.1 (h1 ▸ Set.mem_univ c')
  refine exists_isTverbergFace_of_isPretransitive (p := p) (G := G) hd (by simpa) hcomm hexp hf
    (fun g σ hσ => map_smul_mem_coloringComplex g hσ) ?_
  rwa [Fintype.card_fin]

/-- **A criterion for Tverberg graphs and affine maps.** Let `d ≥ 1`, `r ≥ 2`, `N = (d + 1)(r - 1)`,
let `p^α` divide `r`, and let `H` be a graph on the vertices of `Δ_n` with all degrees at most
`r - 1`. If the coloring complex of `H` is homologically `(N - 1)`-connected over `𝔽_p` and for
every partition of the colors into parts with `p^α` elements the complexes of partial proper list
colorings of `H`, with nonempty unions of parts as lists, are homologically `(N - 2)`-connected over
`𝔽_p`, then `H` is a Tverberg graph for affine maps. -/
theorem isTverbergGraph_affineMaps_of_isAcyclicBelow [Fact p.Prime] (hd : 1 ≤ d) (hr : 2 ≤ r)
    (h : p ^ α ∣ r) (hdeg : ∀ v, (H.neighborSet v).ncard ≤ r - 1)
    (hH : IsAcyclicBelow (ZMod p) (coloringComplex (Fin r) H) ((d + 1) * (r - 1) + 1))
    (hbox : ∀ (ι : Type) [DecidableEq ι] (π : Fin r → ι), (∀ c, #{c' | π c' = π c} = p ^ α) →
      ∀ L : Fin (n + 1) → Finset (Fin r), (∀ v, (L v).Nonempty) → (∀ v, IsUnionOfParts π (L v)) →
        IsAcyclicBelow (ZMod p) (listColoringComplex H L) ((d + 1) * (r - 1))) :
    IsTverbergGraph r (affineMaps n d) H := by
  rintro _ ⟨a, rfl⟩
  refine exists_tverbergFace_forall_mem (fun v => ?_)
    (exists_isTverbergFace_mem_coloringComplex hd hr h hH hbox a)
  rw [Fintype.card_fin]
  have := hdeg v
  omega

/-- **A criterion for Tverberg graphs and continuous maps.** Let `d ≥ 1`, let `r = p^α ≥ 2` be a
prime power, `N = (d + 1)(r - 1)`, and let `H` be a graph on the vertices of `Δ_n` with all degrees
at most `r - 1`. If the coloring complex of `H` is homologically `(N - 1)`-connected over `𝔽_p`,
then `H` is a Tverberg graph for continuous maps. -/
theorem isTverbergGraph_continuousMaps_of_isAcyclicBelow [Fact p.Prime] (hd : 1 ≤ d) (hr : 2 ≤ r)
    (h : r = p ^ α) (hdeg : ∀ v, (H.neighborSet v).ncard ≤ r - 1)
    (hH : IsAcyclicBelow (ZMod p) (coloringComplex (Fin r) H) ((d + 1) * (r - 1) + 1)) :
    IsTverbergGraph r (continuousMaps n d) H := by
  intro f hf
  refine exists_tverbergFace_forall_mem (fun v => ?_)
    (exists_isTverbergFace_mem_coloringComplex_of_continuousOn hd hr h hH hf)
  rw [Fintype.card_fin]
  have := hdeg v
  omega

end TopComb.TverbergGraphs
