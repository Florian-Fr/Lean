module

public import TopComb.Laplacian.MissingFaces
public import TopComb.Leray.AlexanderDual
public import TopComb.Leray.JoinNumber

/-!
# Higher chordality

A graph is chordal if and only if every cycle is a sum of triangles on the vertices of the cycle.
K. A. Adiprasito, E. Nevo and J. A. Samper use this for simplicial complexes. A complex is
*resolution `k`-chordal* if every `k`-cycle is the boundary of a chain with the same vertices, and
*decomposition `k`-chordal* if every `k`-cycle is a sum of cycles that are boundaries of simplices
on the vertices of the cycle.

A complex is a family `S : Set (Finset α)` closed under subsets, and chains are those of
`TopComb.SetChain`. A missing face of dimension at most `k` has at most `k + 1` vertices, see
`TopComb.Laplacian.MissingFacesLE`.

* `TopComb.Leray.IsResolutionChordal`, `TopComb.Leray.IsDecompositionChordal`;
  `TopComb.Leray.isResolutionChordal_iff`: `S` is resolution `k`-chordal if and only if `H̃ₖ`
  vanishes for all induced subcomplexes;
  `TopComb.Leray.isDecompositionChordal_iff_cliqueComplex`: the relation of the two notions.
* `TopComb.Leray.isLeray_of_isResolutionChordal`, `TopComb.Leray.propagation_of_chordality`: **the
  propagation of chordality**. If the missing faces of `S` have dimension at most `k` and `S` is
  chordal in the degrees `k, …, 2k - 1`, then it is chordal in all degrees at least `k`, and it is
  `k`-Leray.
* `TopComb.Leray.exists_isResolutionChordal_not_isLeray`: the range of degrees is optimal.
* `TopComb.Leray.IsResolutionChordal.union`, `TopComb.Leray.IsResolutionChordal.union_of_relative`,
  `TopComb.Leray.IsResolutionChordal.of_union`: **the gluing lemma of Dirac** for complexes.
* `TopComb.Leray.IsResolutionChordal.link`, `TopComb.Leray.isResolutionChordal_of_blockJoin`: links
  and joins.

The proof of the propagation theorem uses the cover of an induced subcomplex by the induced
subcomplexes without one of the vertices of a missing face.

## References

* K. A. Adiprasito, E. Nevo, J. A. Samper, *Higher chordality: from graphs to complexes*, Proc.
  Amer. Math. Soc., arXiv:1503.05620.
* G. A. Dirac, *On rigid circuit graphs*, Abh. Math. Sem. Univ. Hamburg 25 (1961), 71–76.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.Laplacian

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α]

/-! ### Definitions -/

section Definitions

variable {R : Type*} [CommRing R]

/-- The set of the vertices of the faces that have a nonzero coefficient in the chain `c`. -/
def vertexSupport (c : Finset α →₀ R) : Finset α := c.support.biUnion id

theorem vertexSupport_subset_iff {c : Finset α →₀ R} {W : Finset α} :
    vertexSupport c ⊆ W ↔ ∀ s, c s ≠ 0 → s ⊆ W := by
  simp [vertexSupport]

theorem subset_vertexSupport {c : Finset α →₀ R} {s : Finset α} (hs : c s ≠ 0) :
    s ⊆ vertexSupport c := vertexSupport_subset_iff.1 Subset.rfl s hs

theorem vertexSupport_add_subset (c c' : Finset α →₀ R) :
    vertexSupport (c + c') ⊆ vertexSupport c ∪ vertexSupport c' := by
  refine vertexSupport_subset_iff.2 fun s hs => ?_
  by_cases h : c s = 0
  · exact (subset_vertexSupport fun h' => hs (by rw [Finsupp.add_apply, h, h', add_zero])).trans
      subset_union_right
  · exact (subset_vertexSupport h).trans subset_union_left

theorem vertexSupport_sub_subset (c c' : Finset α →₀ R) :
    vertexSupport (c - c') ⊆ vertexSupport c ∪ vertexSupport c' := by
  refine vertexSupport_subset_iff.2 fun s hs => ?_
  by_cases h : c s = 0
  · exact (subset_vertexSupport fun h' => hs (by rw [Finsupp.sub_apply, h, h', sub_zero])).trans
      subset_union_right
  · exact (subset_vertexSupport h).trans subset_union_left

theorem exists_of_bd_ne_zero {c : Finset α →₀ R} {t : Finset α} (h : bd R c t ≠ 0) :
    ∃ s, c s ≠ 0 ∧ ∃ v ∈ s, s.erase v = t := by
  rw [bd, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h
  obtain ⟨s, hs, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, bdFace_apply] at h1
  obtain ⟨v, hv, h2⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul h1)
  exact ⟨s, Finsupp.mem_support_iff.1 hs, v, hv, (ite_ne_right_iff.1 h2).1⟩

theorem vertexSupport_bd_subset (c : Finset α →₀ R) :
    vertexSupport (bd R c) ⊆ vertexSupport c := by
  refine vertexSupport_subset_iff.2 fun t ht => ?_
  obtain ⟨s, hs, v, -, rfl⟩ := exists_of_bd_ne_zero ht
  exact (erase_subset _ _).trans (subset_vertexSupport hs)

variable (R) in
/-- The complex `S` is **resolution `k`-chordal** over `R` if every `k`-cycle `z` of `S` has a
resolution: it is the boundary of a `(k + 1)`-chain of `S` with the same vertices as `z`. -/
def IsResolutionChordal (k : ℕ) (S : Set (Finset α)) : Prop :=
  ∀ z, supp R S (k + 1) z → bd R z = 0 →
    ∃ c, supp R S (k + 2) c ∧ bd R c = z ∧ vertexSupport c = vertexSupport z

/-- A `k`-cycle is **complete** if the faces with nonzero coefficients are the faces of dimension
`k` of a simplex of dimension `k + 1`. -/
def IsCompleteCycle (k : ℕ) (z : Finset α →₀ R) : Prop :=
  bd R z = 0 ∧ ∃ σ : Finset α, #σ = k + 2 ∧ z.support = σ.powersetCard (k + 1)

variable (R) in
/-- The complex `S` is **decomposition `k`-chordal** over `R` if every `k`-cycle `z` of `S` is a sum
of complete `k`-cycles of `S` whose vertices are vertices of `z`. -/
def IsDecompositionChordal (k : ℕ) (S : Set (Finset α)) : Prop :=
  ∀ z, supp R S (k + 1) z → bd R z = 0 →
    z ∈ AddSubmonoid.closure {w | supp R S (k + 1) w ∧ IsCompleteCycle k w ∧
      vertexSupport w ⊆ vertexSupport z}

variable (R) in
/-- The **relative complex** `(S, T)` is **resolution `k`-chordal** over `R` if every relative
`k`-cycle `z` is the boundary, up to chains of `T`, of a `(k + 1)`-chain with the same vertices. The
chains of the relative complex are those on the faces of `S` that are not faces of `T`. -/
def IsRelativeResolutionChordal (k : ℕ) (S T : Set (Finset α)) : Prop :=
  ∀ z, supp R (S \ T) (k + 1) z → supp R T k (bd R z) →
    ∃ c, supp R (S \ T) (k + 2) c ∧ supp R T (k + 1) (bd R c - z) ∧
      vertexSupport c = vertexSupport z

omit [LinearOrder α] in
variable (α) in
/-- The **`k`-clique complex**: the sets of vertices all of whose subsets of dimension at most `k`
are faces. -/
def cliqueComplex (k : ℕ) (S : Set (Finset α)) : Set (Finset α) :=
  {σ | ∀ t ⊆ σ, #t ≤ k + 1 → t ∈ S}

end Definitions

/-! ### First properties -/

section Basic

variable {R : Type*} [CommRing R] {S T : Set (Finset α)} {k : ℕ}

theorem supp_induced_iff {W : Finset α} {n : ℕ} {c : Finset α →₀ R} :
    supp R (induced S W) n c ↔ supp R S n c ∧ vertexSupport c ⊆ W := by
  rw [supp_iff, supp_iff, vertexSupport_subset_iff]
  exact ⟨fun h => ⟨fun s hs => ⟨(h s hs).1.1, (h s hs).2⟩, fun s hs => (h s hs).1.2⟩,
    fun h s hs => ⟨⟨(h.1 s hs).1, h.2 s hs⟩, (h.1 s hs).2⟩⟩

/-- **Resolution chordality and homology** (Fact 3.1 (4) of arXiv:1503.05620). A complex is
resolution `k`-chordal if and only if the reduced homology of all induced subcomplexes vanishes in
degree `k`. -/
theorem isResolutionChordal_iff :
    IsResolutionChordal R k S ↔ ∀ W : Finset α, HZero R (induced S W) k := by
  constructor
  · intro h W z hz hbz
    rw [supp_induced_iff] at hz
    obtain ⟨c, hc, hcz, hv⟩ := h z hz.1 hbz
    exact ⟨c, supp_induced_iff.2 ⟨hc, hv ▸ hz.2⟩, hcz⟩
  · intro h z hz hbz
    obtain ⟨c, hc, hcz⟩ := h (vertexSupport z) z (supp_induced_iff.2 ⟨hz, Subset.rfl⟩) hbz
    rw [supp_induced_iff] at hc
    exact ⟨c, hc.1, hcz, hc.2.antisymm (hcz ▸ vertexSupport_bd_subset c)⟩

/-- A complex is `k`-Leray if and only if it is resolution `i`-chordal for all `i ≥ k`. -/
theorem isLeray_iff_isResolutionChordal :
    IsLeray R k S ↔ ∀ i, k ≤ i → IsResolutionChordal R i S := by
  simp only [isResolutionChordal_iff, IsLeray]
  exact ⟨fun h i hi W => h W i hi, fun h W i hi => h i hi W⟩

omit [LinearOrder α] in
theorem isLowerSet_cliqueComplex : IsLowerSet (cliqueComplex α k S) :=
  fun _ _ hts hs _ hu hk => hs _ (hu.trans hts) hk

omit [LinearOrder α] in
theorem subset_cliqueComplex (hS : IsLowerSet S) : S ⊆ cliqueComplex α k S :=
  fun _ hs _ ht _ => hS ht hs

omit [LinearOrder α] in
theorem mem_cliqueComplex_iff_of_card_le (hS : IsLowerSet S) {s : Finset α} (hs : #s ≤ k + 1) :
    s ∈ cliqueComplex α k S ↔ s ∈ S :=
  ⟨fun h => h s Subset.rfl hs, fun h => subset_cliqueComplex hS h⟩

omit [LinearOrder α] in
/-- If all missing faces have dimension at most `k`, then the complex is its `i`-clique complex for
`i ≥ k`. -/
theorem cliqueComplex_eq (hS : IsLowerSet S) (hm : MissingFacesLE S (k + 1)) {i : ℕ} (hi : k ≤ i) :
    cliqueComplex α i S = S := by
  refine Set.Subset.antisymm (fun s hs => ?_) (subset_cliqueComplex hS)
  by_contra hsS
  obtain ⟨f, hf, hfS, hfk⟩ := hm s hsS
  exact hfS (hs f hf (by omega))

omit [LinearOrder α] in
theorem supp_cliqueComplex_iff (hS : IsLowerSet S) {z : Finset α →₀ R} :
    supp R (cliqueComplex α k S) (k + 1) z ↔ supp R S (k + 1) z := by
  rw [supp_iff, supp_iff]
  refine forall₂_congr fun s _ => and_congr_left fun h => ?_
  exact mem_cliqueComplex_iff_of_card_le hS h.le

theorem support_smul_bdFace {a : R} (ha : a ≠ 0) (σ : Finset α) {n : ℕ} (hσ : #σ = n + 1) :
    (a • bdFace R σ).support = σ.powersetCard n := by
  ext t
  rw [Finsupp.mem_support_iff, Finsupp.smul_apply, bdFace_apply, mem_powersetCard]
  constructor
  · intro h
    obtain ⟨v, hv, h2⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul h)
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 h2
    exact ⟨erase_subset _ _, by rw [card_erase_of_mem hv, hσ, Nat.add_sub_cancel]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ σ, σ.erase v = t := by
      obtain ⟨v, hv⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset h1]; omega : #(σ \ t) = 1)
      have hvσ := mem_sdiff.1 (hv ▸ mem_singleton_self v)
      refine ⟨v, hvσ.1, ?_⟩
      rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self h1]
    rw [sum_eq_single_of_mem v hv fun w hw hwv => ite_eq_right fun h3 => hwv ?_, ite_eq_left rfl]
    · intro h3
      refine ha ?_
      have h4 := congrArg (· * sgn R σ v) h3
      simpa only [smul_eq_mul, mul_assoc, sgn_sq, mul_one, zero_mul] using h4
    · by_contra h4
      exact notMem_erase w σ (h3 ▸ mem_erase.2 ⟨h4, hw⟩)

/-- If the complex `S` is a cone with apex `v`, then its reduced homology vanishes. -/
theorem acyc_of_insert_mem {v : α} (hv : ∀ s ∈ S, insert v s ∈ S) (n : ℕ) : Acyc R S n := by
  intro z hz hbz
  obtain ⟨c₀, c₁, rfl, h₀, h₁⟩ := exists_add_cone R v z
  have a₀ : Avoids R v c₀ := fun s hs => (h₀ s hs).2
  have a₁ : Avoids R v c₁ := fun s hs => (h₁ s hs).2
  rw [bd_add_cone] at hbz
  obtain ⟨h2, -⟩ := eq_zero_of_add_cone_eq_zero R (Avoids.add R (avoids_bd R a₀) a₁)
    (Avoids.neg R (avoids_bd R a₁)) hbz
  refine ⟨cone R v c₀, (supp_iff R).2 fun s hs => ?_, ?_⟩
  · obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero R hs
    obtain ⟨h3, h4⟩ := (supp_iff R).1 hz t (h₀ t ht).1
    exact ⟨hv t h3, by rw [card_insert_of_notMem hvt, h4]⟩
  · rw [bd_cone_eq, eq_neg_of_add_eq_zero_left h2, map_neg, sub_neg_eq_add]

/-- The reduced homology of a simplex with at least one vertex vanishes. -/
theorem acyc_setOf_subset {W : Finset α} (hW : W.Nonempty) (n : ℕ) : Acyc R {s | s ⊆ W} n := by
  obtain ⟨v, hv⟩ := hW
  exact acyc_of_insert_mem (v := v) (fun s hs => insert_subset hv hs) n

/-- **Resolution and decomposition chordality** (Fact 3.1 (2) of arXiv:1503.05620). A complex is
decomposition `k`-chordal if and only if its `k`-clique complex is resolution `k`-chordal. -/
theorem isDecompositionChordal_iff_cliqueComplex (hS : IsLowerSet S) :
    IsDecompositionChordal R k S ↔ IsResolutionChordal R k (cliqueComplex α k S) := by
  constructor
  · intro h
    rw [isResolutionChordal_iff]
    intro W z hz hbz
    rw [supp_induced_iff, supp_cliqueComplex_iff hS] at hz
    have h1 := h z hz.1 hbz
    have hzW := hz.2
    clear hbz hz
    generalize vertexSupport z = U at h1 hzW
    induction h1 using AddSubmonoid.closure_induction with
    | mem w hw =>
      obtain ⟨hw1, ⟨hbw, σ, hσ, hsupp⟩, hw2⟩ := hw
      have hmem : ∀ t, w t ≠ 0 ↔ t ⊆ σ ∧ #t = k + 1 := fun t => by
        rw [← Finsupp.mem_support_iff, hsupp, mem_powersetCard]
      obtain ⟨y, hy, hyw⟩ := acyc_setOf_subset (R := R) (card_pos.1 (by omega : 0 < #σ)) (k + 1) w
        ((supp_iff R).2 fun t ht => (hmem t).1 ht) hbw
      have hface : ∀ t ⊆ σ, #t ≤ k + 1 → t ∈ S := fun t ht hk => by
        obtain ⟨u, htu, hu, huc⟩ := exists_subsuperset_card_eq ht hk (by omega : k + 1 ≤ #σ)
        exact hS htu ((supp_iff R).1 hw1 u ((hmem u).2 ⟨hu, huc⟩)).1
      have hσW : σ ⊆ W := fun v hv => by
        obtain ⟨u, hvu, hu, huc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hv)
          (by rw [card_singleton]; omega) (by omega : k + 1 ≤ #σ)
        exact hzW (hw2 (subset_vertexSupport ((hmem u).2 ⟨hu, huc⟩) (singleton_subset_iff.1 hvu)))
      have hsub : {s | s ⊆ σ} ⊆ induced (cliqueComplex α k S) W := fun s hs =>
        ⟨fun t ht hk => hface t (ht.trans hs) hk, Subset.trans hs hσW⟩
      exact ⟨y, supp_mono R hsub hy, hyw⟩
    | zero => exact ⟨0, supp_zero R _ _, map_zero _⟩
    | add w w' _ _ ih ih' =>
      obtain ⟨y, hy, hyw⟩ := ih
      obtain ⟨y', hy', hyw'⟩ := ih'
      exact ⟨y + y', supp_add R hy hy', by rw [map_add, hyw, hyw']⟩
  · intro h z hz hbz
    obtain ⟨c, hc, rfl, hv⟩ := h z ((supp_cliqueComplex_iff hS).2 hz) hbz
    rw [← hv]
    conv in bd R c => rw [bd, linearCombination_apply, Finsupp.sum]
    refine AddSubmonoid.sum_mem _ fun σ hσ => AddSubmonoid.subset_closure ?_
    have hσ' := Finsupp.mem_support_iff.1 hσ
    obtain ⟨h1, h2⟩ := (supp_iff R).1 hc σ hσ'
    have h3 := support_smul_bdFace hσ' σ (n := k + 1) h2
    have h4 : ∀ t, (c σ • bdFace R σ) t ≠ 0 → t ⊆ σ ∧ #t = k + 1 := fun t ht => by
      rwa [← Finsupp.mem_support_iff, h3, mem_powersetCard] at ht
    exact ⟨(supp_iff R).2 fun t ht => ⟨h1 t (h4 t ht).1 (h4 t ht).2.le, (h4 t ht).2⟩,
      ⟨by rw [map_smul, bd_bdFace, smul_zero], σ, h2, h3⟩,
      vertexSupport_subset_iff.2 fun t ht => (h4 t ht).1.trans (subset_vertexSupport hσ')⟩

/-- Every resolution `k`-chordal complex is decomposition `k`-chordal (Fact 3.1 (3) of
arXiv:1503.05620). -/
theorem IsResolutionChordal.isDecompositionChordal (hS : IsLowerSet S)
    (h : IsResolutionChordal R k S) : IsDecompositionChordal R k S := by
  rw [isDecompositionChordal_iff_cliqueComplex hS]
  intro z hz hbz
  obtain ⟨c, hc, h1, h2⟩ := h z ((supp_cliqueComplex_iff hS).1 hz) hbz
  exact ⟨c, supp_mono R (subset_cliqueComplex hS) hc, h1, h2⟩

/-- If all missing faces have dimension at most `k`, then the two notions agree in degree `k` and in
higher degrees. -/
theorem isDecompositionChordal_iff_isResolutionChordal (hS : IsLowerSet S)
    (hm : MissingFacesLE S (k + 1)) {i : ℕ} (hi : k ≤ i) :
    IsDecompositionChordal R i S ↔ IsResolutionChordal R i S := by
  rw [isDecompositionChordal_iff_cliqueComplex hS, cliqueComplex_eq hS hm hi]

end Basic

/-! ### Propagation of chordality -/

section Propagation

variable {R : Type*} [CommRing R] {S T : Set (Finset α)} {k : ℕ}

/-- **Covers and homology.** Let the complexes `A v`, `v ∈ s`, be such that for all nonempty
`ρ ⊆ s` the intersection of the `A v`, `v ∈ ρ`, has no reduced homology in degree
`m - #ρ`. Then the union has none in degree `m - 1`. -/
theorem acyc_biUnion {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {A : ι → Set (Finset α)}
    (hA : ∀ v ∈ s, IsLowerSet (A v)) {m : ℕ} (hm : #s ≤ m + 1)
    (h : ∀ ρ ⊆ s, ρ.Nonempty → ∀ n, n + #ρ = m + 1 → Acyc R (⋂ v ∈ ρ, A v) n) :
    Acyc R (⋃ v ∈ s, A v) m := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing A m with
  | singleton a =>
    have h1 := h {a} Subset.rfl (singleton_nonempty a) m (by rw [card_singleton])
    simpa using h1
  | cons a s ha hs ih =>
    rw [card_cons] at hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hs.card_pos; omega⟩
    have hU : (⋃ v ∈ cons a s ha, A v) = A a ∪ ⋃ v ∈ s, A v := by
      ext x
      simp
    have hlow : IsLowerSet (⋃ v ∈ s, A v) := isLowerSet_iUnion₂ fun v hv =>
      hA v (mem_cons_of_mem hv)
    rw [hU]
    refine acyc_union R (fun x hx y hy => hA a (mem_cons_self a s) hy hx)
      (fun x hx y hy => hlow hy hx) ?_ (ih (fun v hv => hA v (mem_cons_of_mem hv)) (by omega)
        fun ρ hρ hne n hn => h ρ (hρ.trans (subset_cons ha)) hne n hn) ?_
    · have h1 := h {a} (singleton_subset_iff.2 (mem_cons_self a s)) (singleton_nonempty a) (m + 1)
        (by rw [card_singleton])
      simpa using h1
    · rw [Set.inter_iUnion₂]
      refine ih (fun v hv => (hA a (mem_cons_self a s)).inter (hA v (mem_cons_of_mem hv)))
        (by omega) fun ρ hρ hne n hn => ?_
      have haρ : a ∉ ρ := fun h => ha (hρ h)
      have h1 := h (cons a ρ haρ) (cons_subset_cons.2 hρ) (cons_nonempty haρ) n
        (by rw [card_cons]; omega)
      convert h1 using 1
      ext x
      obtain ⟨b, hb⟩ := hne
      simp only [Set.mem_iInter, Set.mem_inter_iff, mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨(h b hb).1, fun v hv => (h v hv).2⟩, fun h v hv => ⟨h.1, h.2 v hv⟩⟩

/-- **The propagation of chordality** (Theorem 5.1, (1) implies (3), of arXiv:1503.05620). Let all
missing faces of `S` have dimension at most `k`. If `S` is resolution `i`-chordal for
`k ≤ i ≤ 2k - 1`, then `S` is `k`-Leray. This holds over every commutative ring. -/
theorem isLeray_of_isResolutionChordal (hS : IsLowerSet S) (hm : MissingFacesLE S (k + 1))
    (h : ∀ i, k ≤ i → i < 2 * k → IsResolutionChordal R i S) : IsLeray R k S := by
  rw [isLeray_iff_acyc]
  suffices H : ∀ n, k < n → ∀ W, Acyc R (induced S W) n from fun W n hn => H n hn W
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro hn W
    rcases lt_or_ge n (2 * k + 1) with hlt | hge
    · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
      exact isResolutionChordal_iff.1 (h i (by omega) (by omega)) W
    induction W using Finset.strongInduction with
    | H W ihW =>
      by_cases hW : W ∈ S
      · have h1 : induced S W = {s | s ⊆ W} := by
          ext s
          exact ⟨fun h => h.2, fun h => ⟨hS h hW, h⟩⟩
        rw [h1]
        rcases W.eq_empty_or_nonempty with rfl | hne
        · refine acyc_of_card_ne fun s hs hs' => ?_
          rw [subset_empty.1 hs, card_empty] at hs'
          omega
        · exact acyc_setOf_subset hne n
      obtain ⟨f, hfW, hfS, hfk⟩ := hm W hW
      rcases f.eq_empty_or_nonempty with rfl | hne
      · exact acyc_of_card_ne fun s hs => absurd (hS (empty_subset s) hs.1) hfS
      have h1 : induced S W = ⋃ v ∈ f, induced S (W.erase v) := by
        ext s
        simp only [mem_induced, Set.mem_iUnion, exists_prop, subset_erase]
        constructor
        · rintro ⟨hs, hsW⟩
          obtain ⟨v, hv, hvs⟩ := not_subset.1 fun hfs => hfS (hS hfs hs)
          exact ⟨v, hv, hs, hsW, hvs⟩
        · rintro ⟨v, -, hs, hsW, -⟩
          exact ⟨hs, hsW⟩
      rw [h1]
      refine acyc_biUnion hne (fun v _ => isLowerSet_induced hS _) (by omega)
        fun ρ hρ hρne m hmρ => ?_
      have h2 : ⋂ v ∈ ρ, induced S (W.erase v) = induced S (W \ ρ) := by
        ext s
        simp only [mem_induced, Set.mem_iInter, subset_erase, subset_sdiff]
        obtain ⟨b, hb⟩ := hρne
        exact ⟨fun h => ⟨(h b hb).1, (h b hb).2.1, Finset.disjoint_left.2 fun v hv hvρ =>
          (h v hvρ).2.2 hv⟩, fun h v hv => ⟨h.1, h.2.1, fun hvs =>
            Finset.disjoint_left.1 h.2.2 hvs hv⟩⟩
      rw [h2]
      have hρf := card_le_card hρ
      rcases Nat.lt_or_ge 1 #ρ with h3 | h3
      · exact ihn m (by omega) (by omega) _
      · have := hρne.card_pos
        obtain rfl : m = n := by omega
        exact ihW _ (sdiff_ssubset (hρ.trans hfW) hρne)

/-- **The propagation of chordality** (Theorem 1.2 of arXiv:1503.05620). Let all missing faces of
the complex `S` have dimension at most `k`. If `S` is decomposition `i`-chordal for
`k ≤ i ≤ 2k - 1`, then `S` is decomposition `i`-chordal for all `i ≥ k`, and `S` is `k`-Leray. -/
theorem propagation_of_chordality (hS : IsLowerSet S) (hm : MissingFacesLE S (k + 1))
    (h : ∀ i, k ≤ i → i < 2 * k → IsDecompositionChordal R i S) :
    (∀ i, k ≤ i → IsDecompositionChordal R i S) ∧ IsLeray R k S := by
  have h1 := isLeray_of_isResolutionChordal hS hm fun i hi hi' =>
    (isDecompositionChordal_iff_isResolutionChordal hS hm hi).1 (h i hi hi')
  exact ⟨fun i hi => (isDecompositionChordal_iff_isResolutionChordal hS hm hi).2
    (isLeray_iff_isResolutionChordal.1 h1 i hi), h1⟩

end Propagation

/-! ### The range of degrees is optimal -/

section Tight

variable {R : Type*} [CommRing R] {A B : Finset α} {k : ℕ}

variable (A B) in
/-- The join of the boundaries of the simplices on the disjoint sets `A` and `B`: the subsets of
`A ∪ B` that contain neither `A` nor `B`. -/
def boundaryJoin : Set (Finset α) := {s | s ⊆ A ∪ B ∧ ¬ A ⊆ s ∧ ¬ B ⊆ s}

theorem isLowerSet_boundaryJoin : IsLowerSet (boundaryJoin A B) :=
  fun _ _ hts hs => ⟨Subset.trans hts hs.1, fun h => hs.2.1 (h.trans hts),
    fun h => hs.2.2 (h.trans hts)⟩

theorem missingFacesLE_boundaryJoin (hA : #A = k + 1) (hB : #B = k + 1) :
    MissingFacesLE (boundaryJoin A B) (k + 1) := by
  intro s hs
  by_cases h1 : A ⊆ s
  · exact ⟨A, h1, fun h => h.2.1 Subset.rfl, hA.le⟩
  by_cases h2 : B ⊆ s
  · exact ⟨B, h2, fun h => h.2.2 Subset.rfl, hB.le⟩
  obtain ⟨v, hv, hv'⟩ := not_subset.1 fun h => hs ⟨h, h1, h2⟩
  exact ⟨{v}, singleton_subset_iff.2 hv, fun h => hv' (singleton_subset_iff.1 h.1), by simp⟩

/-- The complex of the subsets of `W` that do not contain `B` has no reduced homology in degree
`n - 1 ≥ 0`, except if `W = B` and `n = #B - 1`. -/
theorem acyc_subset_not_subset {W : Finset α} {n : ℕ} (hn : 0 < n)
    (hWB : W = B → n + 1 < #B ∨ #B ≤ n) : Acyc R {s | s ⊆ W ∧ ¬ B ⊆ s} n := by
  by_cases h : W ⊆ B
  · by_cases hB : B ⊆ W
    · obtain rfl := h.antisymm hB
      rcases hWB rfl with h1 | h1
      · intro z hz hbz
        have hsub : {s | s ⊆ W ∧ ¬ W ⊆ s} ⊆ {s | s ⊆ W} := fun _ hs => hs.1
        obtain ⟨y, hy, hyz⟩ := acyc_setOf_subset (card_pos.1 (by omega : 0 < #W)) n z
          (supp_mono R hsub hz) hbz
        refine ⟨y, (supp_iff R).2 fun s hs => ?_, hyz⟩
        obtain ⟨h2, h3⟩ := (supp_iff R).1 hy s hs
        exact ⟨⟨h2, fun h4 => by have := card_le_card h4; omega⟩, h3⟩
      · refine acyc_of_card_ne fun s hs hs' => hs.2 ?_
        exact (eq_of_subset_of_card_le hs.1 (by omega)).ge
    · -- the condition holds for all subsets of `W`
      rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · refine acyc_of_card_ne fun s hs hs' => ?_
        rw [subset_empty.1 hs.1, card_empty] at hs'
        omega
      · refine acyc_of_insert_mem (v := v) (fun s hs => ?_) n
        have h1 := insert_subset hv hs.1
        exact ⟨h1, fun h' => hB (h'.trans h1)⟩
  · obtain ⟨v, hv, hvB⟩ := not_subset.1 h
    refine acyc_of_insert_mem (v := v) (fun s hs => ?_) n
    refine ⟨insert_subset hv hs.1, fun h' => hs.2 fun x hx => ?_⟩
    exact (mem_insert.1 (h' hx)).resolve_left fun h0 => hvB (h0 ▸ hx)

theorem isResolutionChordal_boundaryJoin (hAB : Disjoint A B) (hA : #A = k + 1) (hB : #B = k + 1)
    {i : ℕ} (hi : k ≤ i) (hi' : i + 1 < 2 * k) : IsResolutionChordal R i (boundaryJoin A B) := by
  rw [isResolutionChordal_iff]
  intro W
  change Acyc R _ (i + 1)
  have h1 : induced (boundaryJoin A B) W =
      {s | s ⊆ W ∩ (A ∪ B) ∧ ¬ A ⊆ s ∧ ¬ B ⊆ s} := by
    ext s
    simp only [mem_induced, boundaryJoin, Set.mem_ofPred_eq, subset_inter_iff]
    tauto
  rw [h1]
  by_cases hAW : A ⊆ W ∩ (A ∪ B)
  swap
  · have h2 : {s | s ⊆ W ∩ (A ∪ B) ∧ ¬ A ⊆ s ∧ ¬ B ⊆ s} = {s | s ⊆ W ∩ (A ∪ B) ∧ ¬ B ⊆ s} := by
      ext s
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h' => hAW (h'.trans h.1), h.2⟩⟩
    rw [h2]
    exact acyc_subset_not_subset (by omega) fun _ => .inr (by omega)
  by_cases hBW : B ⊆ W ∩ (A ∪ B)
  swap
  · have h2 : {s | s ⊆ W ∩ (A ∪ B) ∧ ¬ A ⊆ s ∧ ¬ B ⊆ s} = {s | s ⊆ W ∩ (A ∪ B) ∧ ¬ A ⊆ s} := by
      ext s
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h' => hBW (h'.trans h.1)⟩⟩
    rw [h2]
    exact acyc_subset_not_subset (by omega) fun _ => .inr (by omega)
  have hAne : A.Nonempty := card_pos.1 (by omega)
  rw [inter_subset_right.antisymm (union_subset hAW hBW)]
  -- the complex is covered by the joins of the facets of the boundary of `A` with that of `B`
  have h2 : {s | s ⊆ A ∪ B ∧ ¬ A ⊆ s ∧ ¬ B ⊆ s} =
      ⋃ v ∈ A, {s | s ⊆ (A ∪ B).erase v ∧ ¬ B ⊆ s} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, subset_erase]
    constructor
    · rintro ⟨h3, h4, h5⟩
      obtain ⟨v, hv, hvs⟩ := not_subset.1 h4
      exact ⟨v, hv, ⟨h3, hvs⟩, h5⟩
    · rintro ⟨v, hv, ⟨h3, hvs⟩, h5⟩
      exact ⟨h3, fun h => hvs (h hv), h5⟩
  have hlow : ∀ v ∈ A, IsLowerSet {s | s ⊆ (A ∪ B).erase v ∧ ¬ B ⊆ s} := fun v _ s t hts hs =>
    ⟨Subset.trans hts hs.1, fun h => hs.2 (h.trans hts)⟩
  rw [h2]
  refine acyc_biUnion hAne hlow (by omega) fun ρ hρ hne n hn => ?_
  have h3 : ⋂ v ∈ ρ, {s | s ⊆ (A ∪ B).erase v ∧ ¬ B ⊆ s} =
      {s | s ⊆ (A ∪ B) \ ρ ∧ ¬ B ⊆ s} := by
    ext s
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, subset_erase, subset_sdiff]
    obtain ⟨b, hb⟩ := hne
    exact ⟨fun h => ⟨⟨(h b hb).1.1, Finset.disjoint_left.2 fun v hv hvρ => (h v hvρ).1.2 hv⟩,
      (h b hb).2⟩, fun h v hv => ⟨⟨h.1.1, fun hvs => Finset.disjoint_left.1 h.1.2 hvs hv⟩, h.2⟩⟩
  rw [h3]
  have hρA := card_le_card hρ
  refine acyc_subset_not_subset (by omega) fun h4 => .inl ?_
  have h5 : A ⊆ ρ := fun v hv => by
    by_contra hvρ
    exact Finset.disjoint_left.1 hAB hv
      (h4 ▸ mem_sdiff.2 ⟨mem_union_left _ hv, hvρ⟩)
  have := card_le_card h5
  omega

/-- The boundary of a simplex with `k + 1` vertices has reduced homology in degree `k - 1`. -/
theorem not_acyc_boundary [Nontrivial R] (hA : #A = k + 1) :
    ¬ Acyc R {s | s ⊆ A ∧ ¬ A ⊆ s} k := by
  intro h
  have hz : supp R {s | s ⊆ A ∧ ¬ A ⊆ s} k (bdFace R A) := by
    refine (supp_iff R).2 fun t ht => ?_
    rw [bdFace_apply] at ht
    obtain ⟨v, hv, h1⟩ := exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 h1
    exact ⟨⟨erase_subset _ _, fun h => notMem_erase v A (h hv)⟩, by
      rw [card_erase_of_mem hv, hA, Nat.add_sub_cancel]⟩
  obtain ⟨y, hy, hyz⟩ := h (bdFace R A) hz (bd_bdFace R A)
  have h0 : y = 0 := by
    ext s
    by_contra hs
    obtain ⟨h1, h2⟩ := (supp_iff R).1 hy s hs
    exact h1.2 (eq_of_subset_of_card_le h1.1 (by omega)).ge
  rw [h0, map_zero] at hyz
  exact bdFace_ne_zero (card_pos.1 (by omega)) hyz.symm

theorem not_isLeray_boundaryJoin {K : Type*} [Field K] (hAB : Disjoint A B)
    (hlt : ∀ a ∈ A, ∀ b ∉ A, a < b) (hA : #A = k + 1) (hB : #B = k + 1) (hk : 0 < k) :
    ¬ IsLeray K k (boundaryJoin A B) := by
  intro h
  have h1 := h.acyc (A ∪ B) (n := k + k) (by omega)
  have h2 : induced (boundaryJoin A B) (A ∪ B) =
      blockJoin {s | s ⊆ A ∧ ¬ A ⊆ s} {s | s ⊆ B ∧ ¬ B ⊆ s} := by
    ext s
    constructor
    · rintro ⟨⟨h3, h4, h5⟩, -⟩
      exact ⟨s ∩ A, ⟨inter_subset_right, fun h => h4 (h.trans inter_subset_left)⟩, s ∩ B,
        ⟨inter_subset_right, fun h => h5 (h.trans inter_subset_left)⟩, by
          rw [← inter_union_distrib_left, inter_eq_left.2 h3]⟩
    · rintro ⟨u, ⟨hu, hu'⟩, w, ⟨hw, hw'⟩, rfl⟩
      have h3 := union_subset_union hu hw
      refine ⟨⟨h3, fun h => hu' fun v hv => ?_, fun h => hw' fun v hv => ?_⟩, h3⟩
      · exact (mem_union.1 (h hv)).resolve_right fun h' => Finset.disjoint_left.1 hAB hv (hw h')
      · exact (mem_union.1 (h hv)).resolve_left fun h' => Finset.disjoint_left.1 hAB (hu h') hv
  rw [h2] at h1
  have hsA : ∀ s ∈ {s | s ⊆ A ∧ ¬ A ⊆ s}, (s : Set α) ⊆ A := fun s hs => coe_subset.2 hs.1
  have hsB : ∀ t ∈ {s | s ⊆ B ∧ ¬ B ⊆ s}, (t : Set α) ⊆ (A : Set α)ᶜ := fun t ht v hv hvA =>
    Finset.disjoint_left.1 hAB hvA (ht.1 hv)
  rcases acyc_or_acyc_of_acyc_blockJoin hlt hsA hsB h1 with h3 | h3
  · exact not_acyc_boundary hA h3
  · exact not_acyc_boundary hB h3

/-- **The range of degrees in the propagation theorem is optimal** (Proposition 5.3 of
arXiv:1503.05620). For `k ≥ 2` the join of the boundaries of two simplices of dimension `k` is
resolution `i`-chordal for `k ≤ i ≤ 2k - 2`, and its missing faces have dimension at most `k`, but
it is not `k`-Leray. The vertices are the elements of `Fin (2k + 2)`. For `k = 1` the range of
degrees is empty, and the complex is a cycle of length four. -/
theorem exists_isResolutionChordal_not_isLeray (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Set (Finset (Fin (2 * k + 2))), IsLowerSet S ∧ (∀ v, {v} ∈ S) ∧
      MissingFacesLE S (k + 1) ∧ ∀ (K : Type) [Field K],
        (∀ i, k ≤ i → i ≤ 2 * k - 2 → IsResolutionChordal K i S) ∧ ¬ IsLeray K k S := by
  let A : Finset (Fin (2 * k + 2)) := {x | (x : ℕ) < k + 1}
  let B : Finset (Fin (2 * k + 2)) := {x | ¬ (x : ℕ) < k + 1}
  have hAB : Disjoint A B := disjoint_filter_filter_not _ _ _
  have hA : #A = k + 1 := by
    rw [Fin.card_filter_val_lt]
    omega
  have hB : #B = k + 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 2))))
      (fun x => (x : ℕ) < k + 1)
    rw [card_univ, Fintype.card_fin] at this
    change #A + #B = _ at this
    omega
  refine ⟨boundaryJoin A B, isLowerSet_boundaryJoin, fun v => ⟨?_, fun h => ?_, fun h => ?_⟩,
    missingFacesLE_boundaryJoin hA hB, fun K _ => ⟨fun i hi hi' => ?_, ?_⟩⟩
  · rw [singleton_subset_iff, mem_union, mem_filter, mem_filter]
    by_cases h : (v : ℕ) < k + 1
    · exact .inl ⟨mem_univ v, h⟩
    · exact .inr ⟨mem_univ v, h⟩
  · have := card_le_card h
    rw [card_singleton] at this
    omega
  · have := card_le_card h
    rw [card_singleton] at this
    omega
  · exact isResolutionChordal_boundaryJoin hAB hA hB hi (by omega)
  · refine not_isLeray_boundaryJoin hAB (fun a ha b hb => ?_) hA hB hk
    rw [mem_filter] at ha hb
    rw [Fin.lt_def]
    have := ha.2
    have : ¬ (b : ℕ) < k + 1 := fun h => hb ⟨mem_univ _, h⟩
    omega

end Tight

/-! ### Unions, links and joins -/

section Operations

variable {R : Type*} [CommRing R] {S T : Set (Finset α)} {k : ℕ}

/-- **The gluing lemma** (Lemma 4.6 (i) of arXiv:1503.05620). If `S` and `T` are resolution
`(k + 1)`-chordal and `S ∩ T` is resolution `k`-chordal, then `S ∪ T` is resolution
`(k + 1)`-chordal. -/
theorem IsResolutionChordal.union (hS : IsLowerSet S) (hT : IsLowerSet T)
    (h1 : IsResolutionChordal R (k + 1) S) (h2 : IsResolutionChordal R (k + 1) T)
    (h3 : IsResolutionChordal R k (S ∩ T)) : IsResolutionChordal R (k + 1) (S ∪ T) := by
  rw [isResolutionChordal_iff] at h1 h2 h3 ⊢
  intro W
  rw [induced_union]
  refine acyc_union R (fun s hs t ht => isLowerSet_induced hS W ht hs)
    (fun s hs t ht => isLowerSet_induced hT W ht hs) (h1 W) (h2 W) ?_
  rw [← induced_inter]
  exact h3 W

/-- The restriction of a chain of `S ∪ T` to the faces of `S`. -/
theorem exists_add_of_supp_union {n : ℕ} {z : Finset α →₀ R} (hz : supp R (S ∪ T) n z) :
    ∃ a b, z = a + b ∧ supp R S n a ∧ supp R (T \ (T ∩ S)) n b ∧
      vertexSupport a ⊆ vertexSupport z ∧ vertexSupport b ⊆ vertexSupport z := by
  classical
  rw [supp_iff] at hz
  have ha : ∀ s, z.filter (· ∈ S) s ≠ 0 → s ∈ S ∧ z s ≠ 0 := fun s hs => by
    rw [Finsupp.filter_apply] at hs
    exact ite_ne_right_iff.1 hs
  have hb : ∀ s, z.filter (· ∉ S) s ≠ 0 → s ∉ S ∧ z s ≠ 0 := fun s hs => by
    rw [Finsupp.filter_apply] at hs
    exact ite_ne_right_iff.1 hs
  exact ⟨z.filter (· ∈ S), z.filter (· ∉ S), (Finsupp.filter_add_filter_not z _).symm,
    (supp_iff R).2 fun s hs => ⟨(ha s hs).1, (hz s (ha s hs).2).2⟩,
    (supp_iff R).2 fun s hs => ⟨⟨(hz s (hb s hs).2).1.resolve_left (hb s hs).1,
      fun h => (hb s hs).1 h.2⟩, (hz s (hb s hs).2).2⟩,
    vertexSupport_subset_iff.2 fun s hs => subset_vertexSupport (ha s hs).2,
    vertexSupport_subset_iff.2 fun s hs => subset_vertexSupport (hb s hs).2⟩

/-- **The gluing lemma, relative form** (Lemma 4.6 (ii) of arXiv:1503.05620). If `S` and the
relative complex `(T, T ∩ S)` are resolution `k`-chordal, then so is `S ∪ T`. -/
theorem IsResolutionChordal.union_of_relative (hS : IsLowerSet S) (hT : IsLowerSet T)
    (h1 : IsResolutionChordal R k S) (h2 : IsRelativeResolutionChordal R k T (T ∩ S)) :
    IsResolutionChordal R k (S ∪ T) := by
  intro z hz hbz
  obtain ⟨a, b, rfl, ha, hb, haz, hbz'⟩ := exists_add_of_supp_union hz
  have hab : bd R b = -bd R a := by
    rw [map_add] at hbz
    exact eq_neg_of_add_eq_zero_right hbz
  have hbT : supp R (T ∩ S) k (bd R b) := by
    have h3 := (supp_iff R).1 (supp_bd R (fun s hs t ht => hT ht hs)
      (supp_mono R Set.sdiff_subset hb))
    have h4 := (supp_iff R).1 (supp_neg R (supp_bd R (fun s hs t ht => hS ht hs) ha))
    rw [← hab] at h4
    exact (supp_iff R).2 fun s hs => ⟨⟨(h3 s hs).1, (h4 s hs).1⟩, (h3 s hs).2⟩
  obtain ⟨c, hc, he, hcv⟩ := h2 b hb hbT
  obtain ⟨c', hc', h5, h6⟩ := h1 (a - (bd R c - b))
    (supp_sub R ha (supp_mono R Set.inter_subset_right he)) (by
      rw [map_sub, map_sub, bd_bd, hab]
      abel)
  have h7 : vertexSupport (a - (bd R c - b)) ⊆ vertexSupport (a + b) := by
    refine (vertexSupport_sub_subset _ _).trans (union_subset haz
      ((vertexSupport_sub_subset _ _).trans (union_subset ?_ hbz')))
    exact (vertexSupport_bd_subset c).trans (hcv ▸ hbz')
  have h8 : bd R (c' + c) = a + b := by
    rw [map_add, h5]
    abel
  refine ⟨c' + c, supp_add R (supp_mono R Set.subset_union_left hc')
    (supp_mono R (Set.sdiff_subset.trans Set.subset_union_right) hc), h8, Subset.antisymm ?_
      (h8 ▸ vertexSupport_bd_subset _)⟩
  exact (vertexSupport_add_subset _ _).trans (union_subset (h6 ▸ h7) (hcv ▸ hbz'))

/-- **The gluing lemma, third part** (Lemma 4.6 (iii) of arXiv:1503.05620). If `S ∪ T` and `S ∩ T`
are resolution `k`-chordal, then so is `T`. The chordality of `S` is not needed. -/
theorem IsResolutionChordal.of_union (hS : IsLowerSet S) (hT : IsLowerSet T)
    (h1 : IsResolutionChordal R k (S ∪ T)) (h2 : IsResolutionChordal R k (S ∩ T)) :
    IsResolutionChordal R k T := by
  intro z hz hbz
  obtain ⟨c, hc, hcz, hcv⟩ := h1 z (supp_mono R Set.subset_union_right hz) hbz
  obtain ⟨a, b, rfl, ha, hb, hac, hbc⟩ := exists_add_of_supp_union hc
  have hb' := supp_mono R Set.sdiff_subset hb
  rw [map_add] at hcz
  have h3 : supp R (S ∩ T) (k + 1) (bd R a) := by
    have h4 := (supp_iff R).1 (supp_bd R (fun s hs t ht => hS ht hs) ha)
    have h5 := (supp_iff R).1 (supp_sub R hz (supp_bd R (fun s hs t ht => hT ht hs) hb'))
    rw [← hcz, add_sub_cancel_right] at h5
    exact (supp_iff R).2 fun s hs => ⟨⟨(h4 s hs).1, (h5 s hs).1⟩, (h4 s hs).2⟩
  obtain ⟨d, hd, hda, hdv⟩ := h2 _ h3 (bd_bd R a)
  have h6 : bd R (d + b) = z := by rw [map_add, hda, hcz]
  refine ⟨d + b, supp_add R (supp_mono R Set.inter_subset_right hd) hb', h6, Subset.antisymm ?_
    (h6 ▸ vertexSupport_bd_subset _)⟩
  rw [hcv] at hac hbc
  refine (vertexSupport_add_subset _ _).trans (union_subset ?_ hbc)
  exact hdv ▸ (vertexSupport_bd_subset a).trans hac

theorem IsResolutionChordal.vertexLink (hS : IsLowerSet S)
    (h1 : IsResolutionChordal R (k + 1) S) (h2 : IsResolutionChordal R k S) (v : α) :
    IsResolutionChordal R k (vertexLink S v) := by
  rw [isResolutionChordal_iff] at h1 h2 ⊢
  intro W
  change Acyc R _ (k + 1)
  rw [← vertexLink_induced_insert]
  refine acyc_vertexLink (isLowerSet_induced hS _) (h1 _) ?_
  rw [vertexDeletion_induced]
  exact h2 _

/-- **The links lemma** (Lemma 4.3 of arXiv:1503.05620). Let `σ` be a set of vertices. If `S` is
resolution `i`-chordal for `k ≤ i ≤ k + #σ`, then the link of `σ` is resolution `k`-chordal. -/
theorem IsResolutionChordal.link (hS : IsLowerSet S) (σ : Finset α)
    (h : ∀ i, k ≤ i → i ≤ k + #σ → IsResolutionChordal R i S) :
    IsResolutionChordal R k (link S σ) := by
  induction σ using Finset.induction_on generalizing k with
  | empty =>
    rw [link_empty]
    exact h k le_rfl (Nat.le_add_right _ _)
  | insert v σ hv ih =>
    rw [card_insert_of_notMem hv] at h
    rw [link_insert hv]
    exact IsResolutionChordal.vertexLink (isLowerSet_link hS σ)
      (ih fun i hi hi' => h i (by omega) (by omega)) (ih fun i hi hi' => h i hi (by omega)) v

/-- **The join lemma** (Lemma 4.5 of arXiv:1503.05620). Let `X` be a complex with vertices in `A`,
where the elements of `A` come first, and let `c ≠ 0` be a `d`-cycle with vertices in the complement
of `A`. If the join of `X` with the complex generated by the faces of `c` is resolution
`(k + d + 1)`-chordal over the field `K`, then `X` is resolution `k`-chordal. -/
theorem isResolutionChordal_of_blockJoin {K : Type*} [Field K] {X : Set (Finset α)} {A : Set α}
    (hA : ∀ a ∈ A, ∀ b ∉ A, a < b) (hXA : ∀ s ∈ X, (s : Set α) ⊆ A) {d : ℕ} {c : Finset α →₀ K}
    (hc : supp K {t | (t : Set α) ⊆ Aᶜ} (d + 1) c) (hbc : bd K c = 0) (hc0 : c ≠ 0)
    (h : IsResolutionChordal K (k + d + 1) (blockJoin X {t | ∃ s, c s ≠ 0 ∧ t ⊆ s})) :
    IsResolutionChordal K k X := by
  rw [isResolutionChordal_iff] at h ⊢
  intro W
  have hcA := (supp_iff K).1 hc
  have hV : ∀ v ∈ vertexSupport c, v ∉ A := fun v hv => by
    obtain ⟨s, hs, hvs⟩ := mem_biUnion.1 hv
    exact (hcA s (Finsupp.mem_support_iff.1 hs)).1 hvs
  have h1 := h (W ∪ vertexSupport c)
  have h2 : induced X (W ∪ vertexSupport c) = induced X W := by
    ext s
    refine and_congr_right fun hs => ⟨fun h v hv => ?_, fun h => h.trans subset_union_left⟩
    exact (mem_union.1 (h hv)).resolve_right fun h' => hV v h' (hXA s hs hv)
  have h3 : induced {t | ∃ s, c s ≠ 0 ∧ t ⊆ s} (W ∪ vertexSupport c) =
      {t | ∃ s, c s ≠ 0 ∧ t ⊆ s} := by
    ext t
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨s, hs, hts⟩ := h
    exact hts.trans ((subset_vertexSupport hs).trans subset_union_right)
  rw [induced_blockJoin, h2, h3] at h1
  have h4 : ∀ t ∈ {t | ∃ s, c s ≠ 0 ∧ t ⊆ s}, (t : Set α) ⊆ Aᶜ := by
    rintro t ⟨s, hs, hts⟩
    exact (coe_subset.2 hts).trans (hcA s hs).1
  have h5 : Acyc K (blockJoin (induced X W) {t | ∃ s, c s ≠ 0 ∧ t ⊆ s}) (k + 1 + (d + 1)) := by
    rw [show k + 1 + (d + 1) = k + d + 1 + 1 by omega]
    exact h1
  have hX' : ∀ s ∈ induced X W, (s : Set α) ⊆ A := fun s hs => hXA s hs.1
  refine (acyc_or_acyc_of_acyc_blockJoin hA hX' h4 h5).resolve_right
    fun h6 => hc0 ?_
  obtain ⟨y, hy, hyc⟩ := h6 c ((supp_iff K).2 fun s hs => ⟨⟨s, hs, Subset.rfl⟩, (hcA s hs).2⟩) hbc
  have h7 : y = 0 := by
    ext t
    by_contra ht
    obtain ⟨⟨s, hs, hts⟩, h8⟩ := (supp_iff K).1 hy t ht
    have h9 := card_le_card hts
    have h10 := (hcA s hs).2
    omega
  rw [← hyc, h7, map_zero]

end Operations

end TopComb.Leray
