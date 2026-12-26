module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TopComb.CohenMacaulay.Homology
public import TopComb.LocalHomology.LinkIso
public import TopComb.Simplicial.VertexComponents

/-!
# Vanishing of the homology and of the local homology of a polyhedron

Let `K` be a simplicial complex on a finite set of vertices, and let `R` be a commutative ring.

* `TopComb.LocalHomology.isZero_reducedHomology_iff`: the reduced singular homology of `|K|` with
  coefficients in `R` vanishes in degree `k ≥ 0` if and only if the reduced simplicial homology of
  `K` vanishes in degree `k`. In degree zero this is a statement about paths.
* `TopComb.LocalHomology.isZero_iff_acyc_link`: let `x` be a point of `|K|` with the carrier `σ`.
  The local homology of `|K|` at `x` vanishes in degree `i ≥ |σ| - 1` if and only if the reduced
  simplicial homology of the link of `σ` vanishes in degree `i - |σ|`. The case `i = |σ| - 1` is
  included.
* `TopComb.LocalHomology.isZero_of_card_le`: the local homology vanishes above the dimension.
-/

public section

open CategoryTheory Limits TauCeti PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopologicalSpace

namespace TopComb.LocalHomology

variable (R : Type) [CommRing R] {ι : Type}

theorem isZero_of_subsingleton [Subsingleton R] (M : ModuleCat.{0} R) : IsZero M :=
  ModuleCat.isZero_iff_subsingleton.mpr (Module.subsingleton R M)

/-- The vertices of a complex whose edge paths join any two vertices lie in one path component. -/
theorem pathConnectedSpace_realization {V : Type*} [Finite V] (K : AbstractSimplicialComplex V)
    [Nonempty V] (h : ∀ v w : V, Relation.ReflTransGen (fun a b => ∃ s ∈ K, a ∈ s ∧ b ∈ s) v w) :
    PathConnectedSpace K.Realization := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have key (w : V) : Joined (K.vertex v) (K.vertex w) := by
    induction h v w with
    | refl => exact Joined.refl _
    | tail _ hs ih =>
      obtain ⟨s, hs, ha, hb⟩ := hs
      exact ih.trans (VertexComponents.joined_edge K ((K.isRelLowerSet_faces hs).2
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
        (Finset.insert_nonempty _ _)))
  have key' (x : K.Realization) : Joined (K.vertex v) x :=
    (key _).trans (VertexComponents.joined_vertex K (VertexComponents.mem_star K x)).symm
  exact ⟨⟨K.vertex v⟩, fun x y => (key' x).symm.trans (key' y)⟩

variable [Finite ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)

/-- **Comparison of singular and simplicial homology.** The reduced singular homology of the
polyhedron of a finite complex vanishes in degree `k` if and only if the reduced simplicial homology
of the complex vanishes in degree `k`. -/
theorem isZero_reducedHomology_iff (k : ℕ) :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of R R) k).obj (TopCat.of (Nerve.Poly K))) ↔
      Acyc R (augFaces K) (k + 1) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact iff_of_true (isZero_of_subsingleton R _) fun z _ _ =>
      ⟨0, Submodule.zero_mem _, Finsupp.ext fun _ => Subsingleton.elim _ _⟩
  have e : (PreCx.toCx K).Realization ≃ₜ Nerve.Poly K :=
    PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
  have hacyc (j : ℕ) : Acyc R (augFaces K) j ↔ Acyc R (cxFaces (PreCx.toCx K)) j :=
    acyc_iff_of_image R (f := Subtype.val) Subtype.val_injective fun t => by
      rw [mem_augFaces]
      constructor
      · rintro (rfl | ht)
        · exact ⟨∅, .inl rfl, rfl⟩
        · classical
          have h (v : ι) (hv : v ∈ t) : {v} ∈ K := singleton_mem_of_mem ht hv
          have h' : (t.subtype fun v => {v} ∈ K).map (Function.Embedding.subtype _) = t := by
            rw [Finset.subtype_map, Finset.filter_true_of_mem h]
          refine ⟨t.subtype _, .inr ((PreCx.mem_toCx K).mpr (h'.symm ▸ ht)), ?_⟩
          rwa [Finset.map_eq_image] at h'
      · rintro ⟨s, rfl | hs, rfl⟩
        · exact .inl rfl
        · exact .inr (by
            have := (PreCx.mem_toCx K).mp hs
            rwa [Finset.map_eq_image] at this)
  cases k with
  | succ k =>
    rw [hacyc, ← hZero_iff_acyc, ← isZero_singularHomology_iff_hZero]
    have h := (e.toHomotopyEquiv.reducedSingularHomologyIso (ModuleCat.of R R)
      (k + 1)).isZero_iff.symm
    rw [reducedSingularHomologyFunctor_succ] at h ⊢
    exact h
  | zero =>
    rcases isEmpty_or_nonempty (Nerve.Poly K) with hE | hE
    · refine iff_of_true (isZero_reducedSingularHomologyFunctor_of_isEmpty _ _ _) fun z hz _ => ?_
      have : z = 0 := by
        refine Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun s hs => ?_)
        obtain ⟨hs, hc⟩ := (supp_iff R).mp hz s (Finsupp.mem_support_iff.mp hs)
        rcases hs with rfl | hs
        · simp at hc
        · have := Fintype.ofFinite ι
          exact hE.elim (exists_support_eq hs).choose
      exact ⟨0, Submodule.zero_mem _, by rw [this, map_zero]⟩
    · obtain ⟨x⟩ := id hE
      constructor
      · intro h
        have : PathConnectedSpace (Nerve.Poly K) :=
          pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero
            (X := TopCat.of (Nerve.Poly K)) h
        exact isAcyclicBelow_iff.mp (isAcyclicBelow_of_isConnBelow
          ((TopologicalSpace.isConnBelow_one_iff _).mpr ⟨hE, this⟩)) 1 one_lt_two
      · intro h
        obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces x.2).1
        have h2 : IsAcyclicBelow R K 2 := isAcyclicBelow_iff.mpr fun j hj => by
          interval_cases j
          · exact isAcyclicBelow_iff.mp (isAcyclicBelow_one_of_mem x.2) 0 one_pos
          · exact h
        have hvK := singleton_mem_of_mem x.2 hv
        have : Nonempty {a : ι // ({a} : Finset ι) ∈ K} := ⟨⟨v, hvK⟩⟩
        have : PathConnectedSpace (PreCx.toCx K).Realization := by
          refine pathConnectedSpace_realization _ fun a b => ?_
          have key (c : ι) (hc : Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) a.1 c) :
              ∀ hcK : {c} ∈ K, Relation.ReflTransGen
                (fun a b => ∃ s ∈ PreCx.toCx K, a ∈ s ∧ b ∈ s) a ⟨c, hcK⟩ := by
            induction hc with
            | refl => exact fun _ => .refl
            | @tail c d _ hcd ih =>
              intro hd
              have hc := singleton_mem_of_mem hcd (Finset.mem_insert_self c _)
              refine (ih hc).tail ⟨{⟨c, hc⟩, ⟨d, hd⟩}, (PreCx.mem_toCx K).mpr ?_, by simp, by simp⟩
              simpa [Finset.map_insert] using hcd
          exact key b.1 (h2.reflTransGen a.2 b.2) b.2
        have : PathConnectedSpace (TopCat.of (Nerve.Poly K)) :=
          e.surjective.pathConnectedSpace e.continuous
        exact isZero_reducedSingularHomologyFunctor_zero _ _

variable {K}

omit [Finite ι] in
/-- There are no cycles in degrees without faces. -/
theorem acyc_of_card_lt {j : ℕ} (hj : 0 < j) (h : ∀ τ ∈ K, τ.card < j) :
    Acyc R (augFaces K) j := by
  intro z hz _
  have : z = 0 := by
    refine Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun s hs => ?_)
    obtain ⟨rfl | hs, hc⟩ := (supp_iff R).mp hz s (Finsupp.mem_support_iff.mp hs)
    · simp only [Finset.card_empty] at hc
      omega
    · exact (h s hs).ne hc
  exact ⟨0, Submodule.zero_mem _, by rw [this, map_zero]⟩

omit [Finite ι] in
theorem acyc_zero_iff [Nontrivial R] : Acyc R (augFaces K) 0 ↔ K ≠ ⊥ := by
  constructor
  · rintro h rfl
    have h1 : IsAcyclicBelow R (⊥ : PreAbstractSimplicialComplex ι) 1 :=
      isAcyclicBelow_iff.mpr fun j hj => by
        rw [Nat.lt_one_iff] at hj
        exact hj ▸ h
    exact h1.exists_mem.elim fun _ h => h
  · intro h
    obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ K := by
      by_contra! H
      exact h (SetLike.ext fun s => iff_of_false (H s) fun h => h)
    exact isAcyclicBelow_iff.mp (isAcyclicBelow_one_of_mem hσ) 0 one_pos

/-- **Vanishing of the local homology.** Let `σ` be the carrier of the point `x` of `|K|`. The group
`H_i(|K|, |K| ∖ {x}; R)` vanishes, for `i + 1 = |σ| + j`, if and only if
`H̃_{j-1}(link K σ; R) = 0`. -/
theorem isZero_iff_acyc_link (x : Nerve.Poly K) {i j : ℕ} (hij : i + 1 = x.1.1.support.card + j) :
    IsZero (localHomology (ModuleCat.of R R) {x} i) ↔
      Acyc R (augFaces (link K x.1.1.support)) j := by
  have := Fintype.ofFinite ι
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact iff_of_true (isZero_of_subsingleton R _) fun z _ _ =>
      ⟨0, Submodule.zero_mem _, Finsupp.ext fun _ => Subsingleton.elim _ _⟩
  cases j with
  | zero =>
    rw [acyc_zero_iff]
    refine ⟨fun h h' => ?_, fun h => isZero_of_link_ne_bot _ x h hij⟩
    obtain ⟨e⟩ := nonempty_iso_of_link_eq_bot (ModuleCat.of R R) x h' hij
    exact not_subsingleton R (ModuleCat.subsingleton_of_isZero (h.of_iso e.symm))
  | succ j =>
    obtain rfl : i = j + x.1.1.support.card := by omega
    obtain ⟨e⟩ := nonempty_iso_link (ModuleCat.of R R) x j
    rw [e.isZero_iff, isZero_reducedHomology_iff]

/-- The local homology vanishes above the dimension of the complex. -/
theorem isZero_of_card_le (x : Nerve.Poly K) {i : ℕ} (h : ∀ τ ∈ K, τ.card ≤ i) :
    IsZero (localHomology (ModuleCat.of R R) {x} i) := by
  have hx := h _ x.2
  rw [isZero_iff_acyc_link R x (j := i + 1 - x.1.1.support.card) (by omega)]
  refine acyc_of_card_lt R (by omega) fun τ hτ => ?_
  obtain ⟨-, hd, hτ⟩ := mem_link.mp hτ
  have := h _ hτ
  rw [Finset.card_union_of_disjoint hd] at this
  omega

end TopComb.LocalHomology
