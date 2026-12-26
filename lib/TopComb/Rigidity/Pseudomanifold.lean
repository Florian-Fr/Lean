module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TopComb.Combinatorics.Pseudomanifold.Normal
public import TopComb.Combinatorics.Pseudomanifold.Sphere
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.Rigidity.Fogelsanger

/-!
# The rigidity of the graphs of pseudomanifolds and spheres

Let `K` be a finite simplicial complex of dimension `n`.

* `TopComb.Rigidity.isMinimalCycle_facets`: the facets of a strongly connected closed
  `n`-pseudomanifold, `n ≥ 1`, form a minimal cycle modulo two.
* `TopComb.Rigidity.genericallyRigid_oneSkeleton`: **the graph of a strongly connected closed
  `n`-pseudomanifold is generically `(n + 1)`-rigid if `n ≥ 2`** (A. Fogelsanger).
* `TopComb.Rigidity.isPseudomanifold_of_isNormalPseudomanifold`: normal pseudomanifolds, which are
  connected and have connected links of the faces of codimension at least two, are strongly
  connected.
* `TopComb.Rigidity.isNormalPseudomanifold_of_homeomorph_sphere`: triangulations of spheres of
  dimension at least one are normal pseudomanifolds; they need not be combinatorial.
* `TopComb.Rigidity.genericallyRigid_of_homeomorph_sphere`: **the graph of a triangulation of the
  sphere `S^n` is generically `(n + 1)`-rigid for `n ≥ 2`**. For `n = 2` this is H. Gluck's theorem
  `TopComb.Rigidity.genericallyRigid_three_of_homeomorph_sphere`: the graphs of triangulated
  2-spheres are generically 3-rigid.

## References

* H. Gluck, *Almost all simply connected closed surfaces are rigid*, in: Geometric Topology, Lecture
  Notes in Math. 438 (1975), 225–239.
* A. Fogelsanger, *The generic rigidity of minimal cycles*, Ph.D. thesis, Cornell University, 1988.
* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold Metric

namespace TopComb.Rigidity

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-! ### The facets as a minimal cycle -/

/-- The set of vertices of a simplicial complex. -/
def vertices (K : PreAbstractSimplicialComplex ι) : Set ι := {v | ({v} : Finset ι) ∈ K}

omit [DecidableEq ι] in
theorem mem_vertices {v : ι} : v ∈ vertices K ↔ ({v} : Finset ι) ∈ K := Iff.rfl

omit [DecidableEq ι] in
theorem finite_vertices (hK : K.faces.Finite) : (vertices K).Finite :=
  hK.preimage Finset.singleton_injective.injOn

omit [DecidableEq ι] in
theorem ncard_vertices : (vertices K).ncard = K.faceCount 0 := by
  rw [faceCount_def, ← Set.ncard_image_of_injective _ (Finset.singleton_injective (α := ι))]
  congr 1
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, Finset.card_singleton v⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v, hs, rfl⟩

/-- The facets of a finite strongly connected closed pseudomanifold of dimension `n ≥ 1` form a
minimal cycle modulo two. -/
theorem isMinimalCycle_facets (hn : 1 ≤ n) (hfin : K.faces.Finite) (hK : K.IsPseudomanifold n)
    (hb : K.pseudomanifoldBoundary n = ⊥) (hne : K ≠ ⊥) :
    IsMinimalCycle (n + 1) (hfin.toFinset.filter fun s => s.card = n + 1) := by
  have hweak := hK.isWeakPseudomanifold
  have hmem : ∀ {s}, s ∈ hfin.toFinset.filter (fun s => s.card = n + 1) ↔ s ∈ K ∧ s.card =
      n + 1 := by
    intro s
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have hridge : ∀ r ∈ K, r.card = n →
      ((hfin.toFinset.filter fun s => s.card = n + 1).filter (r ⊆ ·)).card = 2 := by
    intro r hr hc
    have h := (isInteriorRidge_iff.mp
      (isInteriorRidge_of_closed hweak hb (isRidge_iff.mpr ⟨hr, hc⟩))).2
    have hset : K.incidentFacets n r =
        (((hfin.toFinset.filter fun s => s.card = n + 1).filter (r ⊆ ·) : Finset _) :
          Set (Finset ι)) := by
      ext s
      rw [mem_incidentFacets_iff, Finset.mem_coe, Finset.mem_filter, hmem]
      tauto
    rw [hset, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  refine ⟨?_, fun s hs => (hmem.mp hs).2, fun r hr => ?_, fun E hE hEne hev => ?_⟩
  · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hne
    obtain ⟨t, ht, -, hc⟩ := isPure_iff.mp hweak.isPure s hs
    exact ⟨t, hmem.mpr ⟨ht, hc⟩⟩
  · by_cases hrK : r ∈ K
    · rw [hridge r hrK (by omega)]
      exact even_two
    · rw [Finset.card_eq_zero.mpr]
      · exact Even.zero
      · refine Finset.filter_eq_empty_iff.mpr fun s hs hrs => hrK ?_
        exact (K.isRelLowerSet_faces (hmem.mp hs).1).2 hrs (Finset.card_pos.mp (by omega))
  · refine Finset.Subset.antisymm hE fun t ht => ?_
    obtain ⟨s, hs⟩ := hEne
    have h := (isPseudomanifold_iff.mp hK).2 ⟨s, hmem.mp (hE hs)⟩ ⟨t, hmem.mp ht⟩
    suffices hsuff : ∀ t : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1},
        Relation.ReflTransGen (fun τ₁ τ₂ => RidgeAdjacent n τ₁.1 τ₂.1) ⟨s, hmem.mp (hE hs)⟩ t →
          t.1 ∈ E from hsuff _ h
    intro t ht
    induction ht with
    | refl => exact hs
    | @tail a b _ hab ih =>
      obtain ⟨hab1, hab2⟩ := ridgeAdjacent_iff_card_inter.mp hab
      have hrK : a.1 ∩ b.1 ∈ K := (K.isRelLowerSet_faces a.2.1).2 Finset.inter_subset_left
        (Finset.card_pos.mp (by omega))
      have h2 := hridge _ hrK hab2
      have hEr : (E.filter (a.1 ∩ b.1 ⊆ ·)) =
          (hfin.toFinset.filter fun s => s.card = n + 1).filter (a.1 ∩ b.1 ⊆ ·) := by
        refine Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hE) ?_
        rw [h2]
        have h3 : 0 < (E.filter (a.1 ∩ b.1 ⊆ ·)).card :=
          Finset.card_pos.mpr ⟨a.1, Finset.mem_filter.mpr ⟨ih, Finset.inter_subset_left⟩⟩
        obtain ⟨k, hk⟩ := hev (a.1 ∩ b.1) (by omega)
        omega
      have hb' : b.1 ∈ E.filter (a.1 ∩ b.1 ⊆ ·) := by
        rw [hEr]
        exact Finset.mem_filter.mpr ⟨hmem.mpr b.2, Finset.inter_subset_right⟩
      exact (Finset.mem_filter.mp hb').1

/-- **The graphs of pseudomanifolds** (A. Fogelsanger, *The generic rigidity of minimal cycles*
(1988)). The graph of a finite strongly connected closed pseudomanifold of dimension `n ≥ 2` is
generically `(n + 1)`-rigid over every infinite field. -/
theorem genericallyRigid_oneSkeleton (k : Type*) [Field k] [Infinite k] (hn : 2 ≤ n)
    (hfin : K.faces.Finite) (hK : K.IsPseudomanifold n) (hb : K.pseudomanifoldBoundary n = ⊥) :
    GenericallyRigid k (n + 1) (K.oneSkeleton.induce (vertices K)) := by
  rcases eq_or_ne K ⊥ with rfl | hne
  · exact ⟨fun _ => 0, fun m _ => ⟨0, zero_mem _, 0, fun v => (notMem_bot (τ := {v.1}) v.2).elim⟩⟩
  have hF := isMinimalCycle_facets (by omega) hfin hK hb hne
  have hmem : ∀ {s}, s ∈ hfin.toFinset.filter (fun s => s.card = n + 1) ↔ s ∈ K ∧ s.card =
      n + 1 := by
    intro s
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have hV : vertexSet ((hfin.toFinset.filter fun s => s.card = n + 1 : Finset (Finset ι)) :
      Set (Finset ι)) = vertices K := by
    ext v
    constructor
    · rintro ⟨s, hs, hv⟩
      exact (K.isRelLowerSet_faces (hmem.mp hs).1).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · intro hv
      obtain ⟨t, ht, hvt, hc⟩ := isPure_iff.mp hK.isWeakPseudomanifold.isPure _ hv
      exact ⟨t, hmem.mpr ⟨ht, hc⟩, Finset.singleton_subset_iff.mp hvt⟩
  refine (hF.genericallyRigid (K := k) (by omega)).of_equiv
    (Equiv.subtypeEquivRight fun v => Set.ext_iff.mp hV v) ?_
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨huv, s, hs, hus, hvs⟩
    exact oneSkeleton_adj.mpr ⟨huv, pair_mem_of_mem (hmem.mp hs).1 hus hvs⟩

/-! ### Normal pseudomanifolds -/

/-- Normal pseudomanifolds are strongly connected: any two facets are joined by a sequence of facets
in which neighbours have a common face of codimension one. -/
theorem isPseudomanifold_of_isNormalPseudomanifold (hK : IsNormalPseudomanifold K n) :
    K.IsPseudomanifold n := by
  refine isPseudomanifold_iff.mpr ⟨hK.isWeakPseudomanifold, ?_⟩
  induction n generalizing K with
  | zero =>
    rintro ⟨s, hs, hsc⟩ ⟨t, ht, htc⟩
    by_cases h : s = t
    · subst h
      exact .refl
    · refine .single (ridgeAdjacent_iff_card_inter.mpr ⟨h, ?_⟩)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hsc
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp htc
      rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_singleton]
      exact fun h' => h (by rw [h'])
  | succ n ih =>
    -- facets with a common vertex are joined in the link of this vertex
    have key : ∀ (v : ι) (a b : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1}), v ∈ a.1 → v ∈ b.1 →
        Relation.ReflTransGen (fun τ₁ τ₂ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1} =>
          RidgeAdjacent (n + 1) τ₁.1 τ₂.1) a b := by
      intro v a b hva hvb
      have hv : ({v} : Finset ι) ∈ K := (K.isRelLowerSet_faces a.2.1).2
        (Finset.singleton_subset_iff.mpr hva) (Finset.singleton_nonempty v)
      have hlift : ∀ s : {σ : Finset ι // σ ∈ link K {v} ∧ σ.card = n + 1},
          insert v s.1 ∈ K ∧ (insert v s.1).card = n + 1 + 1 := fun s =>
        ⟨insert_mem_link_singleton s.2.1,
          by rw [Finset.card_insert_of_notMem (notMem_of_mem_link_singleton s.2.1), s.2.2]⟩
      have herase : ∀ a : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1}, v ∈ a.1 →
          a.1.erase v ∈ link K {v} ∧ (a.1.erase v).card = n + 1 := fun a hva => by
        have hc : (a.1.erase v).card = n + 1 := by rw [Finset.card_erase_of_mem hva, a.2.2]; rfl
        exact ⟨mem_link_singleton_of (Finset.card_pos.mp (by omega)) (Finset.notMem_erase v _)
          (by rw [Finset.insert_erase hva]; exact a.2.1), hc⟩
      have hconn : Relation.ReflTransGen
          (fun τ₁ τ₂ : {σ : Finset ι // σ ∈ link K {v} ∧ σ.card = n + 1} =>
            RidgeAdjacent n τ₁.1 τ₂.1) ⟨a.1.erase v, herase a hva⟩ ⟨b.1.erase v, herase b hvb⟩ := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · by_cases h : a.1.erase v = b.1.erase v
          · rw [show (⟨a.1.erase v, herase a hva⟩ : {σ : Finset ι // σ ∈ link K {v} ∧
              σ.card = 0 + 1}) = ⟨b.1.erase v, herase b hvb⟩ from Subtype.ext h]
          · refine .single (ridgeAdjacent_iff_card_inter.mpr ⟨h, ?_⟩)
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (herase a hva).2
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (herase b hvb).2
            change (a.1.erase v ∩ b.1.erase v).card = 0
            rw [hx, hy] at h ⊢
            rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty,
              Finset.disjoint_singleton]
            exact fun h' => h (by rw [h'])
        · exact ih (hK.link_singleton (by omega) hv) _ _
      have h := hconn.lift (fun s => (⟨insert v s.1, hlift s⟩ :
        {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1})) (p := fun τ₁ τ₂ =>
          RidgeAdjacent (n + 1) τ₁.1 τ₂.1) ?_
      · have ha : (⟨insert v (a.1.erase v), hlift ⟨_, herase a hva⟩⟩ :
            {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1}) = a :=
              Subtype.ext (Finset.insert_erase hva)
        have hb : (⟨insert v (b.1.erase v), hlift ⟨_, herase b hvb⟩⟩ :
            {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1}) = b :=
              Subtype.ext (Finset.insert_erase hvb)
        rw [← ha, ← hb]
        exact h
      · intro s t hst
        obtain ⟨h1, h2⟩ := ridgeAdjacent_iff_card_inter.mp hst
        have hs := notMem_of_mem_link_singleton s.2.1
        have ht := notMem_of_mem_link_singleton t.2.1
        refine ridgeAdjacent_iff_card_inter.mpr ⟨fun h => h1 ?_, ?_⟩
        · have h' : insert v s.1 = insert v t.1 := h
          rw [← Finset.erase_insert hs, h', Finset.erase_insert ht]
        · change (insert v s.1 ∩ insert v t.1).card = n + 1
          rw [← Finset.insert_inter_distrib,
            Finset.card_insert_of_notMem fun h => hs (Finset.mem_inter.mp h).1, h2]
    intro s t
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces s.2.1).1
    obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces t.2.1).1
    have hpath := hK.isConnectedComplex.2 v w
      ((K.isRelLowerSet_faces s.2.1).2 (Finset.singleton_subset_iff.mpr hv) (singleton_nonempty v))
      ((K.isRelLowerSet_faces t.2.1).2 (Finset.singleton_subset_iff.mpr hw) (singleton_nonempty w))
    obtain ⟨r, hwr, hsr⟩ : ∃ r : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1}, w ∈ r.1 ∧
        Relation.ReflTransGen (fun τ₁ τ₂ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1 + 1} =>
          RidgeAdjacent (n + 1) τ₁.1 τ₂.1) s r := by
      clear hw
      induction hpath with
      | refl => exact ⟨s, hv, .refl⟩
      | @tail a b _ hab ih' =>
        obtain ⟨r, har, hsr⟩ := ih'
        obtain ⟨m, hm, hsub, hmc⟩ := isPure_iff.mp hK.isWeakPseudomanifold.isPure _ hab
        exact ⟨⟨m, hm, hmc⟩, hsub (by simp), hsr.trans (key a r ⟨m, hm, hmc⟩ har (hsub (by simp)))⟩
    exact hsr.trans (key w r t hwr hw)

/-- **The graph of a finite normal pseudomanifold** of dimension `n ≥ 2` is generically
`(n + 1)`-rigid over every infinite field. -/
theorem genericallyRigid_of_isNormalPseudomanifold (k : Type*) [Field k] [Infinite k] (hn : 2 ≤ n)
    (hfin : K.faces.Finite) (hK : IsNormalPseudomanifold K n) :
    GenericallyRigid k (n + 1) (K.oneSkeleton.induce (vertices K)) :=
  genericallyRigid_oneSkeleton k hn hfin (isPseudomanifold_of_isNormalPseudomanifold hK)
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2

/-- The closed pseudomanifolds of `TopComb.Pseudomanifold` are normal. -/
theorem isNormalPseudomanifold_of_isClosedPseudomanifold (hn : 1 ≤ n)
    (hK : IsClosedPseudomanifold K n) (hne : K ≠ ⊥) : IsNormalPseudomanifold K n := by
  obtain ⟨x, hx⟩ := exists_singleton_mem_of_ne_bot hne
  exact ⟨isClosedWeakPseudomanifold_iff.mpr ⟨hK.isWeakPseudomanifold, hK.2⟩,
    isConnectedComplex_of_isPseudomanifold hn hK.isPseudomanifold hx, hK.hasConnectedLinks⟩

/-! ### Spheres -/

/-- In an Eulerian sphere of dimension `n ≥ 1` each face with `n` vertices lies in exactly two faces
with `n + 1` vertices. -/
theorem encard_incidentFacets_of_isEulerianSphere (hK : K.IsEulerianSphere (n + 1)) {r : Finset ι}
    (hr : r ∈ K) (hc : r.card = n) : (K.incidentFacets n r).encard = 2 := by
  obtain ⟨hfin, hcard, -, hlink⟩ := (isEulerianSphere_def _ _).mp hK
  have hfinl : (link K r).faces.Finite := hfin.subset fun τ hτ => (mem_link.mp hτ).1
  have hmem : ∀ {s}, s ∈ hfinl.toFinset ↔ s ∈ link K r := Set.Finite.mem_toFinset hfinl
  have h1 := hlink hr
  rw [hc, Nat.add_sub_cancel_left, pow_one, eulerChar_eq_sum_toFinset hfinl] at h1
  have hone : ∀ s ∈ hfinl.toFinset, s.card = 1 := by
    intro s hs
    have hs' : s ∈ link K r := hmem.mp hs
    obtain ⟨hne, hdis, hsr⟩ := mem_link_nonempty.mp hs'
    have := hcard hsr
    rw [Finset.card_union_of_disjoint hdis, hc] at this
    have := Finset.card_pos.mpr hne
    omega
  rw [Finset.sum_congr rfl fun s hs => by rw [hone s hs]] at h1
  have h2 : (hfinl.toFinset.card : ℤ) = 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    norm_num at h1
    omega
  have h3 : K.incidentFacets n r = (fun s => s ∪ r) '' (hfinl.toFinset : Set (Finset ι)) := by
    ext t
    rw [mem_incidentFacets_iff]
    constructor
    · rintro ⟨ht, hrt, htc⟩
      refine ⟨t \ r, ?_, Finset.sdiff_union_of_subset hrt⟩
      have hne : (t \ r).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hrt]; omega)
      have : t \ r ∈ link K r := mem_link_nonempty.mpr
        ⟨hne, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hrt]⟩
      exact hmem.mpr this
    · rintro ⟨s, hs, rfl⟩
      have hs' : s ∈ link K r := hmem.mp hs
      obtain ⟨hne, hdis, hsr⟩ := mem_link_nonempty.mp hs'
      exact ⟨hsr, Finset.subset_union_right, by
        rw [Finset.card_union_of_disjoint hdis, hone s hs, hc, add_comm]⟩
  rw [h3, Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
  · exact_mod_cast h2
  · intro s hs t ht hst
    have hs' : s ∈ link K r := hmem.mp hs
    have ht' : t ∈ link K r := hmem.mp ht
    have hst' : s ∪ r = t ∪ r := hst
    rw [← Finset.union_sdiff_cancel_right (mem_link_nonempty.mp hs').2.1, hst',
      Finset.union_sdiff_cancel_right (mem_link_nonempty.mp ht').2.1]

/-- A pure Cohen–Macaulay complex of dimension `n ≥ 1` that is an Eulerian sphere is a normal
pseudomanifold. -/
theorem isNormalPseudomanifold_of_isCohenMacaulay {R : Type*} [CommRing R] [Nontrivial R]
    (hn : 1 ≤ n) (hpure : K.IsPure n) (hne : K ≠ ⊥) (hCM : IsCohenMacaulay R K)
    (hE : K.IsEulerianSphere (n + 1)) : IsNormalPseudomanifold K n := by
  have hridge : ∀ r, K.IsRidge n r → (K.incidentFacets n r).encard = 2 := fun r hr =>
    encard_incidentFacets_of_isEulerianSphere hE (isRidge_iff.mp hr).1 (isRidge_iff.mp hr).2
  have hlink : ∀ s ∈ augFaces K, s.card + 1 ≤ n → IsConnectedComplex (link K s) := by
    intro s hs hc
    have h := (isCohenMacaulay_iff_of_isPure hpure hne).mp hCM s hs
    exact isAcyclicBelow_two_iff.mp (h.mono (by omega))
  refine ⟨isClosedWeakPseudomanifold_iff.mpr ⟨isWeakPseudomanifold_iff.mpr
    ⟨hpure, fun r hr => (hridge r hr).le⟩, pseudomanifoldBoundary_eq_bot_iff.mpr fun r hr => ?_⟩,
      ?_,
    fun s hs hc => hlink s (.inr hs) hc⟩
  · obtain ⟨h1, h2⟩ := isBoundaryRidge_iff.mp hr
    rw [hridge r h1] at h2
    exact absurd h2 (by decide)
  · have := hlink ∅ empty_mem_augFaces (by simpa using hn)
    rwa [link_empty] at this

/-- **Triangulations of spheres are normal pseudomanifolds.** The triangulation need not be
combinatorial. -/
theorem isNormalPseudomanifold_of_homeomorph_sphere (hn : 1 ≤ n) (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsNormalPseudomanifold K n :=
  isNormalPseudomanifold_of_isCohenMacaulay (R := ℤ) hn
    (FaceNumbers.isPure_of_homeomorph_sphere hK e)
    (FaceNumbers.ne_bot_of_homeomorph_sphere e) (FaceNumbers.isCohenMacaulay_of_homeomorph_sphere hK
      e)
    (FaceNumbers.isEulerianSphere_of_homeomorph_sphere hK e)

/-- **The graph of a triangulation of the sphere `S^n`, `n ≥ 2`, is generically `(n + 1)`-rigid**
over every infinite field. -/
theorem genericallyRigid_of_homeomorph_sphere (k : Type*) [Field k] [Infinite k] (hn : 2 ≤ n)
    (hK : K.faces.Finite) (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    GenericallyRigid k (n + 1) (K.oneSkeleton.induce (vertices K)) :=
  genericallyRigid_of_isNormalPseudomanifold k hn hK
    (isNormalPseudomanifold_of_homeomorph_sphere (by omega) hK e)

/-- **Gluck's theorem** (H. Gluck, *Almost all simply connected closed surfaces are rigid* (1975)):
the graph of a triangulated 2-sphere is generically 3-rigid. -/
theorem genericallyRigid_three_of_homeomorph_sphere (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    GenericallyRigid ℝ 3 (K.oneSkeleton.induce (vertices K)) :=
  genericallyRigid_of_homeomorph_sphere ℝ le_rfl hK e

end TopComb.Rigidity
