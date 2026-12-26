module

public import TopComb.Evasive.FixedPoints
public import TopComb.Evasive.DecisionTree
public import Mathlib.Data.Fintype.Powerset

/-!
# Unions of orbits in families that are not evasive

J. Kahn, M. Saks, D. Sturtevant, *A topological approach to evasiveness*, Combinatorica 4 (1984).

Let `𝒜` be a family of subsets of a finite set `ι` that contains with a set all its subsets, and let
a finite group `G` act on `ι` and preserve `𝒜`. Assume that `G` has a normal `p`-subgroup with
cyclic quotient. If `𝒜` is not evasive, then the fixed point set of `G` in the realization of the
complex of `𝒜` has the Euler characteristic `1`. Here this is written as a sum over sets of orbits.
The orbits are the fibers of a map `q : ι → κ`; for a set `T` of orbits the union of the orbits in
`T` is `orbitUnion q T`.

* `sum_orbitUnion_eq_zero_of_collapsible`: for a collapsible complex, the sum of `(-1) ^ |T|` over
  the sets `T` of orbits whose union is a simplex or empty is `0`;
* `sum_orbitUnion_eq_zero`: the same for a family `𝒜` that is not evasive;
* `sum_orbitUnion_link_eq_zero`: if the symmetries of `𝒜` are transitive on `ι` and `G` fixes a
  point `v`, then also the sum over those `T` that contain the orbit `{v}` is `0`. The reason is
  that the link of `v` is nonevasive as well.
* `isEvasiveProblem_compl_iff`: a problem is evasive if and only if its negation is.
-/

@[expose] public section

open Finset TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Smith

namespace TopComb.EvasiveProperties

/-! ### Negation -/

section Compl

variable {ι X : Type*} {ask : X → Set ι} {P : Set X}

/-- The negation of a problem is decided with the same numbers of questions. -/
theorem decidedWithin_compl_iff {k : ℕ} : DecidedWithin ask Pᶜ k ↔ DecidedWithin ask P k := by
  have key : ∀ Q : Set X, DecidedWithin ask Q k → DecidedWithin ask Qᶜ k := by
    rintro Q ⟨T, hT, hk⟩
    refine ⟨T.bind fun b => .answer !b, fun x => ?_, fun x => ?_⟩
    · rw [DecisionTree.run_bind, DecisionTree.run_answer, Set.mem_compl_iff, ← hT x]
      simp
    · rw [DecisionTree.queries_bind, DecisionTree.queries_answer, add_zero]
      exact hk x
  exact ⟨fun h => compl_compl P ▸ key _ h, key P⟩

/-- **Evasive problems and negation.** A problem is evasive if and only if its negation is. -/
theorem isEvasiveProblem_compl_iff : IsEvasiveProblem ask Pᶜ ↔ IsEvasiveProblem ask P := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact iff_of_eq (congrArg _ (Set.ext fun x => hX.elim x))
  · simp only [isEvasiveProblem_iff_forall_lt, decidedWithin_compl_iff]

end Compl

/-! ### Sets of orbits -/

section Union

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- The union of the fibers of `q` over the points of `T`. -/
def orbitUnion (q : ι → κ) (T : Finset κ) : Finset ι := {x | q x ∈ T}

variable {q : ι → κ} {S T : Finset κ}

@[simp]
theorem mem_orbitUnion {x : ι} : x ∈ orbitUnion q T ↔ q x ∈ T := by simp [orbitUnion]

@[simp]
theorem orbitUnion_empty : orbitUnion q ∅ = ∅ := by ext; simp

@[simp]
theorem orbitUnion_univ [Fintype κ] : orbitUnion q univ = univ := by ext; simp

theorem orbitUnion_nonempty_iff (hq : Function.Surjective q) :
    (orbitUnion q T).Nonempty ↔ T.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ => ⟨q x, mem_orbitUnion.1 hx⟩, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := hq k
  exact ⟨x, mem_orbitUnion.2 hk⟩

theorem orbitUnion_injective (hq : Function.Surjective q) : Function.Injective (orbitUnion q) := by
  intro S T h
  ext k
  obtain ⟨x, rfl⟩ := hq k
  rw [← mem_orbitUnion, h, mem_orbitUnion]

end Union

/-! ### Collapsible complexes -/

section Complex

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {G : Type} [Group G]
  [Finite G] [MulAction G ι] {K : PreAbstractSimplicialComplex ι} {p : ℕ} [Fact p.Prime]

open Classical in
/-- **Unions of orbits in collapsible complexes.** Let `G` be a finite group with a normal
`p`-subgroup `H` such that `G/H` is cyclic, and let `K` be a collapsible complex that is invariant
under an action of `G` on its points. Let the orbits be the fibers of the surjective map `q`. Then
the sum of `(-1) ^ |T|` over all sets `T` of orbits whose union is a simplex of `K` or empty is
`0`. -/
theorem sum_orbitUnion_eq_zero_of_collapsible (hK : Collapsible K) [IsInvariant K G]
    (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] {q : ι → κ}
    (hq : Function.Surjective q) (horb : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) :
    ∑ T : Finset κ with orbitUnion q T ∈ simplexFamily K, (-1 : ℤ) ^ T.card = 0 := by
  have hv : ∀ (g : G) (v : ι), v ∈ K.vertices → g • v ∈ K.vertices := fun g v hv => by
    have := IsInvariant.smul_mem (L := K) g (show ({v} : Finset ι) ∈ K from hv)
    rwa [Finset.map_singleton] at this
  let _ : MulAction G K.vertices :=
    { smul := fun g v => ⟨g • v.1, hv g v.1 v.2⟩
      one_smul := fun v => Subtype.ext (one_smul G v.1)
      mul_smul := fun g h v => Subtype.ext (mul_smul g h v.1) }
  have : K.vertexComplex.IsSimplicialAction G := ⟨fun g σ hσ => by
    rw [mem_vertexComplex] at hσ ⊢
    have := IsInvariant.smul_mem (L := K) g hσ
    convert this using 1
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
  have hmk : ∀ x y : K.vertices, orbitQuotMk G x = orbitQuotMk G y ↔ q x.1 = q y.1 := by
    intro x y
    rw [horb]
    refine Quotient.eq''.trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, by rw [inv_smul_eq_iff]; exact (congrArg Subtype.val hg).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, inv_smul_eq_iff.2 (Subtype.ext hg.symm)⟩
  have hsum := finsum_invariantFaces_eq_one K.vertexComplex H hH
    (isSingularModAcyclic_of_collapsible (p := p) hK)
  -- the invariant simplices are the unions of orbits
  have hbij : ∑ T : Finset κ with orbitUnion q T ∈ K, (-1 : ℤ) ^ (T.card + 1) = 1 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at hsum
    refine Eq.trans ?_ hsum
    refine sum_bij' (fun T _ => univ.filter fun x : K.vertices => q x.1 ∈ T)
      (fun σ _ => σ.image fun x => q x.1) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hT := (mem_filter.1 hT).2
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, fun g x hx => ?_⟩
      · rw [mem_vertexComplex]
        convert hT
        ext x
        simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists, mem_orbitUnion]
        constructor
        · rintro ⟨y, hy, hyT, rfl⟩
          exact hyT
        · refine fun hx => ⟨x, ?_, hx, rfl⟩
          exact (K.isRelLowerSet_faces hT).2 (singleton_subset_iff.2 (mem_orbitUnion.2 hx))
            (singleton_nonempty x)
      · rw [mem_filter] at hx ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [← (horb x.1 (g • x).1).2 ⟨g, rfl⟩]
        exact hx.2
    · intro σ hσ
      rw [Set.Finite.mem_toFinset] at hσ
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h1 := mem_vertexComplex.1 hσ.1
      convert h1
      ext x
      rw [mem_orbitUnion, mem_image, mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨g, rfl⟩ := (horb _ _).1 hyx
        exact ⟨g • y, hσ.2 g y hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    · intro T hT
      have hT := (mem_filter.1 hT).2
      ext k
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hk
        obtain ⟨x, rfl⟩ := hq k
        exact ⟨⟨x, (K.isRelLowerSet_faces hT).2 (singleton_subset_iff.2 (mem_orbitUnion.2 hk))
          (singleton_nonempty x)⟩, hk, rfl⟩
    · intro σ hσ
      rw [Set.Finite.mem_toFinset] at hσ
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨g, hg⟩ := (horb _ _).1 hyx
        obtain rfl : g • y = x := Subtype.ext hg
        exact hσ.2 g y hy
      · exact fun hx => ⟨x, hx, rfl⟩
    · intro T hT
      have hT := (mem_filter.1 hT).2
      congr 2
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr' ?_
      refine Equiv.ofBijective (fun k => ⟨orbitQuotMk G (⟨(hq k.1).choose, ?_⟩ : K.vertices), ?_⟩)
        ⟨?_, ?_⟩
      · refine (K.isRelLowerSet_faces hT).2 (singleton_subset_iff.2 (mem_orbitUnion.2 ?_))
          (singleton_nonempty _)
        rw [(hq k.1).choose_spec]
        exact k.2
      · refine ⟨_, ?_, rfl⟩
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        change q (hq k.1).choose ∈ T
        rw [(hq k.1).choose_spec]
        exact k.2
      · intro k l hkl
        have h1 := (hmk _ _).1 (congrArg Subtype.val hkl)
        change q (hq k.1).choose = q (hq l.1).choose at h1
        rw [(hq k.1).choose_spec, (hq l.1).choose_spec] at h1
        exact Subtype.ext h1
      · rintro ⟨_, x, hx, rfl⟩
        rw [mem_coe, mem_filter] at hx
        exact ⟨⟨q x.1, hx.2⟩, Subtype.ext ((hmk _ _).2 (hq (q x.1)).choose_spec)⟩
  have hsplit : ({T : Finset κ | orbitUnion q T ∈ simplexFamily K} : Finset (Finset κ)) =
      insert ∅ ({T : Finset κ | orbitUnion q T ∈ K} : Finset (Finset κ)) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_simplexFamily]
    refine or_congr_left ⟨fun h => ?_, fun h => h ▸ orbitUnion_empty⟩
    exact orbitUnion_injective hq (h.trans orbitUnion_empty.symm)
  have hempty : (∅ : Finset κ) ∉ ({T : Finset κ | orbitUnion q T ∈ K} : Finset (Finset κ)) := by
    rw [mem_filter, orbitUnion_empty]
    exact fun h => not_nonempty_empty (K.isRelLowerSet_faces h.2).1
  rw [hsplit, sum_insert hempty, card_empty, pow_zero]
  simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib] at hbij
  linarith

end Complex

/-! ### Families that are not evasive -/

section Family

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {𝒜 : Set (Finset ι)}

/-- The complex of the nonempty members of a family that contains with a set all its subsets. -/
def familyComplex (𝒜 : Set (Finset ι)) (h : IsLowerSet 𝒜) : PreAbstractSimplicialComplex ι where
  faces := {S | S.Nonempty ∧ S ∈ 𝒜}
  isRelLowerSet_faces := fun _ hS => ⟨hS.1, fun _ hTS hT => ⟨hT, h hTS hS.2⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mem_familyComplex {h : IsLowerSet 𝒜} {S : Finset ι} :
    S ∈ familyComplex 𝒜 h ↔ S.Nonempty ∧ S ∈ 𝒜 := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem simplexFamily_familyComplex (h : IsLowerSet 𝒜) (hne : 𝒜.Nonempty) :
    simplexFamily (familyComplex 𝒜 h) = 𝒜 := by
  obtain ⟨S₀, hS₀⟩ := hne
  refine Set.ext fun S => ?_
  rw [mem_simplexFamily, mem_familyComplex]
  constructor
  · rintro (rfl | hS)
    · exact h (empty_subset S₀) hS₀
    · exact hS.2
  · exact fun hS => S.eq_empty_or_nonempty.imp_right fun hne => ⟨hne, hS⟩

variable {G : Type} [Group G] [Finite G] [MulAction G ι] {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] [Finite G] in
theorem isInvariant_familyComplex (h : IsLowerSet 𝒜)
    (hinv : ∀ g : G, ∀ S ∈ 𝒜, S.map ⟨(g • ·), MulAction.injective g⟩ ∈ 𝒜) :
    IsInvariant (familyComplex 𝒜 h) G :=
  ⟨fun g S hS => ⟨hS.1.map, hinv g S hS.2⟩⟩

open Classical in
/-- **Unions of orbits in families that are not evasive.** Let `𝒜` be a nonempty family of subsets
of a finite set that contains with a set all its subsets, and let `𝒜` be invariant under a finite
group `G` with a normal `p`-subgroup `H` such that `G/H` is cyclic. Let the orbits be the fibers of
`q`. If `𝒜` is not evasive, then the sum of `(-1) ^ |T|` over all sets `T` of orbits whose union
belongs to `𝒜` is `0`. -/
theorem sum_orbitUnion_eq_zero [Nonempty ι] (h : IsLowerSet 𝒜) (hne : 𝒜.Nonempty)
    (hev : ¬IsEvasiveFamily 𝒜)
    (hinv : ∀ g : G, ∀ S ∈ 𝒜, S.map ⟨(g • ·), MulAction.injective g⟩ ∈ 𝒜)
    (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] {q : ι → κ}
    (hq : Function.Surjective q) (horb : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) :
    ∑ T : Finset κ with orbitUnion q T ∈ 𝒜, (-1 : ℤ) ^ T.card = 0 := by
  have := isInvariant_familyComplex h hinv
  rw [← simplexFamily_familyComplex h hne, isEvasiveFamily_simplexFamily_iff, not_not] at hev
  have key := sum_orbitUnion_eq_zero_of_collapsible hev.collapsible H hH hq horb
  rwa [simplexFamily_familyComplex h hne] at key

/-- **Links in nonevasive complexes with a transitive group.** Let `K` be a
nonevasive complex with points in a set with at least two elements. If a group that preserves `K`
acts transitively on this set, then the link of every point is nonevasive. -/
theorem isNonevasive_link_of_isPretransitive {Λ : Type*} [Group Λ] [MulAction Λ ι]
    [MulAction.IsPretransitive Λ ι] {K : PreAbstractSimplicialComplex ι} [IsInvariant K Λ]
    (hK : IsNonevasive K) (hι : 1 < Fintype.card ι) (v : ι) : IsNonevasive (link K {v}) := by
  have := Fintype.one_lt_card_iff_nontrivial.1 hι
  rcases isNonevasive_iff.1 hK with ⟨w, rfl⟩ | ⟨w, -, -, hw⟩
  · obtain ⟨u, hu⟩ := exists_ne w
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Λ w u
    have := IsInvariant.smul_mem (L := point w) g (mem_point.2 (rfl : ({w} : Finset ι) = {w}))
    rw [Finset.map_singleton, mem_point] at this
    exact (hu (singleton_injective this)).elim
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Λ w v
    have hinj : Function.Injective (g • · : ι → ι) := MulAction.injective g
    have hmem : ∀ S : Finset ι, S.image (g • ·) ∈ K ↔ S ∈ K := fun S => by
      constructor
      · intro hS
        have h1 := IsInvariant.smul_mem (L := K) g⁻¹ hS
        rw [map_eq_image, image_image] at h1
        convert h1
        exact (image_id.symm.trans (image_congr fun x _ => (inv_smul_smul g x).symm))
      · intro hS
        have h1 := IsInvariant.smul_mem (L := K) g hS
        rwa [map_eq_image] at h1
    have e : link K {g • w} = (link K {w}).map (g • ·) := by
      have hlink : ∀ S : Finset ι, S.image (g • ·) ∈ link K {g • w} ↔ S ∈ link K {w} := fun S => by
        rw [mem_link, mem_link, ← image_singleton (g • · : ι → ι) w, disjoint_image hinj,
          ← image_union, hmem, hmem]
      refine SetLike.ext fun S => ⟨fun hS => ?_, ?_⟩
      · have hS' : (S.image (g⁻¹ • ·)).image (g • ·) = S := by
          rw [image_image]
          exact (image_congr fun x _ => smul_inv_smul g x).trans image_id
        exact ⟨S.image (g⁻¹ • ·), (hlink _).1 (hS'.symm ▸ hS), hS'⟩
      · rintro ⟨S, hS, rfl⟩
        exact (hlink S).2 hS
    rw [e]
    exact hw.map hinj

open Classical in
/-- **Unions of orbits in links.** Let `𝒜` be a nonempty family of subsets of a finite set with at
least two points that contains with a set all its subsets, and assume that it is invariant under a
transitive group `Λ`. Let `G` be a finite group with a normal `p`-subgroup `H` such that `G/H` is
cyclic that preserves `𝒜` and fixes a point `v`. If `𝒜` is not evasive, then the sum of
`(-1) ^ |T|` over all sets `T` of `G`-orbits that contain the orbit `{v}` and whose union belongs to
`𝒜` is `0`. -/
theorem sum_orbitUnion_link_eq_zero {Λ : Type*} [Group Λ] [MulAction Λ ι]
    [MulAction.IsPretransitive Λ ι] (hι : 1 < Fintype.card ι) (h : IsLowerSet 𝒜)
    (hne : 𝒜.Nonempty) (hev : ¬IsEvasiveFamily 𝒜)
    (hΛ : ∀ g : Λ, ∀ S ∈ 𝒜, S.map ⟨(g • ·), MulAction.injective g⟩ ∈ 𝒜)
    (hinv : ∀ g : G, ∀ S ∈ 𝒜, S.map ⟨(g • ·), MulAction.injective g⟩ ∈ 𝒜)
    (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] {q : ι → κ}
    (hq : Function.Surjective q) (horb : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) {v : ι}
    (hv : ∀ g : G, g • v = v) :
    ∑ T : Finset κ with q v ∈ T ∧ orbitUnion q T ∈ 𝒜, (-1 : ℤ) ^ T.card = 0 := by
  have : Nonempty ι := ⟨v⟩
  have hqv : ∀ x, q x = q v ↔ x = v := fun x => by
    rw [eq_comm, horb]
    simp only [hv, exists_const]
    exact eq_comm
  have hG := isInvariant_familyComplex h hinv
  have : IsInvariant (familyComplex 𝒜 h) Λ := ⟨fun g S hS => ⟨hS.1.map, hΛ g S hS.2⟩⟩
  have hK : IsNonevasive (familyComplex 𝒜 h) := by
    rwa [← simplexFamily_familyComplex h hne, isEvasiveFamily_simplexFamily_iff, not_not] at hev
  have hL := isNonevasive_link_of_isPretransitive (Λ := Λ) hK hι v
  have : IsInvariant (link (familyComplex 𝒜 h) {v}) G := ⟨fun g S hS => by
    rw [mem_link] at hS ⊢
    refine ⟨hG.smul_mem g hS.1, ?_, ?_⟩
    · rw [disjoint_singleton_right, mem_map]
      rintro ⟨x, hx, hxv⟩
      have : x = v := MulAction.injective g (hxv.trans (hv g).symm)
      exact disjoint_singleton_right.1 hS.2.1 (this ▸ hx)
    · have h1 := hG.smul_mem g hS.2.2
      rw [map_union, map_singleton] at h1
      convert h1
      exact (hv g).symm⟩
  have key := sum_orbitUnion_eq_zero_of_collapsible hL.collapsible H hH hq horb
  have hv𝒜 : {v} ∈ 𝒜 := hL.singleton_mem.2
  rw [← neg_eq_zero, ← key, ← sum_neg_distrib]
  have hU : ∀ T : Finset κ, orbitUnion q (insert (q v) T) = orbitUnion q T ∪ {v} := fun T => by
    ext x
    rw [mem_orbitUnion, mem_insert, mem_union, mem_orbitUnion, mem_singleton, hqv, or_comm]
  refine sum_bij' (fun T _ => T.erase (q v)) (fun T _ => insert (q v) T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨-, hvT, hT⟩ := mem_filter.1 hT
    rw [mem_filter, mem_simplexFamily]
    refine ⟨mem_univ _, (orbitUnion q (T.erase (q v))).eq_empty_or_nonempty.imp_right fun hne => ?_⟩
    refine mem_link.2 ⟨⟨hne, h ?_ hT⟩, by simp, ?_⟩
    · exact fun x hx => mem_orbitUnion.2 (mem_of_mem_erase (mem_orbitUnion.1 hx))
    rw [← hU, insert_erase hvT]
    exact ⟨⟨v, mem_orbitUnion.2 hvT⟩, hT⟩
  · intro T hT
    obtain ⟨-, hT⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨mem_univ _, mem_insert_self _ _, ?_⟩
    rw [hU]
    rcases hT with hT | hT
    · rwa [hT, empty_union]
    · exact (mem_link.1 hT).2.2.2
  · intro T hT
    exact insert_erase (mem_filter.1 hT).2.1
  · intro T hT
    refine erase_insert fun hvT => ?_
    rcases (mem_filter.1 hT).2 with hT | hT
    · exact notMem_empty v (hT ▸ mem_orbitUnion.2 hvT)
    · exact disjoint_singleton_right.1 (mem_link.1 hT).2.1 (mem_orbitUnion.2 hvT)
  · intro T hT
    rw [← card_erase_add_one (mem_filter.1 hT).2.1, pow_succ]
    ring

end Family

end TopComb.EvasiveProperties
