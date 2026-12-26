module

public import TopComb.CellShelling.RegularCW
public import TopComb.Rigidity.Pseudomanifold
public import TopComb.SubwordComplexes.ShellableBalls
public import TopComb.LocalHomology.VertexStar
import TopComb.PLMfd.Ball
import TopComb.Unknot.CubeBridge

/-!
# Shellable regular CW complexes that are pseudomanifolds

Let `X` be a finite regular CW complex in which the maximal cells have the dimension `d ≥ 1` and
every cell of dimension `d - 1` lies in at most two cells of dimension `d`. If `X` has a shelling,
it is a ball or a sphere: a sphere if every cell of dimension `d - 1` lies in exactly two cells of
dimension `d`, and a ball if some such cell lies in only one. This is a theorem of G. Danaraj and
V. Klee for simplicial complexes and of A. Björner for regular CW complexes.

The proof uses the barycentric subdivision. It is shellable by
`IsCWShelling.isNonpureShellable_orderComplex`. The boundary of a cell is a sphere, triangulated by
the chains of smaller cells, and so a chain that lacks the cell of one dimension below its greatest
cell can be completed in exactly two ways.

## Main results

* `IsSphereRank δ`: the elements below `q` form a sphere of dimension `δ q - 1`.
* `IsSphereRank.encard_chainCompletions`: chains below `q` with one element less than a maximal one
  have two completions.
* `IsSphereRank.isWeakPseudomanifold_orderComplex`: the barycentric subdivision is a weak
  pseudomanifold.
* `nonempty_homeomorph_closedBall_of_isCombinatorialBall`: combinatorial balls are balls.
* `IsCWShelling.exists_homotopyEquiv_sphereWedge_of_forall_dim`: a shellable regular CW complex in
  which all maximal cells have dimension `d` is a wedge of spheres of dimension `d`.
* `IsCWShelling.nonempty_homeomorph_sphere`, `IsCWShelling.nonempty_homeomorph_closedBall`:
  **shellable regular CW complexes that are pseudomanifolds are spheres and balls.**

## References

* G. Danaraj, V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974), 443–451.
* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
-/

@[expose] public section

open Set Metric Topology TopComb.CW TopComb.CW.FacePoset PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.CellShelling

section Rank

variable {Q : Type*} [PartialOrder Q] {δ : Q → ℕ} {d : ℕ} {q y : Q} {c : Finset Q}

/-- The function `δ` is the dimension function of a poset in which the elements below each `q` form
a sphere: the order complex of the elements below `q` is homeomorphic to the sphere of dimension
`δ q - 1`. -/
def IsSphereRank (δ : Q → ℕ) : Prop :=
  ∀ q, Nonempty ((orderComplex (Iio q)).Realization ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin (δ q))) 1)

/-- The facets that contain a chain with one element less correspond to the elements by which the
chain can be completed. -/
theorem encard_incidentFacets_orderComplex (c : Finset Q) :
    ((orderComplex Q).toPreAbstractSimplicialComplex.incidentFacets c.card c).encard =
      {x | x ∉ c ∧ IsChain (· ≤ ·) (insert x (c : Set Q))}.encard := by
  classical
  have : (orderComplex Q).toPreAbstractSimplicialComplex.incidentFacets c.card c =
      (fun x => insert x c) '' {x | x ∉ c ∧ IsChain (· ≤ ·) (insert x (c : Set Q))} := by
    ext s
    rw [mem_incidentFacets_iff]
    constructor
    · rintro ⟨hs, hcs, hcard⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (s \ c).card = 1 by
        rw [Finset.card_sdiff_of_subset hcs]; omega)
      have hx' : x ∈ s \ c := hx ▸ Finset.mem_singleton_self x
      have h1 : insert x c = s := by
        rw [Finset.insert_eq, ← hx, Finset.sdiff_union_of_subset hcs]
      refine ⟨x, ⟨(Finset.mem_sdiff.mp hx').2, ?_⟩, h1⟩
      rw [← Finset.coe_insert, h1]
      exact (mem_orderComplex_iff.mp hs).2
    · rintro ⟨x, ⟨hx, hch⟩, rfl⟩
      refine ⟨mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, ?_⟩, Finset.subset_insert _ _,
        Finset.card_insert_of_notMem hx⟩
      rwa [Finset.coe_insert]
  rw [this]
  refine InjOn.encard_image fun x hx y hy h => ?_
  have h1 : x ∈ insert y c := h ▸ Finset.mem_insert_self x c
  exact (Finset.mem_insert.mp h1).resolve_right hx.1

open Classical in
/-- A chain of elements below `q`, as a chain of the poset of these elements. -/
theorem isChain_subtype_iff (hcq : ∀ x ∈ c, x < q) :
    IsChain (· ≤ ·) (c.subtype (· ∈ Iio q) : Set (Iio q)) ↔ IsChain (· ≤ ·) (c : Set Q) := by
  constructor
  · intro h x hx y hy _
    exact h.total (x := ⟨x, hcq x hx⟩) (y := ⟨y, hcq y hy⟩) (by simpa using hx) (by simpa using hy)
  · intro h x hx y hy _
    exact h.total (x := x.1) (y := y.1) (by simpa using hx) (by simpa using hy)

open Classical in
theorem card_subtype_of_forall_lt (hcq : ∀ x ∈ c, x < q) :
    (c.subtype (· ∈ Iio q)).card = c.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem (p := (· ∈ Iio q)) hcq]

variable [Finite Q] (hδ : IsSphereRank δ)
include hδ

theorem IsSphereRank.strictMono : StrictMono δ := fun p q h =>
  CellPosets.lt_of_homeomorph_spheres h (hδ p).some (hδ q).some

/-- Chains of elements below `q` can be completed to chains with `δ q` elements. -/
theorem IsSphereRank.exists_chain (hc : IsChain (· ≤ ·) (c : Set Q)) (hcq : ∀ x ∈ c, x < q) :
    ∃ c' : Finset Q, c ⊆ c' ∧ IsChain (· ≤ ·) (c' : Set Q) ∧ (∀ x ∈ c', x < q) ∧
      c'.card = δ q := by
  classical
  obtain ⟨e⟩ := hδ q
  rcases h0 : δ q with _ | n
  · have hc0 : c = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have h1 := hδ.strictMono (hcq x hx)
      omega
    exact ⟨∅, hc0.le, by simp, by simp, rfl⟩
  · rw [h0] at e
    have e' := (Nerve.realizationHomeomorph _).symm.trans e
    have hpure := FaceNumbers.isPure_of_homeomorph_sphere (Set.toFinite _) e'
    obtain ⟨σ, hσ, hcσ⟩ : ∃ σ ∈ (orderComplex (Iio q)).toPreAbstractSimplicialComplex,
        c.subtype (· ∈ Iio q) ⊆ σ := by
      rcases (c.subtype (· ∈ Iio q)).eq_empty_or_nonempty with h | h
      · obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot (FaceNumbers.ne_bot_of_homeomorph_sphere e')
        exact ⟨σ, hσ, h ▸ Finset.empty_subset σ⟩
      · exact ⟨_, mem_orderComplex_iff.mpr ⟨h, (isChain_subtype_iff hcq).mpr hc⟩, subset_rfl⟩
    obtain ⟨τ, hτ, hστ, hcard⟩ := isPure_iff.mp hpure σ hσ
    refine ⟨τ.map (Function.Embedding.subtype _), fun x hx => Finset.mem_map.mpr
      ⟨⟨x, hcq x hx⟩, hστ (hcσ (by simpa using hx)), rfl⟩, ?_, fun x hx => ?_, ?_⟩
    · rw [Finset.coe_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
      exact (mem_orderComplex_iff.mp hτ).2.total hx hy
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hx
      exact x.2
    · rw [Finset.card_map, hcard]

/-- **Chains with one missing element have two completions.** Let `c` be a chain of elements below
`q` that has one element less than the maximal ones. There are exactly two elements below `q` by
which `c` can be completed. -/
theorem IsSphereRank.encard_chainCompletions (hc : IsChain (· ≤ ·) (c : Set Q))
    (hcq : ∀ x ∈ c, x < q) (hcard : c.card + 1 = δ q) :
    {x | x < q ∧ x ∉ c ∧ IsChain (· ≤ ·) (insert x (c : Set Q))}.encard = 2 := by
  classical
  obtain ⟨e⟩ := hδ q
  rw [← hcard] at e
  have hE := FaceNumbers.isEulerianSphere_of_homeomorph_sphere (Set.toFinite _)
    ((Nerve.realizationHomeomorph _).symm.trans e)
  set c' := c.subtype (· ∈ Iio q)
  have hc' : c'.card = c.card := card_subtype_of_forall_lt hcq
  have h2 : ((orderComplex (Iio q)).toPreAbstractSimplicialComplex.incidentFacets c.card
      c').encard = 2 := by
    rcases c'.eq_empty_or_nonempty with h | h
    · -- the elements below `q` form a sphere of dimension zero
      have h0 : c.card = 0 := by rw [← hc', h, Finset.card_empty]
      rw [h0] at hE ⊢
      obtain ⟨hfin, hle, h1, -⟩ := (isEulerianSphere_def _ _).mp hE
      have hmem : ∀ {s}, s ∈ hfin.toFinset ↔
          s ∈ (orderComplex (Iio q)).toPreAbstractSimplicialComplex := hfin.mem_toFinset
      have hone : ∀ s ∈ hfin.toFinset, s.card = 1 := fun s hs => by
        have h3 := hle (hmem.mp hs)
        have h4 := Finset.card_pos.mpr (mem_orderComplex_iff.mp (hmem.mp hs)).1
        omega
      rw [eulerChar_eq_sum_toFinset hfin, Finset.sum_congr rfl fun s hs => by rw [hone s hs]] at h1
      have h5 : hfin.toFinset.card = 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul] at h1
        norm_num at h1
        omega
      have h6 : (orderComplex (Iio q)).toPreAbstractSimplicialComplex.incidentFacets 0 c' =
          (hfin.toFinset : Set (Finset (Iio q))) := by
        ext s
        rw [mem_incidentFacets_iff, Finset.mem_coe, hmem, h]
        exact ⟨fun hs => hs.1, fun hs => ⟨hs, Finset.empty_subset s, hone s (hmem.mpr hs)⟩⟩
      rw [h6, encard_coe_eq_coe_finsetCard, h5]
      rfl
    · exact Rigidity.encard_incidentFacets_of_isEulerianSphere hE
        (mem_orderComplex_iff.mpr ⟨h, (isChain_subtype_iff hcq).mpr hc⟩) hc'
  rw [← hc', encard_incidentFacets_orderComplex] at h2
  rw [← h2, ← Subtype.val_injective.encard_image]
  congr 1
  ext x
  simp only [mem_image, Subtype.exists, mem_ofPred_eq, exists_and_right, exists_eq_right]
  have key : ∀ hx : x < q, (IsChain (· ≤ ·) (insert (⟨x, hx⟩ : Iio q) (c' : Set (Iio q))) ↔
      IsChain (· ≤ ·) (insert x (c : Set Q))) := fun hx => by
    have h3 : ∀ z ∈ insert x c, z < q := fun z hz =>
      (Finset.mem_insert.mp hz).elim (fun h => h ▸ hx) (hcq z)
    rw [← Finset.coe_insert x, ← isChain_subtype_iff h3]
    refine iff_of_eq (congrArg _ ?_)
    ext z
    have h4 : z ∈ (insert x c).subtype (· ∈ Iio q) ↔ z.1 = x ∨ z.1 ∈ c := by simp
    have h5 : z ∈ c' ↔ z.1 ∈ c := by simp [c']
    rw [mem_insert_iff, Finset.mem_coe, Finset.mem_coe, h4, h5, Subtype.ext_iff]
  constructor
  · rintro ⟨hx, hxc, hch⟩
    exact ⟨hx, by simpa [c'] using hxc, (key hx).mpr hch⟩
  · rintro ⟨hx, hxc, hch⟩
    exact ⟨hx, by simpa [c'] using hxc, (key hx).mp hch⟩

/-! ### Pseudomanifolds -/

variable (hmax : ∀ q, IsMax q → δ q = d)
include hmax

omit hδ in
theorem exists_isMax_ge (q : Q) : ∃ G, q ≤ G ∧ IsMax G ∧ δ G = d := by
  obtain ⟨G, hG, hG'⟩ := Finite.exists_le_maximal (p := fun _ : Q => True) (a := q) trivial
  have : IsMax G := fun z hz => hG'.2 trivial hz
  exact ⟨G, hG, this, hmax G this⟩

theorem IsSphereRank.le (q : Q) : δ q ≤ d := by
  obtain ⟨G, hG, -, h⟩ := exists_isMax_ge hmax q
  exact h ▸ hδ.strictMono.monotone hG

theorem IsSphereRank.isPure_orderComplex :
    (orderComplex Q).toPreAbstractSimplicialComplex.IsPure d := by
  classical
  refine isPure_iff.mpr fun c hc => ?_
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.mp hc
  obtain ⟨y, hy, hy'⟩ := c.exists_maximal hne
  have hle : ∀ x ∈ c, x ≤ y := fun x hx => (hch.total hx hy).elim id fun h => hy' hx h
  obtain ⟨G, hG, -, hGd⟩ := exists_isMax_ge hmax y
  obtain ⟨c', h1, h2, h3, h4⟩ := hδ.exists_chain (q := G) (c := c.erase G)
    (hch.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))) fun x hx =>
      ((hle x (Finset.mem_of_mem_erase hx)).trans hG).lt_of_ne (Finset.ne_of_mem_erase hx)
  refine ⟨insert G c', mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, ?_⟩,
    fun x hx => ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact h2.insert fun x hx _ => Or.inr (h3 x hx).le
  · by_cases hxG : x = G
    · exact hxG ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (h1 (Finset.mem_erase.mpr ⟨hxG, hx⟩))
  · rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (h3 G h), h4, hGd]

/-- A chain with `d` elements that contains an element of dimension `d` lies in exactly two maximal
simplices. -/
theorem IsSphereRank.encard_incidentFacets_of_mem (hc : IsChain (· ≤ ·) (c : Set Q))
    (hcard : c.card = d) (hq : q ∈ c) (hqd : δ q = d) :
    ((orderComplex Q).toPreAbstractSimplicialComplex.incidentFacets d c).encard = 2 := by
  classical
  have htop : ∀ x, x ≤ q ∨ q ≤ x → x ≤ q := fun x h => h.elim id fun h =>
    (h.eq_or_lt.elim (fun h => h.ge) fun h => absurd (hδ.strictMono h) (by
      have := hδ.le hmax x
      omega))
  have hle : ∀ x ∈ c, x ≤ q := fun x hx => htop x (hc.total hx hq)
  subst hcard
  have hpos := Finset.card_pos.mpr ⟨q, hq⟩
  rw [encard_incidentFacets_orderComplex, ← hδ.encard_chainCompletions (q := q) (c := c.erase q)
    (hc.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))) (fun x hx =>
      (hle x (Finset.mem_of_mem_erase hx)).lt_of_ne (Finset.ne_of_mem_erase hx))
    (by rw [Finset.card_erase_of_mem hq, hqd]; omega)]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hch⟩
    have hxq : x ≠ q := fun h => hx (h ▸ hq)
    refine ⟨(htop x (hch.total (mem_insert _ _) (mem_insert_of_mem _ hq))).lt_of_ne hxq,
      fun h => hx (Finset.mem_of_mem_erase h), hch.mono (insert_subset_insert ?_)⟩
    exact Finset.coe_subset.mpr (Finset.erase_subset _ _)
  · rintro ⟨hx, hxc, hch⟩
    refine ⟨fun h => hxc (Finset.mem_erase.mpr ⟨hx.ne, h⟩), ?_⟩
    have h1 : insert x (c : Set Q) = insert q (insert x ((c.erase q : Finset Q) : Set Q)) := by
      rw [insert_comm, ← Finset.coe_insert q, Finset.insert_erase hq]
    rw [h1]
    refine hch.insert fun z hz _ => Or.inr ?_
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact hx.le
    · exact hle z (Finset.mem_of_mem_erase hz)

/-- A chain with `d ≥ 1` elements of dimensions less than `d` has a greatest element `y`, of
dimension `d - 1`, and the maximal simplices that contain it correspond to the elements above
`y`. -/
theorem IsSphereRank.exists_encard_incidentFacets_eq (hd : 1 ≤ d)
    (hc : IsChain (· ≤ ·) (c : Set Q)) (hcard : c.card = d) (hlt : ∀ x ∈ c, δ x ≠ d) :
    ∃ y ∈ c, δ y + 1 = d ∧
      ((orderComplex Q).toPreAbstractSimplicialComplex.incidentFacets d c).encard =
        (Ioi y).encard := by
  classical
  have hinj : InjOn δ (c : Set Q) := fun x hx y hy h => by
    rcases hc.total hx hy with h' | h'
    · exact h'.eq_of_not_lt fun h'' => (hδ.strictMono h'').ne h
    · exact (h'.eq_of_not_lt fun h'' => (hδ.strictMono h'').ne' h).symm
  have hlt' : ∀ x ∈ c, δ x < d := fun x hx => (hδ.le hmax x).lt_of_ne (hlt x hx)
  have himg : c.image δ = Finset.range d := by
    refine Finset.eq_of_subset_of_card_le (fun n hn => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (hlt' x hx)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard]
  have hsurj : ∀ n < d, ∃ x ∈ c, δ x = n := fun n hn =>
    Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hn)
  obtain ⟨y, hy, hyd⟩ := hsurj (d - 1) (by omega)
  have hle : ∀ x ∈ c, x ≤ y := fun x hx => (hc.total hx hy).elim id fun h =>
    (h.eq_or_lt.elim (fun h => h.ge) fun h => absurd (hδ.strictMono h) (by
      have := hlt' x hx
      omega))
  refine ⟨y, hy, by omega, ?_⟩
  have h1 := encard_incidentFacets_orderComplex c
  rw [hcard] at h1
  rw [h1]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hch⟩
    refine (hch.total (mem_insert x _) (mem_insert_of_mem x hy)).elim (fun h => ?_) fun h =>
      h.lt_of_ne fun h => hx (h ▸ hy)
    -- an element of dimension less than `d` has the dimension of an element of the chain
    exfalso
    have hxd : δ x < d := by
      have := hδ.strictMono.monotone h
      omega
    obtain ⟨z, hz, hzx⟩ := hsurj _ hxd
    rcases (hch.total (mem_insert x _) (mem_insert_of_mem x hz)) with h' | h'
    · rcases h'.eq_or_lt with rfl | h'
      · exact hx hz
      · exact (hδ.strictMono h').ne' hzx
    · rcases h'.eq_or_lt with rfl | h'
      · exact hx hz
      · exact (hδ.strictMono h').ne hzx
  · intro hx
    exact ⟨fun h => (hle x h).not_gt hx, hc.insert fun z hz _ => Or.inr ((hle z hz).trans
      (le_of_lt hx))⟩

/-- **The barycentric subdivision of a pseudomanifold.** If all maximal elements have dimension
`d ≥ 1` and every element of dimension `d - 1` lies below at most two others, the order complex is a
weak pseudomanifold of dimension `d`. -/
theorem IsSphereRank.isWeakPseudomanifold_orderComplex (hd : 1 ≤ d)
    (h2 : ∀ y, δ y + 1 = d → (Ioi y).encard ≤ 2) :
    (orderComplex Q).toPreAbstractSimplicialComplex.IsWeakPseudomanifold d := by
  refine isWeakPseudomanifold_iff.mpr ⟨hδ.isPure_orderComplex hmax, fun c hr => ?_⟩
  obtain ⟨hc, hcard⟩ := isRidge_iff.mp hr
  have hch := (mem_orderComplex_iff.mp hc).2
  by_cases h : ∃ q ∈ c, δ q = d
  · obtain ⟨q, hq, hqd⟩ := h
    exact (hδ.encard_incidentFacets_of_mem hmax hch hcard hq hqd).le
  · push Not at h
    obtain ⟨y, -, hy, h1⟩ := hδ.exists_encard_incidentFacets_eq hmax hd hch hcard h
    exact h1.trans_le (h2 y hy)

/-- If every element of dimension `d - 1` lies below exactly two others, the order complex is a
closed weak pseudomanifold. -/
theorem IsSphereRank.isClosedWeakPseudomanifold_orderComplex (hd : 1 ≤ d)
    (h2 : ∀ y, δ y + 1 = d → (Ioi y).encard = 2) :
    (orderComplex Q).toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold d := by
  refine isClosedWeakPseudomanifold_iff.mpr ⟨hδ.isWeakPseudomanifold_orderComplex hmax hd
    fun y hy => (h2 y hy).le, pseudomanifoldBoundary_eq_bot_iff.mpr fun c hc => ?_⟩
  obtain ⟨hr, hc1⟩ := isBoundaryRidge_iff.mp hc
  obtain ⟨hc, hcard⟩ := isRidge_iff.mp hr
  have hch := (mem_orderComplex_iff.mp hc).2
  have h12 : (1 : ℕ∞) ≠ 2 := by norm_num
  by_cases h : ∃ q ∈ c, δ q = d
  · obtain ⟨q, hq, hqd⟩ := h
    exact h12 (hc1.symm.trans (hδ.encard_incidentFacets_of_mem hmax hch hcard hq hqd))
  · push Not at h
    obtain ⟨y, -, hy, h1⟩ := hδ.exists_encard_incidentFacets_eq hmax hd hch hcard h
    exact h12 (hc1.symm.trans (h1.trans (h2 y hy)))

/-- An element of dimension `d - 1` that lies below exactly one other element gives a simplex in the
boundary of the order complex. -/
theorem IsSphereRank.exists_isBoundaryRidge (hd : 1 ≤ d) (hy : δ y + 1 = d)
    (h1 : (Ioi y).encard = 1) :
    ∃ c, (orderComplex Q).toPreAbstractSimplicialComplex.IsBoundaryRidge d c := by
  classical
  obtain ⟨c', -, h2, h3, h4⟩ := hδ.exists_chain (q := y) (c := ∅) (by simp) (by simp)
  have hch : IsChain (· ≤ ·) ((insert y c' : Finset Q) : Set Q) := by
    rw [Finset.coe_insert]
    exact h2.insert fun x hx _ => Or.inr (h3 x hx).le
  have hcard : (insert y c').card = d := by
    rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (h3 y h), h4, hy]
  have hle : ∀ x ∈ insert y c', x ≤ y := fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h.le) fun h => (h3 x h).le
  obtain ⟨z, hz, hzd, h5⟩ := hδ.exists_encard_incidentFacets_eq hmax hd hch hcard fun x hx => by
    have := hδ.strictMono.monotone (hle x hx)
    omega
  have hzy : z = y := (hle z hz).eq_of_not_lt fun h => by
    have := hδ.strictMono h
    omega
  exact ⟨_, isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr
    ⟨mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, hch⟩, hcard⟩, h5.trans (hzy ▸ h1)⟩⟩

end Rank

/-! ### Combinatorial balls -/

/-- **The space of a combinatorial ball is a ball.** -/
theorem nonempty_homeomorph_closedBall_of_isCombinatorialBall {ι : Type*} [Finite ι]
    [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsCombinatorialBall K d) :
    Nonempty (Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have := Fintype.ofFinite ι
  obtain ⟨e⟩ := isPLBall_realizedCoords_of_isCombinatorialBall h
  have h1 : LocalHomology.coordSpace K = realizedCoords K := by
    ext z
    rw [mem_realizedCoords_iff]
    exact and_congr_right fun _ => and_congr_right fun _ => iff_of_eq (congrArg (· ∈ K) (by
      ext v
      simp))
  let e₁ : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ closedBall (0 : Fin d → ℝ) 1 :=
    (EuclideanSpace.equiv (Fin d) ℝ).unitBallHomeomorph.subtype fun x => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact ((EuclideanSpace.equiv (Fin d) ℝ).norm_unitBallHomeomorph_le_one_iff).symm
  exact ⟨(LocalHomology.polyHomeomorphCoordSpace K).trans ((Homeomorph.setCongr h1).trans
    (e.toHomeomorph.symm.trans ((plEquivCubeBall d).toHomeomorph.trans e₁.symm)))⟩

/-! ### Regular CW complexes -/

section CW

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [IsRegularCW (univ : Set X)]

/-- In a regular CW complex the cells properly contained in a cell form a sphere, whose dimension is
one less than the dimension of the cell. -/
theorem isSphereRank_dim : IsSphereRank (dim : FacePoset X → ℕ) := fun F =>
  ⟨(CellPosets.lowerFrontierHomeomorph F).trans
    ((CellPosets.frontierHomeomorph F.cell).trans (CellPosets.sphereNormHomeomorph F.dim).symm)⟩

variable [Nonempty X] [RelCWComplex.Finite (univ : Set X)] {l : List (FacePoset X)} {d : ℕ}

/-- The barycentric subdivision of a shellable regular CW complex with maximal cells of dimension
`d` is shellable of dimension `d`. -/
theorem IsCWShelling.isShellable_orderComplex (h : IsCWShelling univ l)
    (hmax : ∀ F : FacePoset X, IsMax F → F.dim = d) :
    (orderComplex (FacePoset X)).toPreAbstractSimplicialComplex.IsShellable d := by
  have : Finite (FacePoset X) := finite_iff.mp inferInstance
  exact isShellable_iff_isNonpureShellable.mpr
    ⟨h.isNonpureShellable_orderComplex, isSphereRank_dim.isPure_orderComplex hmax⟩

/-- **Pure shellable regular CW complexes are wedges of spheres of one dimension** (A. Björner,
1984). A nonempty finite regular CW complex with a shelling, in which all maximal cells have the
dimension `d`, is homotopy equivalent to a wedge of finitely many spheres of dimension `d`. -/
theorem IsCWShelling.exists_homotopyEquiv_sphereWedge_of_forall_dim (h : IsCWShelling univ l)
    (hmax : ∀ F : FacePoset X, IsMax F → F.dim = d) : ∃ (J : Type u) (_ : Finite J),
      Nonempty (X ≃ₕ TopCat.sphereWedge.{u} fun _ : J => d) := by
  have : Finite (FacePoset X) := finite_iff.mp inferInstance
  obtain ⟨J, hJ, dim', h1, h2⟩ := h.exists_homotopyEquiv_sphereWedge
  have hdim : dim' = fun _ => d := funext fun j => by
    obtain ⟨c, hc, hcard⟩ := h1 j
    obtain ⟨c', hc', hsub, hcard'⟩ := isPure_iff.mp (isSphereRank_dim.isPure_orderComplex hmax) c
      (mem_orderComplex_iff.mpr ⟨Finset.card_pos.mp (by omega), hc.1⟩)
    have h3 := hc.2 (mem_orderComplex_iff.mp hc').2 (Finset.coe_subset.mpr hsub)
    rw [Finset.coe_inj.mp h3, hcard'] at hcard
    omega
  exact ⟨J, hJ, hdim ▸ h2⟩

/-- **Shellable closed pseudomanifolds are spheres** (G. Danaraj and V. Klee, 1974; A. Björner,
1984). Let `X` be a finite regular CW complex with a shelling, such that the maximal cells have the
dimension `d ≥ 1` and every cell of dimension `d - 1` lies in exactly two cells of dimension `d`.
Then `X` is homeomorphic to the sphere of dimension `d`. -/
theorem IsCWShelling.nonempty_homeomorph_sphere (h : IsCWShelling univ l) (hd : 1 ≤ d)
    (hmax : ∀ F : FacePoset X, IsMax F → F.dim = d)
    (h2 : ∀ F : FacePoset X, F.dim + 1 = d → (Ioi F).encard = 2) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  have : Finite (FacePoset X) := finite_iff.mp inferInstance
  have hne : (orderComplex (FacePoset X)).toPreAbstractSimplicialComplex ≠ ⊥ := fun h' => by
    obtain ⟨x⟩ := ‹Nonempty X›
    have := (orderComplex (FacePoset X)).singleton_mem (carrier x)
    exact (h' ▸ this : _ ∈ (⊥ : PreAbstractSimplicialComplex (FacePoset X)))
  have hS := IsShellable.isCombinatorialSphere_of_isClosedWeakPseudomanifold hd hne
    (h.isShellable_orderComplex hmax)
    (isSphereRank_dim.isClosedWeakPseudomanifold_orderComplex hmax hd h2)
  obtain ⟨e⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hS
  exact ⟨(realizationHomeomorph X).symm.trans ((Nerve.realizationHomeomorph _).trans e)⟩

/-- **Shellable pseudomanifolds with boundary are balls** (G. Danaraj and V. Klee, 1974; A. Björner,
1984). Let `X` be a finite regular CW complex with a shelling, such that the maximal cells have the
dimension `d ≥ 1`, every cell of dimension `d - 1` lies in at most two cells of dimension `d` and
some such cell lies in only one. Then `X` is homeomorphic to the closed ball of dimension `d`. -/
theorem IsCWShelling.nonempty_homeomorph_closedBall (h : IsCWShelling univ l) (hd : 1 ≤ d)
    (hmax : ∀ F : FacePoset X, IsMax F → F.dim = d)
    (h2 : ∀ F : FacePoset X, F.dim + 1 = d → (Ioi F).encard ≤ 2)
    (h1 : ∃ F : FacePoset X, F.dim + 1 = d ∧ (Ioi F).encard = 1) :
    Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  have : Finite (FacePoset X) := finite_iff.mp inferInstance
  obtain ⟨F, hF, hF1⟩ := h1
  obtain ⟨c, hc⟩ := isSphereRank_dim.exists_isBoundaryRidge hmax hd hF hF1
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_of_isCombinatorialBall
    (isCombinatorialBall_of_isShellable hd (h.isShellable_orderComplex hmax)
      (isSphereRank_dim.isWeakPseudomanifold_orderComplex hmax hd h2) hc)
  exact ⟨(realizationHomeomorph X).symm.trans ((Nerve.realizationHomeomorph _).trans e)⟩

end CW

end TopComb.CellShelling
