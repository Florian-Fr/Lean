module

public import TopComb.CohenMacaulay.Poset
public import TopComb.FaceRingLocalCohomology.Gorenstein
public import TopComb.HomologicalConnectivity.Basic
public import TopComb.LocalHomology.Balls

/-!
# Removal of vertices from homology spheres, and free faces

Let `K` be a triangulated homology sphere of dimension `n`, let `W` be a set of vertices and let `L`
be the subcomplex of the faces without vertices in `W`. If the faces with all vertices in `W` have
at most `c` vertices, then the reduced homology of `L` vanishes in the degrees below `n - c`, by
`TopComb.IsAcyclicBelow.of_links_of_card_le`. By Alexander duality the homology in the degree
`n - c` is the cohomology of the complex on `W` in its top degree `c - 1`. This group vanishes
when every face with `c` vertices in `W` has a free facet, one that lies in no other face with `c`
vertices in `W`:

* `TopComb.IsGorensteinStar.isAcyclicBelow_of_free_facets`: in this case the reduced homology of `L`
  vanishes in the degrees at most `n - c`.

The proof does not use a duality theorem. It removes from the poset of the faces of `K`, whose order
complex is again a homology sphere, first the faces in `W` that are neither faces with `c` vertices
nor the chosen free facets, then the faces with `c` vertices in `W`, whose links in the remaining
order complex are cones, then the free facets, whose links are homology spheres without one vertex,
and at last the faces that have vertices in `W` and outside `W`, whose links are cones.

Also:
* `TopComb.IsAcyclicBelow.fullSub_diff`: removal of an antichain from a poset;
* `TopComb.isAcyclicBelow_iff_of_homeomorph`: homological connectivity is a topological invariant;
* `TopComb.isAcyclicBelow_orderComplex_face_iff`: the barycentric subdivision.

These statements are used for Lemma 3.2 of arXiv:2609.12483 in the simplicial-ball case.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley, 1984.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
  PreAbstractSimplicialComplex TopComb.Nerve TopComb.FaceRingLocalCohomology

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Order complexes of subsets of a poset -/

section Poset

variable {R : Type*} [CommRing R] {X : Type*} [PartialOrder X] {m : ℕ}

/-- The order complex of a set with a point comparable to all others has no reduced homology. -/
theorem isAcyclicBelow_fullSub_of_comparable [DecidableEq X] {S : Set X} {c : X} (hc : c ∈ S)
    (h : ∀ y ∈ S, y ≤ c ∨ c ≤ y) (m : ℕ) : IsAcyclicBelow R Δ[S] m := by
  have hcone := isCone_fullSub_orderComplex hc h
  exact isAcyclicBelow_of_cone_homologicalConnectivity hcone.apex_mem (fun s hs => hcone.insert_mem hs) m

/-- **Removal of an antichain.** Let `W` be a set of pairwise incomparable elements. If the reduced
homology of the order complex of `S` and, for each `w ∈ W ∩ S`, that of the order complex of the
elements of `S` below or above `w` vanish in the degrees below `m - 1`, the same holds for the order
complex of `S ∖ W`. -/
theorem IsAcyclicBelow.fullSub_diff [DecidableEq X] {S W : Set X}
    (hW : ∀ v ∈ W, ∀ w ∈ W, v ≤ w → v = w) (h : IsAcyclicBelow R Δ[S] m)
    (hl : ∀ w ∈ W, w ∈ S → IsAcyclicBelow R Δ[{y | y ∈ S ∧ (y < w ∨ w < y)}] m) :
    IsAcyclicBelow R Δ[S \ W] m := by
  refine h.deletion (W := W) (fun τ => ?_) (fun τ hτ v hv w hw hvW hwW => ?_) fun x hx hxS => ?_
  · rw [mem_fullSub_orderComplex, mem_fullSub_orderComplex, and_assoc, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩,
      fun h p hp => ⟨h.1 p hp, h.2 p hp⟩⟩
  · obtain ⟨-, hch, -⟩ := mem_fullSub_orderComplex.1 hτ
    exact (hch v hv w hw).elim (hW v hvW w hwW) fun h => (hW w hwW v hvW h).symm
  · have hxS' : x ∈ S := (mem_fullSub_orderComplex.1 hxS).2.2 x (mem_singleton_self x)
    rw [link_fullSub_orderComplex hxS']
    exact hl x hx hxS'

end Poset

/-! ### Topological invariance -/

section Invariance

variable {k : Type} [Field k] {ι κ : Type*} [Finite ι] [Finite κ]

omit [Finite κ] in
theorem ne_bot_of_homeomorph {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (e : Nerve.Poly K ≃ₜ Nerve.Poly L) (hK : K ≠ ⊥) :
    L ≠ ⊥ := by
  classical
  rintro rfl
  have := Fintype.ofFinite ι
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hK
  obtain ⟨x, -⟩ := LocalHomology.exists_support_eq hσ
  exact notMem_bot (τ := (e x).1.1.support) (e x).2

/-- **Homological connectivity is a topological invariant** of finite complexes. -/
theorem isAcyclicBelow_iff_of_homeomorph {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (e : Nerve.Poly K ≃ₜ Nerve.Poly L) {m : ℕ} :
    IsAcyclicBelow k K m ↔ IsAcyclicBelow k L m := by
  rcases m with _ | m
  · exact iff_of_true isAcyclicBelow_zero isAcyclicBelow_zero
  by_cases hK : K = ⊥
  · have hL : L = ⊥ := by
      by_contra hL
      exact ne_bot_of_homeomorph e.symm hL hK
    subst hK hL
    refine iff_of_false (fun h => ?_) fun h => ?_ <;>
    · obtain ⟨s, hs⟩ := (h.mono (Nat.le_add_left 1 m)).exists_mem
      exact notMem_bot hs
  · obtain ⟨n, f, hf, ⟨e'⟩⟩ := LocalHomology.exists_relabel L
    rw [← LocalHomology.isHomologyAcyclicBelow_iff hK (e.trans e'),
      ← LocalHomology.isHomologyAcyclicBelow_iff (ne_bot_of_homeomorph e hK) e']

/-- **The barycentric subdivision** of a finite complex has vanishing reduced homology in the
degrees below `m - 1` if and only if the complex does. -/
theorem isAcyclicBelow_orderComplex_face_iff (K : AbstractSimplicialComplex ι) {m : ℕ} :
    IsAcyclicBelow k (orderComplex (TauCeti.SetLike.Face K)).toPreAbstractSimplicialComplex m ↔
      IsAcyclicBelow k K.toPreAbstractSimplicialComplex m := by
  classical
  exact isAcyclicBelow_iff_of_homeomorph (LocalHomology.subdivisionHomeomorph K)

end Invariance

/-! ### The poset of the faces -/

section Faces

variable {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)

/-- **Complete flags.** For every face `w` of `K` there is a chain of faces contained in `w`, with
`w` among them, that has a face with `i` vertices for every `i = 1, …, |w|`. -/
theorem exists_complete_flag (n : ℕ) : ∀ w : TauCeti.SetLike.Face K, w.1.card = n →
    ∃ σ : Finset (TauCeti.SetLike.Face K), (∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p) ∧
      (∀ p ∈ σ, p ≤ w) ∧ w ∈ σ ∧ (∀ i, 1 ≤ i → i ≤ n → ∃ p ∈ σ, p.1.card = i) ∧ σ.card = n := by
  classical
  induction n with
  | zero =>
    intro w hw
    exact absurd (card_pos.2 (K.isRelLowerSet_faces w.2).1) (by omega)
  | succ n ih =>
    intro w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨{w}, ?_, ?_, mem_singleton_self w, fun i h1 h2 => ⟨w, mem_singleton_self w, by omega⟩,
        card_singleton w⟩
      · intro p hp q hq
        rw [mem_singleton.1 hp, mem_singleton.1 hq]
        exact .inl le_rfl
      · intro p hp
        rw [mem_singleton.1 hp]
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces w.2).1
      have hc : (w.1.erase v).card = n := by rw [card_erase_of_mem hv, hw, Nat.add_sub_cancel]
      let w' : TauCeti.SetLike.Face K := ⟨w.1.erase v, (K.isRelLowerSet_faces w.2).2
        (erase_subset v w.1) (card_pos.1 (hc ▸ hn))⟩
      have hle : w' ≤ w := erase_subset v w.1
      obtain ⟨σ, h1, h2, h3, h4, h5⟩ := ih w' hc
      have hw' : w ∉ σ := fun h => by
        have : w.1.card ≤ (w.1.erase v).card := card_le_card (h2 w h)
        omega
      refine ⟨insert w σ, ?_, ?_, mem_insert_self w σ, fun i hi hin => ?_, ?_⟩
      · intro p hp q hq
        rcases mem_insert.1 hp with hp | hp <;> rcases mem_insert.1 hq with hq | hq
        · exact .inl (hp.trans hq.symm).le
        · exact .inr (((h2 q hq).trans hle).trans hp.ge)
        · exact .inl (((h2 p hp).trans hle).trans hq.ge)
        · exact h1 p hp q hq
      · intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact le_rfl
        · exact (h2 p hp).trans hle
      · rcases hin.lt_or_eq with h | rfl
        · obtain ⟨p, hp, hpi⟩ := h4 i hi (by omega)
          exact ⟨p, mem_insert_of_mem hp, hpi⟩
        · exact ⟨w, mem_insert_self w σ, hw⟩
      · rw [card_insert_of_notMem hw', h5]

/-! ### Removal of a set of vertices with free facets -/

variable {K} {k : Type} [Field k]

omit K [DecidableEq ι] in
/-- **Links in homology spheres without one vertex.** Let `S` be a homology sphere of dimension `n`
over a field, `σ` a face with at most `n` vertices and `t` a vertex. The reduced homology of the
subcomplex of the faces of the link of `σ` that do not contain `t` vanishes in the degrees below the
dimension `n - |σ|` of the link. -/
theorem IsGorensteinStar.isAcyclicBelow_link_deletion {α : Type*} [Finite α] [DecidableEq α]
    {S L : PreAbstractSimplicialComplex α} {n : ℕ} (h : IsGorensteinStar k S n) {σ : Finset α}
    (hσ : σ ∈ S) (hcard : σ.card ≤ n) (t : α)
    (hL : ∀ s, s ∈ L ↔ s ∈ link S σ ∧ t ∉ s) : IsAcyclicBelow k L (n + 1 - σ.card) := by
  have := Fintype.ofFinite α
  intro o j hj
  obtain rfl := Subsingleton.elim ‹DecidableEq α› o.toDecidableEq
  have hS := isSphereLike_augFaces_iff.2 h
  have hlink : augFaces L = linkAvoiding (augFaces S) σ {t} := by
    ext s
    rw [mem_linkAvoiding, disjoint_singleton_right, ← mem_augFaces_link (.inr hσ)]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [empty_mem_augFaces]
    · rw [mem_augFaces_of_nonempty hs, mem_augFaces_of_nonempty hs, hL]
  rw [hlink]
  have hle := FaceRingLocalCohomology.acyc_linkAvoiding (R := k) hS.isLowerSet hS.acyc {t} σ j
  have heq := hS.acyc_linkAvoiding (singleton_nonempty t) σ
  rw [card_singleton] at hle heq
  rcases (show j ≤ n - σ.card by omega).lt_or_eq with hlt | rfl
  · exact hle (by omega)
  · convert heq (by omega) using 1
    omega

/-- The links in the order complex of the faces of a homology sphere without one element. Let `w` be
a face with at most `n` vertices, and let `t` be a face. The reduced homology of the order complex
of the faces that contain `w` strictly and are different from `t` vanishes in the degrees below the
dimension `n - |w|` of the link of `w`. -/
theorem IsGorensteinStar.isAcyclicBelow_Ioi_diff [Finite ι]
    [DecidableEq (TauCeti.SetLike.Face K)] {n : ℕ}
    (h : IsGorensteinStar k
      (orderComplex (TauCeti.SetLike.Face K)).toPreAbstractSimplicialComplex n)
    (w t : TauCeti.SetLike.Face K) (hw : w.1.card ≤ n) :
    IsAcyclicBelow k Δ[{y | w < y ∧ y ≠ t}] (n + 1 - w.1.card) := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := exists_complete_flag K _ w rfl
  have hσ : σ ∈ (orderComplex (TauCeti.SetLike.Face K)).toPreAbstractSimplicialComplex :=
    mem_orderComplex_iff'.2 ⟨⟨w, h3⟩, h1⟩
  rw [← h5]
  refine h.isAcyclicBelow_link_deletion hσ (h5.trans_le hw) t fun s => ?_
  have hlk := link_fullSub_orderComplex_eq (S := Set.univ) (σ := σ) (.inr (by rwa [fullSub_univ]))
  rw [fullSub_univ] at hlk
  rw [hlk, mem_fullSub_orderComplex, mem_fullSub_orderComplex,
    and_assoc, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun hs => ⟨fun y hy => ⟨trivial,
    fun x hx => .inr ((h2 x hx).trans_lt (hs y hy).1)⟩, fun ht => (hs t ht).2 rfl⟩,
    fun ⟨hs, ht⟩ y hy => ⟨?_, fun hyt => ht (hyt ▸ hy)⟩⟩
  refine ((hs y hy).2 w h3).resolve_left fun hyw => ?_
  obtain ⟨x, hx, hxy⟩ := h4 y.1.card (card_pos.2 (K.isRelLowerSet_faces y.2).1)
    (card_le_card hyw.le)
  rcases (hs y hy).2 x hx with hlt | hlt
  · exact absurd (card_lt_card hlt) (by omega)
  · exact absurd (card_lt_card hlt) (by omega)

/-- **Free facets.** Let `K` be a homology sphere of dimension `n` over a field, `W` a set of
vertices and `c ≥ 2` a number such that the faces of `K` with all vertices in `W` have at most `c`
vertices. Suppose that every face `τ` with `c` vertices in `W` has a vertex `v` such that `τ` is the
only face with `c` vertices in `W` that contains `τ ∖ {v}`. Then the reduced homology of the
subcomplex `L` of the faces without vertices in `W` vanishes in the degrees at most `n - c`.

By Alexander duality this is the statement that the complex on `W` has no cohomology in its top
degree `c - 1`. For `c = 1` it does not hold: a circle without two points is not connected. -/
theorem IsGorensteinStar.isAcyclicBelow_of_free_facets [Finite ι] {n c : ℕ}
    (h : IsGorensteinStar k K.toPreAbstractSimplicialComplex n) {W : Set ι} (hc : 2 ≤ c)
    (hcard : ∀ τ ∈ K, (τ : Set ι) ⊆ W → τ.card ≤ c)
    (hfree : ∀ τ ∈ K, (τ : Set ι) ⊆ W → τ.card = c → ∃ v ∈ τ, ∀ τ' ∈ K, (τ' : Set ι) ⊆ W →
      τ'.card = c → τ.erase v ⊆ τ' → τ' = τ)
    {L : PreAbstractSimplicialComplex ι}
    (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ Disjoint (τ : Set ι) W) : IsAcyclicBelow k L (n + 2 - c) := by
  classical
  let F := TauCeti.SetLike.Face K
  have hne : ∀ x : F, x.1.Nonempty := fun x => (K.isRelLowerSet_faces x.2).1
  -- the faces in `W`, those with `c` vertices, and the chosen facets
  let A : Set F := {x | (x.1 : Set ι) ⊆ W}
  have hA : ∀ {x y : F}, x ≤ y → y ∈ A → x ∈ A := fun h hy => (coe_subset.2 h).trans hy
  let Top : Set F := {x | x ∈ A ∧ x.1.card = c}
  have hex : ∀ t ∈ Top, ∃ f : F, f < t ∧ f.1.card = c - 1 ∧ ∀ t' ∈ Top, f ≤ t' → t' = t := by
    rintro t ⟨ht, htc⟩
    obtain ⟨v, hv, h1⟩ := hfree t.1 t.2 ht htc
    have h2 : (t.1.erase v).card = c - 1 := by rw [card_erase_of_mem hv, htc]
    refine ⟨⟨t.1.erase v, (K.isRelLowerSet_faces t.2).2 (erase_subset v t.1)
      (card_pos.1 (by omega))⟩, erase_ssubset hv, h2, fun t' ht' hle => ?_⟩
    exact Subtype.ext (h1 t'.1 t'.2 ht'.1 ht'.2 hle)
  choose! f hf1 hf2 hf3 using hex
  let Fr : Set F := f '' Top
  have hFrA : Fr ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact hA (hf1 t ht).le ht.1
  have hFrc : ∀ x ∈ Fr, x.1.card = c - 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hf2 t ht
  have hanti : ∀ (V : Set F) (j : ℕ), (∀ x ∈ V, x.1.card = j) → ∀ v ∈ V, ∀ w ∈ V, v ≤ w → v = w :=
    fun V j hV v hv w hw hvw =>
      Subtype.ext (eq_of_subset_of_card_le hvw (by rw [hV v hv, hV w hw]))
  have hlt : ∀ {x y : F}, x < y → x.1.card < y.1.card := fun h => card_lt_card h
  have hG : IsGorensteinStar k (orderComplex F).toPreAbstractSimplicialComplex n :=
    (LocalHomology.isGorensteinStar_subdivision_iff K).2 h
  -- the faces in `W` that are neither faces with `c` vertices nor chosen facets
  have h1 : IsAcyclicBelow k Δ[{x : F | x ∈ A → x ∈ Top ∪ Fr}] (n + 2 - c) := by
    have hfin : Finite F := inferInstance
    let B : Finset F := (Set.toFinite {x : F | x ∈ A ∧ x ∉ Top ∪ Fr}).toFinset
    have hB : ∀ x, x ∈ B ↔ x ∈ A ∧ x ∉ Top ∪ Fr := fun x => Set.Finite.mem_toFinset _
    have h2 : IsAcyclicBelow k Δ[{x : F | x ∈ A → x ∈ Top ∪ Fr}] (n + 1 - (c - 1)) := by
      refine IsAcyclicBelow.of_links_of_card_le
        (K := (orderComplex F).toPreAbstractSimplicialComplex) (W := B) (fun τ => ?_)
        (fun τ hτ hτB => ?_) fun τ hτ _ => (hG.2 τ hτ).1
      · rw [mem_fullSub]
        refine and_congr_right fun _ => ⟨fun h => disjoint_left.2 fun x hx hxB => ?_,
          fun h x hx hxA => ?_⟩
        · exact ((hB x).1 hxB).2 (h hx ((hB x).1 hxB).1)
        · by_contra hx'
          exact disjoint_left.1 h hx ((hB x).2 ⟨hxA, hx'⟩)
      · obtain ⟨-, hch⟩ := mem_orderComplex_iff'.1 hτ
        have hinj : Set.InjOn (fun x : F => x.1.card) (τ : Set F) := fun x hx y hy hxy =>
          (hch x hx y hy).elim (fun h => Subtype.ext (eq_of_subset_of_card_le h hxy.ge))
            fun h => (Subtype.ext (eq_of_subset_of_card_le h hxy.le)).symm
        have hmaps : ∀ x ∈ τ, x.1.card ∈ Icc 1 (c - 1) := fun x hx => by
          obtain ⟨hxA, hx'⟩ := (hB x).1 (hτB hx)
          have h3 := hcard x.1 x.2 hxA
          have h4 : x.1.card ≠ c := fun h => hx' (.inl ⟨hxA, h⟩)
          have := card_pos.2 (hne x)
          exact mem_Icc.2 ⟨this, by omega⟩
        simpa using card_le_card_of_injOn _ hmaps hinj
    rwa [show n + 1 - (c - 1) = n + 2 - c by omega] at h2
  -- the faces with `c` vertices in `W`
  have h2 : IsAcyclicBelow k Δ[{x : F | x ∈ A → x ∈ Top ∪ Fr} \ Top] (n + 2 - c) := by
    refine h1.fullSub_diff (hanti Top c fun x hx => hx.2) fun t ht _ => ?_
    refine isAcyclicBelow_fullSub_of_comparable (c := f t) ?_ ?_ _
    · exact ⟨fun _ => .inr ⟨t, ht, rfl⟩, .inl (hf1 t ht)⟩
    rintro y ⟨hy, hyt | hty⟩
    · rcases hy (hA hyt.le ht.1) with h3 | ⟨t', ht', rfl⟩
      · have := hlt hyt
        rw [h3.2, ht.2] at this
        exact absurd this (lt_irrefl _)
      · rw [hf3 t' ht' t ht hyt.le]
        exact .inl le_rfl
    · exact .inr ((hf1 t ht).trans hty).le
  -- the chosen facets
  have h3 : IsAcyclicBelow k Δ[({x : F | x ∈ A → x ∈ Top ∪ Fr} \ Top) \ Fr] (n + 2 - c) := by
    refine h2.fullSub_diff (hanti Fr (c - 1) hFrc) fun w hw _ => ?_
    have hwc := hFrc w hw
    obtain ⟨t, ht, rfl⟩ := hw
    have h4 : {y | y ∈ {x : F | x ∈ A → x ∈ Top ∪ Fr} \ Top ∧ (y < f t ∨ f t < y)} =
        {y | f t < y ∧ y ≠ t} := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyT⟩, hyt | hty⟩
        · have h5 := (hy (hA hyt.le (hFrA ⟨t, ht, rfl⟩))).resolve_left hyT
          have := hlt hyt
          rw [hFrc y h5, hwc] at this
          exact absurd this (lt_irrefl _)
        · exact ⟨hty, fun h => hyT (h ▸ ht)⟩
      · rintro ⟨hty, hyt⟩
        have hyT : y ∉ Top := fun h => hyt (hf3 t ht y h hty.le)
        refine ⟨⟨fun hyA => ?_, hyT⟩, .inr hty⟩
        have := hlt hty
        have h5 := hcard y.1 y.2 hyA
        exact absurd ⟨hyA, by omega⟩ hyT
    rw [h4]
    by_cases hn : c - 1 ≤ n
    · have := hG.isAcyclicBelow_Ioi_diff (f t) t (hwc.trans_le hn)
      rwa [hwc, show n + 1 - (c - 1) = n + 2 - c by omega] at this
    · rw [show n + 2 - c = 0 by omega]
      exact isAcyclicBelow_zero
  -- the faces with vertices in `W` and outside `W`
  have h4 : ∀ i : ℕ, IsAcyclicBelow k
      Δ[{x : F | x ∉ A ∧ (Disjoint (x.1 : Set ι) W ∨ i ≤ x.1.card)}] (n + 2 - c) := by
    intro i
    induction i with
    | zero =>
      convert h3 using 2
      ext x
      have := @hFrA x
      have h5 : x ∈ Top → x ∈ A := fun h => h.1
      simp only [Set.mem_ofPred_eq, Nat.zero_le, or_true, and_true, Set.mem_sdiff, Set.mem_union]
      tauto
    | succ i ih =>
      have h5 := ih.fullSub_diff (W := {x : F | ¬ Disjoint (x.1 : Set ι) W ∧ x.1.card = i})
        (hanti _ i fun x hx => hx.2) fun w hw hwS => ?_
      · convert h5 using 2
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        have : i + 1 ≤ x.1.card ↔ i ≤ x.1.card ∧ x.1.card ≠ i := by omega
        rw [this]
        tauto
      · -- the part of `w` outside `W`
        obtain ⟨v, hv, hvW⟩ := Set.not_subset.1 hwS.1
        let u : F := ⟨w.1.filter (· ∉ W), (K.isRelLowerSet_faces w.2).2 (filter_subset _ _)
          ⟨v, mem_filter.2 ⟨hv, hvW⟩⟩⟩
        have hu : ∀ x ∈ u.1, x ∉ W := fun x hx => (mem_filter.1 hx).2
        have huw : u < w := by
          refine lt_of_le_of_ne (filter_subset _ _) fun h => hw.1 ?_
          rw [← h]
          exact Set.disjoint_left.2 hu
        refine isAcyclicBelow_fullSub_of_comparable (c := u) ?_ ?_ _
        · have hvu : v ∈ u.1 := mem_filter.2 ⟨hv, hvW⟩
          exact ⟨⟨fun h => hu v hvu (h hvu), .inl (Set.disjoint_left.2 hu)⟩, .inl huw⟩
        rintro y ⟨⟨-, hy⟩, hyw | hwy⟩
        · have h6 := hlt hyw
          rw [hw.2] at h6
          exact .inl fun x hx => mem_filter.2
            ⟨hyw.le hx, Set.disjoint_left.1 (hy.resolve_right (by omega)) hx⟩
        · exact .inr (huw.trans hwy).le
  -- the faces without vertices in `W`
  let j : {a : ι // ({a} : Finset ι) ∈ L} ↪ ι := Function.Embedding.subtype _
  let g : TauCeti.SetLike.Face (PreCx.toCx L) → F := fun s => ⟨s.1.map j, ((hL _).1 s.2).1⟩
  have hg : Function.Injective g := fun s t hst =>
    Subtype.ext (map_injective j (congrArg Subtype.val hst))
  have hgle : ∀ s t, g s ≤ g t ↔ s ≤ t := fun s t => map_subset_map
  have hmap : (orderComplex
      (TauCeti.SetLike.Face (PreCx.toCx L))).toPreAbstractSimplicialComplex.map g =
        Δ[{x : F | x ∉ A ∧ (Disjoint (x.1 : Set ι) W ∨ Nat.card ι + 1 ≤ x.1.card)}] := by
    refine SetLike.ext fun τ => ?_
    rw [mem_map_iff, mem_fullSub_orderComplex]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hσne, hch⟩ := mem_orderComplex_iff'.1 hσ
      refine ⟨hσne.image g, ?_, ?_⟩
      · simp only [forall_mem_image, hgle]
        exact hch
      · simp only [forall_mem_image]
        intro s _
        have h6 : Disjoint ((g s).1 : Set ι) W := ((hL _).1 s.2).2
        obtain ⟨v, hv⟩ := hne (g s)
        exact ⟨fun h => Set.disjoint_left.1 h6 hv (h hv), .inl h6⟩
    · rintro ⟨hτne, hch, hτ⟩
      have h6 : ∀ x ∈ τ, x ∈ Set.range g := fun x hx => by
        have hxL : x.1 ∈ L := (hL _).2 ⟨x.2, (hτ x hx).2.resolve_right fun h => by
          have := Fintype.ofFinite ι
          have := card_le_univ x.1
          rw [Nat.card_eq_fintype_card] at h
          omega⟩
        rw [← PreCx.toCx_map L, mem_map_iff] at hxL
        obtain ⟨s, hs, hsx⟩ := hxL
        exact ⟨⟨s, hs⟩, Subtype.ext ((map_eq_image _ _).trans hsx)⟩
      refine ⟨τ.preimage g hg.injOn, mem_orderComplex_iff'.2 ⟨?_, fun p hp q hq => ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := hτne
        obtain ⟨s, rfl⟩ := h6 x hx
        exact ⟨s, mem_preimage.2 hx⟩
      · rw [← hgle, ← hgle]
        exact hch _ (mem_preimage.1 hp) _ (mem_preimage.1 hq)
      · rw [image_preimage]
        exact filter_true_of_mem h6
  have h5 := h4 (Nat.card ι + 1)
  rw [← hmap, isAcyclicBelow_map_iff hg, isAcyclicBelow_orderComplex_face_iff] at h5
  rwa [← isAcyclicBelow_map_iff j.injective, PreCx.toCx_map L] at h5

end Faces

end TopComb
