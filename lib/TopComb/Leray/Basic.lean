module

public import TopComb.Leray.VertexSequence
public import Mathlib.Data.ENat.Lattice

/-!
# Leray numbers

A simplicial complex is given as a family `S : Set (Finset α)` closed under subsets
(`IsLowerSet S`); the empty set is a face of every nonempty complex. Its reduced homology is that of
the set-indexed chains of `TopComb.SetChain`: `SetChain.HZero R S i` says that `H̃ᵢ(S; R) = 0`.

* `TopComb.Leray.induced S W`: the subcomplex induced on the vertex set `W`;
* `TopComb.Leray.link S σ`: the link of a set `σ` of vertices;
* `TopComb.Leray.IsLeray R d S`: **`S` is `d`-Leray** over `R` if `H̃ᵢ(S[W]; R) = 0` for all finite
  sets `W` of vertices and all `i ≥ d`;
* `TopComb.Leray.lerayNumber R S`: the **Leray number**, the least `d` such that `S` is `d`-Leray,
  as an element of `ℕ∞`; `TopComb.Leray.lerayNumber_le_iff`;
* `TopComb.Leray.IsLeray.vertexDeletion`, `TopComb.Leray.IsLeray.link`: induced subcomplexes and
  links of `d`-Leray complexes are `d`-Leray;
* `TopComb.Leray.isLeray_iff_link`: **a finite complex is `d`-Leray if and only if
  `H̃ᵢ(lk σ; R) = 0` for all faces `σ` and all `i ≥ d`**;
* `TopComb.Leray.IsLeray.mem_of_forall_card_le`: **the Helly property**: if every subset of `W` with
  at most `d + 1` elements is a face of the `d`-Leray complex `S`, then `W` is a face.

## References

* G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch. Math. 26 (1975), 317–321.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
* G. Kalai, R. Meshulam, *Intersections of Leray complexes and regularity of monomial ideals*,
  J. Combin. Theory Ser. A 113 (2006), 1586–1592, arXiv:math/0601745.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

/-! ### Induced subcomplexes and links -/

/-- The subcomplex of `S` induced on the vertex set `W`: the faces contained in `W`. For
precomplexes see `TopComb.Nerve.fullSub`, and `TopComb.FaceRing.restrictFaces` with the empty
face. -/
def induced (S : Set (Finset α)) (W : Finset α) : Set (Finset α) := {s | s ∈ S ∧ s ⊆ W}

theorem mem_induced {S : Set (Finset α)} {W s : Finset α} : s ∈ induced S W ↔ s ∈ S ∧ s ⊆ W :=
  Iff.rfl

theorem induced_subset {S : Set (Finset α)} {W : Finset α} : induced S W ⊆ S := fun _ hs => hs.1

theorem isLowerSet_induced {S : Set (Finset α)} (hS : IsLowerSet S) (W : Finset α) :
    IsLowerSet (induced S W) := fun _ _ hba ha => ⟨hS hba ha.1, hba.trans ha.2⟩

theorem finite_induced (S : Set (Finset α)) (W : Finset α) : (induced S W).Finite := by
  classical
  exact (W.powerset.finite_toSet).subset fun s hs => mem_coe.2 (mem_powerset.2 hs.2)

theorem induced_union (S T : Set (Finset α)) (W : Finset α) :
    induced (S ∪ T) W = induced S W ∪ induced T W := by
  ext s
  simp only [mem_induced, Set.mem_union, or_and_right]

theorem induced_inter (S T : Set (Finset α)) (W : Finset α) :
    induced (S ∩ T) W = induced S W ∩ induced T W := by
  ext s
  simp only [mem_induced, Set.mem_inter_iff]
  tauto

section Link

variable [DecidableEq α]

theorem induced_induced (S : Set (Finset α)) (W W' : Finset α) :
    induced (induced S W) W' = induced S (W ∩ W') := by
  ext s
  simp only [mem_induced, subset_inter_iff, and_assoc]

/-- The link of a set `σ` of vertices: the sets `s` disjoint from `σ` such that `s ∪ σ` is a face.
For precomplexes this is `PreAbstractSimplicialComplex.link`, with the empty face. -/
def link (S : Set (Finset α)) (σ : Finset α) : Set (Finset α) := {s | Disjoint s σ ∧ s ∪ σ ∈ S}

theorem mem_link {S : Set (Finset α)} {σ s : Finset α} :
    s ∈ link S σ ↔ Disjoint s σ ∧ s ∪ σ ∈ S := Iff.rfl

theorem isLowerSet_link {S : Set (Finset α)} (hS : IsLowerSet S) (σ : Finset α) :
    IsLowerSet (link S σ) :=
  fun _ _ hba ha => ⟨ha.1.mono_left hba, hS (union_subset_union_left hba) ha.2⟩

theorem link_subset {S : Set (Finset α)} (hS : IsLowerSet S) (σ : Finset α) : link S σ ⊆ S :=
  fun _ hs => hS subset_union_left hs.2

@[simp] theorem link_empty (S : Set (Finset α)) : link S ∅ = S := by
  ext s
  simp [mem_link]

theorem link_union (S T : Set (Finset α)) (σ : Finset α) :
    link (S ∪ T) σ = link S σ ∪ link T σ := by
  ext s
  simp only [mem_link, Set.mem_union]
  tauto

theorem link_inter (S T : Set (Finset α)) (σ : Finset α) :
    link (S ∩ T) σ = link S σ ∩ link T σ := by
  ext s
  simp only [mem_link, Set.mem_inter_iff]
  tauto

/-- The link in an induced subcomplex. -/
theorem link_induced {S : Set (Finset α)} {W σ : Finset α} (hσ : σ ⊆ W) :
    link (induced S W) σ = induced (link S σ) W := by
  ext s
  simp only [mem_link, mem_induced, union_subset_iff, and_iff_left hσ, and_assoc]

/-- The links of `S` are empty at sets that are not faces. -/
theorem link_eq_empty {S : Set (Finset α)} (hS : IsLowerSet S) {σ : Finset α} (hσ : σ ∉ S) :
    link S σ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hs => hσ (hS subset_union_right hs.2)

end Link

variable [LinearOrder α]

theorem vertexLink_eq_link (S : Set (Finset α)) (v : α) : vertexLink S v = link S {v} := by
  ext s
  rw [mem_vertexLink, mem_link, disjoint_singleton_right, union_comm, insert_eq]

/-- The link of a set is an iterated link of vertices. -/
theorem link_insert {S : Set (Finset α)} {v : α} {σ : Finset α} (hv : v ∉ σ) :
    link S (insert v σ) = vertexLink (link S σ) v := by
  ext s
  simp only [mem_link, mem_vertexLink, disjoint_insert_right, disjoint_insert_left, hv,
    not_false_eq_true, true_and, insert_union, union_insert, and_assoc]

omit [LinearOrder α] in
theorem vertexDeletion_eq_self {S : Set (Finset α)} {v : α} (h : ∀ s ∈ S, v ∉ s) :
    vertexDeletion S v = S :=
  Set.Subset.antisymm vertexDeletion_subset fun s hs => ⟨hs, h s hs⟩

theorem vertexDeletion_induced (S : Set (Finset α)) (W : Finset α) (v : α) :
    vertexDeletion (induced S W) v = induced S (W.erase v) := by
  ext s
  simp only [mem_vertexDeletion, mem_induced, subset_erase, and_assoc]

theorem induced_vertexDeletion (S : Set (Finset α)) (W : Finset α) (v : α) :
    induced (vertexDeletion S v) W = induced S (W.erase v) := by
  ext s
  simp only [mem_vertexDeletion, mem_induced, subset_erase, and_assoc]
  tauto

theorem vertexLink_induced_insert (S : Set (Finset α)) (W : Finset α) (v : α) :
    vertexLink (induced S (insert v W)) v = induced (vertexLink S v) W := by
  ext s
  simp only [mem_vertexLink, mem_induced, insert_subset_iff, mem_insert_self, true_and, and_assoc]
  refine and_congr_right fun hv => and_congr_right fun _ => ?_
  exact ⟨fun h x hx => (mem_insert.1 (h hx)).resolve_left fun h' => hv (h' ▸ hx),
    fun h => h.trans (subset_insert v W)⟩

theorem vertexLink_vertexDeletion (S : Set (Finset α)) {v w : α} (h : v ≠ w) :
    vertexLink (vertexDeletion S v) w = vertexDeletion (vertexLink S w) v := by
  ext s
  simp only [mem_vertexLink, mem_vertexDeletion, mem_insert, not_or, and_assoc]
  tauto

/-! ### Leray complexes -/

variable (R : Type*) [CommRing R]

/-- The complex `S` is **`d`-Leray** over `R` if the reduced homology with coefficients in `R` of
every subcomplex induced on a finite set of vertices vanishes in all degrees at least `d`. -/
def IsLeray (d : ℕ) (S : Set (Finset α)) : Prop :=
  ∀ (W : Finset α) (i : ℕ), d ≤ i → HZero R (induced S W) i

/-- The **Leray number** of `S` over `R`: the least `d` such that `S` is `d`-Leray, and `⊤` if there
is no such `d`. -/
def lerayNumber (S : Set (Finset α)) : ℕ∞ := ⨅ (d : ℕ) (_ : IsLeray R d S), (d : ℕ∞)

variable {R} {S : Set (Finset α)} {d : ℕ}

theorem isLeray_iff_acyc :
    IsLeray R d S ↔ ∀ (W : Finset α) (n : ℕ), d < n → Acyc R (induced S W) n := by
  constructor
  · intro h W n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hn
    exact h W (d + i) (Nat.le_add_right d i)
  · exact fun h W i hi => h W (i + 1) (Nat.lt_succ_of_le hi)

theorem IsLeray.acyc (h : IsLeray R d S) (W : Finset α) {n : ℕ} (hn : d < n) :
    Acyc R (induced S W) n := isLeray_iff_acyc.1 h W n hn

theorem IsLeray.mono (h : IsLeray R d S) {d' : ℕ} (hd : d ≤ d') : IsLeray R d' S :=
  fun W i hi => h W i (hd.trans hi)

theorem lerayNumber_le_iff : lerayNumber R S ≤ d ↔ IsLeray R d S := by
  constructor
  · intro h
    by_contra hd
    have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ lerayNumber R S := le_iInf₂ fun d' h' => by
      rw [Nat.cast_le]
      by_contra hlt
      exact hd (h'.mono (by omega))
    have h2 := h1.trans h
    rw [Nat.cast_le] at h2
    omega
  · exact fun h => iInf₂_le d h

theorem IsLeray.lerayNumber_le (h : IsLeray R d S) : lerayNumber R S ≤ d := lerayNumber_le_iff.2 h

theorem exists_lerayNumber_eq (h : lerayNumber R S ≠ ⊤) :
    ∃ d : ℕ, lerayNumber R S = d ∧ IsLeray R d S := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  exact ⟨d, hd.symm, lerayNumber_le_iff.1 hd.symm.le⟩

/-- The homology of a `d`-Leray complex vanishes in all degrees at least `d`, also if there are
infinitely many vertices. -/
theorem IsLeray.hZero (h : IsLeray R d S) {i : ℕ} (hi : d ≤ i) : HZero R S i := by
  classical
  intro z hz hbz
  obtain ⟨y, hy, hyz⟩ := h (z.support.biUnion id) i hi z ((supp_iff R).2 fun s hs =>
    ⟨⟨((supp_iff R).1 hz s hs).1, subset_biUnion_of_mem id (Finsupp.mem_support_iff.2 hs)⟩,
      ((supp_iff R).1 hz s hs).2⟩) hbz
  exact ⟨y, supp_mono R induced_subset hy, hyz⟩

/-! ### Induced subcomplexes and links -/

omit [LinearOrder α] in
theorem isLowerSet_iff_forall_subset :
    IsLowerSet S ↔ ∀ s ∈ S, ∀ t ⊆ s, t ∈ S :=
  ⟨fun h _ hs _ ht => h ht hs, fun h _ _ hba ha => h _ ha _ hba⟩

/-- Induced subcomplexes of `d`-Leray complexes are `d`-Leray. -/
theorem IsLeray.induced (h : IsLeray R d S) (W : Finset α) : IsLeray R d (induced S W) :=
  fun W' i hi => by rw [induced_induced]; exact h _ i hi

theorem lerayNumber_induced_le (S : Set (Finset α)) (W : Finset α) :
    lerayNumber R (induced S W) ≤ lerayNumber R S :=
  le_iInf₂ fun _ hd => (hd.induced W).lerayNumber_le

theorem IsLeray.vertexDeletion (h : IsLeray R d S) (v : α) : IsLeray R d (vertexDeletion S v) :=
  fun W i hi => by rw [induced_vertexDeletion]; exact h _ i hi

/-- The links of the vertices of a `d`-Leray complex are `d`-Leray. -/
theorem IsLeray.vertexLink (hS : IsLowerSet S) (h : IsLeray R d S) (v : α) :
    IsLeray R d (vertexLink S v) := by
  rw [isLeray_iff_acyc] at h ⊢
  intro W n hn
  rw [← vertexLink_induced_insert]
  refine acyc_vertexLink (isLowerSet_induced hS _) (h _ _ (hn.trans n.lt_succ_self)) ?_
  rw [vertexDeletion_induced]
  exact h _ _ hn

/-- **The links of a `d`-Leray complex are `d`-Leray.** -/
theorem IsLeray.link (hS : IsLowerSet S) (h : IsLeray R d S) (σ : Finset α) :
    IsLeray R d (link S σ) := by
  induction σ using Finset.induction_on with
  | empty => rwa [link_empty]
  | insert v σ hv ih =>
    rw [link_insert hv]
    exact IsLeray.vertexLink (isLowerSet_link hS σ) ih v

theorem lerayNumber_link_le (hS : IsLowerSet S) (σ : Finset α) :
    lerayNumber R (link S σ) ≤ lerayNumber R S :=
  le_iInf₂ fun _ hd => (hd.link hS σ).lerayNumber_le

/-- If the homology of all links of a finite complex vanishes in degrees at least `d`, the same
holds after the deletion of finitely many vertices. -/
theorem hZero_induced_of_link (hS : IsLowerSet S)
    (h : ∀ σ ∈ S, ∀ n, d < n → Acyc R (link S σ) n) (U : Finset α) :
    ∀ σ ∈ {s | s ∈ S ∧ Disjoint s U}, ∀ n, d < n →
      Acyc R {s | s ∈ link S σ ∧ Disjoint s U} n := by
  induction U using Finset.induction_on with
  | empty => simpa using h
  | insert v U hv ih =>
    rintro σ ⟨hσ, hσU⟩ n hn
    rw [disjoint_insert_right] at hσU
    have hL : IsLowerSet {s | s ∈ Leray.link S σ ∧ Disjoint s U} := fun s t hts hs =>
      ⟨isLowerSet_link hS σ hts hs.1, hs.2.mono_left hts⟩
    have h1 : {s | s ∈ Leray.link S σ ∧ Disjoint s (insert v U)} =
        Leray.vertexDeletion {s | s ∈ Leray.link S σ ∧ Disjoint s U} v := by
      ext s
      simp only [Set.mem_ofPred_eq, mem_vertexDeletion, disjoint_insert_right]
      tauto
    rw [h1]
    refine acyc_vertexDeletion hL (ih σ ⟨hσ, hσU.2⟩ n hn) ?_
    have h2 : Leray.vertexLink {s | s ∈ Leray.link S σ ∧ Disjoint s U} v =
        {s | s ∈ Leray.link S (insert v σ) ∧ Disjoint s U} := by
      ext s
      rw [link_insert hσU.1]
      simp only [Set.mem_ofPred_eq, mem_vertexLink, disjoint_insert_left, hv, not_false_eq_true,
        true_and, and_assoc]
    rw [h2]
    by_cases hvS : insert v σ ∈ S
    · exact ih _ ⟨hvS, disjoint_insert_left.2 ⟨hv, hσU.2⟩⟩ n hn
    · rw [link_eq_empty hS hvS]
      intro z hz _
      refine ⟨0, supp_zero R _ _, ?_⟩
      ext s
      rw [map_zero]
      by_contra hs
      exact ((supp_iff R).1 hz s (Ne.symm hs)).1.1

/-- **Leray complexes and links.** A finite complex is `d`-Leray if and only if the reduced homology
of the link of each of its faces (the complex itself is the link of the empty face) vanishes in all
degrees at least `d`. -/
theorem isLeray_iff_link (hS : IsLowerSet S) (hfin : S.Finite) :
    IsLeray R d S ↔ ∀ σ ∈ S, ∀ i, d ≤ i → HZero R (link S σ) i := by
  classical
  constructor
  · exact fun h σ _ i hi => (h.link hS σ).hZero hi
  · intro h
    rw [isLeray_iff_acyc]
    intro W n hn
    have h' : ∀ σ ∈ S, ∀ n, d < n → Acyc R (Leray.link S σ) n := fun σ hσ n hn => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hn
      exact h σ hσ (d + i) (Nat.le_add_right d i)
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact acyc_of_card_ne fun s hs => absurd hs.1 (Set.notMem_empty s)
    let V := hfin.toFinset.biUnion id
    have key := hZero_induced_of_link hS h' (V \ W) ∅ ⟨hS (empty_subset s₀) hs₀,
      disjoint_empty_left _⟩ n hn
    have heq : {s | s ∈ Leray.link S ∅ ∧ Disjoint s (V \ W)} = Leray.induced S W := by
      ext s
      rw [link_empty]
      refine and_congr_right fun hs => ⟨fun h x hx => ?_, fun h => ?_⟩
      · by_contra hxW
        exact Finset.disjoint_left.1 h hx (mem_sdiff.2
          ⟨mem_biUnion.2 ⟨s, hfin.mem_toFinset.2 hs, hx⟩, hxW⟩)
      · exact Finset.disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (h hx)
    rwa [heq] at key

/-! ### Examples and the Helly property -/

/-- The complex without faces is `0`-Leray. -/
theorem isLeray_empty : IsLeray R d (∅ : Set (Finset α)) :=
  fun _ _ _ => acyc_of_card_ne fun s hs => absurd hs.1 (Set.notMem_empty s)

/-- A complex all of whose faces have at most `d` vertices is `d`-Leray. -/
theorem isLeray_of_card_le (h : ∀ s ∈ S, #s ≤ d) : IsLeray R d S :=
  fun _ _ hi => acyc_of_card_ne fun s hs => by have := h s hs.1; omega

/-- A complex with finitely many vertices has a finite Leray number. -/
theorem lerayNumber_ne_top [Finite α] : lerayNumber R S ≠ ⊤ := by
  have := Fintype.ofFinite α
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card α))
    (isLeray_of_card_le fun s _ => card_le_univ s).lerayNumber_le

/-- The boundary of a face with at least one vertex is not zero. -/
theorem bdFace_ne_zero [Nontrivial R] {s : Finset α} (hs : s.Nonempty) : bdFace R s ≠ 0 := by
  obtain ⟨v, hv⟩ := hs
  intro h
  have h1 := DFunLike.congr_fun h (s.erase v)
  rw [bdFace_apply, Finset.sum_eq_single_of_mem v hv] at h1
  · rw [ite_eq_left rfl] at h1
    exact ((isUnit_neg_one (α := R)).pow _).ne_zero h1
  · intro w hw hwv
    refine ite_eq_right fun h2 => ?_
    have : w ∈ s.erase v := mem_erase.2 ⟨hwv, hw⟩
    rw [← h2] at this
    exact notMem_erase w s this

/-- **Helly's theorem for Leray complexes.** Let `S` be a `d`-Leray complex over a nonzero ring. If
every subset of `W` with at most `d + 1` elements is a face of `S`, then `W` is a face of `S`. In
other words, the minimal nonfaces of `S` have at most `d + 1` vertices. -/
theorem IsLeray.mem_of_forall_card_le [Nontrivial R] (h : IsLeray R d S) {W : Finset α}
    (hW : ∀ s ⊆ W, #s ≤ d + 1 → s ∈ S) : W ∈ S := by
  classical
  by_contra hWS
  -- a minimal nonface `T ⊆ W`
  obtain ⟨T, hT, hmin⟩ := (W.powerset.filter (· ∉ S)).exists_minimal
    ⟨W, mem_filter.2 ⟨mem_powerset_self W, hWS⟩⟩
  obtain ⟨hTW, hTS⟩ := mem_filter.1 hT
  rw [mem_powerset] at hTW
  have hcard : d + 1 < #T := by
    by_contra hc
    exact hTS (hW T hTW (not_lt.1 hc))
  have hsub : ∀ t ⊂ T, t ∈ S := fun t ht => by
    by_contra htS
    exact ht.2 (hmin (mem_filter.2 ⟨mem_powerset.2 (ht.1.trans hTW), htS⟩) ht.1)
  obtain ⟨n, hn⟩ : ∃ n, #T = n + 1 := ⟨#T - 1, by omega⟩
  have hz : supp R (Leray.induced S T) n (bdFace R T) := by
    unfold supp bdFace
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported R _ ⟨⟨hsub _ (erase_ssubset hv), erase_subset v T⟩, ?_⟩
    rw [card_erase_of_mem hv, hn]; rfl
  obtain ⟨y, hy, hyz⟩ := h.acyc T (n := n) (by omega) _ hz (bd_bdFace R T)
  have hy0 : y = 0 := by
    ext s
    by_contra hs
    obtain ⟨h1, h2⟩ := (supp_iff R).1 hy s hs
    exact hTS (eq_of_subset_of_card_le h1.2 (by omega) ▸ h1.1)
  rw [hy0, map_zero] at hyz
  exact bdFace_ne_zero (R := R) (card_pos.1 (by omega)) hyz.symm

end TopComb.Leray
