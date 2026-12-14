module

public import TopComb.Connectivity.GlueComplex
public import TopComb.Connectivity.Polyhedron

/-!
# Independence complexes and their gluing reductions

For a graph `H` on `W` and a finite set `A` of vertices, `TopComb.IndCx.indPre H A` is the
independence complex of the subgraph of `H` induced on `A`, as a precomplex on `W`. Its
polyhedra live in the realization of `TopComb.IndCx.indCx H`, the independence complex of `H`.

* `TopComb.IndCx.isConnBelow_of_link`: **reduction 1** of A. Engström, *A local criterion for
  Tverberg graphs* (arXiv:1002.3447, §3): `Ind_A = Ind_{A ∖ x} ∪ cone_x Ind_{A ∖ N[x]}`, so if
  `Ind_{A ∖ x}` is `m`-connected and `Ind_{A ∖ N[x]}` is `(m - 1)`-connected, then `Ind_A` is
  `m`-connected.
* `TopComb.IndCx.isConnBelow_of_clique_nbhd`: **reduction 2** there (A. Björner, *Topological
  methods*, Lemma 10.4(ii)): if the neighbours of `x` in `A` form a clique and every
  `Ind_{A ∖ N[y]}`, `y` a neighbour of `x`, is `(m - 1)`-connected, then `Ind_A` is
  `m`-connected. It follows from reduction 1 by removing the neighbours of `x` one at a time.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex

namespace TopComb

namespace IndCx

variable {W : Type} (H : SimpleGraph W)

/-- The independence complex of the subgraph of `H` induced on `A`: the nonempty independent
subsets of `A`. -/
def indPre (A : Finset W) : PreAbstractSimplicialComplex W where
  faces := {σ | σ.Nonempty ∧ σ ⊆ A ∧ ∀ x ∈ σ, ∀ y ∈ σ, ¬ H.Adj x y}
  isRelLowerSet_faces := by
    rintro σ ⟨_, hA, hind⟩
    exact ⟨‹_›, fun τ hτ hτne => ⟨hτne, hτ.trans hA,
      fun x hx y hy => hind x (hτ hx) y (hτ hy)⟩⟩

/-- The independence complex of `H`. -/
def indCx : AbstractSimplicialComplex W where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, ¬ H.Adj x y}
  isRelLowerSet_faces := by
    rintro σ ⟨_, hind⟩
    exact ⟨‹_›, fun τ hτ hτne => ⟨hτne, fun x hx y hy => hind x (hτ hx) y (hτ hy)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    simp

variable {H}

theorem mem_indPre {A : Finset W} {σ : Finset W} :
    σ ∈ indPre H A ↔ σ.Nonempty ∧ σ ⊆ A ∧ ∀ x ∈ σ, ∀ y ∈ σ, ¬ H.Adj x y :=
  Iff.rfl

theorem indPre_le_indCx (A : Finset W) :
    indPre H A ≤ (indCx H).toPreAbstractSimplicialComplex :=
  fun _ hσ => (⟨hσ.1, hσ.2.2⟩ : _ ∈ indCx H)

theorem indPre_mono {A B : Finset W} (h : A ⊆ B) : indPre H A ≤ indPre H B :=
  fun _ hσ => ⟨hσ.1, hσ.2.1.trans h, hσ.2.2⟩

theorem indPre_inf [DecidableEq W] (A B : Finset W) :
    indPre H A ⊓ indPre H B = indPre H (A ∩ B) := by
  refine SetLike.ext fun σ => ?_
  change σ ∈ indPre H A ∧ σ ∈ indPre H B ↔ _
  exact ⟨fun ⟨ha, hb⟩ => ⟨ha.1, Finset.subset_inter ha.2.1 hb.2.1, ha.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1.trans Finset.inter_subset_left, h.2.2⟩,
      ⟨h.1, h.2.1.trans Finset.inter_subset_right, h.2.2⟩⟩⟩

theorem indPre_univ [Fintype W] :
    indPre H Finset.univ = (indCx H).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun σ => ?_
  exact ⟨fun h => (⟨h.1, h.2.2⟩ : σ ∈ indCx H), fun h => ⟨h.1, Finset.subset_univ _, h.2⟩⟩

/-- The polyhedron of an independence complex on a nonempty set is nonempty. -/
theorem nonempty_poly_indPre {A : Finset W} {x : W} (hx : x ∈ A) :
    Nonempty (poly (indCx H) (indPre H A)) := by
  refine ⟨⟨(indCx H).vertex x, ?_⟩⟩
  rw [mem_poly, support_vertex]
  exact ⟨Finset.singleton_nonempty x, by simpa using hx, by simp⟩

variable [DecidableEq W]

/-- An independence complex in which `x` has no neighbour is a cone with apex `x`. -/
theorem isCone_indPre {A : Finset W} {x : W} (hx : x ∈ A) (h : ∀ y ∈ A, ¬ H.Adj x y) :
    PreAbstractSimplicialComplex.IsCone (indPre H A) x where
  apex_mem := ⟨Finset.singleton_nonempty x, by simpa using hx, by simp⟩
  insert_mem := by
    rintro σ ⟨_, hsub, hind⟩
    refine ⟨Finset.insert_nonempty x σ, Finset.insert_subset hx hsub, ?_⟩
    simp only [Finset.mem_insert]
    rintro a (rfl | ha) b (rfl | hb)
    · exact H.loopless.irrefl _
    · exact h b (hsub hb)
    · exact fun hab => h a (hsub ha) hab.symm
    · exact hind a ha b hb

/-- An independence complex with a vertex without neighbours is `m`-connected for every `m`. -/
theorem isConnBelow_of_isolated {A : Finset W} {x : W} (hx : x ∈ A)
    (h : ∀ y ∈ A, ¬ H.Adj x y) (m : ℕ) : IsConnBelow m (poly (indCx H) (indPre H A)) :=
  isConnBelow_poly_of_isCone (indCx H) (indPre_le_indCx A) (isCone_indPre hx h) m

variable [DecidableRel H.Adj]

/-- **Reduction 1** of Engström (arXiv:1002.3447): deletion and link of a vertex. -/
theorem isConnBelow_of_link {A : Finset W} {x : W} (hx : x ∈ A) {m : ℕ}
    (hdel : IsConnBelow (m + 1) (poly (indCx H) (indPre H (A.erase x))))
    (hlink : IsConnBelow m
      (poly (indCx H) (indPre H (A.filter fun y => y ≠ x ∧ ¬ H.Adj x y)))) :
    IsConnBelow (m + 1) (poly (indCx H) (indPre H A)) := by
  classical
  set C := A.filter fun y => ¬ H.Adj x y
  have hcone : IsConnBelow (m + 1) (poly (indCx H) (indPre H C)) :=
    isConnBelow_of_isolated (Finset.mem_filter.2 ⟨hx, H.loopless.irrefl x⟩)
      (fun y hy => (Finset.mem_filter.1 hy).2) _
  have hsup : indPre H A = indPre H (A.erase x) ⊔ indPre H C := by
    refine SetLike.ext fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩
    · by_cases hxσ : x ∈ σ
      · right
        refine ⟨hσ.1, fun y hy => Finset.mem_filter.2 ⟨hσ.2.1 hy, hσ.2.2 x hxσ y hy⟩, hσ.2.2⟩
      · left
        exact ⟨hσ.1, fun y hy => Finset.mem_erase.2 ⟨fun h => hxσ (h ▸ hy), hσ.2.1 hy⟩,
          hσ.2.2⟩
    · rcases hσ with hσ | hσ
      · exact indPre_mono (Finset.erase_subset x A) hσ
      · exact indPre_mono (Finset.filter_subset _ A) hσ
  have hinf : indPre H (A.erase x) ⊓ indPre H C =
      indPre H (A.filter fun y => y ≠ x ∧ ¬ H.Adj x y) := by
    rw [indPre_inf]
    congr 1
    ext y
    simp only [C, Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
    tauto
  rw [hsup]
  exact isConnBelow_poly_sup (indCx H) hdel hcone (hinf ▸ hlink)

/-- **Reduction 2** of Engström (arXiv:1002.3447), Lemma 10.4(ii) of Björner's *Topological
methods* in connectivity form: if the neighbours of `x` in `A` form a clique and every
`Ind_{A ∖ N[y]}`, `y` such a neighbour, is `(m - 1)`-connected, then `Ind_A` is `m`-connected. -/
theorem isConnBelow_of_clique_nbhd {m : ℕ} {x : W} :
    ∀ (A : Finset W), x ∈ A →
      (∀ y ∈ A, ∀ z ∈ A, H.Adj x y → H.Adj x z → y ≠ z → H.Adj y z) →
      (∀ y ∈ A, H.Adj x y →
        IsConnBelow m (poly (indCx H) (indPre H (A.filter fun z => z ≠ y ∧ ¬ H.Adj y z)))) →
      IsConnBelow (m + 1) (poly (indCx H) (indPre H A)) := by
  classical
  intro A
  induction h : (A.filter fun y => H.Adj x y).card generalizing A with
  | zero =>
    intro hx _ _
    refine isConnBelow_of_isolated hx (fun y hy hxy => ?_) _
    have : y ∈ A.filter fun y => H.Adj x y := Finset.mem_filter.2 ⟨hy, hxy⟩
    rw [Finset.card_eq_zero] at h
    simp [h] at this
  | succ n ih =>
    intro hx hclique hlinks
    obtain ⟨y, hy⟩ : (A.filter fun y => H.Adj x y).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨hyA, hxy⟩ := Finset.mem_filter.1 hy
    refine isConnBelow_of_link hyA ?_ (hlinks y hyA hxy)
    have hxy' : x ≠ y := fun h => H.loopless.irrefl x (h ▸ hxy)
    refine ih (A.erase y) ?_ (Finset.mem_erase.2 ⟨hxy', hx⟩)
      (fun a ha b hb => hclique a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      (fun z hz hxz => ?_)
    · have : (A.erase y).filter (fun z => H.Adj x z) =
          (A.filter fun z => H.Adj x z).erase y := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [this, Finset.card_erase_of_mem hy, h]
      rfl
    · have hzA := Finset.mem_of_mem_erase hz
      have hzy : z ≠ y := Finset.ne_of_mem_erase hz
      have heq : (A.erase y).filter (fun a => a ≠ z ∧ ¬ H.Adj z a) =
          A.filter fun a => a ≠ z ∧ ¬ H.Adj z a := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · intro h
          refine ⟨⟨?_, h.1⟩, h.2⟩
          rintro rfl
          exact h.2.2 (hclique z hzA a hyA hxz hxy hzy)
      rw [heq]
      exact hlinks z hzA hxz

/-! ### The box product with a complete graph -/

section Box

variable {V : Type} (G : SimpleGraph V) (q : ℕ)

/-- The box product `G □ K_q` on the vertices `⟨v, i⟩` ("vertex `v` in part `i`"): two vertices
conflict if they are copies of one vertex of `G` in different parts, or copies of adjacent
vertices of `G` in the same part. Its independence complex is the `q`-fold deleted join of the
complex of the faces of a simplex that contain no edge of `G` (arXiv:1002.3447, §2). -/
def boxGraph : SimpleGraph (Σ _ : V, Fin q) where
  Adj a b := (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = b.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    (fun h => Or.inr ⟨G.adj_symm h.1, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) (fun h => G.loopless.irrefl _ h.1)⟩

variable {G q}

theorem boxGraph_adj {a b : Σ _ : V, Fin q} :
    (boxGraph G q).Adj a b ↔ (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = b.2) :=
  Iff.rfl

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (boxGraph G q).Adj :=
  fun _ _ => decidable_of_iff' _ boxGraph_adj

variable (G q) in
/-- Connectivity of the independence complex of `G □ K_q` induced on a set of vertices. -/
abbrev BoxConn (m : ℕ) (S : Finset (Σ _ : V, Fin q)) : Prop :=
  IsConnBelow m (poly (indCx (boxGraph G q)) (indPre (boxGraph G q) S))

variable [DecidableEq V]

/-- The number of copies of `z` in a set of vertices of `G □ K_q`. -/
def copies (S : Finset (Σ _ : V, Fin q)) (z : V) : ℕ :=
  (S.filter fun y => y.1 = z).card

variable [DecidableRel G.Adj]

variable (G q) in
/-- The vertices of a set that remain after removing a vertex and its neighbours in `G □ K_q`. -/
abbrev boxLink (S : Finset (Σ _ : V, Fin q)) (x : Σ _ : V, Fin q) : Finset (Σ _ : V, Fin q) :=
  S.filter fun y => y ≠ x ∧ ¬ (boxGraph G q).Adj x y

omit [DecidableRel G.Adj] in
/-- Removing copies of `z` of at most `R.card` colours loses at most `R.card` copies. -/
theorem copies_le_copies_add {S T : Finset (Σ _ : V, Fin q)} {z : V} (R : Finset (Fin q))
    (h : ∀ c, (⟨z, c⟩ : Σ _ : V, Fin q) ∈ S → (⟨z, c⟩ : Σ _ : V, Fin q) ∉ T → c ∈ R) :
    copies S z ≤ copies T z + R.card := by
  classical
  unfold copies
  calc (S.filter fun y => y.1 = z).card
      ≤ ((T.filter fun y => y.1 = z) ∪ R.image fun c => (⟨z, c⟩ : Σ _ : V, Fin q)).card := by
        apply Finset.card_le_card
        rintro ⟨a, c⟩ hy
        obtain ⟨hyS, rfl⟩ := Finset.mem_filter.1 hy
        by_cases hT : (⟨a, c⟩ : Σ _ : V, Fin q) ∈ T
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hT, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, h c hyS hT, rfl⟩)
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

omit [DecidableRel G.Adj] in
theorem copies_mono {S T : Finset (Σ _ : V, Fin q)} (h : T ⊆ S) (z : V) :
    copies T z ≤ copies S z :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [DecidableRel G.Adj] in
theorem exists_mem_of_copies_pos {S : Finset (Σ _ : V, Fin q)} {z : V} (h : 0 < copies S z) :
    ∃ i, (⟨z, i⟩ : Σ _ : V, Fin q) ∈ S := by
  obtain ⟨⟨a, i⟩, hy⟩ := Finset.card_pos.1 h
  obtain ⟨hyS, rfl⟩ := Finset.mem_filter.1 hy
  exact ⟨i, hyS⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A set of vertices of `G □ K_q` with a vertex is `0`-connected below, that is, nonempty. -/
theorem boxConn_zero {S : Finset (Σ _ : V, Fin q)} {x : Σ _ : V, Fin q} (hx : x ∈ S) :
    BoxConn G q 0 S :=
  (isConnBelow_zero _).2 (nonempty_poly_indPre hx)

/-- The remaining vertices of a link avoid the removed vertex of `G`. -/
theorem fst_ne_of_mem_boxLink {S : Finset (Σ _ : V, Fin q)} {x y : Σ _ : V, Fin q}
    (hy : y ∈ boxLink G q S x) : y.1 ≠ x.1 := by
  intro h
  obtain ⟨-, hne, hadj⟩ := Finset.mem_filter.1 hy
  refine hadj (Or.inl ⟨h.symm, fun h' => hne ?_⟩)
  exact Sigma.ext h (heq_of_eq h'.symm)

/-- **One level of the induction** for `Ind(G □ K_q)`: pick a copy `⟨v, i⟩`, remove the copies
`⟨w, i⟩` of the neighbours `w` of `v` one at a time with reduction 1 (the links of these blocking
copies are `hblock`), then apply reduction 2 at the copy `⟨v, i⟩`, whose neighbours are then the
other copies of `v` (their links are `hcopy`). This is the squid step of Engström's proof
(arXiv:1002.3447, §3), also used for Hell's paths. -/
theorem boxConn_level {m : ℕ} {S : Finset (Σ _ : V, Fin q)} {v : V} {i : Fin q}
    (hvi : (⟨v, i⟩ : Σ _ : V, Fin q) ∈ S)
    (hblock : ∀ T ⊆ S, (∀ y ∈ S, y ∉ T → G.Adj v y.1 ∧ y.2 = i) →
      ∀ y ∈ T, G.Adj v y.1 → y.2 = i → BoxConn G q m (boxLink G q T y))
    (hcopy : ∀ j, j ≠ i → (⟨v, j⟩ : Σ _ : V, Fin q) ∈ S →
      BoxConn G q m (boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩)) :
    BoxConn G q (m + 1) S := by
  classical
  set blk : (Σ _ : V, Fin q) → Prop := fun y => G.Adj v y.1 ∧ y.2 = i with hblk
  suffices H : ∀ n, ∀ T ⊆ S, (∀ y ∈ S, y ∉ T → blk y) → (⟨v, i⟩ : Σ _ : V, Fin q) ∈ T →
      (T.filter blk).card = n → BoxConn G q (m + 1) T from
    H _ S le_rfl (fun _ hy hyS => (hyS hy).elim) hvi rfl
  intro n
  induction n with
  | zero =>
    intro T hTS hrem hvT hcard
    have hT : T = S.filter fun y => ¬ blk y := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · intro hy
        refine ⟨hTS hy, fun hb => ?_⟩
        rw [Finset.card_eq_zero] at hcard
        have : y ∈ T.filter blk := Finset.mem_filter.2 ⟨hy, hb⟩
        simp [hcard] at this
      · rintro ⟨hyS, hb⟩
        by_contra hyT
        exact hb (hrem y hyS hyT)
    refine isConnBelow_of_clique_nbhd T hvT ?_ ?_
    · rintro ⟨a, c⟩ ha ⟨b, d⟩ hb hxa hxb hab
      have hT' := hT
      rw [hT] at ha hb
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      rcases hxa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hxb with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine Or.inl ⟨h1.symm.trans h3, fun hcd => hab ?_⟩
          simp only at h1 h3 hcd
          subst h1 h3 hcd
          rfl
        · exact (hb' ⟨h3, h4.symm⟩).elim
      · exact (ha' ⟨h1, h2.symm⟩).elim
    · rintro ⟨a, c⟩ ha hxa
      have ha' := ha
      rw [hT] at ha'
      have hnb := (Finset.mem_filter.1 ha').2
      rcases hxa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        subst h1
        rw [hT]
        exact hcopy c (Ne.symm h2) (Finset.mem_filter.1 ha').1
      · exact (hnb ⟨h1, h2.symm⟩).elim
  | succ n ih =>
    intro T hTS hrem hvT hcard
    obtain ⟨y, hy⟩ : (T.filter blk).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hyT, hyb⟩ := Finset.mem_filter.1 hy
    refine isConnBelow_of_link hyT ?_ (hblock T hTS hrem y hyT hyb.1 hyb.2)
    have hyv : y ≠ ⟨v, i⟩ := by
      rintro rfl
      exact G.loopless.irrefl v hyb.1
    refine ih (T.erase y) ((Finset.erase_subset y T).trans hTS) ?_
      (Finset.mem_erase.2 ⟨hyv.symm, hvT⟩) ?_
    · intro z hzS hzT
      by_cases hzy : z = y
      · exact hzy ▸ hyb
      · exact hrem z hzS fun h => hzT (Finset.mem_erase.2 ⟨hzy, h⟩)
    · rw [Finset.filter_erase, Finset.card_erase_of_mem hy, hcard]
      rfl

omit [DecidableRel G.Adj] in
/-- Every vertex of `G` has `q` copies in `G □ K_q`. -/
theorem copies_univ [Fintype V] (z : V) : copies (Finset.univ : Finset (Σ _ : V, Fin q)) z = q := by
  unfold copies
  have : (Finset.univ.filter fun y : Σ _ : V, Fin q => y.1 = z) =
      (Finset.univ : Finset (Fin q)).map ⟨fun c => ⟨z, c⟩, fun c d h => by simpa using h⟩ := by
    ext ⟨a, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl
      exact ⟨c, rfl⟩
    · rintro ⟨d, h⟩
      exact (congrArg Sigma.fst h).symm
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- On all vertices, connectivity of the induced complex is connectivity of the realization of
the independence complex of `G □ K_q`. -/
theorem boxConn_univ_iff [Fintype V] {m : ℕ} :
    BoxConn G q m Finset.univ ↔ IsConnBelow m (indCx (boxGraph G q)).Realization := by
  classical
  rw [BoxConn, indPre_univ, isConnBelow_poly_self_iff]

/-- The copies of `z` that the link of a blocking copy `y = ⟨w, i⟩` loses (`z ≠ w`): only the
copy of colour `i`, and only if `z` is a neighbour of `v` or of `w`. -/
theorem miss_of_mem_blockLink {S T : Finset (Σ _ : V, Fin q)} {v : V} {i : Fin q}
    (hrem : ∀ y ∈ S, y ∉ T → G.Adj v y.1 ∧ y.2 = i) {y : Σ _ : V, Fin q} (hyi : y.2 = i)
    {z : V} (hzw : z ≠ y.1) {c : Fin q} (hcS : (⟨z, c⟩ : Σ _ : V, Fin q) ∈ S)
    (hcL : (⟨z, c⟩ : Σ _ : V, Fin q) ∉ boxLink G q T y) :
    c = i ∧ (G.Adj v z ∨ G.Adj y.1 z) := by
  by_cases hcT : (⟨z, c⟩ : Σ _ : V, Fin q) ∈ T
  · have : ¬ (⟨z, c⟩ ≠ y ∧ ¬ (boxGraph G q).Adj y ⟨z, c⟩) :=
      fun h => hcL (Finset.mem_filter.2 ⟨hcT, h⟩)
    rcases not_and_or.1 this with h | h
    · exact (hzw (congrArg Sigma.fst (not_not.1 h))).elim
    · rcases not_not.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact (hzw h1.symm).elim
      · exact ⟨h2.symm.trans hyi, Or.inr h1⟩
  · obtain ⟨h1, h2⟩ := hrem _ hcS hcT
    exact ⟨h2, Or.inl h1⟩

/-- The copies of `z ≠ v` that the link of a copy `⟨v, j⟩` loses once the blocking copies of
colour `i` are removed: only colours `i` and `j`, and only if `z` is a neighbour of `v`. -/
theorem miss_of_mem_copyLink {S : Finset (Σ _ : V, Fin q)} {v z : V} {i j c : Fin q}
    (hzv : z ≠ v) (hcS : (⟨z, c⟩ : Σ _ : V, Fin q) ∈ S)
    (hcL : (⟨z, c⟩ : Σ _ : V, Fin q) ∉
      boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩) :
    c ∈ ({i, j} : Finset (Fin q)) ∧ G.Adj v z := by
  by_cases hcT : ¬ (G.Adj v z ∧ c = i)
  · have : ¬ ((⟨z, c⟩ : Σ _ : V, Fin q) ≠ ⟨v, j⟩ ∧ ¬ (boxGraph G q).Adj ⟨v, j⟩ ⟨z, c⟩) :=
      fun h => hcL (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hcS, hcT⟩, h⟩)
    rcases not_and_or.1 this with h | h
    · exact (hzv (congrArg Sigma.fst (not_not.1 h))).elim
    · rcases not_not.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact (hzv h1.symm).elim
      · exact ⟨by simp [show c = j from h2.symm], h1⟩
  · obtain ⟨h1, h2⟩ := not_not.1 hcT
    exact ⟨by simp [h2], h1⟩

end Box

end IndCx

end TopComb
