module

public import Mathlib.Data.Nat.Choose.Cast
public import TopComb.MatroidHVectors.Recursion
public import TopComb.MatroidHVectors.TransversalIdeals

/-!
# The first `h`-numbers of a matroid form a pure O-sequence

R. Stanley conjectured that the `h`-vector of every matroid is a pure O-sequence. This file proves
theorems of J. DeLoera, Y. Kemper and S. Klee, *h-vectors of small matroid complexes*
(arXiv:1106.2576).

* `TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_two` (Theorem 2.1): the `h`-vector of a
  finite matroid of rank at most `2` is a pure O-sequence;
* `TopComb.MatroidHVectors.isPureOSequence_first_hNumbers` (Theorem 4.1): for a finite matroid of
  any rank the vector `(h_0, h_1, h_2, h_3)` is a pure O-sequence;
* `TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_three`: the `h`-vector of a finite matroid of
  rank at most `3` is a pure O-sequence.

## Main proof

Two elements that are not loops are parallel if they have the same closure. Let `W` contain one
element of every parallel class, let `β` be the set of the other elements that are not loops, and
let `a = #W - d` for the rank `d`. By `hNumber_eq_card_layer` the number `h_k` is for `k ≤ 2` the
number of monomials of degree `k` in the order ideal of `TopComb.MatroidHVectors.layer`, and by
`hNumber_three_le_card_layer` the number `h_3` is at most the number of its monomials of degree
`3`, with equality for `a = 0`. For `a ≥ 1` and a matroid without coloops the inequality
`h_3 ≥ h_2 - h_1 + h_0` permits to choose `h_3` monomials of degree `3` that cover all monomials
of degree `2`. The remaining case is that `a = 1` and all elements of `β` are in one parallel class,
where `h_3 ≥ #β` by `card_le_hNumber_three`. Coloops are contracted.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex Matroid

namespace TopComb.MatroidHVectors

/-! ### Counting partial transversals -/

section Counting

variable {α γ : Type*} [DecidableEq α] {c : α → γ} {V W : Finset α}

open Classical in
/-- The subsets of `V` with `k` elements that contain at most one element of every class. -/
noncomputable def classTransversals (c : α → γ) (V : Finset α) (k : ℕ) : Finset (Finset α) :=
  {I ∈ powersetCard k V | Set.InjOn c I}

omit [DecidableEq α] in
theorem mem_classTransversals {k : ℕ} {I : Finset α} :
    I ∈ classTransversals c V k ↔ (I ⊆ V ∧ #I = k) ∧ Set.InjOn c I := by
  simp [classTransversals]

theorem card_transversals_subtype (c : α → γ) (V : Finset α) (k : ℕ) :
    #(transversals (fun x : V => c x) k) = #(classTransversals c V k) := by
  refine card_bij (fun J _ => J.map (Function.Embedding.subtype _)) (fun J hJ => ?_)
    (fun J _ J' _ h => map_injective _ h) fun I hI => ?_
  · rw [mem_transversals] at hJ
    rw [mem_classTransversals, card_map]
    refine ⟨⟨fun x hx => ?_, hJ.1⟩, ?_⟩
    · obtain ⟨y, -, rfl⟩ := mem_map.mp hx
      exact y.2
    · intro x hx y hy h
      simp only [coe_map, Set.mem_image, mem_coe] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      rw [hJ.2 hx hy h]
  · rw [mem_classTransversals] at hI
    have hmap : (I.subtype (· ∈ V)).map (Function.Embedding.subtype _) = I :=
      subtype_map_of_mem hI.1.1
    refine ⟨I.subtype (· ∈ V), mem_transversals.mpr ⟨?_, ?_⟩, hmap⟩
    · rw [← card_map (Function.Embedding.subtype _), hmap, hI.1.2]
    · intro x hx y hy h
      exact Subtype.ext (hI.2 (by simpa using hx) (by simpa using hy) h)

/-- Let `W ⊆ V` contain exactly one element of every class. A transversal of `V` with `k` elements
consists of a transversal `J` of `V \ W` and `k - #J` elements of `W` in other classes. -/
theorem card_classTransversals (hWV : W ⊆ V) (hW : Set.InjOn c W)
    (hVW : ∀ x ∈ V, ∃ w ∈ W, c w = c x) (k : ℕ) : #(classTransversals c V k) =
      ∑ j ∈ range (k + 1), #(classTransversals c (V \ W) j) * (#W - j).choose (k - j) := by
  classical
  have hmaps : ∀ I ∈ classTransversals c V k,
      I \ W ∈ (range (k + 1)).biUnion fun j => classTransversals c (V \ W) j := by
    intro I hI
    rw [mem_classTransversals] at hI
    rw [mem_biUnion]
    exact ⟨#(I \ W), mem_range.mpr (Nat.lt_succ_of_le (hI.1.2 ▸ card_le_card sdiff_subset)),
      mem_classTransversals.mpr ⟨⟨sdiff_subset_sdiff hI.1.1 le_rfl, rfl⟩,
        hI.2.mono (coe_subset.mpr sdiff_subset)⟩⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_biUnion]
  · refine sum_congr rfl fun j hj => ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun J hJ => ?_
    rw [mem_classTransversals] at hJ
    obtain ⟨⟨hJV, hJc⟩, hJi⟩ := hJ
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    let U := {w ∈ W | c w ∉ J.image c}
    have hU : #U = #W - j := by
      have h1 : #({w ∈ W | c w ∈ J.image c}) = j := by
        rw [← hJc, ← card_image_of_injOn hJi, ← card_image_of_injOn (s := {w ∈ W | c w ∈ J.image c})
          (hW.mono (coe_subset.mpr (filter_subset _ _)))]
        congr 1
        ext x
        rw [mem_image, mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact mem_image.mp (mem_filter.mp hw).2
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨w, hw, hwy⟩ := hVW y (mem_sdiff.mp (hJV hy)).1
          exact ⟨w, mem_filter.mpr ⟨hw, hwy ▸ mem_image_of_mem c hy⟩, hwy⟩
      have h2 : _ + #U = #W := card_filter_add_card_filter_not (s := W) (fun w => c w ∈ J.image c)
      omega
    have hdisj : ∀ x ∈ J, x ∉ W := fun x hx => (mem_sdiff.mp (hJV hx)).2
    rw [← hU, ← card_powersetCard]
    refine card_bij' (fun I _ => I ∩ W) (fun R _ => J ∪ R) (fun I hI => ?_) (fun R hR => ?_)
      (fun I hI => ?_) fun R hR => ?_
    · rw [mem_filter, mem_classTransversals] at hI
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hI
      rw [mem_powersetCard]
      refine ⟨fun w hw => ?_, ?_⟩
      · rw [mem_inter] at hw
        refine mem_filter.mpr ⟨hw.2, fun h => ?_⟩
        obtain ⟨x, hx, hxw⟩ := mem_image.mp h
        have := h3 (mem_sdiff.mp hx).1 hw.1 hxw
        exact (mem_sdiff.mp hx).2 (this ▸ hw.2)
      · have := card_sdiff_add_card_inter I W
        omega
    · rw [mem_powersetCard] at hR
      have hRW : R ⊆ W := hR.1.trans (filter_subset _ _)
      have hd : Disjoint J R := disjoint_left.mpr fun x hx hx' => hdisj x hx (hRW hx')
      rw [mem_filter, mem_classTransversals]
      refine ⟨⟨⟨union_subset (hJV.trans sdiff_subset) (hRW.trans hWV), ?_⟩, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hd]
        omega
      · rw [coe_union, Set.injOn_union (by exact_mod_cast hd)]
        refine ⟨hJi, hW.mono (coe_subset.mpr hRW), fun x hx y hy h => ?_⟩
        exact (mem_filter.mp (hR.1 hy)).2 (h ▸ mem_image_of_mem c hx)
      · ext x
        rw [mem_sdiff, mem_union]
        exact ⟨fun h => h.1.resolve_right fun h' => h.2 (hRW h'), fun h => ⟨.inl h, hdisj x h⟩⟩
    · rw [mem_filter] at hI
      rw [← hI.2, sdiff_union_inter]
    · rw [mem_powersetCard] at hR
      have hRW : R ⊆ W := hR.1.trans (filter_subset _ _)
      ext x
      rw [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_left fun h' => hdisj x h' h.2, fun h => ⟨.inr h, hRW h⟩⟩
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro I hI hI'
    rw [mem_classTransversals] at hI hI'
    exact hij (hI.1.2.symm.trans hI'.1.2)

end Counting

/-! ### Parallel classes -/

variable {α : Type*} {M : Matroid α} {d : ℕ} {e f : α}

/-- Two elements that are not loops are independent if and only if their closures differ. -/
theorem indep_pair_iff (he : M.IsNonloop e) (hf : M.IsNonloop f) (hef : e ≠ f) :
    M.Indep {e, f} ↔ M.closure {e} ≠ M.closure {f} := by
  rw [Ne, he.closure_eq_closure_iff_eq_or_dep hf, not_or, and_iff_right hef, not_not]

/-- Different elements of an independent set are not parallel. -/
theorem injOn_closure_of_indep {I : Set α} (hI : M.Indep I) :
    Set.InjOn (fun x => M.closure {x}) I := by
  intro x hx y hy h
  by_contra hne
  exact (indep_pair_iff (hI.isNonloop_of_mem hx) (hI.isNonloop_of_mem hy) hne).mp
    (hI.subset (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))) h

/-- Parallel elements can be exchanged in independent sets. -/
theorem indep_insert_iff_of_closure_eq (he : M.IsNonloop e) (hf : M.IsNonloop f)
    (h : M.closure {e} = M.closure {f}) {I : Set α} (heI : e ∉ I) (hfI : f ∉ I) :
    M.Indep (insert e I) ↔ M.Indep (insert f I) := by
  have key : ∀ x, M.IsNonloop x → x ∉ I →
      (M.Indep (insert x I) ↔ M.Indep I ∧ ¬ M.closure {x} ⊆ M.closure I) := by
    intro x hx hxI
    have hxE := hx.mem_ground
    rw [insert_indep_iff, M.closure_subset_closure_iff_subset_closure
      (Set.singleton_subset_iff.mpr hxE), Set.singleton_subset_iff]
    refine and_congr_right fun _ => ⟨fun h1 => (h1 hxI).2, fun h1 _ => ⟨hxE, h1⟩⟩
  rw [key e he heI, key f hf hfI, h]

/-- Replacing elements by elements with the same closure preserves the closure of a set. -/
theorem closure_image_eq_of_forall {S : Set α} {g : α → α}
    (h : ∀ x ∈ S, M.closure {g x} = M.closure {x}) : M.closure (g '' S) = M.closure S := by
  have h4 : g '' S = ⋃ x ∈ S, {g x} := by ext; simp [eq_comm]
  have h5 : M.closure S = M.closure (⋃ x ∈ S, {x}) := by rw [Set.biUnion_of_singleton]
  rw [h4, h5, ← closure_biUnion_closure_eq_closure_biUnion, Set.iUnion₂_congr h,
    closure_biUnion_closure_eq_closure_biUnion]

/-- If `F` consists of elements parallel to `e`, the number `h_3` is at least `#F`, for a finite
matroid of rank at least `3` without coloops. -/
theorem card_le_hNumber_three [M.Finite] (hd : M.eRank = d) (h3 : 3 ≤ d)
    (hc : ∀ x, ¬ M.IsColoop x) (he : M.IsNonloop e) {F : Finset α} (heF : e ∉ F)
    (hF : ∀ f ∈ F, M.IsNonloop f ∧ M.closure {e} = M.closure {f}) :
    (#F : ℤ) ≤ (matroidComplex M).hNumber d 3 := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h2 : 1 ≤ (matroidComplex (M ／ {e})).hNumber d 2 :=
    one_le_hNumber (eRank_contract_singleton he hd)
      (fun x hx => hc x (contract_isColoop_iff.mp hx).1) (by omega)
  clear hc
  have hF' : ∀ f ∈ F, M.IsNonloop f ∧ ¬ M.Indep {e, f} := fun f hf =>
    ⟨(hF f hf).1, fun h => (indep_pair_iff he (hF f hf).1 fun h => heF (h ▸ hf)).mp h (hF f hf).2⟩
  clear hF
  induction F using Finset.induction_on generalizing M with
  | empty => simpa using hNumber_nonneg hd 3
  | insert f F hfF ih =>
    have hef : e ≠ f := fun h => heF (h ▸ mem_insert_self _ _)
    obtain ⟨hf, hfe⟩ := hF' f (mem_insert_self _ _)
    have hcl : M.closure {e} = M.closure {f} := not_not.mp ((indep_pair_iff he hf hef).not.mp hfe)
    have hfc : ¬ M.IsColoop f := fun h => hfe (by
      rw [Set.pair_comm]
      exact h.insert_indep_of_indep he.indep)
    have hcon : matroidComplex (M ／ {f}) = matroidComplex (M ／ {e}) := by
      refine matroidComplex_congr fun I => ?_
      rw [hf.contractElem_indep_iff, he.contractElem_indep_iff]
      have h1 : ∀ x y, ¬ M.Indep {x, y} → M.Indep (insert x I) → y ∉ (I : Set α) :=
        fun x y hxy hI hy => hxy (hI.subset (Set.insert_subset_insert
          (Set.singleton_subset_iff.mpr hy)))
      constructor
      · rintro ⟨hfI, hI⟩
        have heI := h1 f e (by rwa [Set.pair_comm]) hI
        exact ⟨heI, (indep_insert_iff_of_closure_eq he hf hcl heI hfI).mpr hI⟩
      · rintro ⟨heI, hI⟩
        have hfI := h1 e f hfe hI
        exact ⟨hfI, (indep_insert_iff_of_closure_eq he hf hcl heI hfI).mp hI⟩
    have he' : (M ＼ {f}).IsNonloop e := delete_isNonloop_iff.mpr ⟨he, by simpa using hef⟩
    have hdel : matroidComplex (M ＼ {f} ／ {e}) = matroidComplex (M ／ {e}) := by
      refine matroidComplex_congr fun I => ?_
      rw [he'.contractElem_indep_iff, he.contractElem_indep_iff, deleteElem_indep_iff]
      refine and_congr_right fun heI => and_iff_left_of_imp fun hI hfI => ?_
      exact hfe (hI.subset (Set.insert_subset (Set.mem_insert _ _)
        (Set.singleton_subset_iff.mpr hfI)))
    have h4 := ih he' (fun h => heF (mem_insert_of_mem h))
      ((eRank_delete_singleton hfc).trans hd) (by rwa [hdel]) fun g hg => ?_
    · rw [card_insert_of_notMem hfF, ← coeff_hPolynomial,
        hPolynomial_eq_delete_add_contract hf hd, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        coeff_hPolynomial, coeff_hPolynomial, hcon]
      push_cast
      exact add_le_add h4 h2
    · have h5 := hF' g (mem_insert_of_mem hg)
      refine ⟨delete_isNonloop_iff.mpr ⟨h5.1, ?_⟩, fun h => h5.2 h.of_delete⟩
      rw [Set.mem_singleton_iff]
      rintro rfl
      exact hfF hg

/-! ### The first face numbers -/

theorem faceCount_matroidComplex [M.Finite] (k : ℕ) :
    (matroidComplex M).faceCount k = #{I ∈ indepFinset M | #I = k + 1} := by
  rw [faceCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext I
  simp only [Set.mem_ofPred_eq, mem_matroidComplex, coe_filter, mem_indepFinset]
  refine and_congr_left fun h => and_iff_right (card_pos.mp ?_)
  omega

/-- A choice of one element in every parallel class of a finite matroid: `V` is the set of the
elements that are not loops, and `W ⊆ V` contains exactly one element of each class. -/
theorem exists_representatives (M : Matroid α) [M.Finite] :
    ∃ V W : Finset α, (∀ x, x ∈ V ↔ M.IsNonloop x) ∧ W ⊆ V ∧
      Set.InjOn (fun x => M.closure {x}) W ∧
      ∀ x ∈ V, ∃ w ∈ W, M.closure {w} = M.closure {x} := by
  classical
  let V := Set.Finite.toFinset (s := {x | M.IsNonloop x})
    (M.ground_finite.subset fun _ hx => IsNonloop.mem_ground hx)
  have hV : ∀ x, x ∈ V ↔ M.IsNonloop x := fun x => Set.Finite.mem_toFinset _
  obtain ⟨W, hW, hb⟩ := Set.exists_subset_bijOn (V : Set α) fun x => M.closure {x}
  have hfin : W.Finite := V.finite_toSet.subset hW
  refine ⟨V, hfin.toFinset, hV, fun x hx => hW (hfin.mem_toFinset.mp hx),
    by simpa using hb.injOn, fun x hx => ?_⟩
  obtain ⟨w, hw, h⟩ := hb.surjOn (Set.mem_image_of_mem _ (mem_coe.mpr hx))
  exact ⟨w, hfin.mem_toFinset.mpr hw, h⟩

section Numbers

variable [M.Finite] {V W : Finset α}

/-- An independent set is a transversal of the parallel classes. -/
theorem filter_indepFinset_subset (hV : ∀ x, x ∈ V ↔ M.IsNonloop x) (k : ℕ) :
    {I ∈ indepFinset M | #I = k} ⊆ classTransversals (fun x => M.closure {x}) V k := by
  intro I hI
  rw [mem_filter, mem_indepFinset] at hI
  exact mem_classTransversals.mpr ⟨⟨fun x hx => (hV x).mpr (hI.1.isNonloop_of_mem hx), hI.2⟩,
    injOn_closure_of_indep hI.1⟩

/-- For at most two elements the converse holds. -/
theorem filter_indepFinset_eq (hV : ∀ x, x ∈ V ↔ M.IsNonloop x) {k : ℕ} (hk : k ≤ 2) :
    {I ∈ indepFinset M | #I = k} = classTransversals (fun x => M.closure {x}) V k := by
  classical
  refine (filter_indepFinset_subset hV k).antisymm fun I hI => ?_
  rw [mem_classTransversals] at hI
  obtain ⟨⟨h1, h2⟩, h3⟩ := hI
  rw [mem_filter, mem_indepFinset]
  refine ⟨?_, h2⟩
  obtain h | h | h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [card_eq_zero.mp (h2.trans h)]
    simp
  · obtain ⟨x, rfl⟩ := card_eq_one.mp (h2.trans h)
    simpa using (hV x).mp (h1 (mem_singleton_self x))
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (h2.trans h)
    rw [coe_pair]
    exact (indep_pair_iff ((hV x).mp (h1 (by simp))) ((hV y).mp (h1 (by simp))) hxy).mpr
      fun h => hxy (h3 (by simp) (by simp) h)

/-- The rank is at most the number of parallel classes. -/
theorem rank_le_card (hd : M.eRank = d) (hV : ∀ x, x ∈ V ↔ M.IsNonloop x)
    (hVW : ∀ x ∈ V, ∃ w ∈ W, M.closure {w} = M.closure {x}) :
    ∃ B : Finset α, M.IsBase B ∧ #B = d ∧ d ≤ #W ∧
      (#W = d → ∀ x ∈ V, ∃ b ∈ B, M.closure {b} = M.closure {x}) := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hfin : B.Finite := M.ground_finite.subset hB.subset_ground
  lift B to Finset α using hfin
  have hcard : #B = d := by
    have := hB.encard_eq_eRank
    rw [hd, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  let c := fun x => M.closure {x}
  have hsub : B.image c ⊆ W.image c := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨w, hw, h⟩ := hVW b ((hV b).mpr (hB.indep.isNonloop_of_mem hb))
    exact mem_image.mpr ⟨w, hw, h⟩
  have hBi : #(B.image c) = d := by
    rw [card_image_of_injOn (injOn_closure_of_indep hB.indep), hcard]
  refine ⟨B, hB, hcard, hBi ▸ (card_le_card hsub).trans card_image_le, fun h x hx => ?_⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [hBi, ← h]; exact card_image_le)
  obtain ⟨w, hw, h'⟩ := hVW x hx
  obtain ⟨b, hb, h''⟩ := mem_image.mp (heq ▸ mem_image_of_mem c hw)
  exact ⟨b, hb, h''.trans h'⟩

/-- If the number of parallel classes is the rank, every transversal is independent. -/
theorem filter_indepFinset_eq_of_card_eq (hd : M.eRank = d) (hV : ∀ x, x ∈ V ↔ M.IsNonloop x)
    (hVW : ∀ x ∈ V, ∃ w ∈ W, M.closure {w} = M.closure {x}) (hW : #W = d) (k : ℕ) :
    {I ∈ indepFinset M | #I = k} = classTransversals (fun x => M.closure {x}) V k := by
  classical
  refine (filter_indepFinset_subset hV k).antisymm fun I hI => ?_
  rw [mem_classTransversals] at hI
  obtain ⟨⟨h1, h2⟩, h3⟩ := hI
  rw [mem_filter, mem_indepFinset]
  refine ⟨?_, h2⟩
  obtain ⟨B, hB, -, -, h⟩ := rank_le_card hd hV hVW
  have h := h hW
  choose! g hg hg' using h
  have hgi : Set.InjOn g I := fun x hx y hy hxy =>
    h3 hx hy ((hg' x (h1 hx)).symm.trans
      ((congrArg (fun z => M.closure {z}) hxy).trans (hg' y (h1 hy))))
  have hind : M.Indep (g '' I) := hB.indep.subset (by
    rintro - ⟨x, hx, rfl⟩
    exact hg x (h1 hx))
  have hcl := closure_image_eq_of_forall fun x hx => hg' x (h1 hx)
  rw [indep_iff_eRk_eq_encard_of_finite I.finite_toSet, ← eRk_closure_eq, ← hcl, eRk_closure_eq,
    hind.eRk_eq_encard, hgi.encard_image]

theorem cast_choose_three (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

theorem cast_multichoose_two (n : ℕ) : (n.multichoose 2 : ℚ) = (n : ℚ) * (n + 1) / 2 := by
  rw [Nat.multichoose_eq, show n + 2 - 1 = n + 1 by omega, Nat.cast_choose_two]
  push_cast
  ring

theorem cast_multichoose_three (n : ℕ) :
    (n.multichoose 3 : ℚ) = (n : ℚ) * (n + 1) * (n + 2) / 6 := by
  rw [Nat.multichoose_eq, show n + 3 - 1 = n + 2 by omega, cast_choose_three]
  push_cast
  ring

variable [DecidableEq α]

/-- The class of an element that is not a loop and not a representative. -/
abbrev parallelClass (M : Matroid α) (V W : Finset α) : (V \ W : Finset α) → Set α :=
  fun x => M.closure {(x : α)}

omit [M.Finite] in
/-- The numbers of transversals of the parallel classes with `1`, `2` and `3` elements. -/
theorem card_classTransversals_closure (hWV : W ⊆ V)
    (hW : Set.InjOn (fun x => M.closure {x}) W)
    (hVW : ∀ x ∈ V, ∃ w ∈ W, M.closure {w} = M.closure {x}) (k : ℕ) :
    #(classTransversals (fun x => M.closure {x}) V k) =
      ∑ j ∈ range (k + 1), #(transversals (parallelClass M V W) j) *
        (#W - j).choose (k - j) := by
  rw [card_classTransversals hWV hW hVW]
  exact sum_congr rfl fun j _ => congrArg (· * _)
    (card_transversals_subtype (fun x => M.closure {x}) (V \ W) j).symm

/-- **The numbers `h_0`, `h_1` and `h_2`** count monomials in the order ideal of partial
transversals of the parallel classes. -/
theorem hNumber_eq_card_layer (hd : M.eRank = d) (hV : ∀ x, x ∈ V ↔ M.IsNonloop x) (hWV : W ⊆ V)
    (hW : Set.InjOn (fun x => M.closure {x}) W)
    (hVW : ∀ x ∈ V, ∃ w ∈ W, M.closure {w} = M.closure {x}) {k : ℕ} (hk : k ≤ 2) (hkd : k ≤ d) :
    (matroidComplex M).hNumber d k = #(layer (parallelClass M V W) (#W - d) k) := by
  obtain ⟨B, -, -, hdW, -⟩ := rank_le_card hd hV hVW
  have hf : ∀ j ≤ 1, ((matroidComplex M).faceCount j) = _ := fun j hj => by
    rw [faceCount_matroidComplex, filter_indepFinset_eq hV (by omega),
      card_classTransversals_closure hWV hW hVW]
  obtain ⟨a, ha⟩ : ∃ a, #W = d + a := ⟨#W - d, by omega⟩
  have hf0 := hf 0 (by omega)
  have hf1 := hf 1 (by omega)
  rw [sum_range_succ, sum_range_one] at hf0
  rw [sum_range_succ, sum_range_succ, sum_range_one] at hf1
  simp only [card_transversals_zero, card_transversals_one, one_mul, Nat.zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, mul_one, Nat.choose_one_right, Nat.reduceSub,
    Nat.reduceAdd] at hf0 hf1
  rw [show #W - d = a by omega, hNumber_eq_sum hkd]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · simp [card_layer_zero]
  · rw [sum_range_succ, sum_range_one, card_layer_one, augFaceCount_zero, augFaceCount_succ, hf0,
      ha]
    simp
    ring
  · obtain ⟨b, rfl⟩ : ∃ b, d = b + 2 := ⟨d - 2, by omega⟩
    rw [sum_range_succ, sum_range_succ, sum_range_one, card_layer_two, augFaceCount_zero,
      augFaceCount_succ, augFaceCount_succ, hf0, hf1, ha, show b + 2 + a - 1 = b + a + 1 by omega]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_one_right, show b + 2 - 1 = b + 1 by omega]
    have key : ((-1) ^ 2 * ((b + 2).choose 2 : ℚ) * (1 : ℕ) +
        (-1) ^ 1 * ((b + 1 : ℕ) : ℚ) * ((b + 2 + a + Fintype.card (V \ W : Finset α) : ℕ) : ℚ) +
        (-1) ^ 0 * ((1 : ℕ) : ℚ) * (((b + 2 + a).choose 2 + Fintype.card (V \ W : Finset α) *
          (b + a + 1) + #(transversals (parallelClass M V W) 2) : ℕ) : ℚ)) =
        ((a.multichoose 2 + Fintype.card (V \ W : Finset α) * a +
          #(transversals (parallelClass M V W) 2) : ℕ) : ℚ) := by
      push_cast
      rw [Nat.cast_choose_two, Nat.cast_choose_two, cast_multichoose_two]
      push_cast
      ring
    exact_mod_cast key

/-- **The number `h_3`** is at most the number of monomials of degree `3` in the order ideal of
partial transversals of the parallel classes, with equality if there are as many parallel classes as
the rank. -/
theorem hNumber_three_le_card_layer (hd : M.eRank = d) (hV : ∀ x, x ∈ V ↔ M.IsNonloop x)
    (hWV : W ⊆ V) (hW : Set.InjOn (fun x => M.closure {x}) W)
    (hVW : ∀ x ∈ V, ∃ w ∈ W, M.closure {w} = M.closure {x}) (h3 : 3 ≤ d) :
    (matroidComplex M).hNumber d 3 ≤ #(layer (parallelClass M V W) (#W - d) 3) ∧
      (#W = d → (matroidComplex M).hNumber d 3 = #(layer (parallelClass M V W) (#W - d) 3)) := by
  obtain ⟨B, -, -, hdW, -⟩ := rank_le_card hd hV hVW
  have hf : ∀ j ≤ 1, ((matroidComplex M).faceCount j) = _ := fun j hj => by
    rw [faceCount_matroidComplex, filter_indepFinset_eq hV (by omega),
      card_classTransversals_closure hWV hW hVW]
  obtain ⟨a, ha⟩ : ∃ a, #W = d + a := ⟨#W - d, by omega⟩
  have hf0 := hf 0 (by omega)
  have hf1 := hf 1 (by omega)
  have hf2 := card_classTransversals_closure hWV hW hVW 3
  have hle : (matroidComplex M).faceCount 2 ≤
      #(classTransversals (fun x => M.closure {x}) V 3) := by
    rw [faceCount_matroidComplex]
    exact card_le_card (filter_indepFinset_subset hV 3)
  have heq : #W = d → (matroidComplex M).faceCount 2 =
      #(classTransversals (fun x => M.closure {x}) V 3) := fun h => by
    rw [faceCount_matroidComplex, filter_indepFinset_eq_of_card_eq hd hV hVW h]
  rw [sum_range_succ, sum_range_one] at hf0
  rw [sum_range_succ, sum_range_succ, sum_range_one] at hf1
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one] at hf2
  simp only [card_transversals_zero, card_transversals_one, one_mul, Nat.zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, mul_one, Nat.choose_one_right, Nat.reduceSub,
    Nat.reduceAdd] at hf0 hf1 hf2
  obtain ⟨b, rfl⟩ : ∃ b, d = b + 3 := ⟨d - 3, by omega⟩
  have hsum : ((matroidComplex M).hNumber (b + 3) 3) =
      #(layer (parallelClass M V W) (#W - (b + 3)) 3) +
        ((matroidComplex M).faceCount 2 -
          #(classTransversals (fun x => M.closure {x}) V 3) : ℤ) := by
    rw [show #W - (b + 3) = a by omega, hNumber_eq_sum h3]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, card_layer_three,
      augFaceCount_zero, augFaceCount_succ, augFaceCount_succ, augFaceCount_succ, hf0, hf1, hf2, ha,
      show b + 3 + a - 1 = b + a + 2 by omega, show b + 3 + a - 2 = b + a + 1 by omega]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_one_right, show b + 3 - 1 = b + 2 by omega, show b + 3 - 2 = b + 1 by omega]
    generalize Fintype.card (V \ W : Finset α) = p
    generalize #(transversals (parallelClass M V W) 2) = q
    generalize #(transversals (parallelClass M V W) 3) = r
    generalize (matroidComplex M).faceCount 2 = u
    have key : ((-1) ^ 3 * ((b + 3).choose 3 : ℚ) * (1 : ℕ) +
        (-1) ^ 2 * ((b + 2).choose 2 : ℚ) * ((b + 3 + a + p : ℕ) : ℚ) +
        (-1) ^ 1 * ((b + 1 : ℕ) : ℚ) * (((b + 3 + a).choose 2 + p * (b + a + 2) + q : ℕ) : ℚ) +
        (-1) ^ 0 * ((1 : ℕ) : ℚ) * (u : ℚ)) =
        ((a.multichoose 3 + p * a.multichoose 2 + q * a + r : ℕ) : ℚ) +
        ((u : ℚ) - (((b + 3 + a).choose 3 + p * (b + a + 2).choose 2 + q * (b + a + 1) + r :
          ℕ) : ℚ)) := by
      push_cast
      rw [cast_choose_three, cast_choose_three, Nat.cast_choose_two, Nat.cast_choose_two,
        Nat.cast_choose_two, cast_multichoose_two, cast_multichoose_three]
      push_cast
      ring
    exact_mod_cast key
  rw [hsum]
  refine ⟨by omega, fun h => by rw [heq h]; omega⟩

end Numbers

/-! ### The theorems -/

/-- **J. DeLoera, Y. Kemper, S. Klee, *h-vectors of small matroid complexes* (arXiv:1106.2576),
Theorem 2.1.** The `h`-vector of a finite matroid of rank at most `2` is a pure O-sequence. -/
theorem isPureOSequence_of_eRank_le_two (M : Matroid α) [M.Finite] (hd : M.eRank = d)
    (h2 : d ≤ 2) : IsPureOSequence fun k => (matroidComplex M).hNumber d k := by
  classical
  obtain ⟨V, W, hV, hWV, hW, hVW⟩ := exists_representatives M
  have h := isPureOSequence_layer (parallelClass M V W) (#W - d) d
  convert h using 2 with k
  split_ifs with hk
  · exact hNumber_eq_card_layer hd hV hWV hW hVW (hk.trans h2) hk
  · exact hNumber_eq_zero_of_lt (by omega)

/-- **J. DeLoera, Y. Kemper, S. Klee, *h-vectors of small matroid complexes* (arXiv:1106.2576),
Theorem 4.1.** For every finite matroid, the vector `(h_0, h_1, h_2, h_3)` of its first `h`-numbers
is a pure O-sequence. The matroid may have loops and coloops, and the rank `d` is arbitrary; for
`d < 3` the numbers `h_k` with `k > d` are zero. -/
theorem isPureOSequence_first_hNumbers (M : Matroid α) [hM : M.Finite] (hd : M.eRank = d) :
    IsPureOSequence fun k => if k ≤ 3 then (matroidComplex M).hNumber d k else 0 := by
  classical
  induction d generalizing M with
  | zero =>
    convert isPureOSequence_of_eRank_le_two M hd (by omega) using 2 with k
    split_ifs with hk
    · rfl
    · exact (hNumber_eq_zero_of_lt (by omega)).symm
  | succ d ih =>
    by_cases h2 : d + 1 ≤ 2
    · convert isPureOSequence_of_eRank_le_two M hd h2 using 2 with k
      split_ifs with hk
      · rfl
      · exact (hNumber_eq_zero_of_lt (by omega)).symm
    by_cases hc : ∃ e, M.IsColoop e
    · obtain ⟨e, he⟩ := hc
      convert ih (M ／ {e}) (eRank_contract_singleton he.isNonloop hd) using 3 with k
      rw [hNumber_def, hPolynomial_eq_contract_of_isColoop he hd, hNumber_def]
    push Not at hc
    obtain ⟨V, W, hV, hWV, hW, hVW⟩ := exists_representatives M
    have hh := fun k (hk : k ≤ 2) =>
      hNumber_eq_card_layer hd hV hWV hW hVW hk (hk.trans (by omega : 2 ≤ d + 1))
    obtain ⟨hle, heq⟩ := hNumber_three_le_card_layer hd hV hWV hW hVW (by omega)
    set c := parallelClass M V W with hcdef
    by_cases ha : #W = d + 1
    · convert isPureOSequence_layer c (#W - (d + 1)) 3 using 3 with k hk
      rcases hk.lt_or_eq with hk | rfl
      · exact hh k (by omega)
      · exact heq ha
    have hdW : d + 1 ≤ #W := by
      obtain ⟨B, -, -, h, -⟩ := rank_le_card hd hV hVW
      exact h
    have ha0 : 0 < #W - (d + 1) := by omega
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (hNumber_nonneg hd 3)
    have hcover : ∃ K ⊆ layer c (#W - (d + 1)) 3, #K ≤ N ∧
        ∀ p ∈ layer c (#W - (d + 1)) 2, ∃ q ∈ K, p ≤ q := by
      by_cases h : 2 ≤ #W - (d + 1) ∨ ∀ b, ∃ b', c b ≠ c b'
      · obtain ⟨K, hK, hKc, hcov⟩ := exists_cover ha0 h
        refine ⟨K, hK, ?_, hcov⟩
        have h1 := sum_neg_one_pow_mul_hNumber_nonneg hd hc (s := 3) (by omega)
        rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, hh 0 (by omega),
          hh 1 (by omega), hh 2 (by omega), card_layer_zero, hN] at h1
        norm_num at h1
        omega
      · push Not at h
        obtain ⟨h1, b, hb⟩ := h
        have h1' : #W - (d + 1) = 1 := by omega
        rw [h1']
        have : Nonempty (V \ W : Finset α) := ⟨b⟩
        obtain ⟨K, hK, hKc, hcov⟩ :=
          exists_cover_of_forall_eq (c := c) fun x y => (hb x).symm.trans (hb y)
        refine ⟨K, hK, hKc.trans ?_, hcov⟩
        obtain ⟨w, hw, hwb⟩ := hVW b (mem_sdiff.mp b.2).1
        have h4 := card_le_hNumber_three hd (by omega) hc ((hV w).mp (hWV hw)) (F := V \ W)
          (fun h => (mem_sdiff.mp h).2 hw) fun f hf =>
            ⟨(hV f).mp (mem_sdiff.mp hf).1, hwb.trans (hb ⟨f, hf⟩)⟩
        rw [hN] at h4
        rw [Fintype.card_coe]
        exact_mod_cast h4
    obtain ⟨K, hK, hKN, hcov⟩ := hcover
    obtain ⟨K', hKK', hK', hK'N⟩ := exists_subsuperset_card_eq hK hKN
      (by rw [hN] at hle; exact_mod_cast hle)
    have hcov' : ∀ k < 3, ∀ p ∈ layer c (#W - (d + 1)) k, ∃ q ∈ K', p ≤ q := by
      intro k hk p hp
      obtain ⟨q, hq, hpq⟩ := exists_le_layer (.inl ha0) (Nat.lt_succ_iff.mp hk) hp
      obtain ⟨q', hq', hqq⟩ := hcov q hq
      exact ⟨q', hKK' hq', hpq.trans hqq⟩
    refine isPureOSequence_of_cover (c := c) (a := #W - (d + 1)) (r := 3) hK' hcov' ?_
      (fun k hk => ?_) ?_ fun k hk => ite_eq_right (by omega)
    · obtain ⟨q, hq, -⟩ := hcov' 0 (by omega) (∅, 0) (mem_layer.mpr (by simp))
      exact ⟨q, hq⟩
    · rw [ite_eq_left (by omega)]
      exact hh k (by omega)
    · rw [ite_eq_left le_rfl, hN, hK'N]

/-- **Stanley's conjecture for matroids of rank at most three** (arXiv:1106.2576, Theorems 2.1 and
4.1): the `h`-vector of a finite matroid of rank at most `3` is a pure O-sequence. -/
theorem isPureOSequence_of_eRank_le_three (M : Matroid α) [M.Finite] (hd : M.eRank = d)
    (h3 : d ≤ 3) : IsPureOSequence fun k => (matroidComplex M).hNumber d k := by
  convert isPureOSequence_first_hNumbers M hd using 2 with k
  split_ifs with hk
  · rfl
  · exact hNumber_eq_zero_of_lt (by omega)

end TopComb.MatroidHVectors
