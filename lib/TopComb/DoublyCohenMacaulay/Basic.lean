module

public import TopComb.CohenMacaulay.Purity
public import TopComb.CohenMacaulay.Shellable
public import TopComb.Rigidity.MinimalCyclesCoefficients
public import TopComb.StellarMoves.ManifoldMoves

/-!
# Doubly Cohen–Macaulay complexes and minimal cycles

A finite-dimensional complex `K` is *doubly Cohen–Macaulay* over a commutative ring `R` if it is
Cohen–Macaulay over `R` and for each vertex `v` the complex `K - v` of the faces that do not contain
`v` is Cohen–Macaulay over `R` of the same dimension.

* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay R K n`: `K` is doubly Cohen–Macaulay over `R`
  of dimension `n`.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.link_singleton`: the links of the vertices are
  doubly Cohen–Macaulay.
* `TopComb.DoublyCohenMacaulay.isDoublyCohenMacaulay_simplexBoundary`: boundaries of simplices are
  doubly Cohen–Macaulay.
* `TopComb.DoublyCohenMacaulay.isMinimalCycleChain_sub_cone`: if `s` is a minimal cycle and `c` is a
  minimal chain with boundary `s`, then `c - v * s` is a minimal cycle for a further vertex `v`.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_cycle_of_facets`: two facets with a
  common face of codimension one belong to a minimal cycle.

## References

* E. Nevo, *Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes*,
  arXiv:math/0505334.
-/

@[expose] public section

open Finset Finsupp TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.Rigidity
open TopComb.StellarMoves (mem_deletion_singleton link_deletion_singleton_of_notMem)

namespace TopComb.DoublyCohenMacaulay

/-! ### Cones over minimal cycles -/

section Cone

variable {V R : Type*} [LinearOrder V] [CommRing R] {d : ℕ} {s c : Finset V →₀ R} {v : V}

/-- **Cones over minimal cycles** (E. Nevo, *Rigidity and the lower bound theorem for doubly
Cohen–Macaulay complexes*, Lemma 3.3, arXiv:math/0505334). Let `s` be a minimal cycle and let `c` be
a chain with boundary `s` such that no other subchain of `c` has boundary `s`. If the vertex `v`
does not belong to the sets of `c`, then `c - v * s` is a minimal cycle. -/
theorem isMinimalCycleChain_sub_cone (hs : IsMinimalCycleChain R d s)
    (hcard : ∀ t ∈ c.support, t.card = d + 1) (hbc : bd R c = s)
    (hmin : ∀ c', IsSubchain c' c → bd R c' = s → c' = c) (hv : ∀ t ∈ c.support, v ∉ t) :
    IsMinimalCycleChain R (d + 1) (c - cone R v s) := by
  have hc0 : ∀ t, v ∈ t → c t = 0 := fun t ht => by_contra fun h =>
    hv t (Finsupp.mem_support_iff.mpr h) ht
  have hs0 : ∀ t, v ∈ t → s t = 0 := fun t ht => by_contra fun h => by
    rw [← hbc] at h
    exact avoids_bd R (fun t' ht' => hv t' (Finsupp.mem_support_iff.mpr ht')) t h ht
  have hval : ∀ t, v ∉ t → (c - cone R v s) (insert v t) = -(sgn R (insert v t) v * s t) :=
    fun t ht => by
      rw [Finsupp.sub_apply, hc0 _ (Finset.mem_insert_self v t), cone_apply_insert R ht, zero_sub]
  have hval' : ∀ t, v ∉ t → (c - cone R v s) t = c t := fun t ht => by
    rw [Finsupp.sub_apply, cone_apply_of_notMem ht, sub_zero]
  refine ⟨fun h0 => ?_, fun t ht => ?_, ?_, fun z hz hbz hz0 => ?_⟩
  · obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hs.ne_zero
    have ht' := Finsupp.mem_support_iff.mp ht
    have hvt : v ∉ t := fun h => ht' (hs0 t h)
    have := hval t hvt
    rw [h0, Finsupp.zero_apply, eq_comm, neg_eq_zero] at this
    exact sgn_mul_ne_zero.mpr ht' this
  · rcases Finset.mem_union.mp (Finsupp.support_sub ht) with h | h
    · exact hcard t h
    · obtain ⟨t', ht', hvt, rfl⟩ := exists_of_cone_apply_ne_zero R (Finsupp.mem_support_iff.mp h)
      rw [Finset.card_insert_of_notMem hvt, hs.card_eq t' (Finsupp.mem_support_iff.mpr ht')]
  · rw [map_sub, bd_cone_eq, hs.bd_eq_zero, map_zero, sub_zero, hbc, sub_self]
  -- a subchain `z` that is a cycle: the part `y` without `v` is a subchain of `c`, and its boundary
  -- is a subchain of `s`
  set y := dropVertex R v z with hy
  have hyc : IsSubchain y c := fun t ht => by
    rw [hy, dropVertex_apply] at ht ⊢
    split_ifs at ht ⊢ with h
    · exact absurd rfl ht
    · rw [hz t ht, hval' t h]
  have hyb : ∀ t, v ∈ t → bd R y t = 0 := fun t ht => by_contra fun h =>
    avoids_bd R (fun t' ht' hv' => ht' (by rw [hy, dropVertex_apply, ite_eq_left hv'])) t h ht
  have hw : cone R v (bd R (z - y)) = z - y := cone_bd_of_forall_mem mem_of_sub_dropVertex
  rw [map_sub, hbz, zero_sub, map_neg] at hw
  have hzt : ∀ t, v ∉ t → z (insert v t) = -(sgn R (insert v t) v * bd R y t) := fun t ht => by
    have := DFunLike.congr_fun hw (insert v t)
    rw [Finsupp.neg_apply, cone_apply_insert R ht, Finsupp.sub_apply, hy, dropVertex_apply,
      ite_eq_left (Finset.mem_insert_self v t), sub_zero] at this
    exact this.symm
  have hys : IsSubchain (bd R y) s := fun t ht => by
    have hvt : v ∉ t := fun h => ht (hyb t h)
    have h1 : z (insert v t) ≠ 0 := by
      rw [hzt t hvt, neg_ne_zero]
      exact sgn_mul_ne_zero.mpr ht
    have h2 := hz _ h1
    rw [hzt t hvt, hval t hvt, neg_inj] at h2
    have h3 := congrArg (sgn R (insert v t) v * ·) h2
    simpa only [← mul_assoc, sgn_sq, one_mul] using h3
  by_cases h0 : bd R y = 0
  · -- then `z = y`, and `c - y` has boundary `s`
    rw [h0, map_zero, neg_zero, eq_comm, sub_eq_zero] at hw
    have h1 := hmin (c - y) hyc.sub (by rw [map_sub, hbc, h0, sub_zero])
    rw [sub_eq_self, ← hw] at h1
    exact absurd h1 hz0
  · have h1 := hs.eq_of_subchain _ hys (bd_bd R y) h0
    rw [h1, hmin y hyc h1, eq_comm, sub_eq_iff_eq_add, neg_add_eq_sub] at hw
    exact hw

end Cone

/-! ### Doubly Cohen–Macaulay complexes -/

section Basic

variable {ι R : Type*} [DecidableEq ι] [CommRing R] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- The complex `K` is **doubly Cohen–Macaulay** over `R` of dimension `n`: it is Cohen–Macaulay
over `R` of dimension `n`, and for each vertex `v` the complex of the faces that do not contain `v`
is Cohen–Macaulay over `R` of dimension `n`. -/
structure IsDoublyCohenMacaulay (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex ι)
    (n : ℕ) : Prop where
  isCohenMacaulay : IsCohenMacaulay R K
  exists_facet : ∃ s ∈ K, s.card = n + 1
  card_le : ∀ s ∈ K, s.card ≤ n + 1
  isCohenMacaulay_deletion : ∀ v, {v} ∈ K → IsCohenMacaulay R (deletion K {v})
  exists_facet_notMem : ∀ v, {v} ∈ K → ∃ s ∈ K, v ∉ s ∧ s.card = n + 1

/-- A Cohen–Macaulay complex of dimension `n` is pure of dimension `n`. -/
theorem isPure_of_isCohenMacaulay [Nontrivial R] (hK : IsCohenMacaulay R K)
    (h : ∃ s ∈ K, s.card = n + 1) (hle : ∀ s ∈ K, s.card ≤ n + 1) : IsPure K n := by
  obtain ⟨s, hs, hc⟩ := h
  have hmax : Maximal (· ∈ K) s := ⟨hs, fun t ht hst =>
    (Finset.eq_of_subset_of_card_le hst (by rw [hc]; exact hle t ht)).superset⟩
  have := hK.isPure hmax
  rwa [hc, Nat.add_sub_cancel] at this

theorem IsDoublyCohenMacaulay.isPure [Nontrivial R] (hK : IsDoublyCohenMacaulay R K n) :
    IsPure K n := isPure_of_isCohenMacaulay hK.isCohenMacaulay hK.exists_facet hK.card_le

theorem IsDoublyCohenMacaulay.isPure_deletion [Nontrivial R] (hK : IsDoublyCohenMacaulay R K n)
    {v : ι} (hv : {v} ∈ K) : IsPure (deletion K {v}) n :=
  isPure_of_isCohenMacaulay (hK.isCohenMacaulay_deletion v hv)
    ((hK.exists_facet_notMem v hv).imp fun _ h =>
      ⟨mem_deletion_singleton.mpr ⟨h.1, h.2.1⟩, h.2.2⟩)
    fun s hs => hK.card_le s (mem_deletion_singleton.mp hs).1

theorem IsDoublyCohenMacaulay.ne_bot (hK : IsDoublyCohenMacaulay R K n) : K ≠ ⊥ := by
  rintro rfl
  obtain ⟨s, hs, -⟩ := hK.exists_facet
  exact notMem_bot hs

/-- A face without the vertex `v` lies in a facet without the vertex `v`. -/
theorem IsDoublyCohenMacaulay.exists_facet_superset [Nontrivial R]
    (hK : IsDoublyCohenMacaulay R K n) {v : ι} (hv : {v} ∈ K) {s : Finset ι}
    (hs : s ∈ augFaces K) (hvs : v ∉ s) : ∃ t ∈ K, s ⊆ t ∧ v ∉ t ∧ t.card = n + 1 := by
  rcases hs with rfl | hs
  · obtain ⟨t, ht, hvt, hc⟩ := hK.exists_facet_notMem v hv
    exact ⟨t, ht, empty_subset t, hvt, hc⟩
  · obtain ⟨t, ht, hst, hc⟩ :=
      isPure_iff.mp (hK.isPure_deletion hv) s (mem_deletion_singleton.mpr ⟨hs, hvs⟩)
    obtain ⟨ht, hvt⟩ := mem_deletion_singleton.mp ht
    exact ⟨t, ht, hst, hvt, hc⟩

/-- **The links of the vertices** of a doubly Cohen–Macaulay complex are doubly Cohen–Macaulay. -/
theorem IsDoublyCohenMacaulay.link_singleton [Nontrivial R]
    (hK : IsDoublyCohenMacaulay R K (n + 1)) {v : ι} (hv : {v} ∈ K) :
    IsDoublyCohenMacaulay R (link K {v}) n := by
  have key : ∀ t ∈ K, v ∈ t → t.card = n + 1 + 1 →
      t.erase v ∈ link K {v} ∧ (t.erase v).card = n + 1 := fun t ht hvt hc => by
    have h1 : (t.erase v).card = n + 1 := by rw [card_erase_of_mem hvt, hc, Nat.add_sub_cancel]
    exact ⟨erase_mem_link ht hvt (card_pos.mp (by omega)), h1⟩
  refine ⟨hK.isCohenMacaulay.link _, ?_, fun s hs => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨t, ht, hvt, hc⟩ := isPure_iff.mp hK.isPure _ hv
    exact ⟨_, key t ht (singleton_subset_iff.mp hvt) hc⟩
  · obtain ⟨-, h1, h2⟩ := mem_link.mp hs
    have := hK.card_le _ h2
    rw [card_union_of_disjoint h1, card_singleton] at this
    omega
  all_goals
    obtain ⟨-, h1, h2⟩ := mem_link.mp hw
    have hwv : w ≠ v := fun h => by simp [h] at h1
    have hwK : {w} ∈ K :=
      (K.isRelLowerSet_faces h2).2 subset_union_left (singleton_nonempty w)
  · rw [← link_deletion_singleton_of_notMem hv (by simpa using hwv)]
    exact (hK.isCohenMacaulay_deletion w hwK).link _
  · obtain ⟨t, ht, hvt, hwt, hc⟩ := hK.exists_facet_superset hwK (.inr hv) (by simpa using hwv)
    obtain ⟨h3, h4⟩ := key t ht (singleton_subset_iff.mp hvt) hc
    exact ⟨_, h3, fun h => hwt (mem_of_mem_erase h), h4⟩

/-- **Boundaries of simplices** are doubly Cohen–Macaulay over every ring: the complex of the
nonempty proper subsets of a set `V` with `n + 2` elements has dimension `n`, and without the vertex
`v` it is the simplex on `V - v`. -/
theorem isDoublyCohenMacaulay_simplexBoundary [Small.{0} ι] {V : Finset ι} (hV : V.card = n + 2) :
    IsDoublyCohenMacaulay R (simplexBoundary V) n := by
  have hfacet : ∀ v ∈ V, V.erase v ∈ simplexBoundary V ∧ (V.erase v).card = n + 1 := fun v hv => by
    have h : (V.erase v).card = n + 1 := by rw [card_erase_of_mem hv, hV]; rfl
    exact ⟨mem_simplexBoundary.mpr ⟨card_pos.mp (by omega), erase_ssubset hv⟩, h⟩
  have hmem : ∀ v, {v} ∈ simplexBoundary V → v ∈ V := fun v hv =>
    singleton_subset_iff.mp (mem_simplexBoundary.mp hv).2.subset
  refine ⟨(isHomotopyCohenMacaulay_simplexBoundary hV).isCohenMacaulay, ?_, fun s hs => ?_,
    fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < V.card)
    exact ⟨_, hfacet v hv⟩
  · have := card_lt_card (mem_simplexBoundary.mp hs).2
    omega
  · have h : deletion (simplexBoundary V) {v} = simplex (V.erase v) := by
      refine SetLike.ext fun s => ?_
      rw [mem_deletion_singleton, mem_simplexBoundary, mem_simplex, subset_erase]
      refine ⟨fun h => ⟨h.1.1, h.1.2.subset, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2.2⟩⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨h.2.1, fun e => h.2.2 (e ▸ hmem v hv)⟩
    rw [h]
    exact (isHomotopyCohenMacaulay_simplex _).isCohenMacaulay
  · exact ⟨_, (hfacet v (hmem v hv)).1, notMem_erase v V, (hfacet v (hmem v hv)).2⟩

end Basic

/-! ### Facets in a common minimal cycle -/

section Cycles

variable {ι R : Type*} [LinearOrder ι] [CommRing R] [Nontrivial R]
  {K : PreAbstractSimplicialComplex ι} {n : ℕ}

omit [Nontrivial R] in
theorem bd_single_singleton (a : ι) (r : R) : bd R (single {a} r) = single ∅ r := by
  rw [bd_single, bdFace, Finset.sum_singleton, sgn, pos, Finset.filter_singleton]
  simp

/-- The difference of two vertices is a minimal cycle. -/
theorem isMinimalCycleChain_single_sub_single {a b : ι} (hab : a ≠ b) :
    IsMinimalCycleChain R 1 (single {a} 1 - single {b} 1 : Finset ι →₀ R) := by
  have hab' : ({a} : Finset ι) ≠ {b} := fun h => hab (singleton_injective h)
  have hsub : ∀ s, (single {a} 1 - single {b} 1 : Finset ι →₀ R) s ≠ 0 →
      s = {a} ∨ s = {b} := fun s hs => by
    by_contra h
    push Not at h
    exact hs (by rw [Finsupp.sub_apply, single_eq_of_ne h.1, single_eq_of_ne h.2, sub_zero])
  have ha : (single {a} 1 - single {b} 1 : Finset ι →₀ R) {a} = 1 := by
    rw [Finsupp.sub_apply, single_eq_same, single_eq_of_ne hab', sub_zero]
  have hb : (single {a} 1 - single {b} 1 : Finset ι →₀ R) {b} = -1 := by
    rw [Finsupp.sub_apply, single_eq_same, single_eq_of_ne hab'.symm, zero_sub]
  refine ⟨fun h => ?_, fun s hs => ?_, ?_, fun z hz hbz hz0 => ?_⟩
  · rw [h] at ha
    exact zero_ne_one ha
  · rcases hsub s (Finsupp.mem_support_iff.mp hs) with rfl | rfl <;> exact card_singleton _
  · rw [map_sub, bd_single_singleton, bd_single_singleton, sub_self]
  · have h0 : ∀ s, s ≠ {a} → s ≠ {b} → z s = 0 := fun s h1 h2 => by
      by_contra h
      exact (hsub s (hz s h ▸ h)).elim h1 h2
    have hz' : z = single {a} (z {a}) + single {b} (z {b}) := by
      ext s
      by_cases h1 : s = {a}
      · rw [h1, Finsupp.add_apply, single_eq_same, single_eq_of_ne hab', add_zero]
      by_cases h2 : s = {b}
      · rw [h2, Finsupp.add_apply, single_eq_same, single_eq_of_ne hab'.symm, zero_add]
      rw [Finsupp.add_apply, single_eq_of_ne h1, single_eq_of_ne h2, add_zero, h0 s h1 h2]
    have h1 : z {a} + z {b} = 0 := by
      rw [hz', map_add, bd_single_singleton, bd_single_singleton, ← Finsupp.single_add] at hbz
      simpa using DFunLike.congr_fun hbz ∅
    by_cases h2 : z {a} = 0
    · rw [h2, zero_add] at h1
      exact absurd (by rw [hz', h2, h1, single_zero, single_zero, add_zero]) hz0
    · have h3 := (hz _ h2).trans ha
      rw [hz', h3, eq_neg_of_add_eq_zero_right h1, h3, single_neg, ← sub_eq_add_neg]

omit [Nontrivial R] in
/-- A chain with boundary `s` on the faces of a family has a minimal subchain with this
property. -/
theorem exists_minimal_filling {S : Set (Finset ι)} {m : ℕ} {s c : Finset ι →₀ R}
    (hc : SetChain.supp R S m c) (hbc : bd R c = s) :
    ∃ c', SetChain.supp R S m c' ∧ bd R c' = s ∧ ∀ y, IsSubchain y c' → bd R y = s → y = c' := by
  induction hk : c.support.card using Nat.strong_induction_on generalizing c with | _ k ih => ?_
  subst hk
  by_cases h : ∀ y, IsSubchain y c → bd R y = s → y = c
  · exact ⟨c, hc, hbc, h⟩
  · push Not at h
    obtain ⟨y, hy, hby, hne⟩ := h
    exact ih _ (hy.card_support_lt hne) ((supp_iff R).mpr fun t ht =>
      (supp_iff R).mp hc t (hy t ht ▸ ht)) hby rfl

/-- Let `r` be a face, or empty, such that `r ∪ {a}` and `r ∪ {b}` are facets of a doubly
Cohen–Macaulay complex. For each subset `τ` of `r` there is a minimal cycle in the link of `r ∖ τ`
that contains `τ ∪ {a}` and `τ ∪ {b}`. -/
theorem IsDoublyCohenMacaulay.exists_cycle_aux (hK : IsDoublyCohenMacaulay R K n) {r : Finset ι}
    {a b : ι} (hr : r.card = n) (hab : a ≠ b) (har : a ∉ r) (hbr : b ∉ r) (ha : insert a r ∈ K)
    (hb : insert b r ∈ K) (τ : Finset ι) (hτ : τ ⊆ r) :
    ∃ z, IsMinimalCycleChain R (τ.card + 1) z ∧
      (∀ s ∈ z.support, Disjoint s (r \ τ) ∧ s ∪ (r \ τ) ∈ K) ∧ insert a τ ∈ z.support ∧
        insert b τ ∈ z.support := by
  induction τ using Finset.induction_on with
  | empty =>
    have hab' : ({a} : Finset ι) ≠ {b} := fun h => hab (singleton_injective h)
    refine ⟨_, isMinimalCycleChain_single_sub_single (R := R) hab, fun s hs => ?_, ?_, ?_⟩
    · have hs' : s = {a} ∨ s = {b} := by
        by_contra h
        push Not at h
        exact Finsupp.mem_support_iff.mp hs
          (by rw [Finsupp.sub_apply, single_eq_of_ne h.1, single_eq_of_ne h.2, sub_zero])
      rw [sdiff_empty]
      rcases hs' with rfl | rfl
      · exact ⟨disjoint_singleton_left.mpr har, by rwa [singleton_union]⟩
      · exact ⟨disjoint_singleton_left.mpr hbr, by rwa [singleton_union]⟩
    · rw [Finsupp.mem_support_iff, insert_empty_eq, Finsupp.sub_apply, single_eq_same,
        single_eq_of_ne hab', sub_zero]
      exact one_ne_zero
    · rw [Finsupp.mem_support_iff, insert_empty_eq, Finsupp.sub_apply, single_eq_same,
        single_eq_of_ne hab'.symm, zero_sub, neg_ne_zero]
      exact one_ne_zero
  | insert v τ hvτ ih =>
    have hvr : v ∈ r := hτ (mem_insert_self v τ)
    have hτr : τ ⊆ r := (subset_insert v τ).trans hτ
    obtain ⟨s, hs, hsK, hsa, hsb⟩ := ih hτr
    set σ := r \ insert v τ with hσ
    have hσv : r \ τ = insert v σ := by
      rw [hσ]
      ext x
      simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hxv : x = v
        · exact .inl hxv
        · exact .inr ⟨h1, hxv, h2⟩
      · rintro (rfl | ⟨h1, -, h2⟩)
        · exact ⟨hvr, hvτ⟩
        · exact ⟨h1, h2⟩
    have hvσ : v ∉ σ := fun h => (mem_sdiff.mp h).2 (mem_insert_self v τ)
    have hvK : {v} ∈ K := (K.isRelLowerSet_faces ha).2
      (singleton_subset_iff.mpr (mem_insert_of_mem hvr)) (singleton_nonempty v)
    have hσK : σ ∈ augFaces (deletion K {v}) := by
      rcases σ.eq_empty_or_nonempty with h | h
      · exact .inl h
      · exact .inr (mem_deletion_singleton.mpr ⟨(K.isRelLowerSet_faces ha).2
          (sdiff_subset.trans (subset_insert a r)) h, hvσ⟩)
    -- the cycle `s` bounds in the link of `σ` in `K - v`
    have hcardσ : n + 1 - σ.card = τ.card + 2 := by
      have h1 : σ.card + (insert v τ).card = r.card := card_sdiff_add_card_eq_card hτ
      rw [card_insert_of_notMem hvτ] at h1
      omega
    have hne : deletion K {v} ≠ ⊥ := by
      obtain ⟨t, ht, hvt, -⟩ := hK.exists_facet_notMem v hvK
      intro h
      have h1 : t ∈ deletion K {v} := mem_deletion_singleton.mpr ⟨ht, hvt⟩
      rw [h] at h1
      exact notMem_bot h1
    have hacyc := (isCohenMacaulay_iff_of_isPure (hK.isPure_deletion hvK) hne).mp
      (hK.isCohenMacaulay_deletion v hvK) σ hσK
    rw [hcardσ, isAcyclicBelow_iff] at hacyc
    have hsv : ∀ t ∈ s.support, v ∉ t ∧ Disjoint t σ ∧ insert v t ∪ σ ∈ K := fun t ht => by
      obtain ⟨h1, h2⟩ := hsK t ht
      rw [hσv] at h1 h2
      rw [disjoint_insert_right] at h1
      refine ⟨h1.1, h1.2, ?_⟩
      rwa [insert_union, ← union_insert]
    obtain ⟨c, hc, hbc, hcmin⟩ : ∃ c,
        SetChain.supp R (augFaces (link (deletion K {v}) σ)) (τ.card + 2) c ∧ bd R c = s ∧
          ∀ y, IsSubchain y c → bd R y = s → y = c := by
      obtain ⟨c, hc, hbc⟩ := hacyc (τ.card + 1) (by omega) s ((supp_iff R).mpr fun t ht => by
        have ht' := Finsupp.mem_support_iff.mpr ht
        obtain ⟨h1, h2, h3⟩ := hsv t ht'
        have h4 := hs.card_eq t ht'
        refine ⟨(mem_augFaces_link hσK).mpr ⟨h2, .inr (mem_deletion_singleton.mpr ⟨?_, ?_⟩)⟩, h4⟩
        · exact (K.isRelLowerSet_faces h3).2 (union_subset_union_left (subset_insert v t))
            ((card_pos.mp (by omega)).mono subset_union_left)
        · exact fun h => (mem_union.mp h).elim h1 hvσ) hs.bd_eq_zero
      exact exists_minimal_filling hc hbc
    have hcK : ∀ t ∈ c.support, v ∉ t ∧ Disjoint t σ ∧ t ∪ σ ∈ K ∧ t.card = τ.card + 2 :=
      fun t ht => by
        obtain ⟨h1, h2⟩ := (supp_iff R).mp hc t (Finsupp.mem_support_iff.mp ht)
        obtain ⟨h3, h4⟩ := (mem_augFaces_link hσK).mp h1
        have h5 := (mem_augFaces_of_nonempty
          ((card_pos.mp (by omega : 0 < t.card)).mono subset_union_left)).mp h4
        obtain ⟨h6, h7⟩ := mem_deletion_singleton.mp h5
        exact ⟨fun h => h7 (mem_union_left _ h), h3, h6, h2⟩
    have hmem : ∀ x, x ∉ r → insert x τ ∈ s.support →
        insert x (insert v τ) ∈ (c - cone R v s).support := fun x hx h => by
      have hvx : v ∉ insert x τ := by
        rw [mem_insert, not_or]
        exact ⟨fun h' => hx (h' ▸ hvr), hvτ⟩
      rw [Finset.insert_comm, Finsupp.mem_support_iff, Finsupp.sub_apply, cone_apply_insert R hvx,
        Finsupp.notMem_support_iff.mp fun h' => (hcK _ h').1 (mem_insert_self v _), zero_sub,
        neg_ne_zero]
      exact sgn_mul_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    refine ⟨c - cone R v s, ?_, fun t ht => ?_, hmem a har hsa, hmem b hbr hsb⟩
    · rw [card_insert_of_notMem hvτ]
      exact isMinimalCycleChain_sub_cone hs (fun t ht => (hcK t ht).2.2.2) hbc hcmin
        fun t ht => (hcK t ht).1
    · rcases Finset.mem_union.mp (Finsupp.support_sub ht) with h | h
      · exact ⟨(hcK t h).2.1, (hcK t h).2.2.1⟩
      · obtain ⟨t', ht', hvt, rfl⟩ := exists_of_cone_apply_ne_zero R (Finsupp.mem_support_iff.mp h)
        obtain ⟨-, h1, h2⟩ := hsv t' (Finsupp.mem_support_iff.mpr ht')
        exact ⟨disjoint_insert_left.mpr ⟨hvσ, h1⟩, h2⟩

/-- Two facets of a doubly Cohen–Macaulay complex that have a common face of codimension one belong
to a minimal cycle on facets of the complex. -/
theorem IsDoublyCohenMacaulay.exists_cycle_of_facets (hK : IsDoublyCohenMacaulay R K n)
    {A B : Finset ι} (hA : A ∈ K) (hB : B ∈ K) (hAc : A.card = n + 1) (hBc : B.card = n + 1)
    (hAB : A ≠ B) (h : n ≤ (A ∩ B).card) :
    ∃ z, IsMinimalCycleChain R (n + 1) z ∧ (∀ s ∈ z.support, s ∈ K) ∧ A ∈ z.support ∧
      B ∈ z.support := by
  have hlt : (A ∩ B).card < n + 1 := by
    refine lt_of_le_of_ne (hAc ▸ card_le_card inter_subset_left) fun h' => hAB ?_
    have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by rw [h', hAc])
    have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by rw [h', hBc])
    exact h1.symm.trans h2
  have hr : (A ∩ B).card = n := by omega
  have key : ∀ C : Finset ι, A ∩ B ⊆ C → C.card = n + 1 →
      ∃ x, x ∉ A ∩ B ∧ insert x (A ∩ B) = C := fun C hC hCc => by
    obtain ⟨x, hx, hxC⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hC, fun h' => by rw [h'] at hr; omega⟩)
    exact ⟨x, hxC, eq_of_subset_of_card_le (insert_subset hx hC)
      (by rw [card_insert_of_notMem hxC, hr, hCc])⟩
  obtain ⟨a, ha, haA⟩ := key A inter_subset_left hAc
  obtain ⟨b, hb, hbB⟩ := key B inter_subset_right hBc
  obtain ⟨z, hz, hzK, h1, h2⟩ := hK.exists_cycle_aux hr (a := a) (b := b)
    (fun h => hAB (haA.symm.trans (h ▸ hbB))) ha hb (by rwa [haA]) (by rwa [hbB]) _ Subset.rfl
  rw [hr] at hz
  refine ⟨z, hz, fun s hs => ?_, haA ▸ h1, hbB ▸ h2⟩
  have := (hzK s hs).2
  rwa [sdiff_self, bot_eq_empty, union_empty] at this

end Cycles

end TopComb.DoublyCohenMacaulay
