module

public import TopComb.Morse.Patchwork
public import TopComb.Morse.RegularComplex
public import TopComb.Shelling.Nonpure

@[expose] public section

/-!
# The acyclic matching of a shelling

Let `F` be a shelling of a poset `P` of simplices (`TopComb.FaceLabeling.IsShelling`), indexed by a
well-ordered set `I`. Assign to each simplex `σ` the first index `j` with `σ ≤ F j`. This is a
monotone map `P →o I`, and its fibre over `j` is the interval of the faces of `F j` that contain the
restriction set `restriction F j`, that is, a Boolean lattice; for the first index the empty simplex
is left out. By the patchwork theorem, acyclic matchings on these intervals form an acyclic matching
on `P`. Here the matchings are given by adding or removing a vertex `a j ∈ F j` outside
`restriction F j`. The critical simplices are the spanning simplices and one vertex.

## Main definitions

* `FaceLabeling.IsShelling.firstIndex`: the monotone map to the index set.
* `FaceLabeling.IsShelling.fiberOrderIso`: the fibres are intervals of finite sets.
* `FaceLabeling.IsShelling.matching hF a`: the matching.

## Main results

* `FaceLabeling.IsShelling.isAcyclic_patch_iff`: a family of matchings on the intervals gives an
  acyclic matching if and only if all matchings of the family are acyclic.
* `FaceLabeling.IsShelling.isAcyclic_matching`,
  `FaceLabeling.IsShelling.mem_critical_matching`.
* `FaceLabeling.IsShelling.exists_isAcyclic`: there is an acyclic matching whose critical simplices
  are the spanning simplices and one vertex of the first simplex, which can be prescribed.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 12.3 and Remark 12.4,
  pp. 212–213.
-/

universe u v w

namespace TopComb.FaceLabeling

open PosetMatching

variable {P : Type u} {V : Type v} [PartialOrder P] {L : FaceLabeling P V} {I : Type w}
  [LinearOrder I] {F : I → P}

/-- For each simplex of a shelling that is not spanning there is a vertex outside its restriction
set. If a vertex of the first simplex is given, it can be chosen for this simplex. -/
theorem exists_apex [Nonempty V] (F : I → P) {j₀ : I}
    (h₀ : ∀ i, j₀ ≤ i) {v : V} (hv : v ∈ L.vert (F j₀)) : ∃ a : I → V, a j₀ = v ∧
      ∀ j, ¬ L.IsSpanning F j → a j ∈ L.vert (F j) ∧ a j ∉ L.restriction F j := by
  classical
  have h : ∀ j, ∃ x, (j = j₀ → x = v) ∧
      (¬ L.IsSpanning F j → x ∈ L.vert (F j) ∧ x ∉ L.restriction F j) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      exact ⟨v, fun _ => rfl, fun _ => ⟨hv, by simp [restriction_eq_empty_of_forall_le h₀]⟩⟩
    · by_cases hs : L.IsSpanning F j
      · exact ⟨Classical.arbitrary V, fun h => (hj h).elim, fun h => (h hs).elim⟩
      · obtain ⟨x, hx⟩ := Finset.not_subset.mp (mt isSpanning_iff_subset.mpr hs)
        exact ⟨x, fun h => (hj h).elim, fun _ => hx⟩
  choose a h₁ h₂ using h
  exact ⟨a, h₁ j₀ rfl, h₂⟩

namespace IsShelling

variable [WellFoundedLT I] (hF : L.IsShelling F)

/-- The first index `j` with `σ ≤ F j`. -/
noncomputable def firstIndex : P →o I where
  toFun σ := wellFounded_lt.min {j | σ ≤ F j} (hF.exists_le σ)
  monotone' σ τ h := le_of_not_gt (WellFounded.not_lt_min wellFounded_lt {j | σ ≤ F j}
    (h.trans (WellFounded.min_mem wellFounded_lt {j | τ ≤ F j} (hF.exists_le τ))))

theorem le_firstIndex (σ : P) : σ ≤ F (hF.firstIndex σ) :=
  WellFounded.min_mem wellFounded_lt {j | σ ≤ F j} (hF.exists_le σ)

theorem firstIndex_le {σ : P} {j : I} (h : σ ≤ F j) : hF.firstIndex σ ≤ j :=
  le_of_not_gt (WellFounded.not_lt_min wellFounded_lt {j | σ ≤ F j} h)

/-- The first index of `σ` is `j` if and only if `σ` is a face of `F j` that contains the
restriction set of `F j`. -/
theorem firstIndex_eq_iff {σ : P} {j : I} :
    hF.firstIndex σ = j ↔ σ ≤ F j ∧ L.restriction F j ⊆ L.vert σ := by
  constructor
  · rintro rfl
    refine ⟨hF.le_firstIndex σ, ?_⟩
    by_contra h
    obtain ⟨i, hi, hσi⟩ := (hF.exists_lt_iff (hF.le_firstIndex σ)).mpr h
    exact hi.not_ge (hF.firstIndex_le hσi)
  · rintro ⟨h, hR⟩
    refine (hF.firstIndex_le h).antisymm (le_of_not_gt fun hlt => ?_)
    exact (hF.exists_lt_iff h).mp ⟨_, hlt, hF.le_firstIndex σ⟩ hR

theorem firstIndex_apply (j : I) : hF.firstIndex (F j) = j :=
  hF.firstIndex_eq_iff.mpr ⟨le_rfl, restriction_subset⟩

variable (L F) in
/-- The nonempty sets of vertices between the restriction set of `F j` and `F j`. -/
abbrev Interval (j : I) : Type v :=
  {s : Finset V // s.Nonempty ∧ L.restriction F j ⊆ s ∧ s ⊆ L.vert (F j)}

/-- The simplices with first index `j` form the interval of the nonempty sets of vertices between
`restriction F j` and the set of all vertices of `F j`. -/
noncomputable def fiberOrderIso (j : I) : (hF.firstIndex ⁻¹' {j} : Set P) ≃o Interval L F j where
  toFun σ := ⟨L.vert σ.1, L.vert_nonempty _, (hF.firstIndex_eq_iff.mp σ.2).2,
    L.vert_mono (hF.firstIndex_eq_iff.mp σ.2).1⟩
  invFun s := ⟨L.faceOn (F j) s.1 s.2.1 s.2.2.2, hF.firstIndex_eq_iff.mpr
    ⟨faceOn_le s.2.1 s.2.2.2, by rw [vert_faceOn]; exact s.2.2.1⟩⟩
  left_inv σ := Subtype.ext (eq_of_vert_eq (faceOn_le (L.vert_nonempty σ.1)
    (L.vert_mono (hF.firstIndex_eq_iff.mp σ.2).1)) (hF.firstIndex_eq_iff.mp σ.2).1
    (vert_faceOn (L.vert_nonempty σ.1) (L.vert_mono (hF.firstIndex_eq_iff.mp σ.2).1)))
  right_inv s := Subtype.ext (vert_faceOn s.2.1 s.2.2.2)
  map_rel_iff' {σ σ'} := (le_iff_vert_subset (hF.firstIndex_eq_iff.mp σ.2).1
    (hF.firstIndex_eq_iff.mp σ'.2).1).symm

@[simp]
theorem coe_fiberOrderIso {j : I} (σ : (hF.firstIndex ⁻¹' {j} : Set P)) :
    (hF.fiberOrderIso j σ).1 = L.vert σ.1 := rfl

/-- **Patchwork along a shelling.** Matchings on the intervals between `restriction F j` and `F j`
form a matching on the poset of simplices, which is acyclic if and only if all of them are. -/
theorem isAcyclic_patch_iff (M : ∀ j, PosetMatching (Interval L F j)) :
    (patch hF.firstIndex fun j => (M j).comap (hF.fiberOrderIso j).toOrderEmbedding).IsAcyclic ↔
      ∀ j, (M j).IsAcyclic := by
  rw [PosetMatching.isAcyclic_patch_iff]
  refine forall_congr' fun j => ⟨fun h => ?_, fun h => h.comap _⟩
  have e : ((M j).comap (hF.fiberOrderIso j).toOrderEmbedding).comap
      (hF.fiberOrderIso j).symm.toOrderEmbedding = M j := by
    refine PosetMatching.ext_pairs (Set.ext fun ⟨x, y⟩ => ?_)
    rw [mk_mem_pairs_comap, mk_mem_pairs_comap]
    simp
  exact e ▸ h.comap (hF.fiberOrderIso j).symm.toOrderEmbedding

section

variable [DecidableEq V] (a : I → V)

open Classical in
/-- The matching of a shelling: a simplex `σ` with first index `j` is matched with the simplex that
is obtained by adding or removing the vertex `a j`, if this simplex also has first index `j`. -/
noncomputable def matching : PosetMatching P :=
  patch hF.firstIndex fun j =>
    (insertMatching (fun s : Finset V => s.Nonempty ∧ L.restriction F j ⊆ s ∧ s ⊆ L.vert (F j))
      (a j)).comap (hF.fiberOrderIso j).toOrderEmbedding

theorem isAcyclic_matching : (hF.matching a).IsAcyclic :=
  PosetMatching.isAcyclic_patch fun _ => isAcyclic_insertMatching.comap _

/-- The critical simplices of the matching: the spanning simplices, and the vertex `a j` of the
first simplex `F j`. Here `a j` has to be a vertex of `F j` outside `restriction F j` for each `F j`
that is not spanning. -/
theorem mem_critical_matching
    (ha : ∀ j, ¬ L.IsSpanning F j → a j ∈ L.vert (F j) ∧ a j ∉ L.restriction F j) {σ : P} :
    σ ∈ (hF.matching a).critical ↔
      σ ∈ L.spanning F ∨ ∃ j, (∀ i, j ≤ i) ∧ σ ≤ F j ∧ L.vert σ = {a j} := by
  classical
  obtain ⟨hle, hR⟩ := hF.firstIndex_eq_iff.mp (rfl : hF.firstIndex σ = hF.firstIndex σ)
  have hne := L.vert_nonempty σ
  have hcrit : σ ∈ (hF.matching a).critical ↔ _ := (mem_critical_patch rfl).trans
    ((mem_critical_comap_orderIso (hF.fiberOrderIso (hF.firstIndex σ))).trans
      mem_critical_insertMatching)
  rw [hcrit]
  simp only [coe_fiberOrderIso]
  generalize hF.firstIndex σ = j at hle hR
  have hsp : σ ∈ L.spanning F ↔ L.IsSpanning F j := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      rwa [← hF.eq_of_le hle]
    · exact fun h => ⟨j, h, (eq_of_le_of_vert_subset hle (h ▸ hR)).symm⟩
  rw [hsp]
  by_cases hs : L.IsSpanning F j
  · refine iff_of_true ?_ (Or.inl hs)
    have hσ : L.vert σ = L.vert (F j) := (L.vert_mono hle).antisymm (hs ▸ hR)
    rw [hσ, hs]
    by_cases hj : a j ∈ L.vert (F j)
    · exact Or.inr ⟨hj, fun h => Finset.notMem_erase _ _ (h.2.1 hj)⟩
    · exact Or.inl ⟨hj, fun h => hj (h.2.2 (Finset.mem_insert_self _ _))⟩
  · obtain ⟨h₁, h₂⟩ := ha j hs
    rw [or_iff_right hs, or_iff_right fun h => h.2 ⟨Finset.insert_nonempty _ _,
      hR.trans (Finset.subset_insert _ _), Finset.insert_subset h₁ (L.vert_mono hle)⟩]
    constructor
    · rintro ⟨h, h'⟩
      have he : (L.vert σ).erase (a j) = ∅ := by
        by_contra hne'
        exact h' ⟨Finset.nonempty_iff_ne_empty.mpr hne', Finset.subset_erase.mpr ⟨hR, h₂⟩,
          (Finset.erase_subset _ _).trans (L.vert_mono hle)⟩
      have hσ : L.vert σ = {a j} := by rw [← Finset.insert_erase h, he]; rfl
      refine ⟨j, hF.restriction_eq_empty_iff.mp (Finset.eq_empty_of_forall_notMem fun x hx => ?_),
        hle, hσ⟩
      have := hR hx
      rw [hσ, Finset.mem_singleton] at this
      exact h₂ (this ▸ hx)
    · rintro ⟨i, hi, hσi, hσ⟩
      have hij : i = j := by
        refine (hi j).antisymm (le_of_not_gt fun hlt => ?_)
        exact (hF.exists_lt_iff hle).mp ⟨i, hlt, hσi⟩ hR
      subst hij
      rw [hσ]
      exact ⟨Finset.mem_singleton_self _, fun h => by simpa using h.1⟩

end

include hF in
/-- **A shelling gives an acyclic matching.** The poset of simplices has an acyclic matching whose
critical simplices are the spanning simplices and one vertex `c`, which may be any vertex of the
first simplex. -/
theorem exists_isAcyclic {j₀ : I} (h₀ : ∀ i, j₀ ≤ i) {c : P} (hc : c ≤ F j₀)
    (hc' : (L.vert c).card = 1) :
    ∃ M : PosetMatching P, M.IsAcyclic ∧ M.critical = insert c (L.spanning F) := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc'
  have hv' : v ∈ L.vert (F j₀) := L.vert_mono hc (hv ▸ Finset.mem_singleton_self v)
  have : Nonempty V := ⟨v⟩
  obtain ⟨a, ha₀, ha⟩ := exists_apex (L := L) F h₀ hv'
  refine ⟨hF.matching a, hF.isAcyclic_matching a, Set.ext fun σ => ?_⟩
  rw [hF.mem_critical_matching a ha, or_comm, Set.mem_insert_iff]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨j, hj, hσ, hσ'⟩
    obtain rfl := (hj j₀).antisymm (h₀ j)
    exact eq_of_vert_eq hσ hc (hσ'.trans ((congrArg _ ha₀).trans hv.symm))
  · rintro rfl
    exact ⟨j₀, h₀, hc, hv.trans (congrArg _ ha₀.symm)⟩

end IsShelling

/-! ### The complex without the interiors of the spanning simplices -/

/-- The spanning simplices of a shelling are maximal, so the other simplices form a subcomplex. -/
theorem IsShelling.isLowerSet_compl_spanning (hF : L.IsShelling F) :
    IsLowerSet (L.spanning F)ᶜ := by
  rintro τ σ hστ hτ ⟨j, hj, rfl⟩
  obtain rfl : F j = τ := (hF.isMax_iff.mpr ⟨j, rfl⟩).eq_of_le hστ
  exact hτ ⟨j, hj, rfl⟩

/-- A vertex of the first simplex of a shelling is not spanning. -/
theorem IsShelling.notMem_spanning_of_le (hF : L.IsShelling F) {j₀ : I} (h₀ : ∀ i, j₀ ≤ i) {c : P}
    (hc : c ≤ F j₀) : c ∉ L.spanning F := by
  rintro ⟨j, hj, rfl⟩
  obtain rfl := hF.eq_of_le hc
  exact not_isSpanning_of_forall_le h₀ hj

end TopComb.FaceLabeling
