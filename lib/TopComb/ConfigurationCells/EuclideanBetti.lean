module

public import TopComb.ConfigurationCells.GeneratorTrees
public import TopComb.ConfigurationCells.PairingBetti
public import TopComb.ConfigurationCells.PlaneBetti
public import TopComb.ConfigurationCells.RayTrees

@[expose] public section

/-!
# The mod-2 Betti numbers of unordered configurations in Euclidean space

The dimension of `Hⁱ(F(ℝ^{d+1}, n)/𝔖_n; 𝔽₂)` is the number of multisets of sequences
`1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d`, `s ≥ 0`, such that the sum of the weights `2 ^ s` is `n` and the sum of the
degrees `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s` is `i` (`finrank_unorderedEuclidean`). Such multisets are the
monomials in iterated lower operations `Q_{i₁} ⋯ Q_{i_s}` on the class of a point.

The cells of `F(ℝ^d, N + 1)/𝔖_{N+1}` correspond to the full trees of level `d` with `N + 1` labels
(`exists_shape_eq`, `shape_injective`), and `card_rayPerms` gives the coefficients of the
coboundary. Thus `treePairing d` gives a `CellPairing` (`shapePairing`) whose cells without pair are
the critical trees.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CellTree Module
open TopComb.Height (F H)
open TopComb.Geometry (UnorderedEuclidean)

variable {d N : ℕ}

/-! ### Cells and trees -/

theorem shape_injective : Function.Injective (shape : (Fin N → Fin d) → CellTree Unit d) :=
  fun _ _ h ↦ (eq_of_treeOf_eq h).1

theorem isFull_shape (l : Fin N → Fin d) : IsFull (shape l) := isFull_treeOf _ _

theorem length_labels_shape (l : Fin N → Fin d) : (labels (shape l)).length = N + 1 := by
  rw [shape, labels_treeOf, List.length_ofFn]

theorem exists_shape_eq {t : CellTree Unit d} (ht : IsFull t) (h : (labels t).length = N + 1) :
    ∃ l : Fin N → Fin d, shape l = t := by
  obtain ⟨l, p, rfl⟩ := exists_treeOf_eq ht h
  exact ⟨l, rfl⟩

theorem dim_shape_add_codim (l : Fin N → Fin d) : dim (shape l) + codim l = (N + 1) * d :=
  dim_treeOf_add_codim _ _

theorem incident_shape_iff {l a : Fin N → Fin d} (h : codim a = codim l + 1) :
    Incident boundary (shape l) (shape a) ↔ Odd (rayPerms l a).card := by
  classical
  rw [card_rayPerms h, incident_iff]

theorem codim_eq_of_incident {l a : Fin N → Fin d} (h : Incident boundary (shape l) (shape a)) :
    codim a = codim l + 1 := by
  have h₁ := dim_of_mem_boundary h.mem
  have h₂ := dim_shape_add_codim l
  have h₃ := dim_shape_add_codim a
  omega

/-! ### The pairs of cells -/

/-- The cells of a pair of trees. -/
def ShapePair (l a : Fin N → Fin d) : Prop := (treePairing d).Pair (shape l) (shape a)

namespace ShapePair

variable {l l' a a' : Fin N → Fin d}

theorem incident (h : ShapePair l a) : Incident boundary (shape l) (shape a) :=
  (treePairing d).incident _ _ h

theorem left_unique (h : ShapePair l a) (h' : ShapePair l' a) : l = l' :=
  shape_injective ((treePairing d).left_unique _ _ _ h h')

theorem right_unique (h : ShapePair l a) (h' : ShapePair l a') : a = a' :=
  shape_injective ((treePairing d).right_unique _ _ _ h h')

theorem odd_card (h : ShapePair l a) : Odd (rayPerms l a).card :=
  (incident_shape_iff (codim_eq_of_incident h.incident)).mp h.incident

end ShapePair

open Classical in
/-- **The pairs of cells** given by the pairs of trees. -/
def shapePairing (d N : ℕ) : CellPairing d N (treePairing d).κ where
  upper := Finset.univ.filter fun a ↦ ∃ l, ShapePair l a
  partner a := if h : ∃ l, ShapePair l a then h.choose else a
  key a := (treePairing d).key (shape a)
  one_le_codim a ha := by
    have h := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left h]
    refine Nat.one_le_iff_ne_zero.mpr fun h₀ ↦ Nat.not_even_iff_odd.mpr h.choose_spec.odd_card ?_
    have := codim_eq_of_incident h.choose_spec.incident
    exact even_card_rayPerms h₀ (by omega)
  codim_eq a ha := by
    have h := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left h]
    exact codim_eq_of_incident h.choose_spec.incident
  partner_notMem a ha h' := by
    have h := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left h] at h'
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp h').2
    exact (treePairing d).not_pair _ _ _ hl h.choose_spec
  injOn_partner a ha b hb h := by
    have ha := (Finset.mem_filter.mp ha).2
    have hb := (Finset.mem_filter.mp hb).2
    simp only [dite_eq_left ha, dite_eq_left hb] at h
    exact ha.choose_spec.right_unique (h ▸ hb.choose_spec)
  odd_card a ha := by
    have h := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left h]
    exact h.choose_spec.odd_card
  key_lt a ha b hb hab hc ho := by
    have ha := (Finset.mem_filter.mp ha).2
    have hb := (Finset.mem_filter.mp hb).2
    rw [dite_eq_left ha] at ho
    have hac := codim_eq_of_incident ha.choose_spec.incident
    rw [← (treePairing d).key_eq _ _ ha.choose_spec]
    refine (treePairing d).key_lt _ _ _ _ (isFull_shape b) hb.choose_spec ha.choose_spec
      ((incident_shape_iff (by omega)).mpr ho) fun h ↦ hab ?_
    have h := shape_injective h
    exact ha.choose_spec.right_unique (h ▸ hb.choose_spec)

theorem mem_upper_shapePairing {a : Fin N → Fin d} :
    a ∈ (shapePairing d N).upper ↔ ∃ l, ShapePair l a := by
  simp [shapePairing]

theorem partner_shapePairing {l a : Fin N → Fin d} (h : ShapePair l a) :
    (shapePairing d N).partner a = l := by
  have h' : ∃ l, ShapePair l a := ⟨l, h⟩
  exact (dite_eq_left h').trans (h'.choose_spec.left_unique h)

/-- The cells without pair are the critical trees. -/
theorem mem_unmatched_shapePairing {a : Fin N → Fin d} :
    a ∈ (shapePairing d N).unmatched ↔ ∃ s, (treePairing d).ι s = shape a := by
  rw [CellPairing.mem_unmatched, mem_upper_shapePairing]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases (treePairing d).total _ (isFull_shape a) with h | ⟨u, h⟩ | ⟨w, h⟩
    · exact h
    · have hf := ((treePairing d).full_iff _ _ h).mp (isFull_shape a)
      have hl := (perm_of_mem_boundary ((treePairing d).incident _ _ h).mem).length_eq
      obtain ⟨b, rfl⟩ := exists_shape_eq (N := N) hf (hl.symm.trans (length_labels_shape a))
      exact absurd (partner_shapePairing (l := a) (a := b) h)
        (h₂ b (mem_upper_shapePairing.mpr ⟨a, h⟩))
    · have hf := ((treePairing d).full_iff _ _ h).mpr (isFull_shape a)
      have hl := (perm_of_mem_boundary ((treePairing d).incident _ _ h).mem).length_eq
      obtain ⟨b, rfl⟩ := exists_shape_eq (N := N) hf (hl.trans (length_labels_shape a))
      exact absurd ⟨b, h⟩ h₁
  · rintro ⟨s, hs⟩
    refine ⟨fun ⟨l, hl⟩ ↦ ((treePairing d).not_pair_ι s (shape l)).2 (hs ▸ hl), fun b hb he ↦ ?_⟩
    obtain ⟨l, hl⟩ := mem_upper_shapePairing.mp hb
    obtain rfl := (partner_shapePairing hl).symm.trans he
    exact ((treePairing d).not_pair_ι s (shape b)).1 (hs ▸ hl)

/-- The dimension is the number of the critical cells. -/
theorem finrank_eq_card_unmatched (d N i : ℕ) :
    finrank F (H (UnorderedEuclidean d (N + 1)) i) =
      ((shapePairing d N).unmatched.filter fun l ↦ codim l = i).card := by
  refine (shapePairing d N).finrank_unordered_eq (fun a ha l hl ↦ ?_) i
  obtain ⟨s, hs⟩ := mem_unmatched_shapePairing.mp ha
  refine Nat.not_odd_iff_even.mp fun ho ↦ (treePairing d).not_incident_ι s (shape l) ?_
  rw [hs]
  exact (incident_shape_iff hl).mpr ho

/-! ### The number of critical cells -/

/-- The multisets of sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d` of weight `n` and degree `i`. A sequence has
the weight `2 ^ s` and the degree `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s`. -/
abbrev IndexMonomial (d n i : ℕ) : Type :=
  {s : Multiset (IndexSequence d) // (s.map fun I ↦ 2 ^ I.1.length).sum = n ∧
    (s.map fun I ↦ lowerDegree I.1).sum = i}

theorem indices_equiv_symm {d : ℕ} (I : IndexSequence d) :
    Gen.indices ((Gen.equiv d).symm I) = I.1 :=
  congrArg Subtype.val ((Gen.equiv d).apply_symm_apply I)

/-- A critical tree is a cell of codimension `i` if and only if the multiset has degree `i`. -/
theorem exists_shape_eq_critical_iff (s : Critical (d + 1)) (i : ℕ) :
    (∃ l : Fin N → Fin (d + 1), codim l = i ∧ (treePairing (d + 1)).ι s = shape l) ↔
      (s.1.map fun z ↦ 2 ^ (Gen.indices z).length).sum = N + 1 ∧
        (s.1.map fun z ↦ lowerDegree (Gen.indices z)).sum = i := by
  have h₁ := length_labels_critical s
  have h₂ := dim_critical s
  constructor
  · rintro ⟨l, hc, hl⟩
    rw [hl, length_labels_shape] at h₁
    rw [hl, ← h₁, ← dim_shape_add_codim l] at h₂
    exact ⟨h₁.symm, by omega⟩
  · rintro ⟨h₃, h₄⟩
    obtain ⟨l, hl⟩ := exists_shape_eq (N := N) ((treePairing (d + 1)).full_ι s) (h₁.trans h₃)
    refine ⟨l, ?_, hl.symm⟩
    rw [← hl, h₃, h₄, ← dim_shape_add_codim l] at h₂
    omega

/-- The critical cells of codimension `i` correspond to the multisets of degree `i`. -/
theorem nonempty_equiv_unmatched (d N i : ℕ) :
    Nonempty ({l // l ∈ (shapePairing (d + 1) N).unmatched.filter fun l ↦ codim l = i} ≃
      IndexMonomial d (N + 1) i) := by
  classical
  let U := (shapePairing (d + 1) N).unmatched.filter fun l ↦ codim l = i
  have hU (l) (hl : l ∈ U) : ∃ s : Critical (d + 1), (treePairing (d + 1)).ι s = shape l :=
    mem_unmatched_shapePairing.mp (Finset.mem_filter.mp hl).1
  choose f hf using hU
  let g (l : U) : IndexMonomial d (N + 1) i := ⟨(f l.1 l.2).1.map (Gen.equiv d), by
    have h := (exists_shape_eq_critical_iff (f l.1 l.2) i).mp
      ⟨l.1, (Finset.mem_filter.mp l.2).2, hf l.1 l.2⟩
    rw [Multiset.map_map, Multiset.map_map]
    exact h⟩
  have hg : Function.Bijective g := by
    constructor
    · intro l l' h
      have h := Multiset.map_injective (Gen.equiv d).injective (Subtype.ext_iff.mp h)
      refine Subtype.ext (shape_injective ?_)
      rw [← hf l.1 l.2, ← hf l'.1 l'.2, Subtype.ext h]
    · rintro ⟨t, h₁, h₂⟩
      have hs : (t.map (Gen.equiv d).symm).map (Gen.equiv d) = t := by simp [Multiset.map_map]
      have ht : t.map (Gen.equiv d).symm ≠ 0 := fun h ↦ by
        rw [Multiset.map_eq_zero.mp h] at h₁
        exact Nat.succ_ne_zero N h₁.symm
      obtain ⟨l, hc, hl⟩ := (exists_shape_eq_critical_iff (N := N) ⟨_, ht⟩ i).mpr (by
        simp only [Multiset.map_map, Function.comp_def, indices_equiv_symm]
        exact ⟨h₁, h₂⟩)
      have hlU : l ∈ U := Finset.mem_filter.mpr ⟨mem_unmatched_shapePairing.mpr ⟨_, hl⟩, hc⟩
      refine ⟨⟨l, hlU⟩, Subtype.ext ?_⟩
      have := (treePairing (d + 1)).ι_injective ((hf l hlU).trans hl.symm)
      exact (congrArg (fun s : Critical (d + 1) ↦ s.1.map (Gen.equiv d)) this).trans hs
  exact ⟨Equiv.ofBijective g hg⟩

theorem card_unmatched (d N i : ℕ) :
    ((shapePairing (d + 1) N).unmatched.filter fun l ↦ codim l = i).card =
      Nat.card (IndexMonomial d (N + 1) i) := by
  obtain ⟨e⟩ := nonempty_equiv_unmatched d N i
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem IndexMonomial.eq_zero {d i : ℕ} (s : IndexMonomial d 0 i) : s.1 = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun I hI ↦ ?_
  have := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
    (Multiset.mem_map_of_mem (fun I : IndexSequence d ↦ 2 ^ I.1.length) hI)
  rw [s.2.1] at this
  exact absurd this (not_le.mpr (Nat.two_pow_pos _))

instance instSubsingletonIndexMonomial (d i : ℕ) : Subsingleton (IndexMonomial d 0 i) :=
  ⟨fun s t ↦ Subtype.ext (s.eq_zero.trans t.eq_zero.symm)⟩

/-- There are finitely many multisets of given weight and degree. -/
instance instFiniteIndexMonomial (d n i : ℕ) : Finite (IndexMonomial d n i) := by
  cases n with
  | zero => infer_instance
  | succ N =>
    obtain ⟨e⟩ := nonempty_equiv_unmatched d N i
    exact .of_equiv _ e

/-- **The mod-2 Betti numbers of `F(ℝ^{d+1}, n)/𝔖_n`** (results of F. R. Cohen and of
C.-F. Bödigheimer, F. R. Cohen and L. R. Taylor, *On the homology of configuration spaces*, 1989;
see Corollary 4.15 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2*, arXiv:2004.12350). The dimension of
`Hⁱ(F(ℝ^{d+1}, n)/𝔖_n; 𝔽₂)` is the number of multisets of sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d`,
`s ≥ 0`, for which the sum of the numbers `2 ^ s` is `n` and the sum of the degrees
`i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s` is `i`. -/
theorem finrank_unorderedEuclidean (d n i : ℕ) :
    finrank F (H (UnorderedEuclidean (d + 1) n) i) = Nat.card (IndexMonomial d n i) := by
  cases n with
  | zero =>
    rw [(finrank_of_contractibleSpace i).2]
    split_ifs with hi
    · subst hi
      have : Nonempty (IndexMonomial d 0 0) := ⟨⟨0, rfl, rfl⟩⟩
      exact (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩).symm
    · have : IsEmpty (IndexMonomial d 0 i) := ⟨fun s ↦ hi (by
        have := s.2.2
        rw [s.eq_zero] at this
        exact this.symm)⟩
      exact Nat.card_of_isEmpty.symm
  | succ N => rw [finrank_eq_card_unmatched, card_unmatched]

end TopComb.ConfigurationCells
