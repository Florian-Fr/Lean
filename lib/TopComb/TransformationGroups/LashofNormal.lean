module

public import TopComb.GCW.Topology
public import TopComb.GCW.Colimit
public import Mathlib.Topology.TietzeExtension

/-!
# Normality of equivariant CW complexes for compact groups

The closed cells are compact Hausdorff. Extend real-valued maps cell by
cell by Tietze extension, then use the weak topology of the filtration.
-/

@[expose] public section

open Set Topology

namespace TopComb.Lashof

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X))

include K in
omit [CompactSpace G] in
/-- Hausdorffness of the ambient space of an absolute complex. -/
theorem t2_of_complex [IsTopologicalGroup G] : T2Space X := by
  have : T2Space (∅ : Set X) := inferInstance
  have := K.t2Space
  exact (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

variable [T2Space X]

omit [T2Space X] in
theorem compact_cell (n : ℕ) (j : K.cell n) : IsCompact (K.closedCell n j) :=
  isCompact_range ((K.cells n).continuous_cellMap j)

private theorem extend_step (n : ℕ) {S : Set X} (hS : IsClosed S)
    (f : X → ℝ) (hf : ContinuousOn f (S ∪ K.skeletonLT n)) :
    ∃ g : X → ℝ, ContinuousOn g (S ∪ K.skeletonLT (n + 1)) ∧ EqOn g f (S ∪ K.skeletonLT n) := by
  classical
  let D := S ∪ K.skeletonLT n
  have hc : IsClosed D := hS.union (K.isClosed_skeletonLT n)
  have he (j : K.cell n) : ∃ u : C(K.closedCell n j, ℝ),
      ∀ x : K.closedCell n j, x.val ∈ D → u x = f x := by
    have : CompactSpace (K.closedCell n j) := isCompact_iff_compactSpace.mp (compact_cell K n j)
    let T : Set (K.closedCell n j) := Subtype.val ⁻¹' D
    let b : C(T, ℝ) := ⟨fun x => f x.val.val, hf.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.2)⟩
    obtain ⟨u, hu⟩ := b.exists_restrict_eq (hc.preimage continuous_subtype_val)
    exact ⟨u, fun x hx => DFunLike.congr_fun hu ⟨x, hx⟩⟩
  choose u hu using he
  have hcell (x : X) (h : ∃ j, x ∈ K.openCell n j) :
      x ∈ K.closedCell n h.choose := (K.cells n).openCell_subset_closedCell _ h.choose_spec
  let g (x : X) := if x ∈ D then f x else if h : ∃ j, x ∈ K.openCell n j then
      u h.choose ⟨x, hcell x h⟩ else f x
  have heq : EqOn g f D := fun x hx => ite_eq_left hx
  refine ⟨g, ?_, heq⟩
  refine ((hf.congr heq).mono subset_union_left).union_of_isClosed
    ((K.cells n).continuousOn_of (K.isClosed_skeletonLT n)
      ((hf.congr heq).mono subset_union_right) ?_) hS (K.isClosed_skeletonLT _)
  intro j
  let v (p : G × CubeDisk n) : K.closedCell n j := ⟨(K.cells n).cellMap j p, p, rfl⟩
  have hv : Continuous v := ((K.cells n).continuous_cellMap j).subtype_mk _
  refine ((u j).continuous.comp hv).congr fun p => ?_
  change u j (v p) = g (v p).val
  by_cases hd : (v p).val ∈ D
  · exact (hu j (v p) hd).trans (heq hd).symm
  have hn : (v p).val ∉ K.skeletonLT n := fun h => hd (.inr h)
  have hp := (CubeDisk.norm_lt_one_or_eq_one p.2).resolve_right
    (fun h => hn (((K.cells n).cellMap_mem_base_iff j p).mpr h))
  have h : ∃ k, (v p).val ∈ K.openCell n k :=
    ⟨j, (K.cells n).smul_charMap_mem_openCell j p.1 hp⟩
  have hj : j = h.choose := ((K.cells n).mem_openCell_iff_of_norm_lt_one hp).mp h.choose_spec
  simp only [g, ite_eq_right hd, dite_eq_left h]
  exact (show ∀ k (hk : (v p).val ∈ K.closedCell n k), j = k →
      u j (v p) = u k ⟨(v p).val, hk⟩ from by rintro _ _ rfl; rfl) _ _ hj

include K in
/-- Tietze extension on the whole complex. -/
theorem extend_real {S : Set X} (hS : IsClosed S) (f : X → ℝ) (hf : ContinuousOn f S) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn g f S := by
  let D (n : ℕ) := S ∪ K.skeletonLT n
  have hd : Monotone D := fun _ _ h => union_subset_union_right _ (K.skeletonLT_mono h)
  let F (n : ℕ) := {g : X → ℝ // ContinuousOn g (D n)}
  have step (n) (g : F n) : ∃ k : F (n + 1), EqOn k.val g.val (D n) := by
    obtain ⟨k, hk, he⟩ := extend_step K n hS g.val g.property
    exact ⟨⟨k, hk⟩, he⟩
  let g : ∀ n, F n := Nat.rec ⟨f, by simpa [D, K.skeletonLT_zero] using hf⟩
    (fun n b => (step n b).choose)
  have hag {n m : ℕ} (h : n ≤ m) : EqOn (g m).val (g n).val (D n) := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih => exact ((step m (g m)).choose_spec.mono (hd hm)).trans ih
  choose N hN using iUnion_eq_univ_iff.mp K.iUnion_skeletonLT
  let u (x : X) := (g (N x)).val x
  have hu (n : ℕ) : EqOn u (g n).val (D n) := by
    intro x hx
    rcases le_total n (N x) with h | h
    · exact hag h hx
    · exact (hag h (show x ∈ D (N x) from .inr (hN x))).symm
  exact ⟨u, continuousOn_univ.mp (K.continuousOn_of_skeletonLT fun n =>
    ((g n).property.congr (hu n)).mono subset_union_right), (hu 0).mono subset_union_left⟩

include K in
/-- Every equivariant CW complex for a compact group is normal. -/
theorem normal_of_complex : NormalSpace X := by
  classical
  refine ⟨fun s t hs ht hst => ?_⟩
  let f (x : X) : ℝ := if x ∈ s then 0 else 1
  have h₀ : EqOn f (fun _ => 0) s := fun _ h => ite_eq_left h
  have h₁ : EqOn f (fun _ => 1) t := fun _ h => ite_eq_right (fun h' => disjoint_left.mp hst h' h)
  obtain ⟨g, hg, he⟩ := extend_real K (hs.union ht) f
    ((continuousOn_const.congr h₀).union_of_isClosed (continuousOn_const.congr h₁) hs ht)
  refine ⟨{x | g x < 1 / 2}, {x | 1 / 2 < g x}, isOpen_lt hg continuous_const,
    isOpen_lt continuous_const hg, fun x hx => ?_, fun x hx => ?_,
    disjoint_left.mpr fun x h₁ h₂ => lt_asymm (show g x < 1 / 2 from h₁) h₂⟩
  · change g x < _
    rw [he (.inl hx), h₀ hx]
    norm_num
  · change _ < g x
    rw [he (.inr hx), h₁ hx]
    norm_num

end TopComb.Lashof
