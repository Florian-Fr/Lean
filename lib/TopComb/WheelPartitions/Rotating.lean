module

public import TopComb.WheelPartitions.QuarterFamily

/-!
# A rotating family of quartering lines

In the family of all quartering pairs each member has a cyclic relabeling
in the same connected space. No uniqueness of bisectors is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace Topology

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- The two oriented lines, followed by their reversals. -/
def cuts (l m : Cut) : Idx → Cut := ![l,m,revCut l,revCut m]

theorem quarters_of_joint (hμ : μ ≪ volume) {l m : Cut} (hl : l ∈ bis μ) (hm : m ∈ bis μ)
    (hj : joint μ l m = 1/4) :
    Quarters μ (fun i => (cuts l m i).1.val) (fun i => (cuts l m i).2) := by
  refine ⟨?_,?_,fun _ => unit_ne _,?_⟩
  · intro i
    fin_cases i <;> first | rfl | exact (neg_neg _).symm
  · intro i
    fin_cases i <;> first | rfl | exact (neg_neg _).symm
  have h1 : joint μ m (revCut l) = 1/4 := by
    rw [joint_swap]; linarith [joint_sum hμ hm l]
  have h2 : joint μ (revCut l) (revCut m) = 1/4 := by
    rw [joint_swap]; linarith [joint_sum hμ (rev_bis hμ hl) m]
  have h3 : joint μ (revCut m) l = 1/4 := by
    rw [joint_swap μ l m] at hj
    linarith [joint_sum hμ hl m]
  intro i
  simp only [sector, side, sub_nonneg]
  change joint μ (cuts l m i) (cuts l m (i+1)) = 1/4
  fin_cases i
  · exact hj
  · exact h1
  · exact h2
  · exact h3

theorem rotate_pair (hμ : μ ≪ volume) {l : Cut} {z : Angle × ℝ} (hz : (l,z) ∈ pairs μ) :
    (other l z, supplement z.1, -l.2) ∈ pairs μ := by
  have hr : other (other l z) (supplement z.1, -l.2) = revCut l :=
    Prod.ext (Subtype.ext (turn_twice l.1 z.1)) rfl
  refine ⟨hz.2.1, ?_, ?_⟩
  · change other (other l z) _ ∈ bis μ
    rw [hr]
    exact rev_bis hμ hz.1
  · change joint μ (other l z) (other (other l z) (supplement z.1, -l.2)) = 1/4
    rw [hr, joint_swap]
    have hm : other l z ∈ bis μ := hz.2.1
    have hj : joint μ l (other l z) = 1/4 := hz.2.2
    linarith [joint_sum hμ hm l]

/-- A connected compact family with a consecutive pair of cyclic labelings. -/
theorem rotating (hμ : μ ≪ volume) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : FirstCountableTopology P) (_ : CompactSpace P)
      (_ : ConnectedSpace P) (u : P → Idx → Plane) (b : P → Idx → ℝ), Continuous u ∧
      Continuous b ∧ (∀ x, Quarters μ (u x) (b x)) ∧
      (∃ x y, (∀ i, u y i = u x (i+1)) ∧ ∀ i, b y i = b x (i+1)) := by
  let L := fun p : pairs μ => p.val.1
  let M := fun p : pairs μ => other p.val.1 p.val.2
  have hL : Continuous L := continuous_subtype_val.fst
  have hM : Continuous M := continuous_other.comp continuous_subtype_val
  have hr : Continuous revCut := by unfold revCut; fun_prop
  have hc (i : Idx) : Continuous (fun p => cuts (L p) (M p) i) := by
    fin_cases i
    · exact hL
    · exact hM
    · exact hr.comp hL
    · exact hr.comp hM
  have hs := connected_pairs hμ
  refine ⟨pairs μ, inferInstance, inferInstance, isCompact_iff_compactSpace.mp (compact_pairs hμ),
    isConnected_iff_connectedSpace.mp hs, fun p i => (cuts (L p) (M p) i).1.val,
    fun p i => (cuts (L p) (M p) i).2,
    continuous_pi fun i => continuous_subtype_val.comp (hc i).fst,
    continuous_pi fun i => (hc i).snd,
    fun p => quarters_of_joint hμ p.property.1 p.property.2.1 p.property.2.2, ?_⟩
  obtain ⟨⟨l,z⟩, hz⟩ := hs.1
  let x : pairs μ := ⟨(l,z),hz⟩
  let y : pairs μ := ⟨(other l z, supplement z.1,-l.2),rotate_pair hμ hz⟩
  have hm : M y = revCut l := Prod.ext (Subtype.ext (turn_twice l.1 z.1)) rfl
  have he : revCut (revCut l) = l := Prod.ext (Subtype.ext (neg_neg _)) (neg_neg _)
  have h (i : Idx) : cuts (L y) (M y) i = cuts (L x) (M x) (i+1) := by
    rw [hm]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact he
  exact ⟨x,y,fun i => congrArg (fun k : Cut => k.1.val) (h i),fun i => congrArg Prod.snd (h i)⟩

end TopComb.WheelPartitions.Cobweb
