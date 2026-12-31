import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Parallel pruning in sharp random simple-connectivity thresholds

The simultaneous cap exchange is a concrete statement of linear algebra.
The finite-set and metric lemmas below isolate the combinatorial bookkeeping.
They do not assert the probabilistic surface enumeration or the existence of the
topological cap and disk data.
-/

open scoped BigOperators

namespace RandomThresholds.Pruning

section Columns

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [AddCommGroup V] [Module K V]

/-- Coefficients of a column exchange: the columns outside the pivot set do not change. -/
def exchangeCoeff (P : Finset ι) (a : ι → ι → K) (i j : ι) : K :=
  if i ∈ P then a i j else if i = j then 1 else 0

/-- The actual exchanged column family. -/
def exchanged (v : ι → V) (P : Finset ι) (a : ι → ι → K) (i : ι) : V :=
  ∑ j, exchangeCoeff P a i j • v j

/-- Simultaneous diagonal-pivot exchanges preserve linear independence.
This allows every cap to use its own deleted face with nonzero coefficient
and other, nondeleted faces, with no coefficients on the other pivots. -/
theorem exchanged_linearIndependent (v : ι → V) (P : Finset ι) (a : ι → ι → K)
    (hv : LinearIndependent K v)
    (hdiag : ∀ i ∈ P, a i i ≠ 0)
    (hoff : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → a i j = 0) :
    LinearIndependent K (exchanged v P a) := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro s c hc i hi
  let b : ι → K := fun j => ∑ k ∈ s, c k * exchangeCoeff P a k j
  have hb : ∑ j, b j • v j = 0 := by
    calc
      ∑ j, b j • v j
          = ∑ j, ∑ k ∈ s, (c k * exchangeCoeff P a k j) • v j := by
              simp only [b, Finset.sum_smul]
      _ = ∑ k ∈ s, ∑ j, (c k * exchangeCoeff P a k j) • v j := by
              rw [Finset.sum_comm]
      _ = ∑ k ∈ s, c k • exchanged v P a k := by
              simp only [exchanged, Finset.smul_sum, mul_smul]
      _ = 0 := hc
  have hbzero (j : ι) : b j = 0 := hv Finset.univ b hb j (Finset.mem_univ j)
  have hpivot (j : ι) (hj : j ∈ s) (hjP : j ∈ P) : c j = 0 := by
    have hsum : b j = c j * a j j := by
      unfold b
      rw [Finset.sum_eq_single j]
      · simp [exchangeCoeff, hjP]
      · intro k hk hkj
        by_cases hkP : k ∈ P
        · simp [exchangeCoeff, hkP, hoff k hkP j hjP hkj]
        · simp [exchangeCoeff, hkP, hkj]
      · exact fun hn => False.elim (hn hj)
    exact (mul_eq_zero.mp (hsum ▸ hbzero j)).resolve_right (hdiag j hjP)
  by_cases hiP : i ∈ P
  · exact hpivot i hi hiP
  have hsum : b i = c i := by
    unfold b
    rw [Finset.sum_eq_single i]
    · simp [exchangeCoeff, hiP]
    · intro k hk hki
      by_cases hkP : k ∈ P
      · simp [hpivot k hk hkP]
      · simp [exchangeCoeff, hkP, hki]
    · exact fun hn => False.elim (hn hi)
  exact hsum ▸ hbzero i

/-- Ordinary columns outside the deleted-face index set really are unchanged. -/
theorem exchanged_of_notMem (v : ι → V) (P : Finset ι) (a : ι → ι → K)
    {i : ι} (hi : i ∉ P) : exchanged v P a i = v i := by
  classical
  simp [exchanged, exchangeCoeff, hi]

/-- Every exchanged column belongs to the span of the original columns. -/
theorem exchanged_span_le (v : ι → V) (P : Finset ι) (a : ι → ι → K) :
    Submodule.span K (Set.range (exchanged v P a)) ≤ Submodule.span K (Set.range v) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  unfold exchanged
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The reverse span inclusion, using the nonzero pivot and zero cross-pivots. -/
theorem exchanged_span_eq (v : ι → V) (P : Finset ι) (a : ι → ι → K)
    (hdiag : ∀ i ∈ P, a i i ≠ 0)
    (hoff : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → a i j = 0) :
    Submodule.span K (Set.range (exchanged v P a)) = Submodule.span K (Set.range v) := by
  classical
  apply le_antisymm (exchanged_span_le v P a)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ P
  · let S := Submodule.span K (Set.range (exchanged v P a))
    have hvsum : ∑ j ∈ Finset.univ.erase i, a i j • v j ∈ S := by
      apply Submodule.sum_mem
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      by_cases hjP : j ∈ P
      · simp [hoff i hi j hjP hji.symm]
      · exact Submodule.smul_mem _ _
          (exchanged_of_notMem v P a hjP ▸ Submodule.subset_span ⟨j, rfl⟩)
    have hsplit : exchanged v P a i =
        (a i i) • v i + ∑ j ∈ Finset.univ.erase i, a i j • v j := by
      simp only [exchanged, exchangeCoeff, hi, ite_true]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
    have hd : a i i • v i ∈ S := by
      have he : exchanged v P a i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      rw [hsplit] at he
      simpa only [add_sub_cancel_right] using Submodule.sub_mem S he hvsum
    have hsm := Submodule.smul_mem S ((a i i)⁻¹) hd
    simpa [smul_smul, inv_mul_cancel₀ (hdiag i hi)] using hsm
  · rw [← exchanged_of_notMem v P a hi]
    exact Submodule.subset_span ⟨i, rfl⟩

end Columns

#print axioms exchanged_linearIndependent
#print axioms exchanged_span_eq


section PatchCount

variable {J F : Type*} [DecidableEq F]

/-- The private face sets of the patches, and their pairwise distinct new caps. -/
def patchFaces (I : Finset J) (D : J → Finset F) : Finset F := I.biUnion D

def capFaces (I : Finset J) (cap : J → F) : Finset F := I.image cap

/-- Cardinality of the union of disjoint disk face sets. -/
theorem card_patchFaces (I : Finset J) (D : J → Finset F)
    (hd : (I : Set J).PairwiseDisjoint D) :
    (patchFaces I D).card = ∑ i ∈ I, (D i).card := by
  exact Finset.card_biUnion hd

/-- Removing the disks and retaining their caps loses precisely the sum of
the disk face counts minus the number of the caps. -/
theorem card_pruned (old : Finset F) (I : Finset J) (D : J → Finset F) (cap : J → F)
    (hd : (I : Set J).PairwiseDisjoint D)
    (hsub : patchFaces I D ⊆ old)
    (hcap : Set.InjOn cap (I : Set J))
    (hnew : Disjoint (capFaces I cap) old) :
    ((old \ patchFaces I D) ∪ capFaces I cap).card +
      ∑ i ∈ I, (D i).card = old.card + I.card := by
  classical
  have hdis : Disjoint (old \ patchFaces I D) (capFaces I cap) :=
    (hnew.mono_right Finset.sdiff_subset).symm
  rw [Finset.card_union_of_disjoint hdis, ← card_patchFaces I D hd]
  have hcc : (capFaces I cap).card = I.card := Finset.card_image_of_injOn hcap
  rw [hcc]
  have hh := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Each nontrivial disk with triangular boundary supplies at least two
net deleted faces, even though its cap is retained. -/
theorem pruned_card_drop (old : Finset F) (I : Finset J) (D : J → Finset F) (cap : J → F)
    (hd : (I : Set J).PairwiseDisjoint D)
    (hsub : patchFaces I D ⊆ old)
    (hcap : Set.InjOn cap (I : Set J))
    (hnew : Disjoint (capFaces I cap) old)
    (hthree : ∀ i ∈ I, 3 ≤ (D i).card) :
    ((old \ patchFaces I D) ∪ capFaces I cap).card + 2 * I.card ≤ old.card := by
  have h := card_pruned old I D cap hd hsub hcap hnew
  have hle : 3 * I.card ≤ ∑ i ∈ I, (D i).card := by
    calc
      3 * I.card = ∑ _i ∈ I, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ I, (D i).card := Finset.sum_le_sum hthree
  omega

end PatchCount

section DualTree

variable {F E : Type*}

/-- A simultaneous disk-dual-tree schedule, expressed using the original
edge-face incidence relation. The deleted root face has depth zero.
Every positive-depth face has a unique pivot edge incident to that face and
its strictly earlier parent. No exterior face uses the pivot. -/
structure DiskSchedule (inc : E → F → Prop) where
  depth : F → ℕ
  pivot : F → E
  parent : F → F
  parent_earlier : ∀ f, 0 < depth f → depth (parent f) < depth f
  pivot_inc : ∀ f, 0 < depth f → ∀ g, inc (pivot f) g ↔ g = f ∨ g = parent f

variable {inc : E → F → Prop}

/-- Distinct non-root faces have distinct pivot edges. -/
theorem DiskSchedule.pivot_inj_positive (S : DiskSchedule inc) {f g : F}
    (hf : 0 < S.depth f) (hg : 0 < S.depth g) (h : S.pivot f = S.pivot g) : f = g := by
  by_contra hne
  have hfg : f = S.parent g := by
    have hi : inc (S.pivot g) f := by
      rw [← h]
      exact (S.pivot_inc f hf f).mpr (Or.inl rfl)
    exact ((S.pivot_inc g hg f).mp hi).resolve_left hne
  have hgf : g = S.parent f := by
    have hi : inc (S.pivot f) g := by
      rw [h]
      exact (S.pivot_inc g hg g).mpr (Or.inl rfl)
    exact ((S.pivot_inc f hf g).mp hi).resolve_left (Ne.symm hne)
  have h1 := S.parent_earlier f hf
  have h2 := S.parent_earlier g hg
  rw [← hgf] at h1
  rw [← hfg] at h2
  omega

/-- At the beginning of the positive-depth face's round, exactly that
face is still incident to its pivot. The depth-zero root is already removed. -/
theorem DiskSchedule.free_at_round (S : DiskSchedule inc) {f : F} (hf : 0 < S.depth f) :
    ∀ g, (S.depth f ≤ S.depth g ∧ inc (S.pivot f) g) ↔ g = f := by
  intro g
  constructor
  · intro h
    rcases (S.pivot_inc f hf g).mp h.2 with hgf | hp
    · exact hgf
    · have hlt := S.parent_earlier f hf
      rw [hp] at h
      omega
  · intro hgf
    subst g
    exact ⟨le_rfl, (S.pivot_inc f hf f).mpr (Or.inl rfl)⟩

/-- No other positive-depth face at the same or later round uses an earlier
pivot edge: the simultaneous collapses commute. -/
theorem DiskSchedule.earlier_pivot_not_inc (S : DiskSchedule inc) {f g : F}
    (hf : 0 < S.depth f) (hlt : S.depth f < S.depth g) :
    ¬ inc (S.pivot f) g := by
  intro hi
  have hh := (S.free_at_round hf g).mp ⟨Nat.le_of_lt hlt, hi⟩
  subst g
  omega

end DualTree

section Depth

/-- The exact iteration inequality for the number of active triangles. -/
theorem shrinking_iterate (s : ℕ → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (h : ∀ n, s (n + 1) ≤ α * s n) (n : ℕ) :
    s n ≤ α ^ n * s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      s (n + 1) ≤ α * s n := h n
      _ ≤ α * (α ^ n * s 0) := mul_le_mul_of_nonneg_left ih hα
      _ = α ^ (n + 1) * s 0 := by rw [pow_succ']; rw [mul_assoc]

/-- In a nonnegative integer process, any geometric upper bound below one
forces no active faces. -/
theorem active_zero_of_bound_lt_one (s : ℕ → ℕ) (α : ℝ) (hα : 0 ≤ α)
    (h : ∀ n, (s (n + 1) : ℝ) ≤ α * (s n : ℝ)) (n : ℕ)
    (hsmall : α ^ n * (s 0 : ℝ) < 1) : s n = 0 := by
  have hh := shrinking_iterate (fun i => (s i : ℝ)) α hα h n
  have hlt : (s n : ℝ) < 1 := hh.trans_lt hsmall
  exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)

end Depth

#print axioms card_pruned
#print axioms pruned_card_drop
#print axioms DiskSchedule.pivot_inj_positive
#print axioms DiskSchedule.free_at_round
#print axioms active_zero_of_bound_lt_one

end RandomThresholds.Pruning
