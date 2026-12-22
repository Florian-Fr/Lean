module

public import TopComb.TransformationGroups.UniversalTwistedMilnor

/-!
# Substitution into Milnor joins

A continuous equivariant map from the label space to a join extends over the join.
For the universal twisted bundle we use this to forget the acting group without
requiring paracompactness of the full classifying space.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction

namespace TopComb.MilnorJoin

variable {L M G : Type*} [TopologicalSpace L] [TopologicalSpace M]
  [Group G] [MulAction G L] [MulAction G M]

/-- A zero-weight label can be filled arbitrarily. Its contribution to every weight
after substitution vanishes. -/
def entry (f : C(L, MilnorJoin M)) (x : MilnorJoin L) (n : ℕ) : MilnorJoin M :=
  if h : 0 < x.weight n then f (x.label n h)
  else f (x.label x.exists_pos.choose x.exists_pos.choose_spec)

theorem entry_pos (f : C(L, MilnorJoin M)) (x : MilnorJoin L) (n : ℕ)
    (hn : 0 < x.weight n) : entry f x n = f (x.label n hn) := dite_eq_left hn

def pairWeight (f : C(L, MilnorJoin M)) (x : MilnorJoin L) (p : ℕ × ℕ) : ℝ :=
  x.weight p.1 * (entry f x p.1).weight p.2

theorem pairWeight_finite (f : C(L, MilnorJoin M)) (x : MilnorJoin L) :
    (support (pairWeight f x)).Finite := by
  refine (x.finite.biUnion (t := fun n => Prod.mk n '' support (entry f x n).weight)
    (fun n _ => (entry f x n).finite.image _)).subset ?_
  rintro ⟨n, k⟩ h
  obtain ⟨hn, hk⟩ := mul_ne_zero_iff.mp (show x.weight n * (entry f x n).weight k ≠ 0 from h)
  exact mem_iUnion₂.mpr ⟨n, hn, k, hk, rfl⟩

theorem pairWeight_sum (f : C(L, MilnorJoin M)) (x : MilnorJoin L) :
    HasSum (pairWeight f x) 1 := by
  have hs : Summable (pairWeight f x) :=
    summable_of_ne_finset_zero (s := (pairWeight_finite f x).toFinset)
      fun p hp => not_not.mp (fun h => hp ((pairWeight_finite f x).mem_toFinset.mpr h))
  have ht (n : ℕ) : HasSum (fun k => pairWeight f x (n,k)) (x.weight n) := by
    simpa only [pairWeight, mul_one] using (entry f x n).sum.mul_left (x.weight n)
  exact (hs.hasSum.prod_fiberwise ht).unique x.sum ▸ hs.hasSum

theorem continuous_entry (f : C(L, MilnorJoin M)) (n : ℕ) :
    ContinuousOn (fun x => entry f x n) {x | 0 < x.weight n} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (f.continuous.comp (continuous_label n)).congr fun x => (entry_pos f x.val n x.2).symm

theorem continuous_pairWeight (f : C(L, MilnorJoin M)) (n k : ℕ) :
    Continuous fun x => pairWeight f x (n,k) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : 0 < x.weight n
  · have he := (continuous_entry f n).continuousAt
      ((isOpen_lt continuous_const (continuous_weight n)).mem_nhds h)
    exact (continuous_weight n).continuousAt.mul ((continuous_weight k).continuousAt.comp he)
  · have hz := le_antisymm (not_lt.mp h) (x.nonneg n)
    have h0 : pairWeight f x (n,k) = 0 := by simp [pairWeight, hz]
    have hc : Filter.Tendsto (fun y : MilnorJoin L => y.weight n) (𝓝 x) (𝓝 0) :=
      hz ▸ (continuous_weight n).tendsto x
    rw [ContinuousAt, h0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun y => mul_nonneg (y.nonneg n) ((entry f y n).nonneg k))
      (fun y => mul_le_of_le_one_right (y.nonneg n)
        (le_hasSum (entry f y n).sum k fun j _ => (entry f y n).nonneg j))

theorem pairWeight_pos (f : C(L, MilnorJoin M)) (x : MilnorJoin L) (p : ℕ × ℕ)
    (h : 0 < pairWeight f x p) : 0 < (entry f x p.1).weight p.2 :=
  pos_of_mul_pos_right h (x.nonneg p.1)

/-- Substitute a join point for each label, indexing the result by pairs of indices.
The multiplication of weights keeps this continuous even at disappearing labels. -/
def bind (f : C(L, MilnorJoin M)) : C(MilnorJoin L, MilnorJoin M) where
  toFun x := {
    weight := pairWeight f x ∘ Nat.pairEquiv.symm
    nonneg := fun p => mul_nonneg (x.nonneg _) ((entry f x _).nonneg _)
    finite := (pairWeight_finite f x).preimage Nat.pairEquiv.symm.injective.injOn
    sum := Nat.pairEquiv.symm.hasSum_iff.mpr (pairWeight_sum f x)
    label := fun p h => (entry f x _).label _ (pairWeight_pos f x (Nat.pairEquiv.symm p) h) }
  continuous_toFun := by
    apply continuous
    · exact fun p => continuous_pairWeight f _ _
    · intro p
      let n := (Nat.pairEquiv.symm p).1
      let k := (Nat.pairEquiv.symm p).2
      let D := {x : MilnorJoin L // 0 < pairWeight f x (n,k)}
      have he : Continuous fun x : D => entry f x.val n :=
        (continuous_entry f n).comp_continuous continuous_subtype_val
          fun x => pos_of_mul_pos_left x.2 ((entry f x.val n).nonneg k)
      exact (continuous_label k).comp (he.subtype_mk fun x => pairWeight_pos f x.val (n,k) x.2)

theorem bind_smul {f : C(L, MilnorJoin M)} (hf : ∀ (g : G) l, f (g • l) = g • f l)
    (g : G) (x : MilnorJoin L) : bind f (g • x) = g • bind f x := by
  have he (n : ℕ) (hn : 0 < x.weight n) : entry f (g • x) n = g • entry f x n := by
    rw [entry_pos f (g • x) n hn, entry_pos f x n hn]
    exact hf g _
  refine ext (fun p => ?_) (fun p h h' => ?_)
  · let q := Nat.pairEquiv.symm p
    change x.weight q.1 * (entry f (g • x) q.1).weight q.2 =
      x.weight q.1 * (entry f x q.1).weight q.2
    by_cases hn : 0 < x.weight q.1
    · rw [he _ hn, weight_smul]
    · rw [le_antisymm (not_lt.mp hn) (x.nonneg _), zero_mul, zero_mul]
  · let q := Nat.pairEquiv.symm p
    have hn := pos_of_mul_pos_left (show 0 < x.weight q.1 * (entry f x q.1).weight q.2 from h')
      ((entry f x q.1).nonneg q.2)
    have hl {y z : MilnorJoin M} (hyz : y = z) (a : 0 < y.weight q.2) (b : 0 < z.weight q.2) :
        y.label q.2 a = z.label q.2 b := by subst z; rfl
    exact hl (he _ hn) (pairWeight_pos f (g • x) q h) (pairWeight_pos f x q h')

end TopComb.MilnorJoin
