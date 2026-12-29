module

public import TopComb.GraphDistortion.Theorems

/-! # Extension of circle parameters across the attached edges -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

variable {X : Type*} [MetricSpace X] {S T : Set X} {L : ℝ}

/-- Local test for a wrapped coordinate being nonexpanding. -/
def NearShort (S : Set X) (q : X → ℝ) :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → |q x - q y| ≤ dist x y

theorem NearShort.global [IsGeodesicSpace X] {q : X → ℝ} (hq : NearShort univ q) (x y : X) :
    |q x - q y| ≤ dist x y := by
  have hc : Continuous q := by
    refine Metric.continuous_iff.mpr fun z ε hε => ?_
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hq z trivial)
    refine ⟨min δ ε,lt_min hδ hε,fun w hw => ?_⟩
    obtain ⟨hh,hh'⟩ := lt_min_iff.mp hw
    rw [dist_comm,Real.dist_eq]
    exact (h hh trivial).trans_lt (by rwa [dist_comm])
  obtain ⟨D,hD⟩ := exists_isSegment x y
  let B := {z | |q x - q z| ≤ dist x z}
  have hb : IsClosed B :=
    isClosed_le (continuous_const.sub hc).abs (continuous_const.dist continuous_id)
  have hx : x ∈ D ∩ B := ⟨hD.left_mem,by simp [B]⟩
  obtain ⟨z,⟨hz,hz'⟩,hm⟩ := (hD.isCompact.inter_right hb).exists_isMaxOn ⟨x,hx⟩
    ((continuous_const (y := x)).dist continuous_id).continuousOn
  by_cases he : z = y
  · subst z; exact hz'
  exfalso
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (hq z trivial)
  have hd : dist x z < dist x y := by linarith [hD.dist_add_dist hz,dist_pos.mpr he]
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hd (show dist x z < dist x z + ε by linarith))
  obtain ⟨w,hw,hw',_⟩ := hD.exists_dist_eq (dist_nonneg.trans ht.le) (lt_min_iff.mp hu).1.le
  have heq := hD.dist_eq hw hz
  rw [hw',abs_of_pos (sub_pos.mpr ht)] at heq
  have hle := h (show dist w z < ε by linarith [(lt_min_iff.mp hu).2]) trivial
  have hn : w ∈ B := by
    change |q x - q w| ≤ dist x w
    change |q x - q z| ≤ dist x z at hz'
    linarith [abs_sub_le (q x) (q z) (q w),dist_comm z w]
  exact ht.not_ge (hw' ▸ (show dist x w ≤ dist x z from hm ⟨hw,hn⟩))

/-- A parameter modulo L tested with real periodic functions. -/
structure Parameter (S : Set X) (L : ℝ) (q : X → ℝ) : Prop where
  bounds : ∀ x ∈ S, q x ∈ Ico 0 L
  short : ∀ a : ℝ → ℝ, a 0 = a L →
    (∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, |a u - a v| ≤ dist u v) → NearShort S (a ∘ q)

theorem Grown.parameter {q : X → ℝ} (hg : Grown S T) (h : Parameter S L q) :
    ∃ d, Parameter T L d ∧ EqOn d q S ∧ (d '' (T \ S)).Finite ∧ S ⊆ T := by
  classical
  induction hg with
  | base => exact ⟨q,h,fun _ _ => rfl,by simp,Subset.rfl⟩
  | @attach T p l _ hc hl he ho ih =>
    obtain ⟨d,hd,eq,hf,hs⟩ := ih
    let R := p '' Icc 0 l
    have hR : IsClosed R := (isCompact_Icc.image_of_continuousOn
      (edge_continuous (fun s hs t ht => (he s hs t ht).le))).isClosed
    have hp := (ho 0 ⟨le_rfl,hl.le⟩).mpr rfl
    let b := fun x => if x ∈ T then d x else d (p 0)
    have ht (x) (hx : x ∈ T) : b x = d x := ite_eq_left hx
    have hr (x) (hx : x ∈ R) : b x = d (p 0) := by
      obtain ⟨s,hs,rfl⟩ := hx
      unfold b
      rw [ho s hs]; split
      · subst s; rfl
      rfl
    refine ⟨b,⟨?_,?_⟩,fun x hx => (ht x (hs hx)).trans (eq hx),?_,
      hs.trans subset_union_left⟩
    · rintro x (hx | hx)
      · rw [ht _ hx]; exact hd.bounds _ hx
      rw [hr _ hx]; exact hd.bounds _ hp
    · intro a ha hh x _
      let P := fun y => |a (b x) - a (b y)| ≤ dist x y
      have et : ∀ᶠ y in 𝓝 x, y ∈ T → P y := by
        by_cases hx : x ∈ T
        · filter_upwards [hd.short a ha hh x hx] with y hy hy'
          unfold P; rw [ht x hx,ht y hy']; exact hy hy'
        filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy hy'
        exact (hy hy').elim
      have er : ∀ᶠ y in 𝓝 x, y ∈ R → P y := by
        by_cases hx : x ∈ R
        · exact Eventually.of_forall fun y hy => by simp [P,hr _ hx,hr _ hy,dist_nonneg]
        filter_upwards [hR.isOpen_compl.mem_nhds hx] with y hy hy'
        exact (hy hy').elim
      filter_upwards [et,er] with y hy hy' hm
      exact hm.elim hy hy'
    · refine (hf.insert (d (p 0))).subset ?_
      rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
      rcases hx with hx|hx
      · exact .inr ⟨x,⟨hx,hn⟩,(ht _ hx).symm⟩
      exact .inl (hr _ hx)

private theorem periodic_test {u v L a : ℝ} :
    |min |u-a| (L-|u-a|) - min |v-a| (L-|v-a|)| ≤ dist u v := by
  have hs : |u-a| ≤ |u-v| + |v-a| := abs_sub_le u v a
  have ht := abs_sub_le v u a
  rw [abs_sub_comm v u] at ht
  rw [Real.dist_eq]
  grind

theorem Parameter.wrapped [IsGeodesicSpace X] {q : X → ℝ} (h : Parameter univ L q)
    (x y : X) : min |q x - q y| (L - |q x - q y|) ≤ dist x y := by
  have hy := h.bounds y trivial
  let a := fun u => min |u-q y| (L - |u-q y|)
  have he : a 0 = a L := by
    simp [a,abs_of_nonneg hy.1,abs_of_nonneg (sub_nonneg.mpr hy.2.le),min_comm]
  have hz : a (q y) = 0 := by simp [a,min_eq_left (hy.1.trans hy.2.le)]
  have hh := (h.short a he (fun _ _ _ _ => periodic_test)).global x y
  rw [Function.comp_apply,Function.comp_apply,hz,sub_zero] at hh
  exact (le_abs_self _).trans hh

end TopComb.GraphDistortion
