module

public import TopComb.GraphDistortion.Line

/-! # Gluing local potentials over closed edges and attaching hanging trees -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

variable {X : Type*} [MetricSpace X] {S T U : Set X} {A : Charge X} {r L : ℝ}
    {p : ℝ → X}

theorem edge_continuous
    (hp : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (p s) (p t) ≤ dist s t) :
    ContinuousOn p (Icc 0 L) :=
  Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε,hε,fun s hs hd => (hp s hs t ht).trans_lt hd⟩

/-- A property eventually valid along every branch through x is valid locally on the edge. -/
theorem along_edge {x : X} {P : X → Prop} (hp : ContinuousOn p (Icc 0 L))
    (h : ∀ s ∈ Icc 0 L, p s = x → ∀ᶠ t in 𝓝 s, t ∈ Icc 0 L → P (p t)) :
    ∀ᶠ y in 𝓝 x, y ∈ p '' Icc 0 L → P y := by
  let B := {t | t ∈ Icc 0 L ∧ ¬ P (p t)}
  have hc : IsClosed (p '' (Icc 0 L ∩ closure B)) :=
    ((isCompact_Icc.inter_right isClosed_closure).image_of_continuousOn
      (hp.mono inter_subset_left)).isClosed
  have hn : x ∈ (p '' (Icc 0 L ∩ closure B))ᶜ := by
    rintro ⟨s,⟨hs,hs'⟩,he⟩
    obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (h s hs he)
    obtain ⟨t,⟨ht,hn⟩,hd⟩ := Metric.mem_closure_iff.mp hs' ε hε
    exact hn (hh (by rwa [dist_comm]) ht)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
  rintro ⟨t,ht,rfl⟩
  by_contra hv
  exact hy ⟨t,⟨ht,subset_closure (show t ∈ B from ⟨ht,hv⟩)⟩,rfl⟩

/-- Attach finitely many pendant edges successively. Subdivision permits branching
at any point of the initial subgraph. -/
inductive Grown (S : Set X) : Set X → Prop
  | base : Grown S S
  | attach {T : Set X} {p : ℝ → X} {L : ℝ} (prev : Grown S T)
      (closed : IsClosed T) (length : 0 < L)
      (edge : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (p s) (p t) = dist s t)
      (root : ∀ s ∈ Icc 0 L, p s ∈ T ↔ s = 0) :
      Grown S (T ∪ p '' Icc 0 L)

theorem Grown.extend (hg : Grown S T) (ha : Cocycle U r A) (hr : 0 < r)
    (h : ExactOn (S ∩ U) A) : ExactOn (T ∩ U) A := by
  classical
  induction hg with
  | base => exact h
  | @attach T p L _ hc _ he ho ih =>
    obtain ⟨b,hb⟩ := ih
    have hp : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (p s) (p t) ≤ dist s t :=
      fun s hs t ht => (he s hs t ht).le
    obtain ⟨c,h0,hh⟩ := primitive ha hr p hp
    have hin : InjOn p (Icc 0 L) := fun s hs t ht hst =>
      dist_eq_zero.mp (by rw [← he s hs t ht,hst,dist_self])
    let d := fun x => if x ∈ T then b x else c (Function.invFunOn p (Icc 0 L) x) + b (p 0)
    have hd (s) (hs : s ∈ Icc 0 L) : d (p s) = c s + b (p 0) := by
      unfold d
      rw [hin.leftInvOn_invFunOn hs,ho s hs]
      split
      · subst s; simp [h0]
      · rfl
    refine ⟨d,fun x hx => ?_⟩
    let P := fun y => y ∈ U → A x y = d x - d y
    have ht : ∀ᶠ y in 𝓝 x, y ∈ T → P y := by
      by_cases hm : x ∈ T
      · filter_upwards [hb x ⟨hm,hx.2⟩] with y hy hy' hu
        simpa [d,hm,hy'] using hy ⟨hy',hu⟩
      filter_upwards [hc.isOpen_compl.mem_nhds hm] with y hy hy'
      exact (hy hy').elim
    have hv : ∀ᶠ y in 𝓝 x, y ∈ p '' Icc 0 L → P y := by
      refine along_edge (edge_continuous hp) fun s hs hse => ?_
      refine Metric.eventually_nhds_iff.mpr ⟨r/4,by positivity,fun t ht ht' hu => ?_⟩
      rw [← hse,hd s hs,hd t ht',add_sub_add_right_eq_sub]
      exact hh s hs (by rw [hse]; exact hx.2) t ht' hu (by rw [dist_comm]; exact ht.le)
    filter_upwards [ht,hv] with y hy hy' hm
    exact hm.1.elim (fun a => hy a hm.2) (fun a => hy' a hm.2)

end TopComb.GraphDistortion
