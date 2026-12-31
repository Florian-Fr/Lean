import RandomThresholds.TopologyGraphComponents

/-! Actual branch graph rank and small excess classification. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance : Fintype X.BranchEdge := Fintype.ofFinite _

def branchGraph : TriComplex V X.BranchEdge PEmpty.{1} where
  endpoint e b := X.endpoint e.1 b
  endpoint_ne e := X.endpoint_ne e.1
  boundary f := f.elim
  cyclic f := f.elim
  edge_inj f := f.elim
  corner_inj f := f.elim

theorem branchGraph_rank_eq : X.branchGraph.graphRank = X.branchRank := by
  classical
  have H : Fintype.card X.branchGraph.GraphClass = Fintype.card X.BranchClass :=
    @Fintype.card_congr X.branchGraph.GraphClass X.BranchClass _ _ (Equiv.refl _)
  simp only [graphRank,branchRank]
  congr 1
  exact congrArg (fun n : Nat => (n : ℤ)) (@Fintype.card_congr X.branchGraph.GraphClass X.BranchClass X.branchGraph.instFintypeGraphClass _ (Equiv.refl _))

theorem branch_excess_sum :
    ∑ e : X.BranchEdge, (X.degree e.1 - 2) = ∑ e : E, (X.degree e - 2) := by
  classical
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : E => X.degree e ≠ 2), (X.degree e - 2) := by
      apply Finset.sum_bij (fun e _ => e.1)
      · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b,(Finset.mem_filter.mp hb).2⟩,Finset.mem_univ _,rfl⟩
      · intros; rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e he hf
      have h : X.degree e = 2 := by simpa using hf
      simp [h]

theorem branch_count_le_three (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hb : ∑ e : E, (X.degree e - 2) ≤ 3) : Fintype.card X.BranchEdge ≤ 3 := by
  have h : ∑ e : X.BranchEdge, 1 ≤ ∑ e : X.BranchEdge, (X.degree e.1 - 2) := by
    apply Finset.sum_le_sum
    intro e _
    have h := hdeg e.1
    have h' := e.2
    omega
  rw [X.branch_excess_sum] at h
  simpa using h.trans hb

/-- In the multi-edge small-excess case every branch edge has degree
exactly three; a degree-four edge would force a unique odd edge. -/
theorem branch_multi_degree_three (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hb : ∑ e : E, (X.degree e - 2) ≤ 3)
    (hcard : 2 ≤ Fintype.card X.BranchEdge) :
    ∀ e : X.BranchEdge, X.degree e.1 = 3 := by
  classical
  have hsum := X.branch_excess_sum
  intro e
  have he : 3 ≤ X.degree e.1 := by have := hdeg e.1; have := e.2; omega
  by_contra hh
  have he' : 4 ≤ X.degree e.1 := by omega
  obtain ⟨d,hd⟩ : ∃ d : X.BranchEdge, d ≠ e := by
    by_contra! H
    have h : Subsingleton X.BranchEdge := ⟨fun a b => (H a).trans (H b).symm⟩
    have h' : Fintype.card X.BranchEdge ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr h
    omega
  have hd' : 3 ≤ X.degree d.1 := by have := hdeg d.1; have := d.2; omega
  have hs : X.degree e.1 - 2 + (X.degree d.1 - 2) ≤
      ∑ t : X.BranchEdge, (X.degree t.1 - 2) := by
    have H := Finset.sum_le_sum_of_subset (s := ({e,d} : Finset X.BranchEdge))
      (t := Finset.univ) (f := fun z => X.degree z.1 - 2) (by simp)
    simpa [Finset.sum_pair hd.symm] using H
  have hE : X.degree e.1 = 4 := by omega
  have hD : X.degree d.1 = 3 := by omega
  apply X.not_unique_odd_degree d.1
  · rw [hD]; decide
  · intro t ht
    by_cases heq : t = e.1
    · rw [heq,hE]; decide
    · have ht2 : X.degree t = 2 := by
        by_contra hn
        let q : X.BranchEdge := ⟨t,hn⟩
        have hq₁ : q ≠ e := fun H => heq (congrArg Subtype.val H)
        have hq₂ : q ≠ d := fun H => ht (congrArg Subtype.val H)
        have H : X.degree e.1 - 2 + (X.degree d.1 - 2) + (X.degree q.1 - 2) ≤
            ∑ z : X.BranchEdge, (X.degree z.1 - 2) := by
          have H := Finset.sum_le_sum_of_subset (s := ({e,d,q} : Finset X.BranchEdge))
            (t := Finset.univ) (f := fun z => X.degree z.1 - 2) (by simp)
          rw [Finset.sum_insert (by simp [hd.symm,hq₁.symm]),Finset.sum_pair hq₂.symm] at H
          omega
        have ht' := hdeg t
        have hq' : 3 ≤ X.degree q.1 := by change 3 ≤ X.degree t; omega
        omega
      rw [ht2]; decide

/-- The actual mod-two branch degree chain is a cycle. -/
theorem branch_degree_cycle :
    X.branchGraph.boundary1 (K:=ZMod 2) (fun e => (X.degree e.1 : ZMod 2)) = 0 := by
  classical
  change ∑ e : X.BranchEdge, ((X.degree e.1 : ZMod 2) • X.edgeBoundary (K:=ZMod 2) e) = 0
  have H : (∑ e : X.BranchEdge, ((X.degree e.1 : ZMod 2) • X.edgeBoundary (K:=ZMod 2) e)) =
      ∑ e ∈ Finset.univ.filter (fun e : E => X.degree e ≠ 2), ((X.degree e : ZMod 2) • X.edgeBoundary (K:=ZMod 2) e) := by
    apply Finset.sum_bij (fun e _ => e.1)
    · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b,(Finset.mem_filter.mp hb).2⟩,Finset.mem_univ _,rfl⟩
    · intros; rfl
  rw [H]
  have H' : (∑ e ∈ Finset.univ.filter (fun e : E => X.degree e ≠ 2),
      ((X.degree e : ZMod 2) • X.edgeBoundary (K:=ZMod 2) e)) =
      ∑ e : E, ((X.degree e : ZMod 2) • X.edgeBoundary (K:=ZMod 2) e) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hf
    have h : X.degree e = 2 := by simpa using hf
    rw [h]
    have hz : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hz,zero_smul]
  rw [H']
  exact X.odd_degree_cycle

theorem two_values (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Every nonzero mod-two cycle in any actual graph uses at least two
edge identities (loops are excluded from the model). -/
theorem nonzero_cycle_support_two
    (x : X.branchGraph.boundary1 (K:=ZMod 2) |>.ker) (hx : x ≠ 0) :
    2 ≤ (Finset.univ.filter (fun e : X.BranchEdge => x.1 e ≠ 0)).card := by
  classical
  let S := Finset.univ.filter (fun e : X.BranchEdge => x.1 e ≠ 0)
  by_contra! H
  have hn : S.Nonempty := by
    by_contra H
    apply hx
    apply Subtype.ext
    funext e
    have he : e ∉ S := fun h => H ⟨e,h⟩
    simpa [S] using he
  obtain ⟨e,he⟩ := hn
  have hc : S.card = 1 := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e,he⟩
    change S.card < 2 at H
    omega
  have hS : S = {e} := Finset.card_eq_one.mp hc |>.elim (fun d hd => by
    have h : e = d := Finset.mem_singleton.mp (hd ▸ he)
    subst d; exact hd)
  have hcoeff : x.1 e = 1 := by
    have hne := (Finset.mem_filter.mp he).2
    rcases two_values (x.1 e) with h | h
    · exact (hne h).elim
    · exact h
  have hsingle : x.1 = Pi.single e 1 := by
    funext d
    by_cases h : d = e
    · subst d; simp [hcoeff]
    · have hnot : d ∉ S := by simp [hS,h]
      have hd : x.1 d = 0 := by simpa [S] using hnot
      simp [h,hd]
  have hz := LinearMap.mem_ker.mp x.2
  rw [hsingle,X.branchGraph.boundary1_single] at hz
  exact X.branchGraph.edgeBoundary_modTwo_ne_zero e hz

/-- Small branch cycle rank at most one; when it is one every nonzero
cycle uses every actual branch edge. -/
theorem branch_cycle_zero_or_one (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hb : ∑ e : E, (X.degree e - 2) ≤ 3)
    (x : (X.branchGraph.boundary1 (K:=ZMod 2)).ker) :
    x = 0 ∨ (∀ e : X.BranchEdge, x.1 e = 1) := by
  classical
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have hsup := X.nonzero_cycle_support_two x hx
    have hcard : 2 ≤ Fintype.card X.BranchEdge :=
      hsup.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hall : X.branchGraph.boundary1 (K:=ZMod 2) (fun _ => 1) = 0 := by
      have H := X.branch_degree_cycle
      have h (e : X.BranchEdge) : (X.degree e.1 : ZMod 2) = 1 := by
        rw [X.branch_multi_degree_three hdeg hb hcard e]; decide
      simpa only [h] using H
    let y : (X.branchGraph.boundary1 (K:=ZMod 2)).ker :=
      ⟨(fun _ => 1) - x.1,by
        apply LinearMap.mem_ker.mpr
        rw [map_sub,hall,LinearMap.mem_ker.mp x.2,sub_zero]⟩
    by_cases hy : y = 0
    · intro e
      have H := congrArg (fun z : (X.branchGraph.boundary1 (K:=ZMod 2)).ker => z.1 e) hy
      change 1 - x.1 e = 0 at H
      exact (sub_eq_zero.mp H).symm
    · have hsup' := X.nonzero_cycle_support_two y hy
      have hdis : Disjoint (Finset.univ.filter (fun e : X.BranchEdge => x.1 e ≠ 0))
          (Finset.univ.filter (fun e : X.BranchEdge => y.1 e ≠ 0)) := by
        rw [Finset.disjoint_left]
        intro e h₁ h₂
        have hne := (Finset.mem_filter.mp h₁).2
        have hne' := (Finset.mem_filter.mp h₂).2
        rcases two_values (x.1 e) with h | h
        · exact hne h
        · apply hne'
          change 1 - x.1 e = 0
          rw [h,sub_self]
      have hsum := Finset.card_union_of_disjoint hdis
      have hle := Finset.card_le_card (Finset.subset_univ
        ((Finset.univ.filter (fun e : X.BranchEdge => x.1 e ≠ 0)) ∪
          (Finset.univ.filter (fun e : X.BranchEdge => y.1 e ≠ 0))))
      have hmax := X.branch_count_le_three hdeg hb
      rw [hsum,Finset.card_univ] at hle
      omega

theorem branch_rank_zero_of_le_one (h : Fintype.card X.BranchEdge ≤ 1) :
    X.branchRank = 0 := by
  classical
  have H (x : (X.branchGraph.boundary1 (K:=ZMod 2)).ker) : x = 0 := by
    by_contra hn
    have H := X.nonzero_cycle_support_two x hn
    have hl := Finset.card_le_card (Finset.filter_subset (fun e : X.BranchEdge => x.1 e ≠ 0) Finset.univ)
    rw [Finset.card_univ] at hl
    omega
  have : Subsingleton (X.branchGraph.boundary1 (K:=ZMod 2)).ker :=
    ⟨fun x y => (H x).trans (H y).symm⟩
  rw [← X.branchGraph_rank_eq,X.branchGraph.graphRank_eq_kernel,Module.finrank_zero_of_subsingleton]
  rfl

theorem branch_rank_one_of_multi (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hb : ∑ e : E, (X.degree e - 2) ≤ 3)
    (hcard : 2 ≤ Fintype.card X.BranchEdge) : X.branchRank = 1 := by
  classical
  have hn : Nonempty X.BranchEdge := Fintype.card_pos_iff.mp (by omega)
  let e := Classical.choice hn
  let M : (X.branchGraph.boundary1 (K:=ZMod 2)).ker →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun x => x.1 e
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hi : Function.Injective M := by
    intro x y h
    rcases X.branch_cycle_zero_or_one hdeg hb x with hx | hx <;>
      rcases X.branch_cycle_zero_or_one hdeg hb y with hy | hy
    · rw [hx,hy]
    · exfalso
      change x.1 e = y.1 e at h
      rw [hx,hy e] at h
      exact zero_ne_one h
    · exfalso
      change x.1 e = y.1 e at h
      rw [hy,hx e] at h
      exact one_ne_zero h
    · exact Subtype.ext (funext (fun d => (hx d).trans (hy d).symm))
  have hs : Function.Surjective M := by
    intro a
    rcases two_values a with h | h
    · exact ⟨0,h.symm⟩
    · let x : (X.branchGraph.boundary1 (K:=ZMod 2)).ker := ⟨fun _ => 1,by
        apply LinearMap.mem_ker.mpr
        have H := X.branch_degree_cycle
        have hd (e : X.BranchEdge) : (X.degree e.1 : ZMod 2) = 1 := by
          rw [X.branch_multi_degree_three hdeg hb hcard e]; decide
        simpa only [hd] using H⟩
      exact ⟨x,h.symm⟩
  have H := (LinearEquiv.ofBijective M ⟨hi,hs⟩).finrank_eq
  rw [Module.finrank_self] at H
  rw [← X.branchGraph_rank_eq,X.branchGraph.graphRank_eq_kernel,H]
  rfl

abbrev AwayBranchEdge (e₀ : X.BranchEdge) := {e : X.BranchEdge // e ≠ e₀}
noncomputable local instance (e₀ : X.BranchEdge) : Fintype (X.AwayBranchEdge e₀) := Fintype.ofFinite _

def branchAwayGraph (e₀ : X.BranchEdge) : TriComplex V (X.AwayBranchEdge e₀) PEmpty.{1} where
  endpoint e b := X.endpoint e.1.1 b
  endpoint_ne e := X.endpoint_ne e.1.1
  boundary f := f.elim
  cyclic f := f.elim
  edge_inj f := f.elim
  corner_inj f := f.elim

noncomputable def zeroExtendBranch (e₀ : X.BranchEdge) (x : X.AwayBranchEdge e₀ → ZMod 2) :
    X.BranchEdge → ZMod 2 :=
  fun e => if h : e ≠ e₀ then x ⟨e,h⟩ else 0

theorem branchAway_boundary (e₀ : X.BranchEdge) (x : X.AwayBranchEdge e₀ → ZMod 2) :
    X.branchGraph.boundary1 (X.zeroExtendBranch e₀ x) =
      (X.branchAwayGraph e₀).boundary1 x := by
  classical
  change (∑ e : X.BranchEdge, X.zeroExtendBranch e₀ x e • X.edgeBoundary (K:=ZMod 2) e.1) =
    ∑ e : X.AwayBranchEdge e₀, x e • X.edgeBoundary (K:=ZMod 2) e.1.1
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : X.BranchEdge => e ≠ e₀),
      X.zeroExtendBranch e₀ x e • X.edgeBoundary (K:=ZMod 2) e.1 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e he hf
      have h : e = e₀ := by simpa using hf
      subst e
      simp [zeroExtendBranch]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun e _ => e.1)
      · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b,(Finset.mem_filter.mp hb).2⟩,Finset.mem_univ _,rfl⟩
      · intro e _
        simp [zeroExtendBranch,e.2]

/-- Removing any one edge of the rank-one small branch graph leaves a
genuine rank-zero graph. This is exact even for two parallel edges. -/
theorem branchAway_rank_zero (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hb : ∑ e : E, (X.degree e - 2) ≤ 3)
    (e₀ : X.BranchEdge) : (X.branchAwayGraph e₀).graphRank = 0 := by
  classical
  have H (x : ((X.branchAwayGraph e₀).boundary1 (K:=ZMod 2)).ker) : x = 0 := by
    let y : (X.branchGraph.boundary1 (K:=ZMod 2)).ker :=
      ⟨X.zeroExtendBranch e₀ x.1,by
        apply LinearMap.mem_ker.mpr
        rw [X.branchAway_boundary e₀,LinearMap.mem_ker.mp x.2]⟩
    rcases X.branch_cycle_zero_or_one hdeg hb y with hy | hy
    · apply Subtype.ext
      funext e
      have H := congrArg (fun z : (X.branchGraph.boundary1 (K:=ZMod 2)).ker => z.1 e.1) hy
      change X.zeroExtendBranch e₀ x.1 e.1 = 0 at H
      simpa [zeroExtendBranch,e.2] using H
    · have H := hy e₀
      change X.zeroExtendBranch e₀ x.1 e₀ = 1 at H
      simp [zeroExtendBranch] at H
  have : Subsingleton ((X.branchAwayGraph e₀).boundary1 (K:=ZMod 2)).ker :=
    ⟨fun a b => (H a).trans (H b).symm⟩
  rw [(X.branchAwayGraph e₀).graphRank_eq_kernel,Module.finrank_zero_of_subsingleton]
  rfl

end TriComplex
end RandomThresholds
