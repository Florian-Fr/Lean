import RandomThresholds.TopologyTestForest
import RandomThresholds.TopologyEulerBound

/-! Actual primal/dual spanning tree-cotree structure on a closed triangular surface. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]
variable (hd : ∀ e : E, X.degree e = 2)

include hd in
theorem exists_dual_endpoints (e : E) :
    ∃ a b : F, a ≠ b ∧ ∀ f, X.incident e f ↔ f = a ∨ f = b := by
  classical
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (hd e)
  refine ⟨a,b,hab,fun f => ?_⟩
  have hh : f ∈ Finset.univ.filter (fun g => X.incident e g) ↔ f ∈ ({a,b} : Finset F) := by rw [he]
  simpa using hh

noncomputable def dualGraph : TriComplex F E PEmpty.{1} where
  endpoint e b := if b then Classical.choose (Classical.choose_spec (X.exists_dual_endpoints hd e))
    else Classical.choose (X.exists_dual_endpoints hd e)
  endpoint_ne e := by
    simp only [Bool.false_eq_true,ite_false,ite_true]
    exact (Classical.choose_spec (Classical.choose_spec (X.exists_dual_endpoints hd e))).1
  boundary f := PEmpty.elim f
  cyclic f := PEmpty.elim f
  edge_inj f := PEmpty.elim f
  corner_inj f := PEmpty.elim f

theorem dualGraph_incident (e : E) (f : F) :
    X.incident e f ↔ f = (X.dualGraph hd).endpoint e false ∨ f = (X.dualGraph hd).endpoint e true := by
  simpa [dualGraph] using (Classical.choose_spec (Classical.choose_spec (X.exists_dual_endpoints hd e))).2 f

theorem dual_boundary_apply (x : F → ZMod 2) (e : E) :
    (X.boundary2 (K:=ZMod 2) x) e =
      x ((X.dualGraph hd).endpoint e false) + x ((X.dualGraph hd).endpoint e true) := by
  classical
  let a := (X.dualGraph hd).endpoint e false
  let b := (X.dualGraph hd).endpoint e true
  have he : (Finset.univ.filter (fun f : F => X.incident e f)) = {a,b} := by
    ext f
    simp [a,b,X.dualGraph_incident hd e f]
  change (∑ f : F, x f • X.faceChain (K:=ZMod 2) f) e = _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,X.faceChain_modTwo,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,he,Finset.sum_pair ((X.dualGraph hd).endpoint_ne e)]

/-- Any mod-two graph cycle supported on an independent family of genuine
primal edge columns is zero. -/
theorem supported_cycle_zero {κ : Type} [Fintype κ] (a : κ → E)
    (hi : Function.Injective a)
    (hind : LinearIndependent (ZMod 2) (X.edgeBoundary (K:=ZMod 2) ∘ a))
    (x : E → ZMod 2) (hx : X.boundary1 (K:=ZMod 2) x = 0)
    (hs : ∀ e, e ∉ Set.range a → x e = 0) : x = 0 := by
  classical
  have H : (∑ k : κ, x (a k) • X.edgeBoundary (K:=ZMod 2) (a k)) = 0 := by
    rw [← hx]
    change _ = ∑ e : E, x e • X.edgeBoundary (K:=ZMod 2) e
    rw [← Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun e => e ∈ Set.range a)]
    have hz : (∑ e ∈ Finset.univ.filter (fun e => e ∉ Set.range a),
        x e • X.edgeBoundary (K:=ZMod 2) e) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [hs e (Finset.mem_filter.mp he).2,zero_smul]
    rw [hz,add_zero]
    apply Finset.sum_bij (fun k _ => a k)
    · intro k hk; simp
    · intro k _ j _ h; exact hi h
    · intro e he
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp he).2
      exact ⟨k,Finset.mem_univ _,hk⟩
    · intros; rfl
  have H' : ∀ k, x (a k) = 0 := by
    apply (Fintype.linearIndependent_iffₛ.mp hind (fun k => x (a k)) 0)
    simpa using H
  funext e
  by_cases he : e ∈ Set.range a
  · obtain ⟨k,rfl⟩ := he
    exact H' k
  · exact hs e he

abbrev DualComplement {κ : Type} (a : κ → E) := {e : E // e ∉ Set.range a}

/-- The dual graph after removing an independent primal family is connected.
A separated face-component indicator would give a nonzero primal cycle
supported entirely on the removed independent columns. -/
theorem dual_complement_connected {κ : Type} [Fintype κ] (a : κ → E)
    (hi : Function.Injective a)
    (hind : LinearIndependent (ZMod 2) (X.edgeBoundary (K:=ZMod 2) ∘ a))
    (hc : X.DualConnected) :
    ∀ f g : F, ((X.dualGraph hd).graphSelect
      (fun e : DualComplement a => e.1)).graphSetoid.r f g := by
  classical
  let Y := (X.dualGraph hd).graphSelect (fun e : DualComplement a => e.1)
  intro f g
  by_contra hn
  let x : F → ZMod 2 := fun t => if Y.graphClass t = Y.graphClass f then 1 else 0
  have hs : ∀ e, e ∉ Set.range a → (X.boundary2 (K:=ZMod 2) x) e = 0 := by
    intro e he
    have H := Y.graphClass_edge ⟨e,he⟩
    change Y.graphClass ((X.dualGraph hd).endpoint e false) =
      Y.graphClass ((X.dualGraph hd).endpoint e true) at H
    rw [X.dual_boundary_apply hd,show x ((X.dualGraph hd).endpoint e false) =
      x ((X.dualGraph hd).endpoint e true) by simp [x,H]]
    generalize x ((X.dualGraph hd).endpoint e true) = z
    fin_cases z <;> decide
  have hz := X.supported_cycle_zero a hi hind (X.boundary2 (K:=ZMod 2) x)
    (X.boundary1_boundary2 x) hs
  have H := X.boundary2_constant_of_cycle hd hc ⟨x,LinearMap.mem_ker.mpr hz⟩ f g
  change x f = x g at H
  have hy : Y.graphClass g ≠ Y.graphClass f := fun h => hn (Quotient.exact h.symm)
  simp [x,hy] at H

/-- Choosing an actual independent column basis also gives a connected
spanning tree when the original graph is connected. -/
theorem exists_connected_independent_tree (h : ∀ u v : V, X.graphSetoid.r u v)
    [Nonempty V] :
    ∃ (κ : Type) (a : κ → E), Function.Injective a ∧
      (∀ u v : V, (X.graphSelect a).graphSetoid.r u v) ∧
      Nat.card κ + 1 = Nat.card V ∧
      ∀ (_ : Fintype κ), LinearIndependent (ZMod 2) (X.edgeBoundary (K:=ZMod 2) ∘ a) := by
  classical
  obtain ⟨κ,a,ha,hsp,hind⟩ := exists_linearIndependent' (ZMod 2) (X.edgeBoundary (K:=ZMod 2))
  let : Fintype κ := Fintype.ofInjective a ha
  let Y := X.graphSelect a
  let : Fintype Y.GraphClass := Fintype.ofSurjective (Quotient.mk Y.graphSetoid) Quotient.mk_surjective
  have hs := X.graphSelect_range_same a hsp
  have he := X.graphSelect_same_components a hs
  have hy : ∀ u v : V, Y.graphSetoid.r u v := fun u v => (he u v).mpr (h u v)
  haveI : Subsingleton Y.GraphClass := ⟨by
    intro u v
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    exact Quotient.sound (hy _ _)⟩
  letI : Unique Y.GraphClass := ⟨⟨Y.graphClass (Classical.choice ‹Nonempty V›)⟩,fun _ => Subsingleton.elim _ _⟩
  have hk : (Y.boundary1 (K:=ZMod 2)).ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro u v h
    funext k
    exact (Fintype.linearIndependent_iffₛ.mp hind u v h) k
  have hr := Y.graphRank_eq_kernel
  rw [hk,finrank_bot] at hr
  unfold graphRank at hr
  have hcard : Fintype.card Y.GraphClass = 1 := Fintype.card_unique
  simp only [← Nat.card_eq_fintype_card] at hr hcard
  exact ⟨κ,a,ha,hy,by omega,fun _ => hind⟩

/-- A genuine tree and cotree with disjoint actual edge identities, and
exact count e=(v-1)+(f-1)+g. Each displayed tree is independent on the
actual mod-two incidence columns of its own graph. -/
theorem exists_tree_cotree [DecidableEq F] (hc : X.GraphConnected) (hf : X.DualConnected) :
    ∃ (κ τ : Type) (a : κ → E) (b : τ → DualComplement a),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ u v : V, (X.graphSelect a).graphSetoid.r u v) ∧
      (∀ u v : F, ((X.dualGraph hd).graphSelect (fun t : τ => (b t).1)).graphSetoid.r u v) ∧
      Nat.card κ + 1 = Nat.card V ∧ Nat.card τ + 1 = Nat.card F ∧
      (∀ (_ : Fintype κ), LinearIndependent (ZMod 2) (X.edgeBoundary (K:=ZMod 2) ∘ a)) ∧
      (∀ (_ : Fintype τ), LinearIndependent (ZMod 2)
        ((X.dualGraph hd).edgeBoundary (K:=ZMod 2) ∘ (fun t : τ => (b t).1))) := by
  classical
  haveI : Nonempty V := ⟨X.corner (Classical.choice hf.1) 0⟩
  letI : Nonempty F := hf.1
  obtain ⟨κ,a,ha,ht,hca,hind⟩ := X.exists_connected_independent_tree (fun u v => by
    obtain ⟨p,hp⟩ := hc u v
    exact Quotient.exact (X.walk_graphClass hp))
  letI : Fintype κ := Fintype.ofInjective a ha
  letI : Fintype (DualComplement a) := Fintype.ofFinite _
  let Y := (X.dualGraph hd).graphSelect (fun e : DualComplement a => e.1)
  have hy := X.dual_complement_connected hd a ha (hind inferInstance) hf
  obtain ⟨τ,b,hb,hspan,hcb,hbind⟩ := Y.exists_connected_independent_tree hy
  exact ⟨κ,τ,a,b,ha,hb,ht,hspan,hca,hcb,hind,hbind⟩


noncomputable def bfsParentEdges (hc : X.GraphConnected) (r : V) (v : {v : V // v ≠ r}) : E :=
  (X.treeParent hc r v.1 v.2).1

theorem bfsParentEdges_connected (hc : X.GraphConnected) (r : V) :
    ∀ u v : V, (X.graphSelect (X.bfsParentEdges hc r)).graphSetoid.r u v := by
  classical
  let Y := X.graphSelect (X.bfsParentEdges hc r)
  have H (v : V) : Y.graphSetoid.r r v := by
    induction hn : X.walkDistance r v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hv : v = r
      · subst v
        exact .refl _
      · let d := X.treeParent hc r v hv
        have hdist := X.treeParent_dist hc r v hv
        have hl : X.walkDistance r (X.start d) < n := by
          change X.walkDistance r (X.start d) + 1 = X.walkDistance r v at hdist
          omega
        have h₁ := ih _ hl _ rfl
        have h₂ : Y.graphSetoid.r (X.start d) v := by
          have hf := X.treeParent_finish hc r v hv
          rw [← hf]
          change Y.graphSetoid.r (X.start d) (X.finish d)
          have hh := Y.graphClass_edge ⟨v,hv⟩
          have hh' : Y.graphClass (X.endpoint d.1 false) = Y.graphClass (X.endpoint d.1 true) := hh
          apply Quotient.exact
          rcases he : d with ⟨e,b⟩
          rw [he] at hh'
          cases b
          · exact hh'
          · exact hh'.symm
        exact .trans _ _ _ h₁ h₂
  intro u v
  exact .trans _ _ _ (.symm _ _ (H u)) (H v)

theorem bfsParentEdges_independent (hc : X.GraphConnected) (r : V) :
    LinearIndependent (ZMod 2) (X.edgeBoundary (K:=ZMod 2) ∘ X.bfsParentEdges hc r) := by
  classical
  let κ := {v : V // v ≠ r}
  let Y := X.graphSelect (X.bfsParentEdges hc r)
  haveI : Subsingleton Y.GraphClass := ⟨by
    intro u v
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    exact Quotient.sound (X.bfsParentEdges_connected hc r _ _)⟩
  letI : Unique Y.GraphClass := ⟨⟨Y.graphClass r⟩,fun _ => Subsingleton.elim _ _⟩
  let : Fintype Y.GraphClass := Fintype.ofSurjective (Quotient.mk Y.graphSetoid) Quotient.mk_surjective
  have hcard : Nat.card Y.GraphClass = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_unique
  have hκ : Nat.card κ + 1 = Nat.card V := by
    have H := Fintype.card_subtype_compl (fun v : V => v = r)
    have H' : Fintype.card {v : V // v = r} = 1 := Fintype.card_unique
    rw [H'] at H
    have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    simp only [← Nat.card_eq_fintype_card] at H this
    change Nat.card {v : V // v ≠ r} + 1 = Nat.card V
    rw [H]
    omega
  have hr := Y.graphRank_eq_kernel
  unfold graphRank at hr
  simp only [← Nat.card_eq_fintype_card] at hr
  have hfin : Module.finrank (ZMod 2) (Y.boundary1 (K:=ZMod 2)).ker = 0 := by
    change (↑(Nat.card κ) : ℤ) - ↑(Nat.card V) + ↑(Nat.card Y.GraphClass) =
      ↑(Module.finrank (ZMod 2) (Y.boundary1 (K:=ZMod 2)).ker) at hr
    omega
  have hker : (Y.boundary1 (K:=ZMod 2)).ker = ⊥ := Submodule.finrank_eq_zero.mp hfin
  have hinj := LinearMap.ker_eq_bot.mp hker
  apply Fintype.linearIndependent_iffₛ.mpr
  intro x y h
  have he := hinj h
  exact congrFun he

/-- The primal tree in the tree-cotree construction may be the actual BFS
parent tree, which is essential for bounded-distance cuts. -/
theorem exists_bfs_cotree [DecidableEq F] (hc : X.GraphConnected) (hf : X.DualConnected)
    (r : V) :
    ∃ (τ : Type) (b : τ → DualComplement (X.bfsParentEdges hc r)),
      Function.Injective b ∧
      (∀ u v : F, ((X.dualGraph hd).graphSelect (fun t : τ => (b t).1)).graphSetoid.r u v) ∧
      Nat.card τ + 1 = Nat.card F ∧
      LinearIndependent (ZMod 2)
        ((X.dualGraph hd).edgeBoundary (K:=ZMod 2) ∘ (fun t : τ => (b t).1)) := by
  classical
  let a := X.bfsParentEdges hc r
  letI : Nonempty F := hf.1
  letI : Fintype (DualComplement a) := Fintype.ofFinite _
  let Y := (X.dualGraph hd).graphSelect (fun e : DualComplement a => e.1)
  have hy := X.dual_complement_connected hd a (X.treeParent_edge_injective hc r)
    (X.bfsParentEdges_independent hc r) hf
  obtain ⟨τ,b,hb,hspan,hcb,hbind⟩ := Y.exists_connected_independent_tree hy
  letI : Fintype τ := Fintype.ofInjective b hb
  exact ⟨τ,b,hb,hspan,hcb,hbind inferInstance⟩


/-- Actual unused edge identities have exactly the Euler-genus count. -/
theorem tree_cotree_leftover_count {κ τ : Type} (a : κ → E) (b : τ → DualComplement a)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hκ : Nat.card κ + 1 = Nat.card V) (hτ : Nat.card τ + 1 = Nat.card F) :
    (Nat.card {e : DualComplement a // e ∉ Set.range b} : ℤ) = 2 - X.chi := by
  classical
  letI : Fintype κ := Fintype.ofInjective a ha
  letI : Fintype (DualComplement a) := Fintype.ofFinite _
  letI : Fintype τ := Fintype.ofInjective b hb
  have hA := Fintype.card_subtype_compl (fun e : E => e ∈ Set.range a)
  have hB := Fintype.card_subtype_compl (fun e : DualComplement a => e ∈ Set.range b)
  have ha' : Nat.card (Set.range a) = Nat.card κ :=
    Nat.card_congr (Equiv.ofInjective a ha).symm
  have hb' : Nat.card (Set.range b) = Nat.card τ :=
    Nat.card_congr (Equiv.ofInjective b hb).symm
  have hA' : Nat.card (Set.range a) ≤ Nat.card E :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hB' : Nat.card (Set.range b) ≤ Nat.card (DualComplement a) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simp only [← Nat.card_eq_fintype_card] at hA hB
  change Nat.card (DualComplement a) = Nat.card E - Nat.card (Set.range a) at hA
  change Nat.card {e : DualComplement a // e ∉ Set.range b} =
    Nat.card (DualComplement a) - Nat.card (Set.range b) at hB
  unfold chi
  simp only [← Nat.card_eq_fintype_card]
  rw [hB,hA,ha',hb']
  omega

end TriComplex
end RandomThresholds
