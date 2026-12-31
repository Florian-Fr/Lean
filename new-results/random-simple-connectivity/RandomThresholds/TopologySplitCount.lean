import RandomThresholds.TopologyTestForest

/-! Quantitative genuine germ splitting and near-surface cutting. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Link graph of all actual oriented germs. The edge for each actual
triangle corner joins exactly the two germs identified in normalization. -/
def germGraph : TriComplex (Dart E) (F × Fin 3) PEmpty.{1} where
  endpoint q s := if s then X.boundary q.1 (q.2+1) else (X.boundary q.1 q.2).rev
  endpoint_ne q h := by
    have H := congrArg Prod.fst h
    have h' := X.edge_inj q.1 H
    rcases q with ⟨f,i⟩
    have hn : i ≠ i+1 := by fin_cases i <;> decide
    exact hn h'
  boundary f := f.elim
  cyclic f := f.elim
  edge_inj f := f.elim
  corner_inj f := f.elim

theorem germGraph_setoid : X.germGraph.graphSetoid = X.linkSetoid := by
  have H : X.germGraph.graphAdj = X.linkAdj := by
    funext u v
    apply propext
    constructor
    · rintro ⟨⟨f,i⟩,hu,hv⟩
      exact ⟨f,i,hu.symm,hv.symm⟩
    · rintro ⟨f,i,rfl,rfl⟩
      exact ⟨⟨f,i⟩,rfl,rfl⟩
  apply Setoid.ext
  intro a b
  change Relation.EqvGen X.germGraph.graphAdj a b ↔ Relation.EqvGen X.linkAdj a b
  rw [H]

noncomputable def germGraphClassEquiv : X.germGraph.GraphClass ≃ X.NormalVertex :=
  Equiv.cast (congrArg Quotient X.germGraph_setoid)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Literal pushforward of finite mod-two vertex coefficients. -/
noncomputable def chainPush (p : A → B) : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2) where
  toFun x b := ∑ a ∈ Finset.univ.filter (fun a => p a = b), x a
  map_add' x y := by funext b; exact Finset.sum_add_distrib
  map_smul' c x := by funext b; simp [Finset.mul_sum,smul_eq_mul]

theorem chainPush_single (p : A → B) (a : A) :
    chainPush p (Pi.single a 1) = Pi.single (p a) 1 := by
  classical
  funext b
  change (∑ i ∈ Finset.univ.filter (fun i => p i = b), Pi.single a (1:ZMod 2) i) = _
  simp [Pi.single_apply,eq_comm]

/-- If a cell map identifies only graph vertices but retains every
edge label, its source cycle kernel maps into target cycle kernel. -/
theorem graph_kernel_mono {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq J]
    (G : TriComplex A J PEmpty.{1}) (H : TriComplex B J PEmpty.{1})
    (p : A → B) (hp : ∀ j s, p (G.endpoint j s) = H.endpoint j s) :
    (G.boundary1 (K:=ZMod 2)).ker ≤ (H.boundary1 (K:=ZMod 2)).ker := by
  intro x hx
  have he (j : J) : chainPush p (G.edgeBoundary (K:=ZMod 2) j) = H.edgeBoundary (K:=ZMod 2) j := by
    simp only [edgeBoundary,map_sub,chainPush_single,hp]
  have H' : chainPush p (G.boundary1 (K:=ZMod 2) x) = H.boundary1 (K:=ZMod 2) x := by
    change chainPush p (∑ j, x j • G.edgeBoundary j) = ∑ j, x j • H.edgeBoundary j
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,he]
  rw [LinearMap.mem_ker.mp hx,map_zero] at H'
  exact LinearMap.mem_ker.mpr H'.symm

noncomputable local instance : Fintype X.UncutEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.CutSide := Fintype.ofFinite _
noncomputable local instance : Fintype X.SplitEdge := instFintypeSum _ _
noncomputable local instance : Fintype X.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype X.Cut.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.Cut.linkSetoid) Quotient.mk_surjective

/-- Splitting an original edge into several side copies can create at
most twice as many new normalized vertices as extra edge copies.
This is the exact rank inequality for the actual corner-link graphs. -/
theorem branchCut_normalized_vertex_bound :
    Nat.card X.Cut.NormalVertex + 2 * Nat.card E ≤
      Nat.card X.NormalVertex + 2 * Nat.card X.SplitEdge := by
  classical
  let G := X.Cut.germGraph
  let H := X.germGraph
  let p (d : Dart X.SplitEdge) : Dart E := (X.splitProjection d.1,d.2)
  have hp (j : F×Fin 3) (s : Bool) : p (G.endpoint j s) = H.endpoint j s := by
    cases s <;> simp [G,H,p,germGraph,Cut,branchCut,splitBoundary,Dart.rev]
  have hmono := Submodule.finrank_mono (graph_kernel_mono G H p hp)
  have hG := G.graphRank_eq_kernel
  have hH := H.graphRank_eq_kernel
  have hineq : G.graphRank ≤ H.graphRank := by rw [hG,hH]; exact_mod_cast hmono
  unfold graphRank at hineq
  simp only [← Nat.card_eq_fintype_card] at hineq
  have hG' : Nat.card G.GraphClass = Nat.card X.Cut.NormalVertex :=
    Nat.card_congr X.Cut.germGraphClassEquiv
  have hH' : Nat.card H.GraphClass = Nat.card X.NormalVertex :=
    Nat.card_congr X.germGraphClassEquiv
  rw [hG',hH'] at hineq
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  simp only [Dart,Nat.card_prod,hb] at hineq
  omega

/-- Total positive branch surplus. -/
noncomputable def branchSurplus : ℕ := ∑ e : E, (X.degree e-2)

/-- Degree incidence identity for a pure support with no unused edges. -/
theorem pure_branch_surplus_identity (hp : ∀ e : E, 1 ≤ X.degree e) :
    3 * Fintype.card F + X.freeEdges.card = 2 * Fintype.card E + X.branchSurplus := by
  classical
  have H (e : E) : X.degree e + (if X.degree e = 1 then 1 else 0) = 2+(X.degree e-2) := by
    have := hp e
    split <;> omega
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset E)) rfl (fun e _ => H e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,X.sum_degree] at hs
  simpa [freeEdges,branchSurplus,← Finset.sum_filter,Nat.mul_comm] using hs

/-- Cardinal budget of original non-degree-two edges. -/
theorem nondegree_two_count_le (hp : ∀ e : E, 1 ≤ X.degree e) :
    Nat.card X.BranchEdge ≤ X.freeEdges.card + X.branchSurplus := by
  classical
  have h (e : E) : (if X.degree e ≠ 2 then 1 else 0) ≤ (if X.degree e = 1 then 1 else 0)+(X.degree e-2) := by
    have := hp e
    split <;> split <;> omega
  have H := Finset.sum_le_sum (s:=(Finset.univ : Finset E)) (fun e _ => h e)
  rw [Finset.sum_add_distrib] at H
  have hc : Nat.card X.BranchEdge = (Finset.univ.filter (fun e : E => X.degree e ≠ 2)).card := by
    let : Fintype X.BranchEdge := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun e => by simp)
  rw [hc]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at H
  exact H

/-- Literal number of cut incidence copies, with one copy for each
original free edge and at most three per unit branch surplus. -/
theorem cut_copy_count (hp : ∀ e : E, 1 ≤ X.degree e) :
    Nat.card X.CutSide ≤ X.freeEdges.card + 3*X.branchSurplus := by
  classical
  let : Fintype X.BranchEdge := Fintype.ofFinite _
  have hs := X.Cut.sum_degree
  have hsum : (∑ e : X.SplitEdge, X.Cut.degree e) =
      2*Nat.card X.UncutEdge+Nat.card X.CutSide := by
    rw [Fintype.sum_sum_type]
    simp only [X.branchCut_uncut_degree,X.branchCut_copy_degree]
    simp [Nat.card_eq_fintype_card,Nat.mul_comm]
  rw [hsum] at hs
  have hE : Nat.card E = Nat.card X.UncutEdge + Nat.card X.BranchEdge := by
    have H := Fintype.card_subtype_compl (fun e : E => X.degree e = 2)
    have hle : Fintype.card X.UncutEdge ≤ Fintype.card E := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    change Fintype.card X.BranchEdge = Fintype.card E - Fintype.card X.UncutEdge at H
    simp only [Nat.card_eq_fintype_card]
    omega
  have hi := X.pure_branch_surplus_identity hp
  have hb := X.nondegree_two_count_le hp
  simp only [← Nat.card_eq_fintype_card] at hs hi
  omega

/-- The actual edge-copy overhead is bounded by twice branch surplus;
free-edge copying does not increase the number of edge labels. -/
theorem split_edge_count (hp : ∀ e : E, 1 ≤ X.degree e) :
    Nat.card X.SplitEdge ≤ Nat.card E + 2*X.branchSurplus := by
  classical
  let : Fintype X.BranchEdge := Fintype.ofFinite _
  have hs := X.Cut.sum_degree
  have hsum : (∑ e : X.SplitEdge, X.Cut.degree e) =
      2*Nat.card X.UncutEdge+Nat.card X.CutSide := by
    rw [Fintype.sum_sum_type]
    simp only [X.branchCut_uncut_degree,X.branchCut_copy_degree]
    simp [Nat.card_eq_fintype_card,Nat.mul_comm]
  rw [hsum] at hs
  have hE : Nat.card E = Nat.card X.UncutEdge + Nat.card X.BranchEdge := by
    have H := Fintype.card_subtype_compl (fun e : E => X.degree e = 2)
    have hle : Fintype.card X.UncutEdge ≤ Fintype.card E := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    change Fintype.card X.BranchEdge = Fintype.card E - Fintype.card X.UncutEdge at H
    simp only [Nat.card_eq_fintype_card]
    omega
  have hsplit : Nat.card X.SplitEdge = Nat.card X.UncutEdge + Nat.card X.CutSide := Nat.card_sum
  have hi := X.pure_branch_surplus_identity hp
  have hb := X.nondegree_two_count_le hp
  simp only [← Nat.card_eq_fintype_card] at hs hi
  omega

/-- Actual normalized sheet vertex copies are at most four per unit
positive branch surplus. -/
theorem normalized_split_count (hp : ∀ e : E, 1 ≤ X.degree e) :
    Nat.card X.Cut.NormalVertex ≤ Nat.card X.NormalVertex + 4*X.branchSurplus := by
  have h := X.branchCut_normalized_vertex_bound
  have he := X.split_edge_count hp
  omega

end TriComplex
end RandomThresholds
