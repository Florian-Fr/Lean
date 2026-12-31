import RandomThresholds.TopologyGermKernel
import RandomThresholds.TopologySeamCut

/-! Exact seam-cut kernel, rather than a coarse vertex-overhead bound.
On a closed normalized regular surface, cutting a seam kills exactly
the old vertex-link cycle for each touched old vertex. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (Q : Set E)

noncomputable local instance : Fintype (KeptSeamEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.SeamSideCopy Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := instFintypeSum _ _

abbrev SeamUntouched := {v : V // ¬ ∃ e ∈ Q, ∃ b : Bool, X.endpoint e b = v}
abbrev SeamTouched := {v : V // ∃ e ∈ Q, ∃ b : Bool, X.endpoint e b = v}

theorem seamCut_germCornerVertex (q : F × Fin 3) :
    (X.seamCut Q).germCornerVertex q = X.germCornerVertex q := by
  simp [germCornerVertex,finish,start,seamCut,seamBoundary,Dart.rev,X.seamProjection_side]

theorem seamCut_germChainOfVertex (z : V → ZMod 2) :
    (X.seamCut Q).germChainOfVertex z = X.germChainOfVertex z := by
  funext q
  exact congrArg z (X.seamCut_germCornerVertex Q q)

theorem seamCut_germ_kernel_mono :
    ((X.seamCut Q).germGraph.boundary1 (K:=ZMod 2)).ker ≤
      (X.germGraph.boundary1 (K:=ZMod 2)).ker := by
  let G := (X.seamCut Q).germGraph
  let H := X.germGraph
  let p (d : Dart (X.SeamSplitEdge Q)) : Dart E := (X.seamProjection Q d.1,d.2)
  have hp (j : F×Fin 3) (s : Bool) : p (G.endpoint j s) = H.endpoint j s := by
    cases s <;> simp [G,H,p,germGraph,seamCut,seamBoundary,Dart.rev]
  exact graph_kernel_mono G H p hp

theorem germChainOfVertex_injective
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d = v) :
    Function.Injective X.germChainOfVertex := by
  intro z w h
  funext v
  obtain ⟨d,hd⟩ := hv v
  obtain ⟨f,hf⟩ := he d.1
  have H := congrArg (fun x => X.germFaceContribution x d f) h
  rw [X.germChainOfVertex_contribution,X.germChainOfVertex_contribution,ite_eq_left hf,hd] at H
  simp only [ite_eq_left hf] at H
  exact H

/-- Extension by zero of a coefficient on vertices not touched by a seam. -/
noncomputable def seamExtend (z : X.SeamUntouched Q → ZMod 2) (v : V) : ZMod 2 :=
  if h : ¬ ∃ e ∈ Q, ∃ b : Bool, X.endpoint e b = v then z ⟨v,h⟩ else 0

theorem seamExtend_cycle (hd : ∀ e : E, X.degree e = 2)
    (z : X.SeamUntouched Q → ZMod 2) :
    (X.seamCut Q).germGraph.boundary1 (K:=ZMod 2)
      ((X.seamCut Q).germChainOfVertex (X.seamExtend Q z)) = 0 := by
  apply ((X.seamCut Q).germChainOfVertex_cycle_iff _).mpr
  rintro ⟨e,b⟩
  rcases e with e|q
  · rw [X.seamCut_uncut_degree,hd]
    exact zero_mul _
  · rw [X.seamCut_copy_degree]
    have h : ∃ e ∈ Q, ∃ c : Bool, X.endpoint e c = (X.seamCut Q).start (Sum.inr q,b) :=
      ⟨(X.boundary q.1.1 q.1.2).1,q.2,b,rfl⟩
    rw [seamExtend,dite_eq_right (not_not_intro h),mul_zero]

/-- A vertex coefficient on a touched old vertex must vanish in the
actual split graph. -/
theorem seamCut_cycle_touched_zero (he : ∀ e : E, ∃ f : F, X.incident e f)
    (z : V → ZMod 2)
    (hz : (X.seamCut Q).germGraph.boundary1 (K:=ZMod 2)
      ((X.seamCut Q).germChainOfVertex z) = 0)
    (v : V) (ht : ∃ e ∈ Q, ∃ b : Bool, X.endpoint e b = v) : z v = 0 := by
  obtain ⟨e,heQ,b,hb⟩ := ht
  obtain ⟨f,j,hj⟩ := he e
  let q : X.SeamSideCopy Q := ⟨(f,j),hj ▸ heQ⟩
  have H := ((X.seamCut Q).germChainOfVertex_cycle_iff z).mp hz (Sum.inr q,b)
  rw [X.seamCut_copy_degree] at H
  change (1 : ZMod 2) * z (X.endpoint (X.boundary f j).1 b) = 0 at H
  rw [hj,hb,one_mul] at H
  exact H

/-- Exact actual kernel equivalence: no dimension estimate is assumed. -/
noncomputable def seamCut_germKernelEquiv
    (hd : ∀ e : E, X.degree e = 2)
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    (X.SeamUntouched Q → ZMod 2) ≃ₗ[ZMod 2] ((X.seamCut Q).germGraph.boundary1 (K:=ZMod 2)).ker := by
  classical
  let Z := X.seamCut Q
  let M : (X.SeamUntouched Q → ZMod 2) →ₗ[ZMod 2] (Z.germGraph.boundary1 (K:=ZMod 2)).ker := {
    toFun := fun z => ⟨Z.germChainOfVertex (X.seamExtend Q z),LinearMap.mem_ker.mpr (X.seamExtend_cycle Q hd z)⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      funext q
      simp only [germChainOfVertex,Submodule.coe_add,Pi.add_apply,seamExtend]
      split <;> simp
    map_smul' := by
      intro a b
      apply Subtype.ext
      funext q
      simp only [germChainOfVertex,Submodule.coe_smul,Pi.smul_apply,seamExtend,smul_eq_mul,RingHom.id_apply]
      split <;> simp }
  apply LinearEquiv.ofBijective M
  constructor
  · intro a b h
    have H := congrArg Subtype.val h
    change Z.germChainOfVertex (X.seamExtend Q a) = Z.germChainOfVertex (X.seamExtend Q b) at H
    rw [X.seamCut_germChainOfVertex,X.seamCut_germChainOfVertex] at H
    have HH := X.germChainOfVertex_injective he hv H
    funext v
    have Hy := congrFun HH v.1
    unfold seamExtend at Hy
    rw [dite_eq_left v.2,dite_eq_left v.2] at Hy
    exact Hy
  · rintro ⟨x,hx⟩
    have hx' := X.seamCut_germ_kernel_mono Q hx
    obtain ⟨z,hz⟩ := X.germCycle_vertex_coeff he (fun e => Or.inr (hd e)) hv hconn x (LinearMap.mem_ker.mp hx')
    rw [← X.seamCut_germChainOfVertex Q z] at hz
    have hzc : (Z.germGraph.boundary1 (K:=ZMod 2)) (Z.germChainOfVertex z) = 0 := by
      rw [← hz]
      exact LinearMap.mem_ker.mp hx
    refine ⟨fun v => z v.1,?_⟩
    apply Subtype.ext
    change Z.germChainOfVertex (X.seamExtend Q (fun v => z v.1)) = x
    rw [hz]
    congr 1
    funext v
    unfold seamExtend
    split
    · rfl
    · exact (X.seamCut_cycle_touched_zero Q he z hzc v (not_not.mp ‹_›)).symm

theorem seamCut_germRank_exact
    (hd : ∀ e : E, X.degree e = 2)
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    (X.seamCut Q).germGraph.graphRank = (Nat.card (X.SeamUntouched Q) : ℤ) := by
  classical
  rw [(X.seamCut Q).germGraph.graphRank_eq_kernel,
    ← (X.seamCut_germKernelEquiv Q hd he hv hconn).finrank_eq]
  let : Fintype (X.SeamUntouched Q) := Fintype.ofFinite _
  simp [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]


/-- Each selected genuine degree-two seam adds exactly one edge copy. -/
theorem closed_seamCut_edge_count (hd : ∀ e : E, X.degree e = 2) :
    Nat.card (X.SeamSplitEdge Q) = Nat.card E + Nat.card Q := by
  classical
  have hE : Nat.card (KeptSeamEdge Q) + Nat.card Q = Nat.card E := by
    have H := Fintype.card_subtype_compl (fun e : E => e ∈ Q)
    have hle : Nat.card Q ≤ Nat.card E := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    simp only [← Nat.card_eq_fintype_card] at H
    change Nat.card (KeptSeamEdge Q) = Nat.card E - Nat.card Q at H
    omega
  have hsum := X.sum_degree
  simp only [hd,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at hsum
  have hsum' : 2 * Nat.card E = 3 * Nat.card F := by simpa [Nat.mul_comm] using hsum
  clear hsum
  have hsumZ : ∑ e : X.SeamSplitEdge Q, (X.seamCut Q).degree e =
      2 * Nat.card (KeptSeamEdge Q) + Nat.card (X.SeamSideCopy Q) := by
    rw [Fintype.sum_sum_type]
    simp [X.seamCut_uncut_degree,X.seamCut_copy_degree,hd,Nat.card_eq_fintype_card,Nat.mul_comm]
  have H := (X.seamCut Q).sum_degree
  rw [hsumZ] at H
  simp only [← Nat.card_eq_fintype_card] at H
  have hs : Nat.card (X.SeamSplitEdge Q) =
      Nat.card (KeptSeamEdge Q)+Nat.card (X.SeamSideCopy Q) := Nat.card_sum
  omega

/-- Exact normalized Euler change for ANY seam cut of a genuinely
normalized closed triangular surface. In particular a 2-regular
contour with as many touched vertices as edges preserves chi. -/
theorem closed_seamCut_normalizedChi_exact
    (hd : ∀ e : E, X.degree e = 2)
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    (X.seamCut Q).normalizedChi = X.chi + (Nat.card Q : ℤ) - Nat.card (X.SeamTouched Q) := by
  classical
  let Z := X.seamCut Q
  let G := Z.germGraph
  let : Fintype G.GraphClass := Fintype.ofSurjective (Quotient.mk G.graphSetoid) Quotient.mk_surjective
  have hr := X.seamCut_germRank_exact Q hd he hv hconn
  unfold graphRank at hr
  simp only [← Nat.card_eq_fintype_card] at hr
  have hGc := Nat.card_congr Z.germGraphClassEquiv
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have h3 : Nat.card (Fin 3) = 3 := by simp
  change (Nat.card (F × Fin 3) : ℤ) - Nat.card (Dart (X.SeamSplitEdge Q)) + Nat.card G.GraphClass =
    Nat.card (X.SeamUntouched Q) at hr
  simp only [Dart,Nat.card_prod,hb,h3] at hr
  change Nat.card G.GraphClass = Nat.card Z.NormalVertex at hGc
  rw [hGc] at hr
  have hE := X.closed_seamCut_edge_count Q hd
  have hsum := X.sum_degree
  simp only [hd,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at hsum
  have hsum' : 2 * Nat.card E = 3 * Nat.card F := by simpa [Nat.mul_comm] using hsum
  have hV : Nat.card (X.SeamUntouched Q) + Nat.card (X.SeamTouched Q) = Nat.card V := by
    have H := Fintype.card_subtype_compl (fun v : V => ∃ e ∈ Q, ∃ b : Bool, X.endpoint e b = v)
    have hle : Nat.card (X.SeamTouched Q) ≤ Nat.card V := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    simp only [← Nat.card_eq_fintype_card] at H
    change Nat.card (X.SeamUntouched Q) = Nat.card V - Nat.card (X.SeamTouched Q) at H
    omega
  unfold normalizedChi chi
  simp only [← Nat.card_eq_fintype_card]
  push_cast at hr
  have hsumI : (2 : ℤ)*Nat.card E = 3*Nat.card F := by exact_mod_cast hsum'
  clear hsum hsum'
  change (Nat.card Z.NormalVertex : ℤ) - Nat.card (X.SeamSplitEdge Q) + Nat.card F =
      (Nat.card V : ℤ) - Nat.card E + Nat.card F + Nat.card Q - Nat.card (X.SeamTouched Q)
  rw [hE]
  omega

end TriComplex
end RandomThresholds
