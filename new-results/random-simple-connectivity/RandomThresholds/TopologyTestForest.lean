import RandomThresholds.TopologyDigonTests

/-! Genuine spanning test forests for arbitrary finite multigraphs. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E]

/-- A graph edge-incidence column span is exactly the boundary-map image. -/
theorem boundary1_range_span :
    (X.boundary1 (K:=ZMod 2)).range = Submodule.span (ZMod 2) (Set.range (X.edgeBoundary (K:=ZMod 2))) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change ∑ e, x e • X.edgeBoundary e ∈ _
    apply Submodule.sum_mem
    intro e _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact ⟨Pi.single e 1,X.boundary1_single e⟩

/-- Membership of a vertex difference in the actual range is precisely
component equivalence, not merely a necessary condition. -/
theorem graphClass_eq_of_vertexDifference_range (a b : V)
    (h : Pi.single b (1 : ZMod 2) - Pi.single a 1 ∈ (X.boundary1 (K:=ZMod 2)).range) :
    X.graphClass a = X.graphClass b := by
  classical
  by_contra hn
  obtain ⟨x,hx⟩ := h
  let S : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun y => ∑ v ∈ Finset.univ.filter (fun v => X.graphClass v = X.graphClass b), y v
    map_add' := by intro x y; exact Finset.sum_add_distrib
    map_smul' := by intro c x; simp [Finset.mul_sum,smul_eq_mul] }
  have hzero (e : E) : S (X.edgeBoundary (K:=ZMod 2) e) = 0 := by
    change (∑ v ∈ Finset.univ.filter (fun v => X.graphClass v = X.graphClass b),
      (X.edgeBoundary (K:=ZMod 2) e) v) = 0
    simp only [edgeBoundary,Pi.sub_apply,Finset.sum_sub_distrib,Pi.single_apply,
        Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and,X.graphClass_edge e,sub_self]
  have H : S (X.boundary1 (K:=ZMod 2) x) = 0 := by
    change S (∑ e, x e • X.edgeBoundary e) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [map_smul,hzero,smul_zero]
  rw [hx,map_sub] at H
  have hb : S (Pi.single b 1) = 1 := by
    change (∑ v ∈ Finset.univ.filter (fun v => X.graphClass v = X.graphClass b), Pi.single b (1:ZMod 2) v) = 1
    simp [Pi.single_apply,Finset.sum_ite_eq']
  have ha : S (Pi.single a 1) = 0 := by
    change (∑ v ∈ Finset.univ.filter (fun v => X.graphClass v = X.graphClass b), Pi.single a (1:ZMod 2) v) = 0
    simp [Pi.single_apply,Finset.sum_ite_eq',hn]
  rw [hb,ha,sub_zero] at H
  exact one_ne_zero H

/-- Select genuine graph edge identities while keeping all vertices. -/
def graphSelect {κ : Type} (a : κ → E) : TriComplex V κ PEmpty.{1} where
  endpoint k s := X.endpoint (a k) s
  endpoint_ne k := X.endpoint_ne (a k)
  boundary f := PEmpty.elim f
  cyclic f := PEmpty.elim f
  edge_inj f := PEmpty.elim f
  corner_inj f := PEmpty.elim f

theorem graphSelect_range_same {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → E)
    (hs : Submodule.span (ZMod 2) (Set.range (X.edgeBoundary (K:=ZMod 2) ∘ a)) =
      Submodule.span (ZMod 2) (Set.range (X.edgeBoundary (K:=ZMod 2)))) :
    ((X.graphSelect a).boundary1 (K:=ZMod 2)).range = (X.boundary1 (K:=ZMod 2)).range := by
  rw [(X.graphSelect a).boundary1_range_span,X.boundary1_range_span]
  exact hs

theorem graphSelect_same_components {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → E)
    (hs : ((X.graphSelect a).boundary1 (K:=ZMod 2)).range = (X.boundary1 (K:=ZMod 2)).range)
    (v w : V) : (X.graphSelect a).graphSetoid.r v w ↔ X.graphSetoid.r v w := by
  constructor
  · intro h
    induction h with
    | rel v w h =>
      obtain ⟨k,hv,hw⟩ := h
      exact .rel _ _ ⟨a k,hv,hw⟩
    | refl v => exact .refl v
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel v w h =>
      obtain ⟨e,hv,hw⟩ := h
      have H : X.edgeBoundary (K:=ZMod 2) e ∈
        ((X.graphSelect a).boundary1 (K:=ZMod 2)).range := by
        rw [hs]
        exact ⟨Pi.single e 1,X.boundary1_single e⟩
      have H' : Pi.single w (1:ZMod 2) - Pi.single v 1 ∈
        ((X.graphSelect a).boundary1 (K:=ZMod 2)).range := by
        simpa [edgeBoundary,hv,hw] using H
      exact Quotient.exact ((X.graphSelect a).graphClass_eq_of_vertexDifference_range v w H')
    | refl v => exact .refl v
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Actual distinct selected-edge spanning forest: the certificate
preserves the exact component equivalence on original vertices and has
the exact edge count v-c. No arbitrary parallel edge identification. -/
theorem exists_graph_spanning_test_forest :
    ∃ (κ : Type) (a : κ → E), Function.Injective a ∧
      (∀ v w, (X.graphSelect a).graphSetoid.r v w ↔ X.graphSetoid.r v w) ∧
      Nat.card κ + Nat.card X.GraphClass = Nat.card V := by
  classical
  obtain ⟨κ,a,ha,hsp,hind⟩ := exists_linearIndependent' (ZMod 2) (X.edgeBoundary (K:=ZMod 2))
  let : Fintype κ := Fintype.ofInjective a ha
  let Y := X.graphSelect a
  let : Fintype X.GraphClass := Fintype.ofSurjective (Quotient.mk X.graphSetoid) Quotient.mk_surjective
  let : Fintype Y.GraphClass := Fintype.ofSurjective (Quotient.mk Y.graphSetoid) Quotient.mk_surjective
  have hs := X.graphSelect_range_same a hsp
  have he := X.graphSelect_same_components a hs
  have hk : (Y.boundary1 (K:=ZMod 2)).ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro u v h
    funext k
    exact (Fintype.linearIndependent_iffₛ.mp hind u v h) k
  have hr := Y.graphRank_eq_kernel
  rw [hk,finrank_bot] at hr
  let eqc : Y.GraphClass ≃ X.GraphClass := {
    toFun := Quotient.map id (fun v w h => (he v w).mp h)
    invFun := Quotient.map id (fun v w h => (he v w).mpr h)
    left_inv := fun c => Quotient.inductionOn c (fun _ => rfl)
    right_inv := fun c => Quotient.inductionOn c (fun _ => rfl) }
  have hcard := Fintype.card_congr eqc
  refine ⟨κ,a,ha,he,?_⟩
  unfold graphRank at hr
  simp only [← Nat.card_eq_fintype_card] at hr hcard
  omega

section Digon
variable {C : Type} (cls : V → C) [LinearOrder C] [DecidableEq F]

/-- Finite independent original digon tests presenting exactly the
full faithful crossing-edge quotient, with an exact count. -/
theorem exists_faithful_digon_test_forest :
    ∃ (κ : Type) (a : κ → X.DigonTest cls), Function.Injective a ∧
      (∀ v w, ((X.digonTestGraph cls).graphSelect a).graphSetoid.r v w ↔ (X.digonSetoid cls).r v w) ∧
      Nat.card κ + Nat.card (X.FoldedEdge cls) = Nat.card (X.CrossEdge cls) := by
  classical
  let G := X.digonTestGraph cls
  let : Fintype (X.CrossEdge cls) := Fintype.ofFinite _
  let : Fintype (X.DigonTest cls) := Fintype.ofFinite _
  obtain ⟨κ,a,ha,he,hcard⟩ := G.exists_graph_spanning_test_forest
  exact ⟨κ,a,ha,fun v w => (he v w).trans (X.digonTestGraph_equiv_iff cls v w),
    by rw [← Nat.card_congr (X.digonTestGraphClassEquiv cls)]; exact hcard⟩

/-- The genuine original trigon tests and selected digon tests map
injectively into original triangle labels, so the Bernoulli test count
is exactly their sum. -/
theorem distinct_original_trigon_digon_tests {κ τ : Type}
    (a : κ → X.DigonTest cls) (b : τ → X.Trigon cls)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (Sum.elim (fun i => (a i).1) (fun j => (b j).1)) := by
  intro u v h
  rcases u with i|j <;> rcases v with k|l
  · exact congrArg Sum.inl (ha (Subtype.ext h))
  · exfalso
    have hw := X.digonTest_witness cls (a i)
    have hn := X.digonWitness_not_trigon cls hw
    change (a i).1 = (b l).1 at h
    rw [h] at hn
    exact hn (b l).2
  · exfalso
    have hw := X.digonTest_witness cls (a k)
    have hn := X.digonWitness_not_trigon cls hw
    change (b j).1 = (a k).1 at h
    rw [← h] at hn
    exact hn (b j).2
  · exact congrArg Sum.inr (hb (Subtype.ext h))

/-- Actual finite set of distinct original triangle tests from selected
trigons and digons. The count is exactly f+h, not a product over
repeated quotient face or edge occurrences. -/
noncomputable def originalTrigonDigonTests {κ τ : Type} [Fintype κ] [Fintype τ]
    (a : κ → X.DigonTest cls) (b : τ → X.Trigon cls) : Finset F :=
  Finset.univ.image (Sum.elim (fun i => (a i).1) (fun j => (b j).1))

theorem originalTrigonDigonTests_card {κ τ : Type} [Fintype κ] [Fintype τ]
    (a : κ → X.DigonTest cls) (b : τ → X.Trigon cls)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (X.originalTrigonDigonTests cls a b).card = Fintype.card κ + Fintype.card τ := by
  classical
  unfold originalTrigonDigonTests
  rw [Finset.card_image_of_injective _ (X.distinct_original_trigon_digon_tests cls a b ha hb)]
  simp

/-- The actual finite subgraph of tests used by a support. Every
chosen original digon's crossing edge identities are retained. -/
noncomputable def relevantDigonTestGraph (A : Set (X.CrossEdge cls))
    (D : Set (X.DigonTest cls))
    (hA : ∀ f ∈ D, X.digonTestFirst cls f ∈ A ∧ X.digonTestSecond cls f ∈ A) :
    TriComplex A D PEmpty.{1} where
  endpoint f s := if s then ⟨X.digonTestSecond cls f.1,(hA f.1 f.2).2⟩
    else ⟨X.digonTestFirst cls f.1,(hA f.1 f.2).1⟩
  endpoint_ne f h := X.digonWitness_ne cls (X.digonTest_witness cls f.1) (congrArg Subtype.val h)
  boundary f := PEmpty.elim f
  cyclic f := PEmpty.elim f
  edge_inj f := PEmpty.elim f
  corner_inj f := PEmpty.elim f

/-- A witness-restricted graph preserving actual folded classes
can be replaced by a distinct original-test forest. The number of
selected tests is the number of extra original crossing roles.
The premise is *actual* witness connectivity, not an arbitrary
identification of parallel edges. -/
theorem relevant_digon_test_forest (A : Set (X.CrossEdge cls))
    (D : Set (X.DigonTest cls))
    (hA : ∀ f ∈ D, X.digonTestFirst cls f ∈ A ∧ X.digonTestSecond cls f ∈ A)
    (hfaithful : ∀ v w : A, (X.relevantDigonTestGraph cls A D hA).graphSetoid.r v w ↔
      X.foldEdge cls v.1 = X.foldEdge cls w.1) :
    ∃ (κ : Type) (a : κ → D), Function.Injective a ∧
      (∀ v w : A, ((X.relevantDigonTestGraph cls A D hA).graphSelect a).graphSetoid.r v w ↔
        X.foldEdge cls v.1 = X.foldEdge cls w.1) ∧
      Nat.card κ + Nat.card (Set.range (fun v : A => X.foldEdge cls v.1)) = Nat.card A := by
  classical
  let G := X.relevantDigonTestGraph cls A D hA
  let : Fintype A := Fintype.ofFinite _
  let : Fintype D := Fintype.ofFinite _
  let R := Set.range (fun v : A => X.foldEdge cls v.1)
  obtain ⟨κ,a,ha,he,hcount⟩ := G.exists_graph_spanning_test_forest
  let m : G.GraphClass → R := Quotient.lift
    (fun v : A => ⟨X.foldEdge cls v.1,⟨v,rfl⟩⟩)
    (fun v w h => Subtype.ext ((hfaithful v w).mp h))
  have hm : Function.Bijective m := by
    constructor
    · intro v w h
      revert h
      refine Quotient.inductionOn₂ v w ?_
      intro v w h
      exact Quotient.sound ((hfaithful v w).mpr (congrArg Subtype.val h))
    · rintro ⟨r,v,rfl⟩
      exact ⟨Quotient.mk _ v,rfl⟩
  let eqr := Equiv.ofBijective m hm
  exact ⟨κ,a,ha,fun v w => (he v w).trans (hfaithful v w),
    by rw [← Nat.card_congr eqr]; exact hcount⟩

/-- Actual crossing roles above selected quotient-edge identities. -/
def rolesAbove (S : Set (X.FoldedEdge cls)) : Set (X.CrossEdge cls) :=
  {a | X.foldEdge cls a ∈ S}

def testsAbove (S : Set (X.FoldedEdge cls)) : Set (X.DigonTest cls) :=
  {f | X.foldEdge cls (X.digonTestFirst cls f) ∈ S}

theorem test_fold_same (f : X.DigonTest cls) :
    X.foldEdge cls (X.digonTestFirst cls f) = X.foldEdge cls (X.digonTestSecond cls f) :=
  Quotient.sound (.rel _ _ ((X.digonAdj_iff_original_test cls _ _).mpr ⟨f.1,X.digonTest_witness cls f⟩))

theorem testsAbove_endpoints (S : Set (X.FoldedEdge cls)) :
    ∀ f ∈ X.testsAbove cls S, X.digonTestFirst cls f ∈ X.rolesAbove cls S ∧
      X.digonTestSecond cls f ∈ X.rolesAbove cls S := by
  intro f hf
  refine ⟨hf,?_⟩
  change X.foldEdge cls (X.digonTestSecond cls f) ∈ S
  rw [← X.test_fold_same cls f]
  exact hf

/-- The restriction to any chosen family of quotient-edge classes
retains the genuine digon equivalence: no path can leave its class,
so all its original test witnesses remain available. -/
theorem testsAbove_faithful (S : Set (X.FoldedEdge cls)) (a b : X.rolesAbove cls S) :
    (X.relevantDigonTestGraph cls (X.rolesAbove cls S) (X.testsAbove cls S)
      (X.testsAbove_endpoints cls S)).graphSetoid.r a b ↔
      X.foldEdge cls a.1 = X.foldEdge cls b.1 := by
  classical
  let A := X.rolesAbove cls S
  let D := X.testsAbove cls S
  let G := X.relevantDigonTestGraph cls A D (X.testsAbove_endpoints cls S)
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨f,ha,hb⟩ := h
      have ha' : X.digonTestFirst cls f.1 = a.1 := congrArg Subtype.val ha
      have hb' : X.digonTestSecond cls f.1 = b.1 := congrArg Subtype.val hb
      rw [← ha',← hb']
      exact X.test_fold_same cls f.1
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hab
    have h : (X.digonSetoid cls).r a.1 b.1 := Quotient.exact hab
    have H (u v : X.CrossEdge cls) (h : (X.digonSetoid cls).r u v) :
        ∀ (hu : u ∈ A) (hv : v ∈ A), G.graphSetoid.r ⟨u,hu⟩ ⟨v,hv⟩ := by
      induction h with
      | rel u v h =>
        intro hu hv
        obtain ⟨f,hf⟩ := (X.digonAdj_iff_original_test cls u v).mp h
        let t : X.DigonTest cls := ⟨f,u,v,hf⟩
        have hw := X.digonTest_witness cls t
        rcases X.digonWitness_unique_pair cls hf hw with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · have ht : t ∈ D := by change X.foldEdge cls (X.digonTestFirst cls t) ∈ S; rw [h1]; exact hu
          exact .rel _ _ ⟨⟨t,ht⟩,Subtype.ext h1,Subtype.ext h2⟩
        · have ht : t ∈ D := by change X.foldEdge cls (X.digonTestFirst cls t) ∈ S; rw [h1]; exact hv
          exact .symm _ _ (.rel _ _ ⟨⟨t,ht⟩,Subtype.ext h1,Subtype.ext h2⟩)
      | refl u => intro hu hv; exact .refl _
      | symm _ _ _ ih => intro hu hv; exact .symm _ _ (ih hv hu)
      | trans u v w h1 h2 ih₁ ih₂ =>
        intro hu hw
        have hv : v ∈ A := by
          change X.foldEdge cls v ∈ S
          rw [← (show X.foldEdge cls u = X.foldEdge cls v from Quotient.sound h1)]
          exact hu
        exact .trans _ _ _ (ih₁ hu hv) (ih₂ hv hw)
    exact H a.1 b.1 h a.2 b.2

/-- All quotient edge classes in a chosen support possess a distinct
original digon-test forest with exact count measured on their actual
original crossing roles. The original tests can be localized further
by witness-restricted subgraphs via relevant_digon_test_forest. -/
theorem selected_folded_class_test_forest (S : Set (X.FoldedEdge cls)) :
    ∃ (κ : Type) (a : κ → X.testsAbove cls S), Function.Injective a ∧
      (∀ v w : X.rolesAbove cls S, ((X.relevantDigonTestGraph cls (X.rolesAbove cls S)
        (X.testsAbove cls S) (X.testsAbove_endpoints cls S)).graphSelect a).graphSetoid.r v w ↔
        X.foldEdge cls v.1 = X.foldEdge cls w.1) ∧
      Nat.card κ + Nat.card S = Nat.card (X.rolesAbove cls S) := by
  classical
  obtain ⟨κ,a,ha,he,hcount⟩ := X.relevant_digon_test_forest cls _ _ _
    (X.testsAbove_faithful cls S)
  have H : Set.range (fun v : X.rolesAbove cls S => X.foldEdge cls v.1) = S := by
    ext q
    constructor
    · rintro ⟨v,rfl⟩
      exact v.2
    · intro hq
      obtain ⟨v,hv⟩ := Quotient.exists_rep q
      have hv' : X.foldEdge cls v = q := hv
      exact ⟨⟨v,by change X.foldEdge cls v ∈ S; rw [hv']; exact hq⟩,hv'⟩
  rw [H] at hcount
  exact ⟨κ,a,ha,he,hcount⟩

end Digon
end TriComplex
end RandomThresholds
