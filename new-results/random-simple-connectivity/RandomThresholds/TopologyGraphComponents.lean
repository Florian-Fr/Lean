import RandomThresholds.TopologyPartialCap

/-! Actual graph components, including isolated vertices and parallel edges.
The mod-two cycle rank equals the ordinary graph excess e-v+c. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type*} (X : TriComplex V E F)

def graphAdj (v w : V) : Prop := ∃ e : E, X.endpoint e false = v ∧ X.endpoint e true = w

def graphSetoid : Setoid V where
  r := Relation.EqvGen X.graphAdj
  iseqv := ⟨Relation.EqvGen.refl,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

abbrev GraphClass := Quotient X.graphSetoid

def graphClass (v : V) : X.GraphClass := Quotient.mk _ v

theorem graphClass_edge (e : E) :
    X.graphClass (X.endpoint e false) = X.graphClass (X.endpoint e true) :=
  Quotient.sound (.rel _ _ ⟨e,rfl,rfl⟩)

theorem walk_graphClass {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.graphClass a = X.graphClass b := by
  induction h with
  | nil => rfl
  | cons d h ih =>
    rcases d with ⟨e,s⟩
    cases s
    · exact (X.graphClass_edge e).trans ih
    · exact (X.graphClass_edge e).symm.trans ih

abbrev GraphVertex (c : X.GraphClass) := {v : V // X.graphClass v = c}
abbrev GraphEdge (c : X.GraphClass) := {e : E // X.graphClass (X.endpoint e false) = c}

def graphComponent (c : X.GraphClass) : TriComplex (X.GraphVertex c) (X.GraphEdge c) PEmpty.{1} where
  endpoint e b := ⟨X.endpoint e.1 b,by cases b; exact e.2; exact (X.graphClass_edge e.1).symm.trans e.2⟩
  endpoint_ne e h := X.endpoint_ne e.1 (congrArg Subtype.val h)
  boundary f := f.elim
  cyclic f := f.elim
  edge_inj f := f.elim
  corner_inj f := f.elim

theorem topologyGraphComponent_connected (c : X.GraphClass) : (X.graphComponent c).GraphConnected := by
  have H (a b : V) (r : Relation.EqvGen X.graphAdj a b) (ha : X.graphClass a = c) :
      ∃ hb : X.graphClass b = c, ∃ w, (X.graphComponent c).Walk ⟨a,ha⟩ ⟨b,hb⟩ w := by
    induction r with
    | rel a b h =>
      obtain ⟨e,rfl,rfl⟩ := h
      exact ⟨(X.graphClass_edge e).symm.trans ha,_,Walk.single (X:=X.graphComponent c) (⟨e,ha⟩,false)⟩
    | refl => exact ⟨ha,[],.nil _⟩
    | symm a b h ih =>
      have hh : X.graphClass a = c := (Quotient.sound h : X.graphClass a = X.graphClass b).trans ha
      obtain ⟨_,w,hw⟩ := ih hh
      exact ⟨hh,_,Walk.reverse _ hw⟩
    | trans a b z h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hb,u,hu⟩ := ih₁ ha
      obtain ⟨hz,v,hv⟩ := ih₂ hb
      exact ⟨hz,_,hu.append hv⟩
  intro a b
  exact (H a.1 b.1 (Quotient.exact (a.2.trans b.2.symm)) a.2).2

theorem walk_component {a b : V} {w : List (Dart E)} (h : X.Walk a b w)
    (c : X.GraphClass) (ha : X.graphClass a = c) :
    ∃ p : List (Dart (X.GraphEdge c)),
      (X.graphComponent c).Walk ⟨a,ha⟩ ⟨b,(X.walk_graphClass h).symm.trans ha⟩ p ∧
      p.map (fun d => (d.1.1,d.2)) = w := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons d h ih =>
    have hm : X.graphClass (X.finish d) = c := by
      rcases d with ⟨e,s⟩
      cases s
      · exact (X.graphClass_edge e).symm.trans ha
      · exact (X.graphClass_edge e).trans ha
    obtain ⟨p,hp,he⟩ := ih hm
    have hstart : X.graphClass (X.endpoint d.1 false) = c := by
      rcases d with ⟨e,s⟩
      cases s
      · exact ha
      · exact (X.graphClass_edge e).trans ha
    let de : Dart (X.GraphEdge c) := (⟨d.1,hstart⟩,d.2)
    refine ⟨de::p,?_,by simp [de,he]⟩
    rcases d with ⟨e,s⟩
    cases s <;> exact .cons de hp

section Rank
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

local instance : Finite X.GraphClass :=
  Finite.of_surjective (Quotient.mk X.graphSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype X.GraphClass := Fintype.ofFinite _
noncomputable local instance (c : X.GraphClass) : Fintype (X.GraphVertex c) := Fintype.ofFinite _
noncomputable local instance (c : X.GraphClass) : Fintype (X.GraphEdge c) := Fintype.ofFinite _

noncomputable def graphRank : ℤ :=
  (Fintype.card E : ℤ) - Fintype.card V + Fintype.card X.GraphClass

theorem graphRank_nonnegative : 0 ≤ X.graphRank := by
  classical
  have hb (c : X.GraphClass) : Nonempty (X.GraphVertex c) := by
    obtain ⟨v,hv⟩ := Quotient.exists_rep c
    exact ⟨⟨v,hv⟩⟩
  have he (c : X.GraphClass) : Fintype.card (X.GraphVertex c) ≤ Fintype.card (X.GraphEdge c) + 1 := by
    have := hb c
    have h := (X.graphComponent c).boundary1_rank_lower (K:=ZMod 2) (X.topologyGraphComponent_connected c)
    have H := LinearMap.finrank_range_add_finrank_ker ((X.graphComponent c).boundary1 (K:=ZMod 2))
    rw [Module.finrank_fintype_fun_eq_card] at H
    omega
  have H := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => he c)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at H
  rw [card_fibers X.graphClass,card_fibers (fun e => X.graphClass (X.endpoint e false))] at H
  simp only [graphRank]
  have H' : Fintype.card V ≤ Fintype.card E + Fintype.card X.GraphClass := H
  omega

/-- A zero-excess graph has all actual component Euler characteristics
equal to one. -/
theorem graphRank_zero_component_chi (hz : X.graphRank = 0) (c : X.GraphClass) :
    (X.graphComponent c).chi = 1 := by
  classical
  have hb (c : X.GraphClass) : Nonempty (X.GraphVertex c) := by
    obtain ⟨v,hv⟩ := Quotient.exists_rep c
    exact ⟨⟨v,hv⟩⟩
  have he (c : X.GraphClass) : Fintype.card (X.GraphVertex c) ≤ Fintype.card (X.GraphEdge c) + 1 := by
    have := hb c
    have h := (X.graphComponent c).boundary1_rank_lower (K:=ZMod 2) (X.topologyGraphComponent_connected c)
    have H := LinearMap.finrank_range_add_finrank_ker ((X.graphComponent c).boundary1 (K:=ZMod 2))
    rw [Module.finrank_fintype_fun_eq_card] at H
    omega
  have hsum : ∑ d : X.GraphClass, ((Fintype.card (X.GraphEdge d) : ℤ) + 1 - Fintype.card (X.GraphVertex d)) = 0 := by
    simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Nat.cast_sum,card_fibers,graphRank] at hz ⊢
    omega
  have hn (d : X.GraphClass) : 0 ≤ (Fintype.card (X.GraphEdge d) : ℤ) + 1 - Fintype.card (X.GraphVertex d) := by have := he d; omega
  have hle := Finset.single_le_sum (fun d _ => hn d) (Finset.mem_univ c)
  rw [hsum] at hle
  have hge := hn c
  simp only [chi,Fintype.card_pempty,Nat.cast_zero,add_zero]
  omega

/-- Exact disconnected graph rank via independent vertex differences
and the surjective component-sum augmentation. -/
theorem graphRank_eq_kernel [Fintype F] : X.graphRank =
    (Module.finrank (ZMod 2) (X.boundary1 (K:=ZMod 2)).ker : ℤ) := by
  classical
  let K := ZMod 2
  let rep (c : X.GraphClass) : V := Classical.choose (Quotient.exists_rep c)
  have hrep (c : X.GraphClass) : X.graphClass (rep c) = c :=
    Classical.choose_spec (Quotient.exists_rep c)
  let U := {v : V // v ≠ rep (X.graphClass v)}
  let R := {v : V // v = rep (X.graphClass v)}
  have hR : Fintype.card R = Fintype.card X.GraphClass := by
    let φ : R ≃ X.GraphClass := {
      toFun := fun v => X.graphClass v.1
      invFun := fun c => ⟨rep c,by rw [hrep]⟩
      left_inv := fun v => Subtype.ext v.2.symm
      right_inv := hrep }
    exact Fintype.card_congr φ
  have hU : Fintype.card U = Fintype.card V - Fintype.card X.GraphClass := by
    have h := Fintype.card_subtype_compl (fun v : V => v = rep (X.graphClass v))
    change Fintype.card U = Fintype.card V - Fintype.card R at h
    rwa [hR] at h
  have hle : Fintype.card X.GraphClass ≤ Fintype.card V :=
    Fintype.card_le_of_injective rep (fun c d h => (hrep c).symm.trans ((congrArg X.graphClass h).trans (hrep d)))
  let B := (X.boundary1 (K:=K)).range
  let basis (v : U) : B := ⟨Pi.single v.1 1 - Pi.single (rep (X.graphClass v.1)) 1,by
    let c := X.graphClass v.1
    obtain ⟨p,hp⟩ := X.topologyGraphComponent_connected c ⟨rep c,hrep c⟩ ⟨v.1,rfl⟩
    -- Forget the component tags on the graph walk.
    have hwalk {a b : X.GraphVertex c} {w : List (Dart (X.GraphEdge c))}
        (h : (X.graphComponent c).Walk a b w) :
        X.Walk a.1 b.1 (w.map fun d => (d.1.1,d.2)) := by
      induction h with
      | nil => exact .nil _
      | cons d h ih => exact .cons (d.1.1,d.2) ih
    exact X.boundary_range_path (hwalk hp)⟩
  have hinj : Function.Injective (fun x : U → K => ∑ v : U, x v • basis v) := by
    intro x y h
    funext v
    have hv (z : U) : v.1 ≠ rep (X.graphClass z.1) := by
      intro H
      apply v.2
      rw [H,hrep]
    have H := congrArg (fun z : B => z.1 v.1) h
    simpa [basis,Pi.single_apply,hv,Finset.sum_ite_eq,Finset.sum_ite_eq',← Subtype.ext_iff,eq_comm] using H
  let M : (U → K) →ₗ[K] B := {
    toFun := fun x => ∑ v : U, x v • basis v
    map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [smul_smul,Finset.smul_sum] }
  have hlow := LinearMap.finrank_le_finrank_of_injective (f:=M) hinj
  rw [Module.finrank_fintype_fun_eq_card,hU] at hlow
  let S : (V → K) →ₗ[K] (X.GraphClass → K) := {
    toFun := fun x c => ∑ v ∈ Finset.univ.filter (fun v => X.graphClass v = c), x v
    map_add' := by intro x y; funext c; exact Finset.sum_add_distrib
    map_smul' := by intro a x; funext c; simp [Finset.mul_sum,smul_eq_mul] }
  have hs : Function.Surjective S := by
    intro x
    refine ⟨fun v => if v = rep (X.graphClass v) then x (X.graphClass v) else 0,?_⟩
    funext c
    change ∑ v ∈ Finset.univ.filter (fun v => X.graphClass v = c),
      (if v = rep (X.graphClass v) then x (X.graphClass v) else 0) = x c
    rw [Finset.sum_eq_single (rep c)]
    · simp [hrep]
    · intro v hv hne
      have hv' := (Finset.mem_filter.mp hv).2
      simp [hv',hne]
    · simp [hrep]
  have hb : B ≤ S.ker := by
    rintro x ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    change S (∑ e, y e • X.edgeBoundary e) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [map_smul]
    have H : S (X.edgeBoundary (K:=K) e) = 0 := by
      funext c
      change (∑ v ∈ Finset.univ.filter (fun v => X.graphClass v = c),
        (X.edgeBoundary (K:=K) e) v) = 0
      simp only [edgeBoundary,Pi.sub_apply,Finset.sum_sub_distrib,Pi.single_apply,
        Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and,X.graphClass_edge e,sub_self]
    rw [H,smul_zero]
  have hS := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hS
  have hupper := Submodule.finrank_mono hb
  have hD := LinearMap.finrank_range_add_finrank_ker (X.boundary1 (K:=K))
  rw [Module.finrank_fintype_fun_eq_card] at hD
  change Fintype.card V - Fintype.card X.GraphClass ≤ Module.finrank K B at hlow
  change (Fintype.card X.GraphClass) + Module.finrank K S.ker = Fintype.card V at hS
  change Module.finrank K B + _ = Fintype.card E at hD
  change Module.finrank K B ≤ _ at hupper
  change (Fintype.card E : ℤ) - Fintype.card V + Fintype.card X.GraphClass =
    (Module.finrank K (X.boundary1 (K:=K)).ker : ℤ)
  omega

/-- The actual graph-component path map into an arbitrary triangular target. -/
def componentWordMap {W D H : Type*} (Y : TriComplex W D H) (vm : V → W)
    (g : X.VertexWordMorphism Y vm) (c : X.GraphClass) :
    (X.graphComponent c).VertexWordMorphism Y (vm ∘ Subtype.val) where
  dart := fun d => g.dart (d.1.1,d.2)
  spur := by
    rintro ⟨e,b⟩
    cases b
    · exact g.spur (e.1,false)
    · exact g.spur (e.1,true)
  triangle := fun f => f.elim

theorem componentWordMap_eval {W D H : Type*} (Y : TriComplex W D H) (vm : V → W)
    (g : X.VertexWordMorphism Y vm) (c : X.GraphClass)
    {a b : X.GraphVertex c} {w : List (Dart (X.GraphEdge c))}
    (h : (X.graphComponent c).Walk a b w) :
    (X.graphComponent c).evalMappedWord Y (vm ∘ Subtype.val)
      (X.componentWordMap Y vm g c).dart w h =
      X.evalMappedWord Y vm g.dart (w.map (fun d => (d.1.1,d.2)))
        (show X.Walk a.1 b.1 (w.map (fun d => (d.1.1,d.2))) from by
          induction h with
          | nil => exact .nil _
          | cons d _h ih => exact .cons (d.1.1,d.2) ih) := by
  induction h with
  | nil => rfl
  | cons d h ih =>
    exact congrArg (fun p => (g.dart (d.1.1,d.2)).comp p) ih

/-- Zero graph excess implies every actual edge loop maps trivially,
in particular after any choice of triangular target relators. -/
theorem graphRank_zero_all_loops {W D H : Type*} (Y : TriComplex W D H) (vm : V → W)
    (g : X.VertexWordMorphism Y vm) (hz : X.graphRank = 0)
    {a : V} {w : List (Dart E)} (h : X.Walk a a w) :
    X.evalMappedWord Y vm g.dart w h = WordClass.id (vm a) := by
  let c := X.graphClass a
  let v : X.GraphVertex c := ⟨a,rfl⟩
  let Z := X.graphComponent c
  obtain ⟨p,hp,hproj⟩ := X.walk_component h c rfl
  have hs := Z.graph_chi_one_trivial (X.topologyGraphComponent_connected c)
    (X.graphRank_zero_component_chi hz c) v
  have heq : WordClass.mk hp = WordClass.id (X:=Z) v :=
    (Z.loopWordEquiv v).symm.injective (hs.elim _ _)
  have Hmap := congrArg ((X.componentWordMap Y vm g c).mapClass (a:=v) (b:=v)) heq
  rw [VertexWordMorphism.mapClass_mk,VertexWordMorphism.mapClass_id] at Hmap
  have HH := X.componentWordMap_eval Y vm g c hp
  have H' := HH.symm.trans Hmap
  exact (show ∀ p (hp : X.Walk a a p), p = w →
    X.evalMappedWord Y vm g.dart p hp = X.evalMappedWord Y vm g.dart w h from
      fun p hp eq => by subst p; rfl) _ _ hproj ▸ H'

end Rank
end TriComplex
end RandomThresholds
