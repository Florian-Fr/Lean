import RandomThresholds.TopologySelectiveDensity

/-! Genuine minimum mod-two fillings and their actual triangular supports. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _

theorem support_faceChain_mod2 (P : Set F) (f : P) (e : X.SupportEdge P) :
    (X.supportComplex P).faceChain (K:=ZMod 2) f e = X.faceChain (K:=ZMod 2) f.1 e.1 := by
  classical
  rw [faceChain,faceChain,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases h : X.boundary f.1 i with ⟨k,b⟩
  cases b <;> simp [supportComplex,dartChain,Pi.single_apply,h,Subtype.ext_iff]

open Classical in
/-- Extend face coefficients by zero outside the actual support. -/
noncomputable def extendMod2Support (P : Set F) (x : P → ZMod 2) (f : F) : ZMod 2 :=
  if h : f ∈ P then x ⟨f,h⟩ else 0

theorem boundary2_extendMod2Support (P : Set F) (x : P → ZMod 2) (e : X.SupportEdge P) :
    X.boundary2 (K:=ZMod 2) (extendMod2Support P x) e.1 = (X.supportComplex P).boundary2 (K:=ZMod 2) x e := by
  classical
  change (∑ f : F, extendMod2Support P x f • X.faceChain f) e.1 = (∑ f : P, x f • (X.supportComplex P).faceChain f) e
  rw [Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,X.support_faceChain_mod2]
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f : F => f ∈ P), extendMod2Support P x f * X.faceChain (K:=ZMod 2) f e.1 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hn
      have hf' : f ∉ P := fun H => hn (Finset.mem_filter.mpr ⟨hf,H⟩)
      simp [extendMod2Support,hf']
    _ = _ := by
      symm
      apply Finset.sum_bij (fun f _ => f.1)
      · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b,(Finset.mem_filter.mp hb).2⟩,Finset.mem_univ _,rfl⟩
      · intro f _
        simp [extendMod2Support,f.2]

theorem boundary2_extendMod2Support_outside (P : Set F) (x : P → ZMod 2) (e : E)
    (he : ¬ ∃ f ∈ P, X.incident e f) :
    X.boundary2 (K:=ZMod 2) (extendMod2Support P x) e = 0 := by
  classical
  change (∑ f : F, extendMod2Support P x f • X.faceChain f) e = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro f _
  by_cases h : f ∈ P
  · have hi : ¬ X.incident e f := fun hi => he ⟨f,h,hi⟩
    simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff f e).mpr hi,smul_zero]
  · simp [extendMod2Support,h]

theorem extendMod2Support_cycle (P : Set F) (x : ((X.supportComplex P).boundary2 (K:=ZMod 2)).ker) :
    X.boundary2 (K:=ZMod 2) (extendMod2Support P x.1) = 0 := by
  classical
  funext e
  by_cases h : ∃ f ∈ P, X.incident e f
  · exact (X.boundary2_extendMod2Support P x.1 ⟨e,h⟩).trans (congrFun (LinearMap.mem_ker.mp x.2) ⟨e,h⟩)
  · exact X.boundary2_extendMod2Support_outside P x.1 e h


/-- An exact minimum mod-two filling in a genuine triangular complex. -/
def IsMinimumMod2Fill (z : E → ZMod 2) (x : F → ZMod 2) : Prop :=
  X.boundary2 x = z ∧ ∀ y : F → ZMod 2, X.boundary2 y = z →
    (Finset.univ.filter (fun f => x f ≠ 0)).card ≤
    (Finset.univ.filter (fun f => y f ≠ 0)).card

theorem exists_minimum_mod2_fill (z : E → ZMod 2) (h : z ∈ (X.boundary2 (K:=ZMod 2)).range) :
    ∃ x, X.IsMinimumMod2Fill z x := by
  classical
  obtain ⟨w,hw⟩ := h
  let P (n : ℕ) : Prop := ∃ x : F → ZMod 2, X.boundary2 x = z ∧
    (Finset.univ.filter (fun f => x f ≠ 0)).card = n
  have hn : ∃ n, P n := ⟨_,w,hw,rfl⟩
  obtain ⟨x,hx,hcard⟩ := Nat.find_spec hn
  refine ⟨x,hx,?_⟩
  intro y hy
  rw [hcard]
  exact Nat.find_min' hn ⟨y,hy,rfl⟩

theorem mod2_nonzero_one (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> first | rfl | exact (h rfl).elim

/-- Minimum face support excludes every nontrivial absolute mod-two cycle. -/
theorem minimum_mod2_support_kernel (z : E → ZMod 2) (x : F → ZMod 2)
    (h : X.IsMinimumMod2Fill z x) :
    ((X.supportComplex {f | x f ≠ 0}).boundary2 (K:=ZMod 2)).ker = ⊥ := by
  classical
  let P : Set F := {f | x f ≠ 0}
  let Z := X.supportComplex P
  apply le_antisymm _ bot_le
  intro w hw
  change w = 0
  let y := extendMod2Support P w
  have hy : X.boundary2 (K:=ZMod 2) y = 0 :=
    X.extendMod2Support_cycle P ⟨w,hw⟩
  by_contra hn
  obtain ⟨f,hf⟩ : ∃ f : P, w f ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  have hnew : X.boundary2 (K:=ZMod 2) (x+y) = z := by rw [map_add,h.1,hy,add_zero]
  have hsub : Finset.univ.filter (fun g : F => (x+y) g ≠ 0) ⊆
      Finset.univ.filter (fun g : F => x g ≠ 0) := by
    intro g hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro hg0
    have : g ∉ P := fun hg => hg hg0
    exact (Finset.mem_filter.mp hg).2 (by simp [y,extendMod2Support,this,hg0])
  have hnot : f.1 ∉ Finset.univ.filter (fun g : F => (x+y) g ≠ 0) := by
    have hx1 : x f.1 = 1 := mod2_nonzero_one _ f.2
    have hw1 : w f = 1 := mod2_nonzero_one _ hf
    have hsum : (x+y) f.1 = 0 := by
      change x f.1 + extendMod2Support P w f.1 = 0
      simp only [hx1,extendMod2Support,f.2,dite_true,hw1]
      decide
    exact fun hm => (Finset.mem_filter.mp hm).2 hsum
  have hstrict : Finset.univ.filter (fun g : F => (x+y) g ≠ 0) ⊂
      Finset.univ.filter (fun g : F => x g ≠ 0) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hnot (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.2⟩)⟩
  exact (not_lt_of_ge (h.2 (x+y) hnew)) (Finset.card_lt_card hstrict)

/-- A simple boundary cycle has no proper nonzero mod-two subcycle. -/
def IsCircuitBoundary (z : E → ZMod 2) : Prop :=
  z ≠ 0 ∧ X.boundary1 z = 0 ∧
  ∀ y : E → ZMod 2, X.boundary1 y = 0 →
    (∀ e, z e = 0 → y e = 0) → y = 0 ∨ y = z

theorem minimum_mod2_support_all_faces (z : E → ZMod 2) (x : F → ZMod 2)
    (h : X.IsMinimumMod2Fill z x) (e : X.SupportEdge {f | x f ≠ 0}) :
    ((X.supportComplex {f | x f ≠ 0}).degree e : ZMod 2) = z e.1 := by
  classical
  let P : Set F := {f | x f ≠ 0}
  have hext : extendMod2Support P (fun _ => 1) = x := by
    funext f
    by_cases hf : x f = 0
    · have hnp : f ∉ P := fun hp => hp hf
      simp [extendMod2Support,hnp,hf]
    · have hp : f ∈ P := hf
      simp [extendMod2Support,hp,mod2_nonzero_one _ hf]
  have H := congrFun (X.supportComplex P).boundary2_all_faces e
  rw [← X.boundary2_extendMod2Support P,hext,h.1] at H
  exact H.symm

/-- A free support edge is an edge of the actual prescribed boundary. -/
theorem minimum_mod2_support_free_edge (z : E → ZMod 2) (x : F → ZMod 2)
    (h : X.IsMinimumMod2Fill z x) (e : X.SupportEdge {f | x f ≠ 0})
    (he : (X.supportComplex {f | x f ≠ 0}).degree e = 1) : z e.1 = 1 := by
  have H := X.minimum_mod2_support_all_faces z x h e
  rw [he] at H
  exact H.symm

/-- The number of free edges is bounded by the number of distinct
nonzero original boundary edges. -/
theorem minimum_mod2_support_free_count (z : E → ZMod 2) (x : F → ZMod 2)
    (h : X.IsMinimumMod2Fill z x) :
    (X.supportComplex {f | x f ≠ 0}).freeEdges.card ≤
    (Finset.univ.filter (fun e => z e ≠ 0)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun e : X.SupportEdge {f | x f ≠ 0} => e.1)
  · intro e he
    have hd : (X.supportComplex {f | x f ≠ 0}).degree e = 1 := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [X.minimum_mod2_support_free_edge z x h e hd]; decide⟩
  · intro a _ b _ hab
    exact Subtype.ext hab

open Classical in
/-- Restricting the all-faces chain to one face-dual component does
not split any edge's incident faces. -/
theorem component_chain_boundary (f : F)
    (he : ∀ e : E, ∃ j i, (X.boundary j i).1 = e) (e : E) :
    X.boundary2 (K:=ZMod 2) (fun j => if X.faceClass j = X.faceClass f then 1 else 0) e =
      if ∃ j, X.incident e j ∧ X.faceClass j = X.faceClass f
      then X.boundary2 (K:=ZMod 2) (fun _ => 1) e else 0 := by
  classical
  obtain ⟨j,i,hi⟩ := he e
  by_cases hj : X.faceClass j = X.faceClass f
  · have hx : ∃ j, X.incident e j ∧ X.faceClass j = X.faceClass f := ⟨j,⟨i,hi⟩,hj⟩
    simp only [hx,ite_true]
    change (∑ k : F, (if X.faceClass k = X.faceClass f then 1 else 0 : ZMod 2) • X.faceChain k) e =
      (∑ k : F, (1 : ZMod 2) • X.faceChain k) e
    rw [Finset.sum_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : X.incident e k
    · have hc : X.faceClass k = X.faceClass f := (X.faceClass_adj e hk ⟨i,hi⟩).trans hj
      simp [hc]
    · simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff k e).mpr hk,smul_zero]
  · have hx : ¬ ∃ j, X.incident e j ∧ X.faceClass j = X.faceClass f := by
      rintro ⟨k,hk,hkf⟩
      exact hj ((X.faceClass_adj e ⟨i,hi⟩ hk).trans hkf)
    simp only [hx,ite_false]
    change (∑ k : F, (if X.faceClass k = X.faceClass f then 1 else 0 : ZMod 2) • X.faceChain k) e = 0
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : X.incident e k
    · have hc : X.faceClass k ≠ X.faceClass f :=
        fun hc => hj ((X.faceClass_adj e ⟨i,hi⟩ hk).trans hc)
      simp [hc]
    · simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff k e).mpr hk,smul_zero]

/-- A genuine minimum filling of an irreducible cycle has connected
face-dual graph, even if its support is singular or has split vertices. -/
theorem minimum_mod2_support_dual (z : E → ZMod 2) (x : F → ZMod 2)
    (hz : X.IsCircuitBoundary z) (h : X.IsMinimumMod2Fill z x) :
    (X.supportComplex {f | x f ≠ 0}).DualConnected := by
  classical
  let P : Set F := {f | x f ≠ 0}
  let Z := X.supportComplex P
  have hne : Nonempty P := by
    by_contra hn
    have hx0 : x = 0 := by
      funext f
      by_contra hf
      exact hn ⟨⟨f,hf⟩⟩
    exact hz.1 (by rw [← h.1,hx0,map_zero])
  have hext : extendMod2Support P (fun _ => 1) = x := by
    funext f
    by_cases hf : x f = 0
    · have hnp : f ∉ P := fun hp => hp hf
      simp [extendMod2Support,hnp,hf]
    · have hp : f ∈ P := hf
      simp [extendMod2Support,hp,mod2_nonzero_one _ hf]
  have hk := X.minimum_mod2_support_kernel z x h
  have hinj : Function.Injective (Z.boundary2 (K:=ZMod 2)) := LinearMap.ker_eq_bot.mp hk
  refine ⟨hne,?_⟩
  intro f g
  by_contra hn
  let w : P → ZMod 2 := fun j => if Z.faceClass j = Z.faceClass f then 1 else 0
  let y := X.boundary2 (K:=ZMod 2) (extendMod2Support P w)
  have hsub : ∀ e, z e = 0 → y e = 0 := by
    intro e hz0
    by_cases hs : ∃ f ∈ P, X.incident e f
    · let e' : X.SupportEdge P := ⟨e,hs⟩
      change X.boundary2 (K:=ZMod 2) (extendMod2Support P w) e'.1 = 0
      rw [X.boundary2_extendMod2Support P w e']
      change Z.boundary2 w e' = 0
      rw [Z.component_chain_boundary f (X.support_every_edge P) e']
      rw [← X.boundary2_extendMod2Support P (fun _ => 1) e',hext,h.1]
      change (if _ then z e else 0) = 0
      simp [hz0]
    · exact X.boundary2_extendMod2Support_outside P w e hs
  have hcycle : X.boundary1 y = 0 := X.boundary1_boundary2 _
  rcases hz.2.2 y hcycle hsub with hy | hy
  · have hw : Z.boundary2 (K:=ZMod 2) w = 0 := by
      funext e
      rw [← X.boundary2_extendMod2Support P w e]
      exact congrFun hy e.1
    have hw0 : w = 0 := hinj (hw.trans (map_zero _).symm)
    have H := congrFun hw0 f
    simp [w] at H
  · have hw : Z.boundary2 (K:=ZMod 2) w = Z.boundary2 (fun _ => 1) := by
      funext e
      rw [← X.boundary2_extendMod2Support P w e, ← X.boundary2_extendMod2Support P (fun _ => 1) e,hext,h.1]
      exact congrFun hy e.1
    have hw1 := hinj hw
    have hneq : Z.faceClass g ≠ Z.faceClass f := fun hgf => hn (Quotient.exact hgf.symm)
    have H := congrFun hw1 g
    simp [w,hneq] at H

/-- Exact evaluation of the mod-two edge boundary at a vertex. -/
theorem boundary1_mod2_vertex (y : E → ZMod 2) (v : V) :
    X.boundary1 y v = ∑ e, if X.endpoint e false = v ∨ X.endpoint e true = v then y e else 0 := by
  classical
  change (∑ e : E, y e • X.edgeBoundary e) v = _
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hf : X.endpoint e false = v
  · have ht : X.endpoint e true ≠ v := fun h => X.endpoint_ne e (hf.trans h.symm)
    have hs : (X.edgeBoundary (K:=ZMod 2) e) v = 1 := by simp [edgeBoundary,hf,Ne.symm ht]
    change y e * X.edgeBoundary e v = _
    simp [hs,hf]
  · by_cases ht : X.endpoint e true = v
    · have hs : (X.edgeBoundary (K:=ZMod 2) e) v = 1 := by simp [edgeBoundary,ht,Ne.symm hf]
      change y e * X.edgeBoundary e v = _
      simp [hs,ht]
    · have hs : (X.edgeBoundary (K:=ZMod 2) e) v = 0 := by simp [edgeBoundary,Ne.symm hf,Ne.symm ht]
      change y e * X.edgeBoundary e v = _
      simp [hs,hf,ht]

/-- Two distinct boundary edges that are the only nonzero edges at
their common vertex must have identical coefficient in every subcycle. -/
theorem circuit_pair_coeff_eq (z y : E → ZMod 2) (hy : X.boundary1 y = 0)
    (hs : ∀ e, z e = 0 → y e = 0) {a b : E} (hab : a ≠ b)
    (v : V) (ha : X.endpoint a false = v ∨ X.endpoint a true = v)
    (hb : X.endpoint b false = v ∨ X.endpoint b true = v)
    (honly : ∀ e, (X.endpoint e false = v ∨ X.endpoint e true = v) →
      z e ≠ 0 → e = a ∨ e = b) : y a = y b := by
  classical
  have H := congrFun hy v
  rw [X.boundary1_mod2_vertex y v] at H
  have hsum : (∑ e : E, if X.endpoint e false = v ∨ X.endpoint e true = v then y e else 0) =
      ∑ e ∈ ({a,b} : Finset E), y e := by
    calc
      _ = ∑ e ∈ ({a,b} : Finset E), if X.endpoint e false = v ∨ X.endpoint e true = v then y e else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ he
        by_cases hi : X.endpoint e false = v ∨ X.endpoint e true = v
        · have hz : z e = 0 := by
            by_contra hn
            exact he (by simpa only [Finset.mem_insert,Finset.mem_singleton] using honly e hi hn)
          simp [hi,hs e hz]
        · simp [hi]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        have H' : e = a ∨ e = b := by simpa only [Finset.mem_insert,Finset.mem_singleton] using he
        rcases H' with rfl | rfl
        · simp [ha]
        · simp [hb]
  rw [hsum] at H
  simp [hab] at H
  rcases two_values (y a) with h0 | h1
  · rw [h0] at H ⊢
    simpa using H.symm
  · rw [h1] at H ⊢
    rcases two_values (y b) with hb0 | hb1
    · rw [hb0] at H
      exact ((by decide : (1 : ZMod 2) + 0 ≠ 0) H).elim
    · exact hb1.symm

/-- A boundary with cyclically adjacent distinct edges and exactly two
incident support edges at every junction is a mod-two circuit. The
cyclic enumeration may have any positive length (in particular 3 or 4),
and its vertices and edges are the actual cell labels. -/
theorem actual_cyclic_boundary_circuit (z : E → ZMod 2) (n : ℕ) (hn : 0 < n)
    (es : Fin n → E) (hinj : Function.Injective es)
    (hsupp : ∀ e, z e ≠ 0 ↔ ∃ i, es i = e)
    (hcycle : X.boundary1 z = 0)
    (hjunction : ∀ (i : ℕ) (hi : i+1 < n), ∃ v : V,
        (X.endpoint (es ⟨i,by omega⟩) false = v ∨ X.endpoint (es ⟨i,by omega⟩) true = v) ∧
        (X.endpoint (es ⟨i+1,hi⟩) false = v ∨ X.endpoint (es ⟨i+1,hi⟩) true = v) ∧
        ∀ e, (X.endpoint e false = v ∨ X.endpoint e true = v) → z e ≠ 0 →
          e = es ⟨i,by omega⟩ ∨ e = es ⟨i+1,hi⟩) :
    X.IsCircuitBoundary z := by
  refine ⟨?_,hcycle,?_⟩
  · intro h
    have H := (hsupp (es ⟨0,hn⟩)).mpr ⟨⟨0,hn⟩,rfl⟩
    exact H (congrFun h _)
  · intro y hy hs
    have heq (i : ℕ) (hi : i < n) : y (es ⟨i,hi⟩) = y (es ⟨0,hn⟩) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hi' : i < n := by omega
        obtain ⟨v,ha,hb,honly⟩ := hjunction i hi
        have hne : es ⟨i,hi'⟩ ≠ es ⟨i+1,hi⟩ := fun H => by
          have H' := congrArg Fin.val (hinj H)
          change i = i+1 at H'
          omega
        exact (X.circuit_pair_coeff_eq z y hy hs hne v ha hb honly).symm.trans (ih hi')
    rcases two_values (y (es ⟨0,hn⟩)) with h0 | h1
    · left
      funext e
      by_cases hz : z e = 0
      · exact hs e hz
      · obtain ⟨i,rfl⟩ := (hsupp e).mp hz
        exact (heq i.1 i.2).trans h0
    · right
      funext e
      by_cases hz : z e = 0
      · exact (hs e hz).trans hz.symm
      · obtain ⟨i,rfl⟩ := (hsupp e).mp hz
        exact (heq i.1 i.2).trans (h1.trans (mod2_nonzero_one _ hz).symm)

/-- In the normalized genuine support of a minimum simple cyclic
filling the Euler characteristic is at most one. -/
theorem minimum_mod2_normalized_chi_le_one (z : E → ZMod 2) (x : F → ZMod 2)
    (hz : X.IsCircuitBoundary z) (h : X.IsMinimumMod2Fill z x) :
    (X.supportComplex {f | x f ≠ 0}).normalizedChi ≤ 1 := by
  classical
  let P : Set F := {f | x f ≠ 0}
  let Z := X.supportComplex P
  let N := Z.normalize
  let : Fintype Z.NormalVertex := Fintype.ofSurjective (Quotient.mk Z.linkSetoid) Quotient.mk_surjective
  have hdual := Z.normalize_dualConnected (X.minimum_mod2_support_dual z x hz h)
  have hg := N.graphConnected_of_dual (X.support_every_edge P) Z.normalize_every_vertex_has_edge hdual
  have : Nonempty Z.NormalVertex := ⟨N.corner (Classical.choice hdual.1) 0⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker (N.boundary1 (K:=ZMod 2))
  have h₂ := LinearMap.finrank_range_add_finrank_ker (N.boundary2 (K:=ZMod 2))
  have hr : (N.boundary2 (K:=ZMod 2)).range ≤ (N.boundary1 (K:=ZMod 2)).ker := by
    rintro y ⟨w,rfl⟩
    exact LinearMap.mem_ker.mpr (N.boundary1_boundary2 w)
  have hm := Submodule.finrank_mono hr
  have hk : (N.boundary2 (K:=ZMod 2)).ker = ⊥ := X.minimum_mod2_support_kernel z x h
  rw [Module.finrank_fintype_fun_eq_card] at h₁ h₂
  rw [hk,finrank_bot] at h₂
  have hv := N.boundary1_rank_lower (K:=ZMod 2) hg
  change (Nat.card Z.NormalVertex : ℤ) - Nat.card (X.SupportEdge P) + Nat.card P ≤ 1
  simp only [Nat.card_eq_fintype_card]
  omega

/-- Injective lists of actual cyclically incident vertices and edges
give the preceding junction certificate automatically. This includes
genuine triangles and chordless or chorded squares. -/
theorem simple_boundary_of_actual_cycle (z : E → ZMod 2) (n : ℕ) (hn : 2 ≤ n)
    (vs : Fin n → V) (es : Fin n → E) (hv : Function.Injective vs)
    (he : Function.Injective es)
    (hsupp : ∀ e, z e ≠ 0 ↔ ∃ i, es i = e)
    (hends : ∀ i : Fin n,
      (X.endpoint (es i) false = vs i ∧ X.endpoint (es i) true = vs ⟨(i.1+1)%n, Nat.mod_lt _ (by omega)⟩) ∨
      (X.endpoint (es i) true = vs i ∧ X.endpoint (es i) false = vs ⟨(i.1+1)%n, Nat.mod_lt _ (by omega)⟩))
    (hcycle : X.boundary1 z = 0) : X.IsCircuitBoundary z := by
  apply X.actual_cyclic_boundary_circuit z n (by omega) es he hsupp hcycle
  intro i hi
  have hi' : i < n := by omega
  let t : Fin n := ⟨i+1,hi⟩
  refine ⟨vs t,?_,?_,?_⟩
  · have H := hends ⟨i,hi'⟩
    have ht : (⟨(i+1)%n,Nat.mod_lt _ (by omega)⟩ : Fin n) = t :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [ht] at H
    rcases H with H | H
    · exact Or.inr H.2
    · exact Or.inl H.2
  · rcases hends t with H | H
    · exact Or.inl H.1
    · exact Or.inr H.1
  · intro e he' hz
    obtain ⟨j,rfl⟩ := (hsupp e).mp hz
    have H := hends j
    have hcase : vs j = vs t ∨ vs ⟨(j.1+1)%n,Nat.mod_lt _ (by omega)⟩ = vs t := by
      rcases H with H | H <;> rcases he' with hf|ht
      · exact Or.inl (H.1.symm.trans hf)
      · exact Or.inr (H.2.symm.trans ht)
      · exact Or.inr (H.2.symm.trans hf)
      · exact Or.inl (H.1.symm.trans ht)
    rcases hcase with hcase|hcase
    · exact Or.inr (congrArg es (hv hcase))
    · left
      have H' := congrArg Fin.val (hv hcase)
      change (j.1+1)%n = i+1 at H'
      have hj : j.1+1 < n := by
        by_contra Hn
        have Hj : j.1+1 = n := by omega
        rw [Hj,Nat.mod_self] at H'
        omega
      rw [Nat.mod_eq_of_lt hj] at H'
      exact congrArg es (Fin.ext (by change j.1 = i; omega))

/-- Existence of a minimum genuine support with all the topological
conditions needed by the singular-support enumeration. Normalization
uses its actual vertex-link equivalence, not an abstract diagram bound. -/
theorem exists_minimum_mod2_certificate (z : E → ZMod 2)
    (hfill : z ∈ (X.boundary2 (K:=ZMod 2)).range) (hz : X.IsCircuitBoundary z) :
    ∃ x : F → ZMod 2, X.IsMinimumMod2Fill z x ∧
      ((X.supportComplex {f | x f ≠ 0}).boundary2 (K:=ZMod 2)).ker = ⊥ ∧
      (X.supportComplex {f | x f ≠ 0}).DualConnected ∧
      (X.supportComplex {f | x f ≠ 0}).normalizedChi ≤ 1 ∧
      (X.supportComplex {f | x f ≠ 0}).freeEdges.card ≤
        (Finset.univ.filter (fun e => z e ≠ 0)).card := by
  classical
  obtain ⟨x,hx⟩ := X.exists_minimum_mod2_fill z hfill
  exact ⟨x,hx,X.minimum_mod2_support_kernel z x hx,X.minimum_mod2_support_dual z x hz hx,
    X.minimum_mod2_normalized_chi_le_one z x hz hx,X.minimum_mod2_support_free_count z x hx⟩

end TriComplex
end RandomThresholds
