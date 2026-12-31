import RandomThresholds.TopologySlabBudget
import RandomThresholds.TopologySplitCount

/-! Genuine mod-two link-cycle accounting in a triangular surface with
boundary. Link cycles give cycles in the dual graph (with differences
of neighboring corner coefficients); this is the tree-cut disk step. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F]

/-- Contribution of one actual triangle to a specified oriented germ. -/
noncomputable def germFaceContribution (x : F × Fin 3 → ZMod 2) (d : Dart E) (f : F) : ZMod 2 :=
  ∑ i : Fin 3, x (f,i) * (X.germGraph.edgeBoundary (K:=ZMod 2) (f,i)) d

theorem germ_boundary_apply (x : F × Fin 3 → ZMod 2) (d : Dart E) :
    (X.germGraph.boundary1 (K:=ZMod 2) x) d = ∑ f : F, X.germFaceContribution x d f := by
  classical
  change (∑ j : F × Fin 3, x j • X.germGraph.edgeBoundary j) d = _
  rw [Finset.sum_apply,Fintype.sum_prod_type]
  rfl

/-- The only two contributions at a side come from its adjacent genuine
corners, one on each endpoint; orientation determines which. -/
theorem germFaceContribution_side (x : F × Fin 3 → ZMod 2) (f : F) (i : Fin 3) :
    X.germFaceContribution x (X.boundary f i) f = x (f,i-1) ∧
    X.germFaceContribution x (X.boundary f i).rev f = x (f,i) := by
  classical
  have hr (a b : Dart E) (h : a.1 ≠ b.1) : a ≠ b := fun q => h (congrArg Prod.fst q)
  have he (j k : Fin 3) (h : j ≠ k) : (X.boundary f j).1 ≠ (X.boundary f k).1 :=
    fun q => h (X.edge_inj f q)
  have hrev (d : Dart E) : d.rev ≠ d := by
    rcases d with ⟨e,b⟩
    cases b <;> simp [Dart.rev]
  have hrev' (d : Dart E) : d ≠ d.rev := (hrev d).symm
  have hneg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl
  fin_cases i
  all_goals
    simp only [germFaceContribution,Fin.sum_univ_three,edgeBoundary,germGraph,
      Pi.sub_apply,Pi.single_apply, Bool.false_eq_true,ite_false,ite_true]
    -- Simplify all actual unordered-side inequalities and opposite orientation inequalities.
    have h01 := he 0 1 (by decide)
    have h02 := he 0 2 (by decide)
    have h12 := he 1 2 (by decide)
    have h10 := h01.symm
    have h20 := h02.symm
    have h21 := h12.symm
    have H (a b : Fin 3) (h : (X.boundary f a).1 ≠ (X.boundary f b).1) :
        X.boundary f a ≠ X.boundary f b ∧
        (X.boundary f a).rev ≠ X.boundary f b ∧
        X.boundary f a ≠ (X.boundary f b).rev ∧
        (X.boundary f a).rev ≠ (X.boundary f b).rev := ⟨hr _ _ h,hr _ _ h,hr _ _ h,hr _ _ h⟩
    have h01' := H 0 1 h01
    have h02' := H 0 2 h02
    have h12' := H 1 2 h12
    have h10' := H 1 0 h10
    have h20' := H 2 0 h20
    have h21' := H 2 1 h21
    norm_num only [Fin.isValue,Fin.reduceAdd,Fin.reduceSub] at *
    simp [h01'.1,h01'.2.1,h01'.2.2.1,h01'.2.2.2,
      h02'.1,h02'.2.1,h02'.2.2.1,h02'.2.2.2,
      h12'.1,h12'.2.1,h12'.2.2.1,h12'.2.2.2,
      h10'.1,h10'.2.1,h10'.2.2.1,h10'.2.2.2,
      h20'.1,h20'.2.1,h20'.2.2.1,h20'.2.2.2,
      h21'.1,h21'.2.1,h21'.2.2.1,h21'.2.2.2,
      hrev,hrev',hneg,show (-1 : Fin 3) = 2 by rfl]


theorem germFaceContribution_nonincident (x : F × Fin 3 → ZMod 2)
    (d : Dart E) (f : F) (h : ¬ X.incident d.1 f) : X.germFaceContribution x d f = 0 := by
  classical
  unfold germFaceContribution
  apply Finset.sum_eq_zero
  intro i _
  have h₁ : (X.boundary f (i+1)) ≠ d := fun h' => h ⟨i+1,congrArg Prod.fst h'⟩
  have h₀ : (X.boundary f i).rev ≠ d := by
    intro h'
    have h'' := congrArg (fun t : Dart E => t.1) h'
    exact h ⟨i,h''⟩
  simp [edgeBoundary,germGraph,h₁,h₀]

/-- Sum of the two endpoint coefficients at any actual face side. -/
noncomputable def germSideSum (x : F × Fin 3 → ZMod 2) (e : E) (f : F) : ZMod 2 :=
  X.germFaceContribution x (e,false) f + X.germFaceContribution x (e,true) f

theorem germSideSum_side (x : F × Fin 3 → ZMod 2) (f : F) (i : Fin 3) :
    X.germSideSum x (X.boundary f i).1 f = x (f,i-1) + x (f,i) := by
  have H := X.germFaceContribution_side x f i
  unfold germSideSum
  rcases he : X.boundary f i with ⟨e,b⟩
  rw [he] at H
  cases b
  · exact congrArg₂ (·+·) H.1 H.2
  · rw [add_comm]
    exact congrArg₂ (·+·) H.1 H.2

theorem germSideSum_nonincident (x : F × Fin 3 → ZMod 2) (e : E) (f : F)
    (h : ¬ X.incident e f) : X.germSideSum x e f = 0 := by
  unfold germSideSum
  rw [X.germFaceContribution_nonincident x (e,false) f h,
    X.germFaceContribution_nonincident x (e,true) f h,add_zero]

theorem germFaceContribution_total_zero (x : F × Fin 3 → ZMod 2)
    (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) (d : Dart E) :
    ∑ f ∈ Finset.univ.filter (fun f => X.incident d.1 f), X.germFaceContribution x d f = 0 := by
  classical
  have h := congrFun hx d
  rw [X.germ_boundary_apply] at h
  have H : (∑ f ∈ Finset.univ.filter (fun f => ¬ X.incident d.1 f),
      X.germFaceContribution x d f) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    exact X.germFaceContribution_nonincident x d f (Finset.mem_filter.mp hf).2
  rw [← Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun f => X.incident d.1 f),H,add_zero] at h
  exact h

theorem germFaceContribution_free (x : F × Fin 3 → ZMod 2)
    (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) (d : Dart E)
    (f : F) (hf : X.incident d.1 f) (hd : X.degree d.1 = 1) :
    X.germFaceContribution x d f = 0 := by
  classical
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hd
  have he : f = g := by
    have hm : f ∈ Finset.univ.filter (fun t => X.incident d.1 t) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    rwa [hg,Finset.mem_singleton] at hm
  have h := X.germFaceContribution_total_zero x hx d
  rw [hg,Finset.sum_singleton] at h
  exact he ▸ h

theorem germFaceContribution_two (x : F × Fin 3 → ZMod 2)
    (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) (d : Dart E)
    (f g : F) (hf : X.incident d.1 f) (hg : X.incident d.1 g) (hne : f ≠ g)
    (hd : X.degree d.1 = 2) :
    X.germFaceContribution x d f = X.germFaceContribution x d g := by
  classical
  have hfg : (Finset.univ.filter (fun t => X.incident d.1 t)) = {f,g} := by
    apply Finset.eq_of_subset_of_card_le (s:={f,g}) ?_ ?_ |>.symm
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    · rw [Finset.card_pair hne]
      exact le_of_eq hd
  have H := X.germFaceContribution_total_zero x hx d
  rw [hfg,Finset.sum_pair hne] at H
  have htwo (a b : ZMod 2) : a + b = 0 → a = b := by
    fin_cases a <;> fin_cases b <;> intro h <;> first | rfl |
      (exfalso; exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by change (0 : ZMod 2) + 1 = 0 at h; rwa [zero_add] at h))
  exact htwo _ _ H

theorem germSideSum_free (x : F × Fin 3 → ZMod 2)
    (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) (e : E) (f : F)
    (hf : X.incident e f) (hd : X.degree e = 1) : X.germSideSum x e f = 0 := by
  unfold germSideSum
  rw [X.germFaceContribution_free x hx (e,false) f hf hd,
    X.germFaceContribution_free x hx (e,true) f hf hd,add_zero]

theorem germSideSum_two (x : F × Fin 3 → ZMod 2)
    (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) (e : E) (f g : F)
    (hf : X.incident e f) (hg : X.incident e g) (hne : f ≠ g) (hd : X.degree e = 2) :
    X.germSideSum x e f = X.germSideSum x e g := by
  unfold germSideSum
  rw [X.germFaceContribution_two x hx (e,false) f g hf hg hne hd,
    X.germFaceContribution_two x hx (e,true) f g hf hg hne hd]

/-- The actual sum of endpoint differences vanishes around each
triangle, since each actual corner occurs twice. -/
theorem germSideSum_face_zero (x : F × Fin 3 → ZMod 2) (f : F) :
    ∑ i : Fin 3, X.germSideSum x (X.boundary f i).1 f = 0 := by
  rw [Finset.sum_congr rfl (fun i _ => X.germSideSum_side x f i)]
  have H (a : ZMod 2) : a+a=0 := by fin_cases a <;> rfl
  simp only [Fin.sum_univ_three,show (0:Fin 3)-1=2 by rfl,
    show (1:Fin 3)-1=0 by rfl,show (2:Fin 3)-1=1 by rfl]
  calc
    _ = (x (f,0)+x (f,0))+(x (f,1)+x (f,1))+(x (f,2)+x (f,2)) := by abel
    _ = 0 := by simp [H]


abbrev PairedEdge := {e : E // X.degree e = 2}

theorem exists_paired_endpoints (e : X.PairedEdge) :
    ∃ a b : F, a ≠ b ∧ ∀ f, X.incident e.1 f ↔ f = a ∨ f = b := by
  classical
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp e.2
  refine ⟨a,b,hab,fun f => ?_⟩
  have hh : f ∈ Finset.univ.filter (fun g => X.incident e.1 g) ↔ f ∈ ({a,b} : Finset F) := by rw [he]
  simpa using hh

/-- Actual dual graph of surviving internal (degree-two) edges. -/
noncomputable def pairedDualGraph : TriComplex F X.PairedEdge PEmpty.{1} where
  endpoint e b := if b then Classical.choose (Classical.choose_spec (X.exists_paired_endpoints e))
    else Classical.choose (X.exists_paired_endpoints e)
  endpoint_ne e := by
    simp only [Bool.false_eq_true,ite_false,ite_true]
    exact (Classical.choose_spec (Classical.choose_spec (X.exists_paired_endpoints e))).1
  boundary f := PEmpty.elim f
  cyclic f := PEmpty.elim f
  edge_inj f := PEmpty.elim f
  corner_inj f := PEmpty.elim f

theorem pairedDualGraph_incident (e : X.PairedEdge) (f : F) :
    X.incident e.1 f ↔ f = X.pairedDualGraph.endpoint e false ∨ f = X.pairedDualGraph.endpoint e true := by
  simpa [pairedDualGraph] using (Classical.choose_spec (Classical.choose_spec (X.exists_paired_endpoints e))).2 f

noncomputable def germToDual (x : F × Fin 3 → ZMod 2) (e : X.PairedEdge) : ZMod 2 :=
  X.germSideSum x e.1 (X.pairedDualGraph.endpoint e false)

theorem germToDual_incident (x : F × Fin 3 → ZMod 2)
    (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) (e : X.PairedEdge) (f : F)
    (hf : X.incident e.1 f) : X.germToDual x e = X.germSideSum x e.1 f := by
  rcases (X.pairedDualGraph_incident e f).mp hf with h|h
  · rw [h]; rfl
  · rw [h]
    exact X.germSideSum_two x hx e.1 _ _
      ((X.pairedDualGraph_incident e _).mpr (Or.inl rfl))
      ((X.pairedDualGraph_incident e _).mpr (Or.inr rfl))
      (X.pairedDualGraph.endpoint_ne e) e.2

noncomputable local instance : Fintype X.PairedEdge := Fintype.ofFinite _

theorem pairedDualGraph_edgeBoundary_apply (e : X.PairedEdge) (f : F) :
    (X.pairedDualGraph.edgeBoundary (K:=ZMod 2) e) f = if X.incident e.1 f then 1 else 0 := by
  classical
  rw [X.pairedDualGraph_incident]
  unfold edgeBoundary
  simp only [Pi.sub_apply,Pi.single_apply]
  have hn := X.pairedDualGraph.endpoint_ne e
  by_cases h₁ : f = X.pairedDualGraph.endpoint e false
  · subst f
    simp [hn,show -(1:ZMod 2)=1 by rfl]
  · by_cases h₂ : f = X.pairedDualGraph.endpoint e true
    · subst f
      simp [hn.symm]
    · simp [h₁,h₂]

/-- Actual mod-two corner-link cycles induce dual graph cycles on the
internal edge identities, with no identification of original edges. -/
theorem germToDual_cycle (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (x : F × Fin 3 → ZMod 2) (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) :
    X.pairedDualGraph.boundary1 (K:=ZMod 2) (X.germToDual x) = 0 := by
  classical
  funext f
  change (∑ e : X.PairedEdge, X.germToDual x e • X.pairedDualGraph.edgeBoundary (K:=ZMod 2) e) f = 0
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,X.pairedDualGraph_edgeBoundary_apply,mul_ite,mul_one,mul_zero]
  have hreplace : (∑ e : X.PairedEdge, if X.incident e.1 f then X.germToDual x e else 0) =
      ∑ e : X.PairedEdge, X.germSideSum x e.1 f := by
    apply Finset.sum_congr rfl
    intro e _
    split
    · exact X.germToDual_incident x hx e f ‹_›
    · exact (X.germSideSum_nonincident x e.1 f ‹_›).symm
  rw [hreplace]
  have hpair : (∑ e : X.PairedEdge, X.germSideSum x e.1 f) =
      ∑ e ∈ Finset.univ.filter (fun e => X.degree e = 2), X.germSideSum x e f := by
    apply Finset.sum_bij (fun e _ => e.1)
    · intro e _; simp [e.2]
    · intro e _ g _ h; exact Subtype.ext h
    · intro e he
      exact ⟨⟨e,(Finset.mem_filter.mp he).2⟩,Finset.mem_univ _,rfl⟩
    · intros; rfl
  rw [hpair]
  have hfree : (∑ e ∈ Finset.univ.filter (fun e => X.degree e ≠ 2), X.germSideSum x e f) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    by_cases hi : X.incident e f
    · have hd : X.degree e = 1 := (hp e).resolve_right (Finset.mem_filter.mp he).2
      exact X.germSideSum_free x hx e f hi hd
    · exact X.germSideSum_nonincident x e f hi
  rw [← add_zero (∑ e ∈ Finset.univ.filter (fun e => X.degree e = 2), X.germSideSum x e f),← hfree,
    Finset.sum_filter_add_sum_filter_not]
  have hnon : (∑ e ∈ Finset.univ.filter (fun e => ¬ X.incident e f), X.germSideSum x e f) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    exact X.germSideSum_nonincident x e f (Finset.mem_filter.mp he).2
  rw [← Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun e => X.incident e f),hnon,add_zero]
  have hsum : (∑ i : Fin 3, X.germSideSum x (X.boundary f i).1 f) =
      ∑ e ∈ Finset.univ.filter (fun e => X.incident e f), X.germSideSum x e f := by
    apply Finset.sum_bij (fun i _ => (X.boundary f i).1)
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,rfl⟩⟩
    · intro i _ j _ h; exact X.edge_inj f h
    · intro e he
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp he).2
      exact ⟨i,Finset.mem_univ _,hi⟩
    · intros; rfl
  rw [← hsum,X.germSideSum_face_zero,hfree]


theorem germFaceContribution_constant (x : F × Fin 3 → ZMod 2)
    (f : F) (hf : ∀ i : Fin 3, x (f,i) = x (f,0)) (e : E) (b : Bool)
    (he : X.incident e f) : X.germFaceContribution x (e,b) f = x (f,0) := by
  obtain ⟨i,hi⟩ := he
  have H := X.germFaceContribution_side x f i
  rw [hf i,hf (i-1)] at H
  rcases h : X.boundary f i with ⟨a,c⟩
  rw [h] at H hi
  change a = e at hi
  subst a
  cases b <;> cases c <;> first | exact H.1 | exact H.2

/-- A genuinely dual-acyclic connected triangular sheet with boundary
has no corner-link cycles. This is not an assertion about abstract
graph cardinalities: the actual mod-two link chain is annihilated. -/
theorem germ_cycle_zero_of_pairedDual_acyclic (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : X.DualConnected) (hfree : ∃ e : E, X.degree e = 1)
    (hacyclic : ∀ y : X.PairedEdge → ZMod 2,
      X.pairedDualGraph.boundary1 (K:=ZMod 2) y = 0 → y = 0)
    (x : F × Fin 3 → ZMod 2) (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) : x = 0 := by
  classical
  have hz := hacyclic _ (X.germToDual_cycle hp x hx)
  have hs (f : F) (i : Fin 3) : x (f,i-1)+x (f,i) = 0 := by
    rw [← X.germSideSum_side]
    rcases hp (X.boundary f i).1 with h|h
    · exact X.germSideSum_free x hx _ _ ⟨i,rfl⟩ h
    · rw [← X.germToDual_incident x hx ⟨_,h⟩ f ⟨i,rfl⟩,hz]
      rfl
  have htwo (a b : ZMod 2) : a + b = 0 → a = b := by
    fin_cases a <;> fin_cases b <;> intro h <;> first | rfl |
      (exfalso; exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by change (0 : ZMod 2) + 1 = 0 at h; rwa [zero_add] at h))
  have hconst (f : F) (i : Fin 3) : x (f,i) = x (f,0) := by
    fin_cases i
    · rfl
    · exact (htwo _ _ (hs f 1)).symm
    · exact htwo _ _ (hs f 0)
  obtain ⟨e,he⟩ := hfree
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp he
  have hfi : X.incident e f := by
    have H : f ∈ Finset.univ.filter (fun z => X.incident e z) := by rw [hf]; simp
    exact (Finset.mem_filter.mp H).2
  have hzero : x (f,0) = 0 := by
    rw [← X.germFaceContribution_constant x f (hconst f) e false hfi]
    exact X.germFaceContribution_free x hx (e,false) f hfi he
  have hrel (a b : F) (hab : X.FaceAdj a b) : x (a,0) = x (b,0) := by
    by_cases h : a=b
    · rw [h]
    obtain ⟨e,ha,hb⟩ := hab
    have hdeg : X.degree e = 2 := by
      rcases hp e with h'|h'
      · obtain ⟨g,hg⟩ := Finset.card_eq_one.mp h'
        have Ha := Finset.mem_filter.mpr (⟨Finset.mem_univ a,ha⟩ : a ∈ Finset.univ ∧ X.incident e a)
        have Hb := Finset.mem_filter.mpr (⟨Finset.mem_univ b,hb⟩ : b ∈ Finset.univ ∧ X.incident e b)
        rw [hg,Finset.mem_singleton] at Ha Hb
        exact (h (Ha.trans Hb.symm)).elim
      · exact h'
    rw [← X.germFaceContribution_constant x a (hconst a) e false ha,
      ← X.germFaceContribution_constant x b (hconst b) e false hb]
    exact X.germFaceContribution_two x hx (e,false) a b ha hb h hdeg
  have H (g t : F) : x (g,0) = x (t,0) := by
    have hfg := hc.2 g t
    induction hfg with
    | rel a b h => exact hrel a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  funext p
  rcases p with ⟨g,i⟩
  exact (hconst g i).trans ((H g f).trans hzero)

/-- The actual degree-two dual graph connects the genuine triangles
of a sheet (the only other sides are boundary edges). -/
theorem pairedDualGraph_connected (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : X.DualConnected) : ∀ f g : F, X.pairedDualGraph.graphSetoid.r f g := by
  classical
  intro f g
  have hh := hc.2 f g
  induction hh with
  | rel a b h =>
    by_cases h' : a=b
    · subst b; exact .refl _
    obtain ⟨e,ha,hb⟩ := h
    have hdeg : X.degree e = 2 := by
      rcases hp e with hd|hd
      · obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hd
        have Ha := Finset.mem_filter.mpr (⟨Finset.mem_univ a,ha⟩ : a ∈ Finset.univ ∧ X.incident e a)
        have Hb := Finset.mem_filter.mpr (⟨Finset.mem_univ b,hb⟩ : b ∈ Finset.univ ∧ X.incident e b)
        rw [hg,Finset.mem_singleton] at Ha Hb
        exact (h' (Ha.trans Hb.symm)).elim
      · exact hd
    let k : X.PairedEdge := ⟨e,hdeg⟩
    rcases (X.pairedDualGraph_incident k a).mp ha with ha'|ha' <;>
      rcases (X.pairedDualGraph_incident k b).mp hb with hb'|hb'
    · exact (h' (ha'.trans hb'.symm)).elim
    · exact .rel _ _ ⟨k,ha'.symm,hb'.symm⟩
    · exact .symm _ _ (.rel _ _ ⟨k,hb'.symm,ha'.symm⟩)
    · exact (h' (ha'.trans hb'.symm)).elim
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂


/-- An actual connected, dual-acyclic cut sheet has normalized Euler
characteristic one. The proof uses genuine germ components and the
actual paired dual graph rank. In particular this gives the Euler
disk conclusion for the cotree cut, rather than assuming it. -/
theorem dual_acyclic_sheet_normalizedChi
    (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : X.DualConnected) (hfree : ∃ e : E, X.degree e = 1)
    (hacyclic : ∀ y : X.PairedEdge → ZMod 2,
      X.pairedDualGraph.boundary1 (K:=ZMod 2) y = 0 → y = 0) :
    X.normalizedChi = 1 := by
  classical
  let G := X.germGraph
  let Y := X.pairedDualGraph
  let : Fintype G.GraphClass := Fintype.ofSurjective (Quotient.mk G.graphSetoid) Quotient.mk_surjective
  let : Fintype Y.GraphClass := Fintype.ofSurjective (Quotient.mk Y.graphSetoid) Quotient.mk_surjective
  let : Fintype X.NormalVertex := Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
  have hG : (G.boundary1 (K:=ZMod 2)).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact X.germ_cycle_zero_of_pairedDual_acyclic hp hc hfree hacyclic x hx
  have hY : (Y.boundary1 (K:=ZMod 2)).ker = ⊥ := LinearMap.ker_eq_bot'.mpr hacyclic
  have hrG := G.graphRank_eq_kernel
  have hrY := Y.graphRank_eq_kernel
  rw [hG,finrank_bot] at hrG
  rw [hY,finrank_bot] at hrY
  have hconn := X.pairedDualGraph_connected hp hc
  have : Subsingleton Y.GraphClass := ⟨by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (hconn _ _)⟩
  let : Unique Y.GraphClass := ⟨⟨Y.graphClass (Classical.choice hc.1)⟩,fun _ => Subsingleton.elim _ _⟩
  have hYc : Nat.card Y.GraphClass = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_unique
  have hGc : Nat.card G.GraphClass = Nat.card X.NormalVertex :=
    Nat.card_congr X.germGraphClassEquiv
  unfold graphRank at hrG hrY
  simp only [← Nat.card_eq_fintype_card] at hrG hrY
  have hB : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have h3 : Nat.card (Fin 3) = 3 := by simp
  change (Nat.card (F × Fin 3) : ℤ) - Nat.card (Dart E) + Nat.card G.GraphClass = 0 at hrG
  simp only [Dart,Nat.card_prod,hB,h3,hGc] at hrG
  change (Nat.card X.PairedEdge : ℤ) - Nat.card F + Nat.card Y.GraphClass = 0 at hrY
  rw [hYc] at hrY
  have hd (e : E) : X.degree e = 1+(if X.degree e=2 then 1 else 0) := by
    rcases hp e with h|h <;> simp [h]
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => hd e)
  rw [X.sum_degree,Finset.sum_add_distrib,← Finset.sum_filter] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at hsum
  have hpair : Nat.card X.PairedEdge = (Finset.univ.filter (fun e => X.degree e=2)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun e => by simp)
  rw [← hpair,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at hsum
  unfold normalizedChi
  push_cast at hrG hrY
  have hsum' : (3 : ℤ) * Nat.card F = (Nat.card E : ℤ) + Nat.card X.PairedEdge := by exact_mod_cast hsum
  clear hsum hpair
  omega


/-- A dual-acyclic actual cut sheet has exactly one boundary component,
and its actual capped normalized-sheet Euler characteristic is two. -/
theorem dual_acyclic_sheet_capped_chi
    (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : X.DualConnected) (hfree : ∃ e : E, X.degree e = 1)
    (hacyclic : ∀ y : X.PairedEdge → ZMod 2,
      X.pairedDualGraph.boundary1 (K:=ZMod 2) y = 0 → y = 0) :
    Nat.card X.normalize.BoundaryComponent = 1 ∧
      (Nat.card X.normalize.CappedVertex : ℤ) -
        Nat.card X.normalize.CappedEdge + Nat.card X.normalize.CappedFace = 2 := by
  classical
  let N := X.normalize
  have he (e : E) : ∃ f i, (X.boundary f i).1 = e := by
    by_contra hn
    have h0 : X.degree e = 0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
      exact hn ⟨f,i,hi⟩
    rcases hp e with h|h <;> omega
  let : Fintype X.NormalVertex := Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
  let : Fintype N.BoundaryComponent := Fintype.ofFinite _
  have hchi := X.dual_acyclic_sheet_normalizedChi hp hc hfree hacyclic
  have hgen := N.weak_sheet_genus_nonnegative (fun e => he e) X.normalize_every_vertex_has_edge
    (fun e => hp e) (X.normalized_vertex_link_connected he)
    (N.graphConnected_of_dual (fun e => he e) X.normalize_every_vertex_has_edge (X.normalize_dualConnected hc))
    (X.normalize_dualConnected hc)
  simp only [chi,← Nat.card_eq_fintype_card] at hgen
  change 0 ≤ (2 : ℤ) - X.normalizedChi - Nat.card N.BoundaryComponent at hgen
  rw [hchi] at hgen
  obtain ⟨e,hd⟩ := hfree
  have hpos : 1 ≤ Nat.card N.BoundaryComponent := by
    have : Nonempty N.BoundaryComponent := ⟨N.component (N.boundaryEndpoint ⟨e,hd⟩ false)⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr this
  have hcard : Nat.card N.BoundaryComponent = 1 := by omega
  have hcap := N.capped_euler (fun e => he e) X.normalize_every_vertex_has_edge
    (fun e => hp e) (X.normalized_vertex_link_connected he)
  simp only [chi,← Nat.card_eq_fintype_card] at hcap
  change (Nat.card N.CappedVertex : ℤ) - Nat.card N.CappedEdge + Nat.card N.CappedFace =
    X.normalizedChi + Nat.card N.BoundaryComponent at hcap
  rw [hchi,hcard] at hcap
  exact ⟨hcard,hcap⟩

end TriComplex
end RandomThresholds
