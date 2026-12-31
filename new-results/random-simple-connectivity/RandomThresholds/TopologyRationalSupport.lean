import RandomThresholds.TopologyRationalCore

/-! Actual pure support of an inclusion-minimal nonzero rational cycle,
with precise transfers of triangular chain coefficients and relators. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

abbrev SupportEdge (P : Set F) := {e : E // ∃ f ∈ P, X.incident e f}
abbrev SupportVertex (P : Set F) := {v : V // ∃ e : X.SupportEdge P, ∃ b, X.endpoint e.1 b = v}

def supportComplex (P : Set F) :
    TriComplex (X.SupportVertex P) (X.SupportEdge P) P where
  endpoint e b := ⟨X.endpoint e.1 b,e,b,rfl⟩
  endpoint_ne e h := X.endpoint_ne e.1 (congrArg Subtype.val h)
  boundary f i := (⟨(X.boundary f.1 i).1,f.1,f.2,i,rfl⟩,(X.boundary f.1 i).2)
  cyclic f i := Subtype.ext (X.cyclic f.1 i)
  edge_inj f _i _j h := X.edge_inj f.1 (congrArg Subtype.val h)
  corner_inj f _i _j h := X.corner_inj f.1 (congrArg Subtype.val h)

theorem support_every_edge (P : Set F) (e : X.SupportEdge P) :
    ∃ f i, ((X.supportComplex P).boundary f i).1 = e := by
  obtain ⟨f,hf,i,hi⟩ := e.2
  exact ⟨⟨f,hf⟩,i,Subtype.ext hi⟩

theorem support_every_vertex (P : Set F) (v : X.SupportVertex P) :
    ∃ e b, (X.supportComplex P).endpoint e b = v := by
  obtain ⟨e,b,h⟩ := v.2
  exact ⟨e,b,Subtype.ext h⟩

def supportCellMap (P : Set F) : (X.supportComplex P).CellMap X where
  vertex := Subtype.val
  edge := Subtype.val
  face := Subtype.val
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _

theorem support_faceChain (P : Set F) (f : P) (e : X.SupportEdge P) :
    (X.supportComplex P).faceChain (K:=ℚ) f e = X.faceChain (K:=ℚ) f.1 e.1 := by
  classical
  rw [faceChain,faceChain,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases h : X.boundary f.1 i with ⟨k,b⟩
  cases b <;> simp [supportComplex,dartChain,Pi.single_apply,h,Subtype.ext_iff]

open Classical in
/-- Extend face coefficients by zero outside the actual support. -/
noncomputable def extendSupport (P : Set F) (x : P → ℚ) (f : F) : ℚ :=
  if h : f ∈ P then x ⟨f,h⟩ else 0

theorem boundary2_extendSupport (P : Set F) (x : P → ℚ) (e : X.SupportEdge P) :
    X.boundary2 (K:=ℚ) (extendSupport P x) e.1 = (X.supportComplex P).boundary2 (K:=ℚ) x e := by
  classical
  change (∑ f : F, extendSupport P x f • X.faceChain f) e.1 = (∑ f : P, x f • (X.supportComplex P).faceChain f) e
  rw [Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,X.support_faceChain]
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f : F => f ∈ P), extendSupport P x f * X.faceChain (K:=ℚ) f e.1 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hn
      have hf' : f ∉ P := fun H => hn (Finset.mem_filter.mpr ⟨hf,H⟩)
      simp [extendSupport,hf']
    _ = _ := by
      symm
      apply Finset.sum_bij (fun f _ => f.1)
      · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b,(Finset.mem_filter.mp hb).2⟩,Finset.mem_univ _,rfl⟩
      · intro f _
        simp [extendSupport,f.2]

theorem boundary2_extendSupport_outside (P : Set F) (x : P → ℚ) (e : E)
    (he : ¬ ∃ f ∈ P, X.incident e f) :
    X.boundary2 (K:=ℚ) (extendSupport P x) e = 0 := by
  classical
  change (∑ f : F, extendSupport P x f • X.faceChain f) e = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro f _
  by_cases h : f ∈ P
  · have hi : ¬ X.incident e f := fun hi => he ⟨f,h,hi⟩
    simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff f e).mpr hi,smul_zero]
  · simp [extendSupport,h]

theorem extendSupport_cycle (P : Set F) (x : ((X.supportComplex P).boundary2 (K:=ℚ)).ker) :
    X.boundary2 (K:=ℚ) (extendSupport P x.1) = 0 := by
  classical
  funext e
  by_cases h : ∃ f ∈ P, X.incident e f
  · exact (X.boundary2_extendSupport P x.1 ⟨e,h⟩).trans (congrFun (LinearMap.mem_ker.mp x.2) ⟨e,h⟩)
  · exact X.boundary2_extendSupport_outside P x.1 e h

/-- Choose an inclusion-minimal nonzero actual rational two-cycle by
minimizing the finite count of its nonzero coefficients. -/
theorem exists_minimal_support_cycle (h : (X.boundary2 (K:=ℚ)).ker ≠ ⊥) :
    ∃ x : (X.boundary2 (K:=ℚ)).ker, x ≠ 0 ∧
      ∀ y : (X.boundary2 (K:=ℚ)).ker, y ≠ 0 →
        (Finset.univ.filter (fun f => x.1 f ≠ 0)).card ≤
        (Finset.univ.filter (fun f => y.1 f ≠ 0)).card := by
  classical
  obtain ⟨w,hw⟩ := (Submodule.exists_mem_ne_zero_of_ne_bot h)
  let z : (X.boundary2 (K:=ℚ)).ker := ⟨w,hw.1⟩
  have hne : z ≠ 0 := fun h => hw.2 (congrArg Subtype.val h)
  let P (n : ℕ) : Prop := ∃ x : (X.boundary2 (K:=ℚ)).ker,
    x ≠ 0 ∧ (Finset.univ.filter (fun f => x.1 f ≠ 0)).card = n
  have hn : ∃ n, P n := ⟨_,z,hne,rfl⟩
  obtain ⟨x,hx,hcard⟩ := Nat.find_spec hn
  refine ⟨x,hx,?_⟩
  intro y hy
  rw [hcard]
  exact Nat.find_min' hn ⟨y,hy,rfl⟩

/-- The actual pure support of the chosen minimal cycle is a genuine
rational minimal core. -/
theorem minimal_support_is_core (x : (X.boundary2 (K:=ℚ)).ker) (hx : x ≠ 0)
    (hm : ∀ y : (X.boundary2 (K:=ℚ)).ker, y ≠ 0 →
        (Finset.univ.filter (fun f => x.1 f ≠ 0)).card ≤
        (Finset.univ.filter (fun f => y.1 f ≠ 0)).card) :
    (X.supportComplex {f | x.1 f ≠ 0}).IsMinimalRationalCore := by
  classical
  let P : Set F := {f | x.1 f ≠ 0}
  let Z := X.supportComplex P
  let x' : P → ℚ := fun f => x.1 f.1
  have hext : extendSupport P x' = x.1 := by
    funext f
    by_cases h : x.1 f = 0
    · simp [P,extendSupport,h]
    · simp [P,extendSupport,h,x']
  have hz : Z.boundary2 (K:=ℚ) x' = 0 := by
    funext e
    rw [← X.boundary2_extendSupport P x' e,hext,LinearMap.mem_ker.mp x.2]
    rfl
  let z : (Z.boundary2 (K:=ℚ)).ker := ⟨x',LinearMap.mem_ker.mpr hz⟩
  have hne : z ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    have h0 : x' = 0 := congrArg Subtype.val h
    rw [← hext,h0]
    funext f
    simp [extendSupport]
  refine ⟨⟨z,hne⟩,?_⟩
  intro y hy f hf
  let y' : (X.boundary2 (K:=ℚ)).ker :=
    ⟨extendSupport P y.1,LinearMap.mem_ker.mpr (X.extendSupport_cycle P y)⟩
  have hy' : y' ≠ 0 := by
    intro H
    apply hy
    apply Subtype.ext
    funext g
    have H' := congrArg (fun z : (X.boundary2 (K:=ℚ)).ker => z.1 g.1) H
    simpa [y',extendSupport,g.2] using H'
  have hsub : Finset.univ.filter (fun f : F => y'.1 f ≠ 0) ⊆
      Finset.univ.filter (fun f : F => x.1 f ≠ 0) := by
    intro g hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra h
    exact (Finset.mem_filter.mp hg).2 (by simp [y',extendSupport,P,h])
  have hneq : Finset.univ.filter (fun f : F => y'.1 f ≠ 0) ≠
      Finset.univ.filter (fun f : F => x.1 f ≠ 0) := by
    intro H
    have hf' : f.1 ∈ Finset.univ.filter (fun g : F => x.1 g ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.2⟩
    rw [← H] at hf'
    exact (Finset.mem_filter.mp hf').2 (by simp [y',extendSupport,hf])
  exact (not_lt_of_ge (hm y' hy')) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩))

/-- A redundant face in a pure sub-support gives a redundant original
face by projecting its actual van Kampen relation. -/
theorem support_redundancy_descends (P : Set F) (f : P)
    (h : ((X.supportComplex P).restrictFaces {g | g ≠ f}).PathRel
       ((X.supportComplex P).start ((X.supportComplex P).boundary f 0))
       ((X.supportComplex P).start ((X.supportComplex P).boundary f 0))
       ((X.supportComplex P).faceWord f) []) :
    (X.restrictFaces {g | g ≠ f.1}).PathRel (X.start (X.boundary f.1 0))
      (X.start (X.boundary f.1 0)) (X.faceWord f.1) [] := by
  let A := X.supportComplex P
  let Z := A.restrictFaces {g | g ≠ f}
  let Y := X.restrictFaces {g | g ≠ f.1}
  let g : Z.CellMap Y := {
    vertex := Subtype.val
    edge := Subtype.val
    face := fun t => ⟨t.1.1,fun ht => t.2 (Subtype.ext ht)⟩
    endpoint_comm := fun _ _ => rfl
    boundary_comm := fun _ _ => rfl }
  have he := WordClass.sound h
  have H := congrArg (g.toVertexWordMorphism.mapClass
    (a:=A.start (A.boundary f 0)) (b:=A.start (A.boundary f 0))) he
  rw [VertexWordMorphism.mapClass_mk,VertexWordMorphism.mapClass_mk] at H
  change Z.evalMappedWord Y g.vertex g.dartClass _ _ =
      Z.evalMappedWord Y g.vertex g.dartClass _ _ at H
  rw [g.evalMapped_eq,g.evalMapped_eq] at H
  have Hr := Quotient.exact H
  change Y.PathRel (X.start (X.boundary f.1 0)) (X.start (X.boundary f.1 0))
    ((A.faceWord f).map g.dart) (([] : List (Dart (X.SupportEdge P))).map g.dart) at Hr
  have h' : (A.faceWord f).map g.dart = X.faceWord f.1 := by rfl
  rw [h',List.map_nil] at Hr
  exact Hr

/-- Flag model: every nonzero rational cycle has some face which is
already redundant in the full actual complex, provided every nonempty
pure support has e <= 3(v-1). -/
theorem flag_rational_cycle_redundancy
    (hdense : ∀ P : Set F, P.Nonempty →
      (Fintype.card (X.SupportEdge P) : ℤ) ≤ 3 * ((Fintype.card (X.SupportVertex P) : ℤ)-1))
    (h : (X.boundary2 (K:=ℚ)).ker ≠ ⊥) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  obtain ⟨x,hx,hm⟩ := X.exists_minimal_support_cycle h
  let P : Set F := {f | x.1 f ≠ 0}
  let Z := X.supportComplex P
  let : Fintype Z.NormalVertex := Fintype.ofSurjective (Quotient.mk Z.linkSetoid) Quotient.mk_surjective
  have hp : P.Nonempty := by
    by_contra hn
    apply hx
    apply Subtype.ext
    funext f
    by_contra H
    exact hn ⟨f,H⟩
  have hcore := X.minimal_support_is_core x hx hm
  obtain ⟨f,hf⟩ := Z.rational_minimal_flag_redundant hcore
    (X.support_every_edge P) (X.support_every_vertex P) (hdense P hp)
  exact ⟨f.1,X.support_redundancy_descends P f hf⟩

/-- LM model: every nonzero rational cycle supplies a redundant original
face if every nonempty pure support has f < 2v. -/
theorem lm_rational_cycle_redundancy
    (hdense : ∀ P : Set F, P.Nonempty →
      (Fintype.card P : ℤ) < 2 * (Fintype.card (X.SupportVertex P) : ℤ))
    (h : (X.boundary2 (K:=ℚ)).ker ≠ ⊥) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  obtain ⟨x,hx,hm⟩ := X.exists_minimal_support_cycle h
  let P : Set F := {f | x.1 f ≠ 0}
  let Z := X.supportComplex P
  let : Fintype Z.NormalVertex := Fintype.ofSurjective (Quotient.mk Z.linkSetoid) Quotient.mk_surjective
  have hp : P.Nonempty := by
    by_contra hn
    apply hx
    apply Subtype.ext
    funext f
    by_contra H
    exact hn ⟨f,H⟩
  have hcore := X.minimal_support_is_core x hx hm
  obtain ⟨f,hf⟩ := Z.rational_minimal_lm_redundant hcore
    (X.support_every_edge P) (X.support_every_vertex P) (hdense P hp)
  exact ⟨f.1,X.support_redundancy_descends P f hf⟩

end TriComplex
end RandomThresholds
