module

public import TopComb.SimpleHomotopyTypes.Suspensions
import TopComb.Homotopy.RelUpgrade
import TopComb.Nerve.Gluing

/-!
# Homotopies relative to a cone

* `TopComb.SimpleHomotopy.homotopicRel_of_homotopic`: two homotopic maps to a simply connected space
  that agree on a contractible closed set with the homotopy extension property are homotopic
  relative to this set;
* `TopComb.SimpleHomotopy.isNull_of_cones`: let `a`, `b`, `c` be three cones over `P` that are
  mapped to a simply connected space. If the maps of the suspensions formed by `a`, `b` and by
  `a`, `c` are homotopic, then the map of the suspension formed by `b`, `c` is homotopic to a
  constant map;
* `TopComb.SimpleHomotopy.homotopic_of_joined`: maps of a discrete space are homotopic if their
  values are joined by paths.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike Topology
open Set TauCeti

local notation "I" => unitInterval

namespace TopComb.SimpleHomotopy

/-- Two homotopic maps to a simply connected space that agree on a contractible closed set with the
homotopy extension property are homotopic relative to this set. -/
theorem homotopicRel_of_homotopic {X : Type} {Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [SimplyConnectedSpace Z] {A : Set X} (hA : IsClosed A) (hA' : HasHomotopyExtensionProperty A)
    [ContractibleSpace A] {f g : C(X, Z)} (hfg : ∀ a ∈ A, f a = g a) (h : f.Homotopic g) :
    f.HomotopicRel g A := by
  classical
  obtain ⟨H⟩ := h
  obtain ⟨q₀, ⟨c⟩⟩ := id_nullhomotopic A
  obtain ⟨K, hK0, hK1, hK⟩ := exists_loop_nullhomotopy (Z := Z) c.toContinuousMap
    (fun q => c.apply_zero q) q₀ (fun q => c.apply_one q)
    (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap ⟨Subtype.val, continuous_subtype_val⟩))
    (fun q => H.apply_zero q.1) (fun q => (H.apply_one q.1).trans (hfg q.1 q.2).symm)
  let E : Set (I × X) := ({0, 1} : Set I) ×ˢ univ ∪ univ ×ˢ A
  have hE : HasHomotopyExtensionProperty E := hA'.zero_one_prod_univ_union_univ_prod hA
  have hE' : IsClosed E := ((Set.toFinite _).isClosed.prod isClosed_univ).union
    (isClosed_univ.prod hA)
  let bF : I × (I × X) → Z := fun p => if hp : p.2.2 ∈ A then K (p.1, (p.2.1, ⟨p.2.2, hp⟩))
    else H (p.2.1, p.2.2)
  have hb₁ : ContinuousOn bF {p | p.2.2 ∈ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun p : {p : I × (I × X) | p.2.2 ∈ A} =>
        K (p.1.1, (p.1.2.1, ⟨p.1.2.2, p.2⟩)) := by fun_prop
    refine h.congr fun p => ?_
    have hp : p.1.2.2 ∈ A := p.2
    change _ = bF p.1
    simp only [bF, hp, dite_true]
  have hb₂ : ContinuousOn bF {p | p.2.1 = 0 ∨ p.2.1 = 1} := by
    refine (H.continuous.comp continuous_snd).continuousOn.congr fun p hp => ?_
    by_cases hpA : p.2.2 ∈ A
    · refine (dite_eq_left hpA).trans ?_
      rcases p with ⟨s, t, x⟩
      rcases hp with rfl | rfl
      · exact ((hK s ⟨x, hpA⟩).1).trans (H.apply_zero x).symm
      · exact ((hK s ⟨x, hpA⟩).2).trans ((hfg x hpA).trans (H.apply_one x).symm)
    · exact dite_eq_right hpA
  have hb : ContinuousOn bF {p | p.2 ∈ E} := by
    have h₁ : IsClosed {p : I × (I × X) | p.2.2 ∈ A} := hA.preimage (by fun_prop)
    have h₂ : IsClosed {p : I × (I × X) | p.2.1 = 0 ∨ p.2.1 = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)
    refine (hb₁.union_of_isClosed hb₂ h₁ h₂).mono fun p hp => ?_
    rcases hp with hp | hp
    · exact .inr (by simpa using hp.1)
    · exact .inl hp.2
  let B : C(I × E, Z) := ⟨fun p => bF (p.1, p.2.1), hb.comp_continuous (by fun_prop) fun p => p.2.2⟩
  obtain ⟨G, -, hG⟩ := hE.exists_extension_of_isClosed hE' H.toContinuousMap B (fun p => by
    change bF (0, p.1) = H p.1
    by_cases hpA : p.1.2 ∈ A
    · exact (dite_eq_left hpA).trans (hK0 _)
    · exact dite_eq_right hpA)
  have hG0 : ∀ x, G (1, (0, x)) = f x := fun x => by
    refine (hG 1 ⟨(0, x), .inl ⟨by simp, mem_univ _⟩⟩).trans ?_
    by_cases hx : x ∈ A
    · exact (dite_eq_left hx).trans (hK 1 ⟨x, hx⟩).1
    · exact (dite_eq_right hx).trans (H.apply_zero x)
  have hG1 : ∀ x, G (1, (1, x)) = g x := fun x => by
    refine (hG 1 ⟨(1, x), .inl ⟨by simp, mem_univ _⟩⟩).trans ?_
    by_cases hx : x ∈ A
    · exact ((dite_eq_left hx).trans (hK 1 ⟨x, hx⟩).2).trans (hfg x hx)
    · exact (dite_eq_right hx).trans (H.apply_one x)
  refine ⟨⟨⟨⟨fun p => G (1, p), by fun_prop⟩, hG0, hG1⟩, fun t x hx => ?_⟩⟩
  exact (hG 1 ⟨(t, x), .inr ⟨mem_univ _, hx⟩⟩).trans ((dite_eq_left hx).trans (hK1 _))

/-- Maps of a discrete space are homotopic if their values are joined by paths. -/
theorem homotopic_of_joined {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [DiscreteTopology X] {f g : C(X, Z)} (h : ∀ x, Joined (f x) (g x)) : f.Homotopic g := by
  let γ : ∀ x, Path (f x) (g x) := fun x => (h x).some
  exact ⟨⟨⟨fun p => γ p.2 p.1, continuous_prod_of_discrete_right.2 fun x => (γ x).continuous⟩,
    fun x => (γ x).source, fun x => (γ x).target⟩⟩

/-! ### Points of polyhedra -/

section Points

variable {α β : Type} [DecidableEq β] {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex β}

theorem exists_polyMap_eq {f : α → β} (hf : Function.Injective f) (h : MapsFaces f K L)
    {z : Poly L} (hz : z.1.1.support ∈ K.map f) : ∃ y, polyMap f h y = z := by
  let e := relabelHomeomorph K ⟨f, hf⟩
  refine ⟨e.symm ⟨z.1, hz⟩, poly_ext ((polyMap_val _ _ _).trans ?_)⟩
  refine (relabelingHomeomorph_val K ⟨f, hf⟩ (le_top _) (le_top _) (e.symm ⟨z.1, hz⟩)).symm.trans ?_
  exact congrArg (fun y : Poly (K.map f) => y.1.1) (e.apply_symm_apply ⟨z.1, hz⟩)

omit [DecidableEq β] in
theorem eq_of_support_eq_singleton {x y : Poly K} {v : α} (hx : x.1.1.support = {v})
    (hy : y.1.1.support = {v}) : x = y := by
  have key : ∀ z : Poly K, z.1.1.support = {v} → z.1.1 = Finsupp.single v 1 := fun z hz => by
    have h₁ := Realization.sum_eq_one _ z.1
    obtain ⟨-, h₂⟩ := Finsupp.support_eq_singleton.1 hz
    rw [Finsupp.sum, hz, Finset.sum_singleton] at h₁
    rw [h₂, h₁]
  exact poly_ext ((key x hx).trans (key y hy).symm)

/-- The polyhedron of a finite complex of dimension at most `0` is discrete. -/
theorem discreteTopology_poly [Finite α] (h : ∀ s ∈ K, s.card ≤ 1) : DiscreteTopology (Poly K) := by
  have : Finite (Poly K) := Finite.of_injective (fun x : Poly K => x.1.1.support) fun x y hxy => by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1
      (le_antisymm (h _ x.2) (Finset.card_pos.2 (nonempty_of_mem x.2)))
    exact eq_of_support_eq_singleton hv
      ((show y.1.1.support = x.1.1.support from hxy.symm).trans hv)
  infer_instance

/-- Maps of complexes of dimension at most `0` to path connected spaces are homotopic to constant
maps. -/
theorem isNull_of_card_le_one [Finite α] (h : ∀ s ∈ K, s.card ≤ 1) {Z : Type*} [TopologicalSpace Z]
    [PathConnectedSpace Z] (θ : Cls (Poly K) Z) : IsNull θ := by
  have := discreteTopology_poly h
  obtain ⟨f, rfl⟩ := exists_cls θ
  obtain ⟨z⟩ := PathConnectedSpace.nonempty (X := Z)
  exact ⟨z, SimpleHomotopy.cls_eq.2 (homotopic_of_joined fun x => PathConnectedSpace.joined _ _)⟩

end Points

/-! ### Three cones -/

section Cones

variable {π : Type} [DecidableEq π] {P : AbstractSimplicialComplex π}

/-- The cone in the suspension with the first suspension point as apex. -/
def firstCone (P : AbstractSimplicialComplex π) : PreAbstractSimplicialComplex (π ⊕ Bool) where
  faces := {s | s ∈ susp' P ∧ .inr false ∉ s}
  isRelLowerSet_faces := fun _ hs => ⟨nonempty_of_mem hs.1, fun _ hts ht =>
    ⟨mem_of_subset hs.1 hts ht, fun h => hs.2 (hts h)⟩⟩

omit [DecidableEq π] in
theorem insert_mem_susp [DecidableEq π] {s : Finset (π ⊕ Bool)} (hs : s ∈ susp' P) {b : Bool}
    (hb : .inr (!b) ∉ s) : insert (.inr b) s ∈ susp' P := by
  have h₅ : ∀ c ∈ (insert (.inr b) s).toRight, c = b := fun c hc => by
    rcases Finset.mem_insert.1 (Finset.mem_toRight.1 hc) with h | h
    · exact Sum.inr_injective h
    · by_contra hcb
      exact hb (Bool.eq_not.2 hcb ▸ h)
  refine ⟨Finset.insert_nonempty _ _, ?_, fun c hc c' hc' => (h₅ c hc).trans (h₅ c' hc').symm⟩
  rw [Finset.toLeft_insert_inr]
  exact hs.2.1

instance contractibleSpace_firstCone : ContractibleSpace
    {x : Poly (susp' P) | x.1.1.support ∈ firstCone P} := by
  have h : IsCone (firstCone P) (.inr true) :=
    ⟨⟨(susp P).singleton_mem _, by simp⟩, fun s hs => ⟨insert_mem_susp hs.1 hs.2, fun h =>
      (Finset.mem_insert.1 h).elim (by simp) hs.2⟩⟩
  have := contractibleSpace_poly_top_of_isCone h
  let e : Poly (firstCone P) ≃ₜ {x : Poly (susp' P) | x.1.1.support ∈ firstCone P} :=
    { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2⟩
      invFun := fun q => ⟨q.1.1, q.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.symm.toHomotopyEquiv.contractibleSpace

/-- The exchange of the suspension points. -/
def flip : π ⊕ Bool → π ⊕ Bool := Sum.map id not

theorem mapsFaces_flip : MapsFaces (flip (π := π)) (susp' P) (susp' P) := fun s hs => by
  have h₁ : (s.image flip).toLeft = s.toLeft := by ext; simp [flip]
  refine ⟨hs.1.image _, h₁ ▸ hs.2.1, fun b hb b' hb' => ?_⟩
  have h₂ : ∀ b, b ∈ (s.image flip).toRight → (!b) ∈ s.toRight := fun b hb => by
    simpa [flip] using hb
  exact Bool.not_inj (hs.2.2 _ (h₂ b hb) _ (h₂ b' hb'))

/-- **Three cones.** Let `g₁`, `g₂`, `g₃` be maps of the suspension of `P` to a simply connected
space. If `g₁` and `g₂` agree on the first cone and are homotopic, and if `g₃` is given by the
second cone of `g₁` on the first cone and by the second cone of `g₂` on the second cone, then `g₃`
is homotopic to a constant map. -/
theorem isNull_of_cones [Finite π] {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    {g₁ g₂ g₃ : C(Poly (susp' P), Z)}
    (h₁₂ : ∀ x, .inr false ∉ x.1.1.support → g₁ x = g₂ x) (h : g₁.Homotopic g₂)
    (h₃₁ : ∀ x, .inr false ∉ x.1.1.support → g₃ x = g₁ (polyMap flip mapsFaces_flip x))
    (h₃₂ : ∀ x, .inr true ∉ x.1.1.support → g₃ x = g₂ x) : IsNull (cls g₃) := by
  classical
  let A : Set (Poly (susp' P)) := {x | x.1.1.support ∈ firstCone P}
  have hA : IsClosed A :=
    (isClosed_setOf_support_mem (le_top (firstCone P))).preimage continuous_subtype_val
  have hmem : ∀ x : Poly (susp' P), x ∈ A ↔ .inr false ∉ x.1.1.support := fun x =>
    ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  obtain ⟨H⟩ := homotopicRel_of_homotopic hA (hasHomotopyExtensionProperty_support_mem _ _)
    (fun a ha => h₁₂ a ((hmem a).1 ha)) h
  let F : C(Poly (susp' P), Poly (susp' P)) := polyMap flip mapsFaces_flip
  have hF : ∀ x : Poly (susp' P), .inr false ∉ x.1.1.support → .inr true ∉ x.1.1.support →
      F x = x := fun x h h' => poly_ext <| by
    refine (polyMap_val _ _ _).trans ?_
    conv_rhs => rw [← Finsupp.mapDomain_id (v := x.1.1)]
    refine Finsupp.mapDomain_congr fun v hv => ?_
    rcases v with a | b | b
    · rfl
    · exact (h hv).elim
    · exact (h' hv).elim
  let B : Set (Poly (susp' P)) := {x | .inr true ∉ x.1.1.support}
  have hB : IsClosed B := by
    have h : B = {x | x.1.1 (.inr true) = 0} := by
      ext x
      exact Finsupp.notMem_support_iff
    rw [h]
    exact isClosed_eq (((_root_.continuous_apply _).comp
      (continuous_realization_coe _)).comp continuous_subtype_val)
      continuous_const
  have hAB : ∀ x, x ∈ A ∨ x ∈ B := fun x => by
    by_contra h
    rw [not_or, hmem, not_not] at h
    have h₁ : (Sum.inr true : π ⊕ Bool) ∈ x.1.1.support := not_not.1 h.2
    simpa using x.2.2.2 _ (Finset.mem_toRight.2 h.1) _ (Finset.mem_toRight.2 h₁)
  let G : I × Poly (susp' P) → Z := fun p => if p.2 ∈ A then H (p.1, F p.2) else g₂ p.2
  have hGB : ∀ p, p.2 ∈ B → G p = g₂ p.2 := fun p hp => by
    by_cases hpA : p.2 ∈ A
    · refine (ite_eq_left hpA).trans ?_
      rw [hF p.2 ((hmem _).1 hpA) hp, H.eq_fst p.1 hpA]
      exact h₁₂ _ ((hmem _).1 hpA)
    · exact ite_eq_right hpA
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    have h₁ : ContinuousOn G {p | p.2 ∈ A} :=
      (show Continuous fun p : I × Poly (susp' P) => H (p.1, F p.2) by fun_prop).continuousOn.congr
        fun p hp => ite_eq_left hp
    have h₂ : ContinuousOn G {p | p.2 ∈ B} :=
      (g₂.continuous.comp continuous_snd).continuousOn.congr hGB
    exact (h₁.union_of_isClosed h₂ (hA.preimage continuous_snd) (hB.preimage continuous_snd)).mono
      fun p _ => hAB p.2
  -- the end of the homotopy factors through the second cone
  let r : π ⊕ Bool → π ⊕ Bool := Sum.map id fun _ => false
  have hr : MapsFaces r (susp' P) (susp' P) := fun s hs => by
    have h₁ : (s.image r).toLeft = s.toLeft := by ext; simp [r]
    have h₂ : ∀ b ∈ (s.image r).toRight, b = false := fun b hb => by
      obtain ⟨a | a, -, ha⟩ := Finset.mem_image.1 (Finset.mem_toRight.1 hb)
      · simp [r] at ha
      · exact (Sum.inr_injective ha).symm
    exact ⟨hs.1.image _, h₁ ▸ hs.2.1, fun b hb b' hb' => (h₂ b hb).trans (h₂ b' hb').symm⟩
  have hr' : ∀ x, G (1, x) = g₂ (polyMap r hr x) := fun x => by
    by_cases hx : x ∈ A
    · refine (ite_eq_left hx).trans ((H.apply_one _).trans (congrArg g₂ (poly_ext ?_)))
      refine (polyMap_val _ _ _).trans (.trans ?_ (polyMap_val _ _ _).symm)
      refine Finsupp.mapDomain_congr fun v hv => ?_
      rcases v with a | b | b
      · rfl
      · exact ((hmem x).1 hx hv).elim
      · rfl
    · have hxB := (hAB x).resolve_left hx
      refine (hGB (1, x) hxB).trans (congrArg g₂ (poly_ext ?_))
      refine .trans ?_ (polyMap_val _ _ _).symm
      conv_lhs => rw [← Finsupp.mapDomain_id (v := x.1.1)]
      refine Finsupp.mapDomain_congr fun v hv => ?_
      rcases v with a | b | b
      · rfl
      · rfl
      · exact (hxB hv).elim
  have hc : MapsFaces (fun _ => .inr false : π ⊕ Bool → π ⊕ Bool) (susp' P) (susp' P) :=
    fun s hs => by
      rw [Finset.image_const (nonempty_of_mem hs)]
      exact (susp P).singleton_mem _
  obtain ⟨p₀, hp₀⟩ := exists_support_eq (S := susp' P) ((susp P).singleton_mem (.inr false))
  have hnull : IsNull (cls (polyMap r hr)) := by
    refine ⟨p₀, (cls_polyMap_eq finite_susp hr hc fun σ hσ => ?_).trans (congrArg cls
      (ContinuousMap.ext fun x => eq_of_support_eq_singleton ?_ hp₀))⟩
    · rw [Finset.image_const (nonempty_of_mem hσ), Finset.union_comm]
      refine insert_mem_susp (hr σ hσ) fun h => ?_
      obtain ⟨a | a, -, ha⟩ := Finset.mem_image.1 h <;> simp [r] at ha
    · rw [support_polyMap, Finset.image_const (nonempty_of_mem ((mem_poly ..).1 x.2))]
  have h₁ : cls g₃ = cls g₂ ⊚ cls (polyMap r hr) := by
    refine SimpleHomotopy.cls_eq.2 ⟨⟨⟨G, hG⟩, fun x => ?_, hr'⟩⟩
    by_cases hx : x ∈ A
    · exact (ite_eq_left hx).trans ((H.apply_zero _).trans (h₃₁ x ((hmem x).1 hx)).symm)
    · have hxB := (hAB x).resolve_left hx
      exact (hGB (0, x) hxB).trans (h₃₂ x hxB).symm
  rw [h₁]
  exact hnull.comp_left _

end Cones

end TopComb.SimpleHomotopy
