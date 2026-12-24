module

public import TopComb.Cohomology.BorelDimension.JoinThom
public import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial

/-!
# Lifting maps of contractible compact spaces to Milnor's join

Let `G` be a topological group and `EG → BG` the orbit map of Milnor's countable join. The pullback
of `EG` along a map `σ : K → BG` is locally trivial. If `K` is a contractible compact Hausdorff
space, for instance a simplex, `σ` therefore lifts to `EG` (`TopComb.JoinBorel.exists_lift`). Two
lifts differ by a continuous function `K → G` (`TopComb.JoinBorel.exists_continuous_smul_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TauCeti MulAction Bundle

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The point of `EG` over `b` with the `i`-th label `g`. -/
def columnSection (i : ℕ) (z : MilnorJoin.Base G × G) : MilnorJoin G :=
  (z.2 * (columnLabel i z.1.out)⁻¹) • z.1.out

omit [TopologicalSpace G] in
theorem mk_columnSection (i : ℕ) (z : MilnorJoin.Base G × G) :
    (Quotient.mk _ (columnSection i z) : MilnorJoin.Base G) = z.1 :=
  (Quotient.sound (s := orbitRel G (MilnorJoin G)) ⟨_, rfl⟩).trans (Quotient.out_eq z.1)

omit [TopologicalSpace G] in
theorem columnSection_mk {i : ℕ} {e : MilnorJoin G} (h : 0 < e.weight i) (g : G) :
    columnSection i (Quotient.mk _ e, g) = (g * (columnLabel i e)⁻¹) • e := by
  obtain ⟨a, ha⟩ : ∃ a : G, a • e = (Quotient.mk (orbitRel G (MilnorJoin G)) e).out :=
    Quotient.mk_out (s := orbitRel G (MilnorJoin G)) e
  rw [columnSection, ← ha, columnLabel_smul h, smul_smul]
  congr 1
  group

omit [TopologicalSpace G] in
theorem columnLabel_columnSection {i : ℕ} {b : MilnorJoin.Base G} (hb : b ∈ columnSet G i) (g : G) :
    columnLabel i (columnSection i (b, g)) = g := by
  have h : 0 < b.out.weight i := by
    rw [← Quotient.out_eq b] at hb
    exact hb
  rw [columnSection, columnLabel_smul h, inv_mul_cancel_right]

omit [TopologicalSpace G] in
theorem columnSection_columnLabel {i : ℕ} {e : MilnorJoin G} (h : 0 < e.weight i) :
    columnSection i (Quotient.mk _ e, columnLabel i e) = e := by
  rw [columnSection_mk h, mul_inv_cancel, one_smul]

variable [IsTopologicalGroup G]

theorem continuous_columnSection (i : ℕ) :
    Continuous fun z : columnSet G i × G ↦ columnSection i (z.1.1, z.2) := by
  have hq := (isOpenQuotientMap_restrictPreimage (isOpenQuotientMap_quotientMk
    (Γ := G) (T := MilnorJoin G)) (columnSet G i)).prodMap (IsOpenQuotientMap.id (X := G))
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have h (e : Quotient.mk (orbitRel G (MilnorJoin G)) ⁻¹' columnSet G i) : 0 < e.1.weight i := e.2
  have hc : Continuous fun z : (Quotient.mk (orbitRel G (MilnorJoin G)) ⁻¹' columnSet G i) × G ↦
      (z.2 * (columnLabel i z.1.1)⁻¹) • z.1.1 :=
    (continuous_snd.mul ((continuous_columnLabel i).comp ((continuous_subtype_val.comp
      continuous_fst).subtype_mk fun z ↦ h z.1)).inv).smul
        (continuous_subtype_val.comp continuous_fst)
  exact hc.congr fun z ↦ (columnSection_mk (h z.1) z.2).symm

section Lift

variable {K : Type} [TopologicalSpace K] (σ : C(K, MilnorJoin.Base G))

/-- The pullback of `EG` along a map to `BG`. -/
abbrev LiftSpace : Type := {x : K × MilnorJoin G // σ x.1 = Quotient.mk _ x.2}

/-- The trivialization of the pullback of `EG` over the points with nonzero `i`-th coordinate. -/
def liftTrivialization (i : ℕ) : Trivialization G fun x : LiftSpace σ ↦ x.1.1 where
  toFun x := (x.1.1, columnLabel i x.1.2)
  invFun z := ⟨(z.1, columnSection i (σ z.1, z.2)), (mk_columnSection i (σ z.1, z.2)).symm⟩
  source := (fun x : LiftSpace σ ↦ x.1.1) ⁻¹' (σ ⁻¹' columnSet G i)
  target := (σ ⁻¹' columnSet G i) ×ˢ univ
  baseSet := σ ⁻¹' columnSet G i
  map_source' _ hx := ⟨hx, trivial⟩
  map_target' _ hz := hz.1
  left_inv' x hx := Subtype.ext (Prod.ext rfl (by
    have h : 0 < x.1.2.weight i := by
      have hx' : σ x.1.1 ∈ columnSet G i := hx
      rw [x.2] at hx'
      exact hx'
    refine (congrArg (fun b ↦ columnSection i (b, columnLabel i x.1.2)) x.2).trans ?_
    exact columnSection_columnLabel h))
  right_inv' z hz := Prod.ext rfl (columnLabel_columnSection hz.1 z.2)
  open_source := ((isOpen_columnSet i).preimage σ.continuous).preimage
    (continuous_fst.comp continuous_subtype_val)
  open_target := ((isOpen_columnSet i).preimage σ.continuous).prod isOpen_univ
  open_baseSet := (isOpen_columnSet i).preimage σ.continuous
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl
  continuousOn_toFun := by
    refine ContinuousOn.prodMk (continuous_fst.comp continuous_subtype_val).continuousOn ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_columnLabel i).comp (Continuous.subtype_mk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) fun x ↦ ?_)
    have hx' : σ x.1.1.1 ∈ columnSet G i := x.2
    rw [x.1.2] at hx'
    exact hx'
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk ?_) _
    exact (continuous_columnSection i).comp ((Continuous.subtype_mk (σ.continuous.comp
      (continuous_fst.comp continuous_subtype_val)) fun z ↦ z.2.1).prodMk
        (continuous_snd.comp continuous_subtype_val))

/-- **Lifts.** Every map of a contractible compact Hausdorff space to `BG` lifts to `EG`. -/
theorem exists_lift [CompactSpace K] [T2Space K] [ContractibleSpace K] :
    ∃ e : C(K, MilnorJoin G), ∀ t, (Quotient.mk _ (e t) : MilnorJoin.Base G) = σ t := by
  have h := hasHomotopyLiftingProperty_of_exists_trivialization (p := fun x : LiftSpace σ ↦ x.1.1)
    (fun t ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_columnSet (G := G) ▸ mem_univ (σ t))
      exact ⟨liftTrivialization σ i, hi⟩) K
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic K).1 inferInstance
  let x₀ : LiftSpace σ := ⟨(v, (σ v).out), (Quotient.out_eq _).symm⟩
  obtain ⟨L, hL, -⟩ := h (.const K x₀) H.symm.toContinuousMap fun a ↦ H.symm.map_zero_left a
  refine ⟨⟨fun a ↦ (L (1, a)).1.2, by fun_prop⟩, fun a ↦ (L (1, a)).2.symm.trans ?_⟩
  refine congrArg σ ((congrFun hL (1, a)).trans ?_)
  exact H.symm.map_one_left a

omit σ in
/-- Two lifts of the same map differ by a continuous function to `G`. -/
theorem exists_continuous_smul_eq (e e' : C(K, MilnorJoin G))
    (h : ∀ t, (Quotient.mk _ (e t) : MilnorJoin.Base G) = Quotient.mk _ (e' t)) :
    ∃ γ : C(K, G), ∀ t, γ t • e t = e' t := by
  have h₀ (t : K) : ∃ g : G, g • e t = e' t := Quotient.exact (h t).symm
  choose γ hγ using h₀
  have hγ' (i : ℕ) (t : K) (ht : 0 < (e t).weight i) :
      γ t = columnLabel i (e' t) * (columnLabel i (e t))⁻¹ := by
    rw [← hγ, columnLabel_smul ht, mul_inv_cancel_right]
  refine ⟨⟨γ, continuous_iff_continuousAt.2 fun t ↦ ?_⟩, hγ⟩
  obtain ⟨i, hi⟩ := (e t).exists_pos
  let U : Set K := {t | 0 < (e t).weight i}
  have hU : IsOpen U := isOpen_Ioi.preimage ((MilnorJoin.continuous_weight i).comp e.continuous)
  have hU' (t : U) : 0 < (e' t).weight i := by
    rw [← hγ]
    exact t.2
  refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hi)
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun t : U ↦ columnLabel i (e' t) * (columnLabel i (e t))⁻¹ :=
    ((continuous_columnLabel i).comp ((e'.continuous.comp continuous_subtype_val).subtype_mk
      hU')).mul ((continuous_columnLabel i).comp ((e.continuous.comp
        continuous_subtype_val).subtype_mk fun t ↦ t.2)).inv
  exact hc.congr fun t ↦ (hγ' i t.1 t.2).symm

end Lift

end TopComb.JoinBorel
