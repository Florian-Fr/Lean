import RandomThresholds.TopologyBranchTransfer

/-! Small closed excess yields an actual redundant face, with all
normalization, branch rank and genus-zero attachment proofs supplied. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance : Fintype X.BranchEdge := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetFace c) := Fintype.ofFinite _
noncomputable local instance : Fintype X.SplitEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.Cut.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.Cut.linkSetoid) Quotient.mk_surjective
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetEdge X.cutEveryEdge c) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetVertex X.cutEveryEdge c) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryEdge) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryVertex) := Fintype.ofFinite _
local instance (c : X.CutSheetClass) : Finite ((X.cutSheet c).BoundaryComponent) :=
  Finite.of_surjective (Quotient.mk (X.cutSheet c).boundarySetoid) Quotient.mk_surjective
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryComponent) := Fintype.ofFinite _
local instance : Finite X.CutSheetClass :=
  Finite.of_surjective (Quotient.mk X.Cut.faceSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype X.CutSheetClass := Fintype.ofFinite _

abbrev Copies (e₀ : X.BranchEdge) (c : X.CutSheetClass) :=
  {q : (X.cutSheet c).BoundaryEdge // X.splitProjection q.1.1 = e₀.1}

noncomputable local instance (e₀ : X.BranchEdge) (c : X.CutSheetClass) : Fintype (X.Copies e₀ c) :=
  Fintype.ofFinite _

/-- Distinct copies of a fixed original branch edge correspond to its
distinct incident original faces. -/
theorem copy_count_sum (e₀ : X.BranchEdge) :
    ∑ c : X.CutSheetClass, Fintype.card (X.Copies e₀ c) = X.degree e₀.1 := by
  classical
  let A := (Σ c : X.CutSheetClass, X.Copies e₀ c)
  let B := {q : X.CutSide // X.splitProjection (.inr q) = e₀.1}
  let Q := {f : F // X.incident e₀.1 f}
  have witness (z : A) : ∃ r : X.CutSide, z.2.1.1.1 = .inr r := by
    rcases h : z.2.1.1.1 with e | q
    · have H := X.cutSheet_free_projects_branch z.2.1
      rw [h] at H
      exact False.elim (H e.2)
    · exact ⟨q,rfl⟩
  let toCut (z : A) : B := ⟨Classical.choose (witness z),by
    have H := z.2.2
    rw [Classical.choose_spec (witness z)] at H
    exact H⟩
  have spec (z : A) : z.2.1.1.1 = .inr (toCut z).1 := Classical.choose_spec (witness z)
  have toCut_inj : Function.Injective toCut := by
    intro a b h
    have H : a.2.1.1.1 = b.2.1.1.1 := (spec a).trans ((congrArg (fun q : B => (Sum.inr q.1 : X.SplitEdge)) h).trans (spec b).symm)
    have hc : a.1 = b.1 := a.2.1.1.2.symm.trans ((congrArg (X.Cut.edgeClass X.cutEveryEdge) H).trans b.2.1.1.2)
    rcases a with ⟨c,q⟩
    rcases b with ⟨d,r⟩
    change c = d at hc
    subst d
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (Subtype.ext H))))
  have toCut_surj : Function.Surjective toCut := by
    intro z
    let c := X.Cut.edgeClass X.cutEveryEdge (.inr z.1)
    let e : X.Cut.SheetEdge X.cutEveryEdge c := ⟨.inr z.1,rfl⟩
    have h : (X.cutSheet c).degree e = 1 :=
      (X.Cut.sheet_degree X.cutEveryEdge e).trans (X.branchCut_copy_degree z.1)
    let q : (X.cutSheet c).BoundaryEdge := ⟨e,h⟩
    let a : A := ⟨c,⟨q,z.2⟩⟩
    have H := spec a
    exact ⟨a,Subtype.ext (Sum.inr.inj H.symm)⟩
  let φ : A ≃ B := Equiv.ofBijective toCut ⟨toCut_inj,toCut_surj⟩
  let ψ : B ≃ Q := {
    toFun := fun q => ⟨q.1.1.1,q.1.1.2,q.2⟩
    invFun := fun f =>
      let i := Classical.choose f.2
      let hi := Classical.choose_spec f.2
      ⟨⟨(f.1,i),hi.symm ▸ e₀.2⟩,hi⟩
    left_inv := by
      intro q
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact X.edge_inj q.1.1.1 ((Classical.choose_spec (show X.incident e₀.1 q.1.1.1 from
          ⟨q.1.1.2,q.2⟩)).trans q.2.symm)
    right_inv := fun _ => rfl }
  have H := Fintype.card_congr (φ.trans ψ)
  rw [Fintype.card_sigma] at H
  simpa [A,Q,Fintype.card_subtype,degree] using H

/-- A genuinely redundant original face exists in every connected pure
closed triangular multigraph of Euler characteristic two with branch
excess at most three. This is the actual topological redundancy step. -/
theorem redundant_face_chi_two
    [Nonempty F] (hg : X.GraphConnected)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hχ : X.chi = 2) (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hb : (∑ e : E, (X.degree e - 2)) ≤ 3) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  let good (c : X.CutSheetClass) : Prop :=
    (X.cutSheet c).chi + (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) = 2
  let S := Finset.univ.filter good
  have hcount : X.chi + X.branchRank - 1 ≤ (S.card : ℤ) := X.genus_zero_sheet_count hg he
  have hchoose (c : X.CutSheetClass) :
      Nonempty (X.Cut.SheetFace c) := (X.Cut.sheet_dualConnected X.cutEveryEdge c).1
  have hzero (c : X.CutSheetClass) (hc : good c) (hz : X.branchRank = 0) :
      ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
        (X.start (X.boundary f 0)) (X.faceWord f) [] := by
    obtain ⟨f⟩ := hchoose c
    exact ⟨f.1,X.genus_zero_sheet_redundant c f hc (X.punctured_sheet_boundary_null_zero c f hz)⟩
  by_cases hsmall : Fintype.card X.BranchEdge ≤ 1
  · have hz := X.branch_rank_zero_of_le_one hsmall
    have hs : 0 < S.card := by rw [hχ,hz] at hcount; omega
    obtain ⟨c,hc⟩ := Finset.card_pos.mp hs
    exact hzero c (Finset.mem_filter.mp hc).2 hz
  · have hmulti : 2 ≤ Fintype.card X.BranchEdge := by omega
    have hr := X.branch_rank_one_of_multi hdeg hb hmulti
    have hs : 2 ≤ S.card := by rw [hχ,hr] at hcount; omega
    obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have gc : good c := (Finset.mem_filter.mp hc).2
    have gd : good d := (Finset.mem_filter.mp hd).2
    have hn : Nonempty X.BranchEdge := Fintype.card_pos_iff.mp (by omega)
    let e₀ := Classical.choice hn
    have hcopy := X.copy_count_sum e₀
    rw [X.branch_multi_degree_three hdeg hb hmulti e₀] at hcopy
    have hsmallcopies : Fintype.card (X.Copies e₀ c) + Fintype.card (X.Copies e₀ d) ≤ 3 := by
      have H := Finset.sum_le_sum_of_subset (s := ({c,d} : Finset X.CutSheetClass))
        (t := Finset.univ) (f := fun t => Fintype.card (X.Copies e₀ t)) (by simp)
      rw [Finset.sum_pair hcd,hcopy] at H
      exact H
    have hnone (c : X.CutSheetClass) (hc : good c) (h0 : Fintype.card (X.Copies e₀ c) = 0) :
        ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
          (X.start (X.boundary f 0)) (X.faceWord f) [] := by
      obtain ⟨f⟩ := hchoose c
      have hn (q : (X.cutSheet c).BoundaryEdge) : X.splitProjection q.1.1 ≠ e₀.1 := by
        intro h
        have H : Nonempty (X.Copies e₀ c) := ⟨⟨q,h⟩⟩
        have hp := Fintype.card_pos_iff.mpr H
        omega
      exact ⟨f.1,X.genus_zero_sheet_redundant c f hc
        (X.punctured_sheet_boundary_null_away c f hdeg hb e₀ hn)⟩
    by_cases h0c : Fintype.card (X.Copies e₀ c) = 0
    · exact hnone c gc h0c
    by_cases h0d : Fintype.card (X.Copies e₀ d) = 0
    · exact hnone d gd h0d
    have hone (c d : X.CutSheetClass) (hc : good c) (hd : good d) (hcd : c ≠ d)
        (h1 : Fintype.card (X.Copies e₀ c) = 1) :
        ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
          (X.start (X.boundary f 0)) (X.faceWord f) [] := by
      obtain ⟨f⟩ := hchoose d
      let q := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (X.Copies e₀ c)))
      have hq (r : (X.cutSheet c).BoundaryEdge) (hr : X.splitProjection r.1.1 = e₀.1) : r = q.1 := by
        have hinj : Subsingleton (X.Copies e₀ c) := Fintype.card_le_one_iff_subsingleton.mp h1.le
        exact congrArg Subtype.val (hinj.elim ⟨r,hr⟩ q)
      have hP (t : X.Cut.SheetFace c) : t.1 ∈ ({g : F | g ≠ f.1}) := by
        intro hm
        exact hcd (t.2.symm.trans ((congrArg X.Cut.faceClass hm).trans f.2))
      have hbranch (a : V) (w : List (Dart E))
          (h : (X.restrictFaces {g | g ≠ f.1}).Walk a a w)
          (hf : ∀ d ∈ w, X.degree d.1 ≠ 2) :
          WordClass.mk h = WordClass.id a :=
        X.one_copy_sheet_kills_branch c _ hP hdeg hb e₀ q.1 q.2 hq hc h hf
      exact ⟨f.1,X.genus_zero_sheet_redundant d f hd
        (X.punctured_sheet_boundary_null_of_branch d f hbranch)⟩
    by_cases h1 : Fintype.card (X.Copies e₀ c) = 1
    · exact hone c d gc gd hcd h1
    · have h1' : Fintype.card (X.Copies e₀ d) = 1 := by omega
      exact hone d c gd gc hcd.symm h1'

end TriComplex
end RandomThresholds
