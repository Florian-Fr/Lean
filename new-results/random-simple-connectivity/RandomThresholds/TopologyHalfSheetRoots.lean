import RandomThresholds.TopologyHalfRootPaths
import RandomThresholds.TopologySheetBoundaryComponents
import RandomThresholds.PruningRootForest

/-! Actual root sets on the genuinely capped slab sheets; all old and
cap vertices are within k+3 edges of them. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical

variable {A B C : Type} (Z : TriComplex A B C)
variable (hz : ∀ e : B, ∃ f i, (Z.boundary f i).1=e)

/-- Genuine normalized paths lift to their actual dual sheet with the
same number of original edge identities. -/
theorem normalized_walk_sheet_lift {a b : Z.NormalVertex} {w : List (Dart B)}
    (h : Z.normalize.Walk a b w) (c : Z.SheetClass) (ha : Z.vertexClass hz a=c) :
    ∃ hb : Z.vertexClass hz b=c, ∃ p : List (Dart (Z.SheetEdge hz c)),
      (Z.sheet hz c).Walk ⟨a,ha⟩ ⟨b,hb⟩ p ∧ p.length=w.length := by
  induction h generalizing c with
  | nil a => exact ⟨ha,[],Walk.nil _,rfl⟩
  | @cons d b w hw ih =>
    have hE : Z.edgeClass hz d.1=c := ha
    have hnext : Z.vertexClass hz (Z.normalize.finish d)=c := hE
    obtain ⟨hb,p,hp,hlen⟩ := ih c hnext
    let d' : Dart (Z.SheetEdge hz c) := (⟨d.1,hE⟩,d.2)
    exact ⟨hb,d'::p,Walk.cons (X:=Z.sheet hz c) d' hp,by simp [hlen]⟩

variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (hd : ∀ e : E, X.degree e = 2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1 = e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
variable (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)

noncomputable local instance : Fintype (X.HalfAffected r k i) :=
  Fintype.ofInjective (fun f : X.HalfAffected r k i => f.1) Subtype.val_injective
noncomputable local instance : Fintype (X.UnaffectedFace (X.halfSlabEdges r k i) ∅) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅ => f.1) Subtype.val_injective
noncomputable local instance (f : X.HalfAffected r k i) :
    Fintype (X.FanRole (X.halfSlabEdges r k i) ∅ f) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfMid r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanV r k i) := instFintypeSum _ _
noncomputable local instance : Fintype (X.HalfFanE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanF r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfCutE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.halfCut r k i).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.halfCut r k i).linkSetoid) Quotient.mk_surjective

abbrev HalfSheetClass := (X.halfCut r k i).SheetClass
noncomputable abbrev halfSheet (c : X.HalfSheetClass r k i) :=
  (X.halfCut r k i).sheet (X.halfCut_every_edge r k i he) c

noncomputable local instance : Fintype (X.HalfSheetClass r k i) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetVertex (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetEdge (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryEdge := Fintype.ofFinite _

/-- The upper-copy cap of a cut contour is an incoming (lower-height)
root for the slab above that contour. -/
noncomputable def halfSheetIncoming (c : X.HalfSheetClass r k i)
    (b : (X.halfSheet r k i he c).BoundaryComponent) : Bool :=
  (X.halfBoundaryComponentEquiv hc r k i hd he hv hconn
    (((X.halfCut r k i).boundaryComponentSheetEquiv (X.halfCut_every_edge r k i he)).symm ⟨c,b⟩)).2

theorem halfSheetIncoming_component (c : X.HalfSheetClass r k i)
    (v : (X.halfSheet r k i he c).BoundaryVertex) :
    X.halfSheetIncoming hc r k i hd he hv hconn c ((X.halfSheet r k i he c).component v) =
      X.halfBoundaryVertexSide r k i he
        ((X.halfCut r k i).forgetSheetBoundaryVertex (X.halfCut_every_edge r k i he) c v) := rfl

noncomputable def halfSheetRoots (c : X.HalfSheetClass r k i) :
    Finset (X.halfSheet r k i he c).CappedVertex :=
  Finset.univ.filter (fun v => match v with
    | .inl v => v.1 = X.halfCutOldVertex hc r k i hd he hv hconn r
    | .inr b => X.halfSheetIncoming hc r k i hd he hv hconn c b = true)

theorem halfSheetRoots_mem_old (c : X.HalfSheetClass r k i)
    (v : (X.halfCut r k i).SheetVertex (X.halfCut_every_edge r k i he) c)
    (h : v.1 = X.halfCutOldVertex hc r k i hd he hv hconn r) :
    Sum.inl v ∈ X.halfSheetRoots hc r k i hd he hv hconn c :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

theorem halfSheetRoots_mem_cap (c : X.HalfSheetClass r k i)
    (b : (X.halfSheet r k i he c).BoundaryComponent)
    (h : X.halfSheetIncoming hc r k i hd he hv hconn c b = true) :
    Sum.inr b ∈ X.halfSheetRoots hc r k i hd he hv hconn c :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

/-- From an actual old vertex of a capped slab, lift the actual path to
its sheet and append a single genuine radial edge when reaching the
upper-copy contour. -/
theorem halfSheet_old_root_path (c : X.HalfSheetClass r k i)
    (v : (X.halfCut r k i).SheetVertex (X.halfCut_every_edge r k i he) c) :
    ∃ a ∈ X.halfSheetRoots hc r k i hd he hv hconn c,
      ∃ w : List (Dart (X.halfSheet r k i he c).CappedEdge),
        (X.halfSheet r k i he c).capped.Walk (.inl v) a w ∧ w.length ≤ k+2 := by
  classical
  let Z := X.halfCut r k i
  let hz := X.halfCut_every_edge r k i he
  let S := X.halfSheet r k i he c
  obtain ⟨a,ha,w,hw,hlen⟩ := X.halfCut_all_root_path hc r k i hd he hv hconn v.1
  obtain ⟨hac,p,hp,hplen⟩ := Z.normalized_walk_sheet_lift hz hw c v.2
  let a' : Z.SheetVertex hz c := ⟨a,hac⟩
  have hp' : S.Walk v a' p := hp
  let p' : List (Dart S.CappedEdge) := p.map (fun d => (Sum.inl d.1,d.2))
  have hp'' : S.capped.Walk (.inl v) (.inl a') p' := S.capped_walk hp'
  have hpplen : p'.length = w.length := (List.length_map _).trans hplen
  rcases ha with h|⟨b,rfl,hb⟩
  · refine ⟨.inl a',X.halfSheetRoots_mem_old hc r k i hd he hv hconn c a' h,p',hp'',?_⟩
    omega
  · let b' := Z.liftSheetBoundaryVertex hz c b hac
    have hbi : X.halfSheetIncoming hc r k i hd he hv hconn c (S.component b') = true := by
      rw [X.halfSheetIncoming_component hc r k i hd he hv hconn]
      exact hb
    let d : Dart S.CappedEdge := (Sum.inr b',false)
    have hdw : S.capped.Walk (.inl a') (.inr (S.component b')) [d] := Walk.single d
    refine ⟨.inr (S.component b'),X.halfSheetRoots_mem_cap hc r k i hd he hv hconn c _ hbi,p'++[d],hp''.append hdw,?_⟩
    rw [List.length_append,List.length_singleton]
    omega

/-- The exact rooted-distance hypothesis for the actual finite
rooted spanning forest construction. No graph connectivity surrogate. -/
theorem halfSheet_rootDistance (c : X.HalfSheetClass r k i) :
    (X.halfSheet r k i he c).capped.RootDistanceHyp (X.halfSheetRoots hc r k i hd he hv hconn c) (k+3) := by
  classical
  let S := X.halfSheet r k i he c
  intro v
  rcases v with v|b
  · obtain ⟨a,ha,p,hp,hlen⟩ := X.halfSheet_old_root_path hc r k i hd he hv hconn c v
    exact ⟨a,ha,p,hp,by omega⟩
  · obtain ⟨v,hv'⟩ := Quotient.exists_rep b
    let d : Dart S.CappedEdge := (Sum.inr v,true)
    have hw : S.capped.Walk (.inr b) (.inl v.1) [d] := by
      rw [← hv']
      exact Walk.single d
    obtain ⟨a,ha,p,hp,hlen⟩ := X.halfSheet_old_root_path hc r k i hd he hv hconn c v.1
    exact ⟨a,ha,[d]++p,hw.append hp,by rw [List.length_append,List.length_singleton]; omega⟩


abbrev HalfIncomingPair :=
  {p : Σ c : X.HalfSheetClass r k i,(X.halfSheet r k i he c).BoundaryComponent //
    X.halfSheetIncoming hc r k i hd he hv hconn p.1 p.2 = true}

noncomputable def halfIncomingEquiv :
    X.HalfIncomingPair hc r k i hd he hv hconn ≃ (X.halfContourGraph r k i).GraphClass := by
  let P := ((X.halfCut r k i).boundaryComponentSheetEquiv (X.halfCut_every_edge r k i he)).symm.trans
    (X.halfBoundaryComponentEquiv hc r k i hd he hv hconn)
  let f (p : X.HalfIncomingPair hc r k i hd he hv hconn) := (P p.1).1
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    apply P.injective
    exact Prod.ext h (a.2.trans b.2.symm)
  · intro a
    let b := P.symm (a,true)
    have hb : X.halfSheetIncoming hc r k i hd he hv hconn b.1 b.2 = true :=
      congrArg Prod.snd (P.apply_symm_apply (a,true))
    exact ⟨⟨b,hb⟩,congrArg Prod.fst (P.apply_symm_apply (a,true))⟩

/-- Across all sheets, root vertices are precisely one global root and
one cap center per incoming boundary component. -/
noncomputable def halfSheetRootSumEquiv :
    (Σ c : X.HalfSheetClass r k i,
      {v : (X.halfSheet r k i he c).CappedVertex // v∈X.halfSheetRoots hc r k i hd he hv hconn c}) ≃
      Unit ⊕ X.HalfIncomingPair hc r k i hd he hv hconn := by
  let Z := X.halfCut r k i
  let hz := X.halfCut_every_edge r k i he
  let root := X.halfCutOldVertex hc r k i hd he hv hconn r
  let f (p : Σ c : X.HalfSheetClass r k i,
      {v : (X.halfSheet r k i he c).CappedVertex // v∈X.halfSheetRoots hc r k i hd he hv hconn c}) :
      Unit ⊕ X.HalfIncomingPair hc r k i hd he hv hconn := by
    rcases p with ⟨c,v,hv'⟩
    rcases v with v|b
    · exact .inl ()
    · exact .inr ⟨⟨c,b⟩,(Finset.mem_filter.mp hv').2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,v,hv'⟩ ⟨d,w,hw'⟩ H
    rcases v with v|b <;> rcases w with w|a
    · have hv₀ : v.1=root := (Finset.mem_filter.mp hv').2
      have hw₀ : w.1=root := (Finset.mem_filter.mp hw').2
      have hcd : c=d := by
        rw [← v.2,← w.2,hv₀,hw₀]
      subst d
      have H' : v=w := Subtype.ext (hv₀.trans hw₀.symm)
      subst w
      rfl
    · cases H
    · cases H
    · have H' : (⟨c,b⟩ : Σ c : X.HalfSheetClass r k i,(X.halfSheet r k i he c).BoundaryComponent) = ⟨d,a⟩ :=
        congrArg Subtype.val (Sum.inr.inj H)
      have hcd := congrArg Sigma.fst H'
      change c=d at hcd
      subst d
      have hb : b=a := eq_of_heq (Sigma.mk.inj_iff.mp H').2
      subst a
      rfl
  · intro b
    rcases b with b|⟨⟨c,a⟩,ha⟩
    · let c := Z.vertexClass hz root
      let v : Z.SheetVertex hz c := ⟨root,rfl⟩
      exact ⟨⟨c,⟨.inl v,X.halfSheetRoots_mem_old hc r k i hd he hv hconn c v rfl⟩⟩,by cases b; rfl⟩
    · exact ⟨⟨c,⟨.inr a,X.halfSheetRoots_mem_cap hc r k i hd he hv hconn c a ha⟩⟩,rfl⟩

theorem halfSheetRoots_sum :
    (∑ c : X.HalfSheetClass r k i, (X.halfSheetRoots hc r k i hd he hv hconn c).card) =
      1 + Nat.card (X.halfContourGraph r k i).GraphClass := by
  classical
  let A := X.HalfSheetClass r k i
  let B (c : A) := {v : (X.halfSheet r k i he c).CappedVertex // v∈X.halfSheetRoots hc r k i hd he hv hconn c}
  let : ∀ c : A, Fintype (B c) := fun c => Fintype.ofFinset _ (fun _ => Iff.rfl)
  let : Fintype (Σ c : A,B c) := Fintype.ofFinite _
  have hσ : Nat.card (Σ c : A,B c) = ∑ c : A,Fintype.card (B c) := by
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_sigma (α:=B) using 1
    simp only [← Nat.card_eq_fintype_card]
  have H (c : A) : Fintype.card (B c) = (X.halfSheetRoots hc r k i hd he hv hconn c).card :=
    Fintype.card_of_subtype _ (fun _ => Iff.rfl)
  simp only [H] at hσ
  have hcard := Nat.card_congr (X.halfSheetRootSumEquiv hc r k i hd he hv hconn)
  have hIncoming := Nat.card_congr (X.halfIncomingEquiv hc r k i hd he hv hconn)
  rw [Nat.card_sum,show Nat.card Unit = 1 by simp,hIncoming] at hcard
  exact hσ.symm.trans hcard


noncomputable def halfSheetEulerGenus (c : X.HalfSheetClass r k i) : ℤ :=
    2 - (Nat.card (X.halfSheet r k i he c).CappedVertex : ℤ) +
      Nat.card (X.halfSheet r k i he c).CappedEdge - Nat.card (X.halfSheet r k i he c).CappedFace

include hd in
theorem halfCut_degrees : ∀ e : X.HalfCutE r k i, (X.halfCut r k i).degree e = 1 ∨ (X.halfCut r k i).degree e = 2 :=
  (X.halfFan r k i).seamCut_degree_one_or_two (X.halfContour r k i)
    (fun e _ => X.halfFan_closed_degree r k i hd e)

include hd in
theorem halfSheetEulerGenus_nonneg (c : X.HalfSheetClass r k i) :
    0 ≤ X.halfSheetEulerGenus r k i he c := by
  classical
  let Z := X.halfCut r k i
  let hz := X.halfCut_every_edge r k i he
  let S := X.halfSheet r k i he c
  have hp (e : Z.SheetEdge hz c) : S.degree e = 1 ∨ S.degree e = 2 := by
    rw [Z.sheet_degree hz]
    exact X.halfCut_degrees r k i hd e.1
  have hg := S.weak_sheet_genus_nonnegative (Z.sheet_every_edge hz) (Z.sheet_every_vertex hz)
    hp (Z.sheet_connected_links hz) (Z.sheet_graphConnected hz c) (Z.sheet_dualConnected hz c)
  have hcap := S.capped_euler (Z.sheet_every_edge hz) (Z.sheet_every_vertex hz)
    hp (Z.sheet_connected_links hz)
  unfold halfSheetEulerGenus
  simp only [chi,← Nat.card_eq_fintype_card] at hg hcap
  change 0 ≤ 2 - (Nat.card S.CappedVertex : ℤ) + Nat.card S.CappedEdge - Nat.card S.CappedFace
  omega

theorem halfSheetRoots_nonempty (c : X.HalfSheetClass r k i) :
    (X.halfSheetRoots hc r k i hd he hv hconn c).Nonempty := by
  obtain ⟨f,hf⟩ := Quotient.exists_rep c
  let v := (X.halfSheet r k i he c).corner ⟨f,hf⟩ 0
  obtain ⟨a,ha,w,hw,hlen⟩ := X.halfSheet_rootDistance hc r k i hd he hv hconn c (.inl v)
  exact ⟨a,ha⟩

/-- Exact total genus and extra-root budget for all slabs. The number of
extra root connections is half the difference between the original
Euler genus and the sum of the actual capped-slab Euler genera. -/
theorem halfSheet_genus_root_budget :
    2-X.chi =
      (∑ c : X.HalfSheetClass r k i, X.halfSheetEulerGenus r k i he c) +
        2*(∑ c : X.HalfSheetClass r k i,
          (((X.halfSheetRoots hc r k i hd he hv hconn c).card : ℤ)-1)) := by
  classical
  let Z := X.halfCut r k i
  let hz := X.halfCut_every_edge r k i he
  have hgen := Z.sheet_capped_genus_sum hz (X.halfCut_degrees r k i hd)
  have hv' (v : V) : ∃ d : Dart E, X.start d=v := by
    obtain ⟨e,b,h⟩ := hv v
    exact ⟨(e,b),h⟩
  have hχ := X.halfContour_cut_chi hc r k i hd he hv' hconn
  have hχ' : Z.normalize.chi=X.chi := by
    rw [← hχ]
    exact (Z.normalizedChi_eq_chi).symm
  have hB := Nat.card_congr (X.halfBoundaryComponentEquiv hc r k i hd he hv hconn)
  rw [Nat.card_prod,show Nat.card Bool=2 by simp [Nat.card_eq_fintype_card]] at hB
  have hRoots := X.halfSheetRoots_sum hc r k i hd he hv hconn
  have hsumRoots : (∑ c : X.HalfSheetClass r k i,
      ((X.halfSheetRoots hc r k i hd he hv hconn c).card : ℤ)) =
      1+Nat.card (X.halfContourGraph r k i).GraphClass := by exact_mod_cast hRoots
  have hBE : (Nat.card Z.normalize.BoundaryComponent : ℤ) =
      2*(Nat.card (X.halfContourGraph r k i).GraphClass : ℤ) := by exact_mod_cast hB.trans (Nat.mul_comm _ _)
  rw [hχ'] at hgen
  simp only [chi,← Nat.card_eq_fintype_card] at hgen
  have hgen' : 2-X.chi =
      (∑ c : X.HalfSheetClass r k i,X.halfSheetEulerGenus r k i he c)+
      (Nat.card Z.normalize.BoundaryComponent : ℤ)-2*Nat.card (X.HalfSheetClass r k i)+2 := by
    have H : (∑ c : X.HalfSheetClass r k i,X.halfSheetEulerGenus r k i he c) =
        ∑ c : X.HalfSheetClass r k i,(2 -
          ((Nat.card (Z.sheet hz c).CappedVertex : ℤ)-Nat.card (Z.sheet hz c).CappedEdge +
            Nat.card (Z.sheet hz c).CappedFace)) := by
      apply Finset.sum_congr rfl
      intro c _
      unfold halfSheetEulerGenus
      change 2 - (Nat.card (Z.sheet hz c).CappedVertex : ℤ) + Nat.card (Z.sheet hz c).CappedEdge -
        Nat.card (Z.sheet hz c).CappedFace = _
      ring
    rw [H]
    simpa only [chi,← Nat.card_eq_fintype_card] using hgen
  have hsum : (∑ c : X.HalfSheetClass r k i,
      (((X.halfSheetRoots hc r k i hd he hv hconn c).card : ℤ)-1)) =
      (1+Nat.card (X.halfContourGraph r k i).GraphClass : ℤ)-Nat.card (X.HalfSheetClass r k i) := by
    rw [Finset.sum_sub_distrib,hsumRoots,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    simp only [← Nat.card_eq_fintype_card]
  rw [hsum]
  omega

end TriComplex
end RandomThresholds
