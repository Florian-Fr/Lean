import RandomThresholds.TopologyHalfSimple

/-! Strengthened actual planarizing-cut certificate recording the literal dual connectivity and Euler characteristic for subsequent fan repair. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical TopComb.TriangulatedSurfaces
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Actual rooted short planarizing seam cut. The original graph roots
need not be unique; each extra root contributes one connector. All
selected cut labels are literal original edges, and the actual cut cap
is a topological sphere. This is unconditional on the rooted-distance
hypothesis, with no planarization supplied as a premise. -/
theorem exists_rooted_short_euler_cut
    (R : Finset V) (L : ℕ) (H : X.RootDistanceHyp R L)
    (hd : ∀ e : E, X.degree e=2)
    (hc : X.GraphConnected) (hf : X.DualConnected)
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d=v)
    (hconn : ∀ d e : Dart E, X.start d=X.start e → X.linkSetoid.r d e) :
    ∃ Q : Finset E,
      Q.card ≤ (2*L+1)*((2-X.chi).toNat+(R.card-1)) ∧
      (X.seamCut (Q : Set E)).DualConnected ∧
      (X.seamCut (Q : Set E)).normalizedChi +
        Nat.card (X.seamCut (Q : Set E)).normalize.BoundaryComponent = 2 := by
  classical
  obtain ⟨T,U,S,hTF,hTc,hTcard,hTr,hTU,hTS,hUS,hUconn,hUcard,hScard⟩ :=
    X.rooted_tree_cotree_finsets R L H hd hc hf
  let P := X.chooseRootForestPaths R L H
  let A := (T \ X.rootForestEdges R L H) ∪ S
  let Q := P.roleEdges A
  have hQ := X.rooted_cut_roles_subset R L H P T U S hTF hTU hUS
  have hQa := P.roleEdges_card A
  have hA := Finset.card_union_le (T \ X.rootForestEdges R L H) S
  have hbudget : Q.card ≤ (2*L+1)*((2-X.chi).toNat+(R.card-1)) := by
    have hSc : S.card=(2-X.chi).toNat := by rw [← hScard,Int.toNat_natCast]
    have hAc : A.card ≤ (2-X.chi).toNat+(R.card-1) := by
      change A.card ≤ _ at hA
      omega
    exact hQa.trans (Nat.mul_le_mul_left _ hAc)
  have hkeep (e : {e : E // e∈U}) : e.1 ∉ (Q : Set E) :=
    fun h => (Finset.disjoint_left.mp hQ.2) e.2 h
  have hcutc := X.seamCut_dual_connected_of_kept (Q : Set E) hd
    (fun e : {e : E // e∈U} => e.1) hkeep hf.1 hUconn
  refine ⟨Q,hbudget,hcutc,?_⟩
  let Z := X.seamCut (Q : Set E)
  let : Fintype (KeptSeamEdge (Q : Set E)) := Fintype.ofFinite _
  let : Fintype (X.SeamSideCopy (Q : Set E)) := Fintype.ofFinite _
  let : Fintype (X.SeamSplitEdge (Q : Set E)) := instFintypeSum _ _
  have hp : ∀ e, Z.degree e=1 ∨ Z.degree e=2 := X.seamCut_degree_one_or_two _ (fun e _ => hd e)
  by_cases hne : Q.Nonempty
  · have hconnA : T \ X.rootForestEdges R L H ⊆ A := fun e h => Finset.mem_union_left _ h
    have hr := P.roleEdges_spanning_rank T A hTF hconnA hne hTc
    have hTAS : T∪A=T∪S := by
      ext e
      simp only [A,Finset.mem_union,Finset.mem_sdiff]
      tauto
    rw [hTAS,Finset.card_union_of_disjoint hTS] at hr
    have hcardQ : Nat.card (Q : Set E)=Q.card := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe Q
    have hcardV : Nat.card (X.SeamTouched (Q : Set E))=(X.cutTouched Q).card := by
      let : Fintype (X.SeamTouched (Q : Set E)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun v => X.cutTouched_iff Q v)
    have hcount : (Nat.card (Q : Set E) : ℤ)-Nat.card (X.SeamTouched (Q : Set E)) = 1-X.chi := by
      rw [hcardQ,hcardV]
      change (Q.card : ℤ)-(X.cutTouched Q).card = _ at hr
      rw [← Nat.card_eq_fintype_card] at hr
      push_cast at hr
      omega
    have Hs := X.seamCut_sphere_of_touched_count (Q : Set E) hd he hv hconn hcutc hne hcount
    have hχ := X.closed_seamCut_normalizedChi_exact (Q : Set E) hd he hv hconn
    rw [Hs.1,hχ]
    omega
  · have hzero : Q=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hS0 : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e heS
      have hmem := P.roleEdges_contains A (Finset.mem_union_right _ heS)
      exact hne ⟨e,hmem⟩
    have hχ : X.chi=2 := by rw [hS0] at hScard; simp at hScard; omega
    have hQ0 : Nat.card (Q : Set E)=0 := by rw [hzero]; simp
    have hV0 : Nat.card (X.SeamTouched (Q : Set E))=0 := by
      have : IsEmpty (X.SeamTouched (Q : Set E)) := ⟨by
        rintro ⟨v,e,he,b,hb⟩
        exact hne ⟨e,he⟩⟩
      let : Fintype (X.SeamTouched (Q : Set E)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_isEmpty
    have hcutχ := X.closed_seamCut_normalizedChi_exact (Q : Set E) hd he hv hconn
    rw [hQ0,hV0,hχ] at hcutχ
    have Hs := Z.normalizedChi_two_cap_sphere hp hcutc (by simpa using hcutχ)
    rw [Hs.1,hcutχ]
    simp

end TriComplex
end RandomThresholds
