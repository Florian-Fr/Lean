import RandomThresholds.PruningRootForest

/-! Rooted seam roles are downward-closed along the selected
nearest-root forest. The complement can therefore be deleted as
hanging leaves without touching any chosen connector/cotree edge. -/
namespace RandomThresholds.TriComplex
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E]
variable (X : TriComplex V E F) (R : Finset V) (L : ℕ) (H : X.RootDistanceHyp R L)

/-- A shortest rooted walk decreases the root-distance on its first
actual dart and leaves another shortest rooted walk. -/
theorem shortest_step {d : Dart E} {r : V} {w : List (Dart E)}
    (hr : r∈R) (hw : X.Walk (X.finish d) r w)
    (hlen : (d::w).length = X.rootDistance R L H (X.start d)) :
    w.length = X.rootDistance R L H (X.finish d) ∧
    X.rootDistance R L H (X.finish d)+1=X.rootDistance R L H (X.start d) := by
  have hle := X.rootDistance_min R L H (X.finish d) r hr w hw
  obtain ⟨r',hr',q,hq,hqlen⟩ := X.rootDistance_spec R L H (X.finish d)
  have hle' := X.rootDistance_min R L H (X.start d) r' hr' (d::q) (Walk.cons d hq)
  simp only [List.length_cons] at hlen hle'
  omega

/-- An original forest dart that decreases distance is precisely the
chosen parent dart of its child. -/
theorem forest_decreasing_parent (d : Dart E)
    (hd : d.1∈X.rootForestEdges R L H)
    (hdec : X.rootDistance R L H (X.finish d)<X.rootDistance R L H (X.start d)) :
    ∃ v : NonRoot R, X.parentDart R L H v=d := by
  obtain ⟨v,_,hv⟩ := mem_image.mp hd
  refine ⟨v,?_⟩
  let p := X.parentDart R L H v
  change p.1=d.1 at hv
  by_cases h : p.2=d.2
  · exact Prod.ext hv h
  · have he : p=d.rev := Prod.ext hv (by change p.2 = !d.2; cases hp : p.2 <;> cases hd : d.2 <;> simp_all)
    have hs := X.parentDart_start R L H v
    have hdepth := X.parentDart_depth R L H v
    change X.start p=v.1 at hs
    change X.rootDistance R L H (X.finish p)+1=X.rootDistance R L H v.1 at hdepth
    rw [he,X.start_rev] at hs
    rw [he,X.finish_rev,← hs] at hdepth
    omega

theorem shortest_forest_first {v r : V} {w : List (Dart E)}
    (hr : r∈R) (hw : X.Walk v r w)
    (hlen : w.length=X.rootDistance R L H v)
    (he : ∀ d∈w, d.1∈X.rootForestEdges R L H)
    (hv : v∉R) : X.parentDart R L H ⟨v,hv⟩ ∈ w := by
  cases w with
  | nil =>
    have h := (X.rootDistance_zero_iff R L H v).mp hlen.symm
    exact (hv h).elim
  | cons d w =>
    have hs := (Walk.cons_data X hw).1
    have hwalk := (Walk.cons_data X hw).2
    have hlen' : (d::w).length=X.rootDistance R L H (X.start d) := hs.symm ▸ hlen
    have hstep := X.shortest_step R L H hr hwalk hlen'
    obtain ⟨u,hu⟩ := X.forest_decreasing_parent R L H d (he d (by simp)) (by omega)
    have hroot := X.parentDart_start R L H u
    rw [hu,hs] at hroot
    have hu' : u = ⟨v,hv⟩ := Subtype.ext hroot.symm
    subst u
    rw [hu]
    simp

/-- Every dart in a shortest actual rooted path is oriented toward
the root, and the parent edge of its terminal vertex (if nonroot)
also belongs to the path. -/
theorem shortest_forest_suffix {v r : V} {w : List (Dart E)}
    (hr : r∈R) (hw : X.Walk v r w)
    (hlen : w.length=X.rootDistance R L H v)
    (he : ∀ d∈w, d.1∈X.rootForestEdges R L H)
    (d : Dart E) (hd : d∈w) :
    (∃ x : NonRoot R, X.parentDart R L H x=d) ∧
      ∀ hf : X.finish d∉R, X.parentDart R L H ⟨X.finish d,hf⟩∈w := by
  induction hw with
  | nil => simp at hd
  | cons e hw ih =>
    have hstep := X.shortest_step R L H hr hw hlen
    rcases List.mem_cons.mp hd with rfl|hd
    · refine ⟨X.forest_decreasing_parent R L H _ (he _ (by simp)) (by omega),?_⟩
      intro hf
      exact List.mem_cons_of_mem _ (X.shortest_forest_first R L H hr hw hstep.1
        (fun d hd => he d (by simp [hd])) hf)
    · obtain ⟨h₁,h₂⟩ := ih hr hstep.1 (fun d hd => he d (by simp [hd])) hd
      exact ⟨h₁,fun hf => List.mem_cons_of_mem _ (h₂ hf)⟩

variable {X R L H}
namespace RootForestPaths
variable (P : RootForestPaths X R L H)

theorem first_parent (v : NonRoot R) : X.parentEdge R L H v∈P.pathEdges v.1 := by
  have h := X.shortest_forest_first R L H (P.root_mem v.1) (P.walk v.1) (P.length_eq v.1)
    (P.inForest v.1) v.2
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem role_parent_at_selected (A : Finset E) (e : E) (he : e∈A) (b : Bool)
    (hv : X.endpoint e b∉R) :
    X.parentEdge R L H ⟨X.endpoint e b,hv⟩∈P.roleEdges A :=
  P.roleEdges_path A he b (P.first_parent ⟨_,hv⟩)

/-- If an included forest edge ends at a nonroot parent vertex, the
next ancestor edge is included as well. -/
theorem role_parent_closed (A : Finset E) (v : NonRoot R)
    (h : X.parentEdge R L H v∈P.roleEdges A)
    (hv : X.finish (X.parentDart R L H v)∉R) :
    X.parentEdge R L H ⟨X.finish (X.parentDart R L H v),hv⟩∈P.roleEdges A := by
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp h
  rcases mem_insert.mp hm with heq|hm
  · have hE : X.parentEdge R L H v∈A := heq.symm ▸ he
    exact P.role_parent_at_selected A _ hE (!(X.parentDart R L H v).2) hv
  · obtain ⟨b,hb⟩ : ∃ b : Bool, X.parentEdge R L H v∈P.pathEdges (X.endpoint e b) := by
      rcases mem_union.mp hm with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨d,hd,hlabel⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    let z := X.endpoint e b
    obtain ⟨⟨u,hu⟩,hnext⟩ := X.shortest_forest_suffix R L H (P.root_mem z) (P.walk z)
      (P.length_eq z) (P.inForest z) d hd
    have hU : u=v := X.parentEdge_injective R L H (congrArg Prod.fst hu |>.trans hlabel)
    subst u
    subst d
    exact P.roleEdges_path A he b (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hnext hv,rfl⟩))

/-- Maximal-depth omitted parent has a child that is incident to no
chosen edge, and to no other surviving uncut tree edge. This is the
actual hanging-leaf graph lemma for pruning a cut graph. -/
theorem exists_hanging_leaf (T A : Finset E)
    (hA : T \ X.rootForestEdges R L H ⊆ A)
    (hmiss : (T \ P.roleEdges A).Nonempty) :
    ∃ v : NonRoot R, X.parentEdge R L H v∈T \ P.roleEdges A ∧
      (∀ e∈T, ∀ b, X.endpoint e b=v.1 → e=X.parentEdge R L H v) ∧
      (∀ e∈A, ∀ b, X.endpoint e b≠v.1) := by
  classical
  let Q := univ.filter (fun v : NonRoot R => X.parentEdge R L H v∈T \ P.roleEdges A)
  have hQ : Q.Nonempty := by
    obtain ⟨e,he⟩ := hmiss
    have hF' : e∈X.rootForestEdges R L H := by
      by_contra hn
      exact (mem_sdiff.mp he).2 (P.roleEdges_contains A (hA (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hn⟩)))
    obtain ⟨v,_,hv⟩ := mem_image.mp hF'
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv.symm ▸ he⟩⟩
  obtain ⟨v,hv,hmax⟩ := Q.exists_max_image (fun v => X.rootDistance R L H v.1) hQ
  have hvT := (mem_filter.mp hv).2
  have hv' := (mem_sdiff.mp hvT).2
  have hnotA (e : E) (he : e∈A) (b : Bool) : X.endpoint e b≠v.1 := by
    intro h
    have hnr : X.endpoint e b∉R := h ▸ v.2
    have Hc := P.role_parent_at_selected A e he b hnr
    have heq : (⟨X.endpoint e b,hnr⟩ : NonRoot R)=v := Subtype.ext h
    exact hv' (heq ▸ Hc)
  refine ⟨v,hvT,?_,hnotA⟩
  intro e he b h
  have heF : e∈X.rootForestEdges R L H := by
    by_contra hn
    exact hnotA e (hA (mem_sdiff.mpr ⟨he,hn⟩)) b h
  obtain ⟨u,_,hu⟩ := mem_image.mp heF
  by_cases huv : u=v
  · exact hu.symm.trans (congrArg (X.parentEdge R L H) huv)
  · let p := X.parentDart R L H u
    have hlabel : p.1=e := hu
    have hstart := X.parentDart_start R L H u
    have hb : b≠p.2 := by
      intro hb
      have Hc : X.endpoint e b=u.1 := by
        rw [← hlabel,hb]
        exact hstart
      exact huv (Subtype.ext (Hc.symm.trans h))
    have hb' : b=(!p.2) := by cases h₁ : b <;> cases h₂ : p.2 <;> simp_all
    have hfinish : X.finish p=v.1 := by rw [← hlabel,hb'] at h; exact h
    have hnr : X.finish p∉R := hfinish ▸ v.2
    have hnu : X.parentEdge R L H u∉P.roleEdges A := by
      intro hu'
      have Hc := P.role_parent_closed A u hu' hnr
      have heq : (⟨X.finish p,hnr⟩ : NonRoot R)=v := Subtype.ext hfinish
      exact hv' (heq ▸ Hc)
    have hmu := hmax u (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hu.symm ▸ he,hnu⟩⟩)
    have hdepth := X.parentDart_depth R L H u
    change X.rootDistance R L H (X.finish p)+1=X.rootDistance R L H u.1 at hdepth
    rw [hfinish] at hdepth
    omega

#print axioms shortest_forest_suffix
#print axioms role_parent_closed
#print axioms exists_hanging_leaf
end RootForestPaths
end
end RandomThresholds.TriComplex
