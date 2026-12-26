module

public import TopComb.Evasive.MonotoneMap
public import TopComb.Nerve.Models
public import TopComb.Nerve.Stable
public import TopComb.PosetFibers.Connected

/-!
# Contractible deletions and wedges of suspensions

Let `F` be a set of vertices of a simplicial complex `N` such that no two of them lie in a common
face. If the subcomplex of the faces without vertices in `F` is contractible, then `N` is homotopy
equivalent to the wedge of the suspensions of the links of the vertices in `F`.

* `TopComb.onePointWedge K k`: the wedge of the complexes `K j` with the vertices `k j` as base
  points.
* `TopComb.nonempty_homotopyEquiv_onePointWedge_suspension`: the theorem.
* `TopComb.nonempty_homotopyEquiv_onePointWedge_of_isAntichain`: for a poset and an antichain, the
  links are the joins `Δ(X_{< y}) * Δ(X_{> y})`.

This is the general form of the homotopy complementation formula of A. Björner and J. W. Walker, *A
homotopy complementation formula for partially ordered sets*, European J. Combin. 4 (1983),
11–19. -/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

universe u

namespace TopComb

section Wedge

variable {κ J : Type*} [DecidableEq κ] [DecidableEq J]

/-- The wedge of the complexes `K j` with the vertices `k j` as base points. All vertices `k j` are
identified with the element of `PUnit`. The wedge of an empty family is a point, and a void complex
`K j` adds nothing. -/
def onePointWedge (K : J → PreAbstractSimplicialComplex κ) (k : J → κ) :
    PreAbstractSimplicialComplex (PUnit.{u + 1} ⊕ J × κ) :=
  attachComplex (point PUnit.unit) K (fun _ => PUnit.unit) k

/-- The base point of a wedge. -/
theorem singleton_mem_onePointWedge (K : J → PreAbstractSimplicialComplex κ) (k : J → κ) :
    ({Sum.inl PUnit.unit} : Finset (PUnit.{u + 1} ⊕ J × κ)) ∈ onePointWedge K k :=
  map_inl_le_attachComplex (mem_map_iff.2 ⟨{PUnit.unit}, mem_point.2 rfl, rfl⟩)

/-- Injective maps of the vertices that respect the base points give an isomorphism of the
wedges. -/
theorem nonempty_homeomorph_onePointWedge_map {κ' : Type*} [DecidableEq κ']
    (K : J → PreAbstractSimplicialComplex κ) (k : J → κ) (k' : J → κ') (b : J → κ ↪ κ')
    (hb : ∀ j, b j (k j) = k' j) :
    Nonempty (Poly (onePointWedge.{u} K k) ≃ₜ
      Poly (onePointWedge.{u} (fun j => (K j).map (b j)) k')) := by
  let B : PUnit.{u + 1} ⊕ J × κ ↪ PUnit.{u + 1} ⊕ J × κ' :=
    { toFun := Sum.map id fun p => (p.1, b p.1 p.2)
      inj' := Function.injective_id.sumMap fun p q h => by
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
        obtain ⟨i, v⟩ := p
        obtain ⟨j, w⟩ := q
        change i = j at h₁
        subst h₁
        exact Prod.ext rfl ((b i).injective h₂) }
  have hcomp (j : J) (v : κ) : B (attachVertex (fun _ => PUnit.unit) k j v) =
      attachVertex (fun _ => PUnit.unit) k' j (b j v) := by
    by_cases hv : v = k j
    · rw [hv, attachVertex_self, hb, attachVertex_self]
      rfl
    · rw [attachVertex_of_ne hv,
        attachVertex_of_ne fun h => hv ((b j).injective (h.trans (hb j).symm))]
      rfl
  have h : (onePointWedge.{u} K k).map B = onePointWedge.{u} (fun j => (K j).map (b j)) k' := by
    refine SetLike.ext fun s => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨t, ht | ⟨j, ht⟩, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
        refine Or.inl (mem_map_iff.2 ⟨r, hr, ?_⟩)
        rw [Finset.image_image]
        rfl
      · obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
        refine Or.inr ⟨j, mem_map_iff.2 ⟨_, mem_map_iff.2 ⟨r, hr, rfl⟩, ?_⟩⟩
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun v _ => (hcomp j v).symm
    · rintro (hs | ⟨j, hs⟩)
      · obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 hs
        refine ⟨_, Or.inl (mem_map_iff.2 ⟨r, hr, rfl⟩), ?_⟩
        rw [Finset.image_image]
        rfl
      · obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 hs
        obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hr
        refine ⟨_, Or.inr ⟨j, mem_map_iff.2 ⟨t, ht, rfl⟩⟩, ?_⟩
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun v _ => hcomp j v
  exact ⟨(relabelHomeomorph _ B).trans (congrHomeomorph h)⟩

/-- The wedge of one complex is this complex. -/
theorem nonempty_homeomorph_onePointWedge_of_unique [Unique J]
    (K : J → PreAbstractSimplicialComplex κ)
    (k : J → κ) (hk : {k default} ∈ K default) :
    Nonempty (Poly (K default) ≃ₜ Poly (onePointWedge.{u} K k)) := by
  have h : (K default).map (attachVertex (fun _ => PUnit.unit.{u + 1}) k default) =
      onePointWedge.{u} K k := by
    refine le_antisymm (map_attachVertex_le_attachComplex default) fun s hs => ?_
    rcases hs with hs | ⟨j, hs⟩
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
      rw [mem_point] at ht
      refine mem_map_iff.2 ⟨_, hk, ?_⟩
      rw [ht, Finset.image_singleton, Finset.image_singleton, attachVertex_self]
      rfl
    · rwa [Unique.eq_default j] at hs
  exact ⟨(relabelHomeomorph _ _).trans (congrHomeomorph h)⟩

end Wedge

section Suspension

variable {ι : Type u} [DecidableEq ι] {N : PreAbstractSimplicialComplex ι} {F : Set ι}
  {Lk : F → PreAbstractSimplicialComplex ι}

/-- The faces `s` such that `s ∪ {v}` is a face: the cone with apex `v` over the link of `v`. -/
private def starComplex (N : PreAbstractSimplicialComplex ι) (v : ι) :
    PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ insert v s ∈ N}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, (N.isRelLowerSet_faces hs.2).2 (Finset.insert_subset_insert v hts)
      (Finset.insert_nonempty _ _)⟩⟩

private theorem mem_starComplex {v : ι} {s : Finset ι} :
    s ∈ starComplex N v ↔ s.Nonempty ∧ insert v s ∈ N := Iff.rfl

/-- The vertices of the first cone in the suspension: `v` is the apex. -/
private def coneVertex (v : ι) : ι ↪ ι ⊕ Bool where
  toFun x := if x = v then Sum.inr false else Sum.inl x
  inj' x y h := by
    dsimp only at h
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · rw [ite_eq_left hx, ite_eq_right hy] at h
      exact (Sum.inr_ne_inl h).elim
    · rw [ite_eq_right hx, ite_eq_left hy] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [ite_eq_right hx, ite_eq_right hy] at h
      exact Sum.inl_injective h

private theorem coneVertex_self (v : ι) : coneVertex v v = Sum.inr false := ite_eq_left rfl

private theorem coneVertex_of_ne {v x : ι} (h : x ≠ v) : coneVertex v x = Sum.inl x :=
  ite_eq_right h

private theorem image_coneVertex {v : ι} {s : Finset ι} (h : v ∉ s) :
    s.image (coneVertex v) = s.image Sum.inl :=
  Finset.image_congr fun _ hx => coneVertex_of_ne fun h' => h (h' ▸ hx)

/-- The suspension of the link as the union of two cones. -/
private theorem suspension_eq {v : ι} {L : PreAbstractSimplicialComplex ι}
    (hL : ∀ s, s ∈ L ↔ s.Nonempty ∧ v ∉ s ∧ insert v s ∈ N) (hv : {v} ∈ N) :
    suspension L = (starComplex N v).map (coneVertex v) ⊔ L.join (simplex {true}) := by
  rw [suspension, sphereZero_eq, join_sup_right]
  congr 1
  refine SetLike.ext fun s => ?_
  rw [PreAbstractSimplicialComplex.mem_join_iff, mem_map_iff]
  constructor
  · rintro ⟨hne, hl, hr⟩
    have hvl : v ∉ s.toLeft := by
      rcases hl with hl | hl
      · simp [hl]
      · exact ((hL _).1 hl).2.1
    have hins : insert v s.toLeft ∈ N := by
      rcases hl with hl | hl
      · rwa [hl]
      · exact ((hL _).1 hl).2.2
    have hdisj : s = s.toLeft.image Sum.inl ∪ s.toRight.image Sum.inr := by
      ext x
      rcases x with x | x <;> simp
    rcases hr with hr | hr
    · refine ⟨s.toLeft, ⟨?_, hins⟩, ?_⟩
      · rw [hdisj, hr] at hne
        simpa using hne
      · rw [image_coneVertex hvl]
        conv_rhs => rw [hdisj, hr]
        simp
    · have hr' : s.toRight = {false} := by
        obtain ⟨hne', hsub⟩ := mem_simplex.1 hr
        exact (Finset.Nonempty.subset_singleton_iff hne').1 hsub
      refine ⟨insert v s.toLeft, ⟨Finset.insert_nonempty _ _, by rwa [Finset.insert_idem]⟩, ?_⟩
      rw [Finset.image_insert, coneVertex_self, image_coneVertex hvl]
      conv_rhs => rw [hdisj, hr']
      rw [Finset.image_singleton, Finset.insert_eq, Finset.union_comm]
  · rintro ⟨t, ⟨hne, ht⟩, rfl⟩
    have hl : (t.image (coneVertex v)).toLeft = t.erase v := by
      ext x
      rw [Finset.mem_toLeft, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, h⟩
        by_cases hyv : y = v
        · rw [hyv, coneVertex_self] at h
          exact (Sum.inr_ne_inl h).elim
        · rw [coneVertex_of_ne hyv] at h
          exact Sum.inl_injective h ▸ ⟨hyv, hy⟩
      · exact fun h => ⟨x, h.2, coneVertex_of_ne h.1⟩
    refine ⟨hne.image _, ?_, ?_⟩
    · rw [hl]
      refine (t.erase v).eq_empty_or_nonempty.imp id fun h =>
        (hL _).2 ⟨h, Finset.notMem_erase v t, ?_⟩
      exact (N.isRelLowerSet_faces ht).2 (Finset.insert_subset_insert v (Finset.erase_subset v t))
        (Finset.insert_nonempty _ _)
    · refine (Finset.eq_empty_or_nonempty _).imp id fun h => mem_simplex.2 ⟨h, fun x hx => ?_⟩
      obtain ⟨y, -, h⟩ := Finset.mem_image.1 (Finset.mem_toRight.1 hx)
      by_cases hyv : y = v
      · rw [hyv, coneVertex_self] at h
        exact Finset.mem_singleton.2 (Sum.inr_injective h).symm
      · rw [coneVertex_of_ne hyv] at h
        exact (Sum.inl_ne_inr h).elim

/-- The faces of `N` whose vertices in `F` lie in `U`. -/
private def stageComplex (N : PreAbstractSimplicialComplex ι) (F : Set ι) (U : Set F) :
    PreAbstractSimplicialComplex ι :=
  fullSub N {x | ∀ h : x ∈ F, (⟨x, h⟩ : F) ∈ U}

omit [DecidableEq ι] in
private theorem mem_stageComplex {U : Set F} {s : Finset ι} :
    s ∈ stageComplex N F U ↔ s ∈ N ∧ ∀ x ∈ s, ∀ h : x ∈ F, (⟨x, h⟩ : F) ∈ U := Iff.rfl

variable [ContractibleSpace (Poly (fullSub N Fᶜ))]

/-- **Contractible deletions and wedges of suspensions.** Let `F` be a finite set of vertices of
a simplicial complex `N` such that every face has at most one vertex in `F`, and suppose that the
faces without vertices in `F` form a contractible complex. Let `Lk v` be the link of `v ∈ F` in `N`.
Then `N` is homotopy equivalent to the wedge of the suspensions of the complexes `Lk v`. -/
theorem nonempty_homotopyEquiv_onePointWedge_suspension [Finite F] [DecidableEq F]
    (hF : ∀ s ∈ N, ∀ a ∈ s, ∀ b ∈ s, a ∈ F → b ∈ F → a = b) (hv : ∀ v ∈ F, {v} ∈ N)
    (hLk : ∀ (v : F) s, s ∈ Lk v ↔ s.Nonempty ∧ v.1 ∉ s ∧ insert v.1 s ∈ N) :
    Nonempty (Poly N ≃ₕ
      Poly (onePointWedge.{u} (fun v => suspension (Lk v)) fun _ => Sum.inr true)) := by
  classical
  have := Fintype.ofFinite F
  let pt : F → PUnit.{u + 1} := fun _ => PUnit.unit
  let k : F → ι ⊕ Bool := fun _ => Sum.inr true
  let fam : Finset F → F → PreAbstractSimplicialComplex (ι ⊕ Bool) := fun U v =>
    if v ∈ U then suspension (Lk v) else ⊥
  let W : Finset F → PreAbstractSimplicialComplex (PUnit.{u + 1} ⊕ F × (ι ⊕ Bool)) := fun U =>
    onePointWedge (fam U) k
  have hN₀ (U : Finset F) : fullSub N Fᶜ ≤ stageComplex N F ↑U := fun s hs =>
    ⟨hs.1, fun x hx h => (hs.2 hx h).elim⟩
  obtain ⟨p₀⟩ : Nonempty (Poly (fullSub N Fᶜ)) := inferInstance
  have stage : ∀ U : Finset F, ∃ e : Poly (stageComplex N F ↑U) ≃ₕ Poly (W U),
      Joined (e (polyInclusion (hN₀ U) p₀))
        (polyVertex (singleton_mem_onePointWedge (fam U) k)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      have h₁ : stageComplex N F ↑(∅ : Finset F) = fullSub N Fᶜ := by
        refine le_antisymm (fun s hs => ⟨hs.1, fun x hx h => ?_⟩) (hN₀ ∅)
        exact Finset.notMem_empty _ (hs.2 hx h)
      have h₂ : W ∅ = (point PUnit.unit).map
          (Function.Embedding.inl : PUnit.{u + 1} ↪ PUnit.{u + 1} ⊕ F × (ι ⊕ Bool)) := by
        have : fam ∅ = fun _ => ⊥ := funext fun v => ite_eq_right (Finset.notMem_empty v)
        change onePointWedge (fam ∅) k = _
        rw [this]
        exact attachComplex_bot
      have c₁ : ContractibleSpace (Poly (stageComplex N F ↑(∅ : Finset F))) := by
        rw [h₁]
        infer_instance
      have c₂ : ContractibleSpace (Poly (W ∅)) := by
        rw [h₂]
        have : ContractibleSpace (Poly (point PUnit.unit.{u + 1})) :=
          contractibleSpace_poly_top_of_isCone (v := PUnit.unit) ⟨mem_point.2 rfl, fun σ hσ => by
            rw [mem_point] at hσ ⊢
            rw [hσ, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]⟩
        exact (relabelHomeomorph _ _).symm.contractibleSpace
      exact ⟨(ContractibleSpace.hequiv _ _).some, PathConnectedSpace.joined _ _⟩
    | insert v U hvU ih =>
    obtain ⟨e, he⟩ := ih
    set g : ι ⊕ Bool ↪ PUnit.{u + 1} ⊕ F × (ι ⊕ Bool) := attachVertex pt k v with hg
    have hginl (x : ι) : g (Sum.inl x) = Sum.inr (v, Sum.inl x) := attachVertex_of_ne Sum.inl_ne_inr
    have hgf : g (Sum.inr false) = Sum.inr (v, Sum.inr false) :=
      attachVertex_of_ne fun h => by simpa using Sum.inr_injective h
    have hgt : g (Sum.inr true) = Sum.inl PUnit.unit := attachVertex_self v
    let C : PreAbstractSimplicialComplex (ι ⊕ Bool) := (Lk v).join (simplex {true})
    let A := starComplex N v.1
    let φ' : ι ↪ PUnit.{u + 1} ⊕ F × (ι ⊕ Bool) := (coneVertex v.1).trans g
    have hφ' : A.map φ' = (A.map (coneVertex v.1)).map g := by
      refine SetLike.ext fun s => ?_
      rw [mem_map_iff, mem_map_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, mem_map_iff.2 ⟨t, ht, rfl⟩, by rw [Finset.image_image]; rfl⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hr
        exact ⟨t, ht, by rw [Finset.image_image]; rfl⟩
    have hfamv : fam U v = ⊥ := ite_eq_right hvU
    have hfam' : fam (insert v U) = Function.update (fam U) v (suspension (Lk v)) := by
      funext w
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self]
        exact ite_eq_left (Finset.mem_insert_self _ _)
      · rw [Function.update_of_ne hw]
        change (if _ then _ else _) = if _ then _ else _
        simp only [Finset.mem_insert, hw, false_or]
    have hW' : W (insert v U) = A.map φ' ⊔ (W U ⊔ C.map g) := by
      change onePointWedge (fam (insert v U)) k = _
      rw [hfam', hφ', onePointWedge, attachComplex_update hfamv, suspension_eq (hLk v) (hv v.1 v.2),
        Nerve.map_sup, sup_left_comm]
      rfl
    -- the second cone
    have hC₁ : {Sum.inr true} ∈ C :=
      PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.singleton_nonempty _,
        Or.inl (by ext; simp),
        Or.inr (mem_simplex.2 ⟨⟨true, by simp⟩, fun x hx => by simpa using hx⟩)⟩
    have hCcone : IsCone C (Sum.inr true) := ⟨hC₁, fun σ hσ => by
      obtain ⟨-, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hσ
      refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.insert_nonempty _ _, ?_,
        Or.inr (mem_simplex.2
        ⟨⟨true, by simp⟩, fun x hx => ?_⟩)⟩
      · have : (insert (Sum.inr true) σ).toLeft = σ.toLeft := by ext; simp
        rwa [this]
      · rcases Finset.mem_insert.1 (Finset.mem_toRight.1 hx) with h | h
        · exact Finset.mem_singleton.2 (Sum.inr_injective h)
        · rcases hr with hr | hr
          · rw [← Finset.mem_toRight, hr] at h
            exact (Finset.notMem_empty _ h).elim
          · exact (mem_simplex.1 hr).2 (Finset.mem_toRight.2 h)⟩
    have : ContractibleSpace (Poly C) := contractibleSpace_poly_top_of_isCone hCcone
    have hCg : ContractibleSpace (Poly (C.map g)) :=
      (relabelHomeomorph _ _).symm.contractibleSpace
    have hinf : W U ⊓ C.map g = point (Sum.inl PUnit.unit) := by
      have h := map_attachVertex_inf_attachComplex (Y := point PUnit.unit.{u + 1})
        (K := Function.update (fam U) v C) (y := pt) (k := k) (j := v) (mem_point.2 rfl)
        (by rwa [Function.update_self])
      rw [Function.update_self, Function.update_idem, ← hfamv, Function.update_eq_self,
        inf_comm] at h
      refine h.trans (SetLike.ext fun s => ?_)
      rw [mem_map_iff, mem_point]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [mem_point] at ht
        rw [ht, Finset.image_singleton]
        exact congrArg _ hgt
      · rintro rfl
        exact ⟨_, mem_point.2 rfl, (Finset.image_singleton _ _).trans (congrArg _ hgt)⟩
    obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_sup_of_inf_eq_point hinf
    have hLA : Lk v ≤ A := fun s hs => ⟨((hLk v s).1 hs).1, ((hLk v s).1 hs).2.2⟩
    have hLN : Lk v ≤ fullSub N Fᶜ := by
      intro s hs
      obtain ⟨hne, hvs, hins⟩ := (hLk v s).1 hs
      refine ⟨(N.isRelLowerSet_faces hins).2 (Finset.subset_insert _ _) hne, fun x hx hxF => ?_⟩
      exact hvs (hF _ hins x (Finset.mem_insert_of_mem hx) v.1 (Finset.mem_insert_self _ _) hxF v.2
        ▸ hx)
    have hZ : A.map (Function.Embedding.refl ι) ⊓ stageComplex N F ↑U =
        (Lk v).map (Function.Embedding.refl ι) := by
      rw [map_embedding_refl, map_embedding_refl]
      refine le_antisymm (fun s hs => ?_) (le_inf hLA (hLN.trans (hN₀ U)))
      exact (hLk v s).2 ⟨hs.1.1, fun h => hvU (hs.2.2 h v.2), hs.1.2⟩
    have hsup : A.map (Function.Embedding.refl ι) ⊔ stageComplex N F ↑U =
        stageComplex N F ↑(insert v U) := by
      rw [map_embedding_refl]
      refine le_antisymm (sup_le (fun s hs => ?_) fun s hs => ⟨hs.1, fun x hx h =>
        Finset.mem_coe.2 (Finset.mem_insert_of_mem (hs.2 hx h))⟩) fun s hs => ?_
      · refine ⟨(N.isRelLowerSet_faces hs.2).2 (Finset.subset_insert _ _) hs.1, fun x hx h => ?_⟩
        refine Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl (Subtype.ext ?_)))
        exact hF _ hs.2 x (Finset.mem_insert_of_mem hx) v.1 (Finset.mem_insert_self _ _) h v.2
      · by_cases hvs : v.1 ∈ s
        · exact Or.inl ⟨⟨_, hvs⟩, by rw [Finset.insert_eq_of_mem hvs]; exact hs.1⟩
        · refine Or.inr ⟨hs.1, fun x hx h => ?_⟩
          refine (Finset.mem_insert.1 (Finset.mem_coe.1 (hs.2 hx h))).resolve_left fun h' => ?_
          exact hvs (congrArg Subtype.val h' ▸ hx)
    have hLC : (Lk v).map φ' ≤ C.map g := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
      refine mem_map_iff.2 ⟨t.image Sum.inl,
        PreAbstractSimplicialComplex.mem_join_iff.2 ⟨((hLk v t).1 ht).1.image _,
        Or.inr ?_, Or.inl (by ext; simp)⟩, ?_⟩
      · have : (t.image (Sum.inl : ι → ι ⊕ Bool)).toLeft = t := by ext; simp
        rwa [this]
      · rw [← image_coneVertex ((hLk v t).1 ht).2.1, Finset.image_image]
        rfl
    have hZ' : A.map φ' ⊓ (W U ⊔ C.map g) = (Lk v).map φ' := by
      refine le_antisymm (fun s hs => ?_) (le_inf (fun s hs => ?_) (hLC.trans le_sup_right))
      · obtain ⟨hs, hs'⟩ := hs
        obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
        refine mem_map_iff.2 ⟨t, (hLk v t).2 ⟨ht.1, fun hvt => ?_, ht.2⟩, rfl⟩
        have hmem : Sum.inr (v, Sum.inr false) ∈ t.image φ' :=
          Finset.mem_image.2 ⟨v.1, hvt, (congrArg g (coneVertex_self v.1)).trans hgf⟩
        rcases hs' with (hs' | ⟨i, hs'⟩) | hs'
        · obtain ⟨r, -, h⟩ := mem_map_iff.1 hs'
          rw [← h] at hmem
          obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hmem
          exact Sum.inl_ne_inr hx
        · obtain ⟨r, hr, h⟩ := mem_map_iff.1 hs'
          rw [← h] at hmem
          obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hmem
          have hiv := (attachVertex_eq_inr_iff.1 hx).2.1
          subst hiv
          rw [hfamv] at hr
          exact hr
        · obtain ⟨r, hr, h⟩ := mem_map_iff.1 hs'
          rw [← h, ← hgf] at hmem
          obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 hmem
          rw [g.injective hx'] at hx
          rcases (PreAbstractSimplicialComplex.mem_join_iff.1 hr).2.2 with h | h
          · rw [← Finset.mem_toRight, h] at hx
            exact Finset.notMem_empty _ hx
          · simpa using (mem_simplex.1 h).2 (Finset.mem_toRight.2 hx)
      · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
        exact mem_map_iff.2 ⟨t, hLA ht, rfl⟩
    have hb : ({Sum.inl PUnit.unit} : Finset (PUnit.{u + 1} ⊕ F × (ι ⊕ Bool))) ∈ C.map g :=
      mem_map_iff.2 ⟨_, hC₁, (Finset.image_singleton _ _).trans (congrArg _ hgt)⟩
    have hj : Joined ((e.trans e₁) (polyInclusion (hN₀ U) p₀))
        (polyInclusion (le_sup_right : C.map g ≤ W U ⊔ C.map g) (polyVertex hb)) := by
      have h := he.map (polyInclusion (le_sup_left : W U ≤ W U ⊔ C.map g)).continuous
      have heq : (e.trans e₁) (polyInclusion (hN₀ U) p₀) =
          polyInclusion le_sup_left (e (polyInclusion (hN₀ U) p₀)) := Subtype.ext (he₁ _)
      rw [heq]
      exact h
    obtain ⟨E, hE⟩ := exists_homotopyEquiv_sup hLA (Function.Embedding.refl ι) φ' hZ hZ'
      (e.trans e₁) (by
        have hL₀ : (Lk v).map (Function.Embedding.refl ι) ≤ fullSub N Fᶜ := map_refl_le hLN
        have h₁ : ((e.trans e₁).toFun.comp (polyMap (Function.Embedding.refl ι)
            (hZ ▸ inf_le_right : (Lk v).map (Function.Embedding.refl ι) ≤
              stageComplex N F ↑U))).Homotopic
            (ContinuousMap.const _ ((e.trans e₁) (polyInclusion (hN₀ U) p₀))) := by
          have h := (ContinuousMap.Homotopic.refl
            ((e.trans e₁).toFun.comp (polyInclusion (hN₀ U)))).comp
            (Nerve.homotopic_of_contractibleSpace (polyMap (Function.Embedding.refl ι) hL₀)
              (ContinuousMap.const _ p₀))
          exact h
        have h₂ : (polyMap φ' (hZ' ▸ inf_le_right : (Lk v).map φ' ≤ W U ⊔ C.map g)).Homotopic
            (ContinuousMap.const _ (polyInclusion le_sup_right (polyVertex hb))) := by
          have h := (ContinuousMap.Homotopic.refl
            (polyInclusion (le_sup_right : C.map g ≤ W U ⊔ C.map g))).comp
            (Nerve.homotopic_of_contractibleSpace (polyMap φ' hLC)
              (ContinuousMap.const _ (polyVertex hb)))
          exact h
        obtain ⟨γ⟩ := hj
        refine h₁.trans (ContinuousMap.Homotopic.trans ?_ h₂.symm)
        exact ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩)
    -- transport along the equalities of complexes
    have key : ∀ (M : PreAbstractSimplicialComplex ι)
        (V : PreAbstractSimplicialComplex (PUnit.{u + 1} ⊕ F × (ι ⊕ Bool)))
        (_ : A.map (Function.Embedding.refl ι) ⊔ stageComplex N F ↑U = M)
        (_ : A.map φ' ⊔ (W U ⊔ C.map g) = V) (h₃ : fullSub N Fᶜ ≤ M)
        (h₄ : ({Sum.inl PUnit.unit} : Finset (PUnit.{u + 1} ⊕ F × (ι ⊕ Bool))) ∈ V),
        ∃ e : Poly M ≃ₕ Poly V, Joined (e (polyInclusion h₃ p₀)) (polyVertex h₄) := by
      rintro M V rfl rfl h₃ h₄
      refine ⟨E, ?_⟩
      have h := hj.map (polyInclusion
        (le_sup_right : W U ⊔ C.map g ≤ A.map φ' ⊔ (W U ⊔ C.map g))).continuous
      rw [← hE] at h
      exact h
    exact key _ _ hsup hW'.symm _ _
  obtain ⟨e, -⟩ := stage Finset.univ
  have h₁ : stageComplex N F ↑(Finset.univ : Finset F) = N :=
    le_antisymm (fun s h => (mem_stageComplex.1 h).1) fun s h =>
      mem_stageComplex.2 ⟨h, fun x _ _ => Finset.mem_coe.2 (Finset.mem_univ _)⟩
  have h₂ : fam Finset.univ = fun v => suspension (Lk v) :=
    funext fun v => ite_eq_left (Finset.mem_univ v)
  change Poly _ ≃ₕ Poly (onePointWedge (fam Finset.univ) k) at e
  rw [h₁, h₂] at e
  exact ⟨e⟩

end Suspension

section Antichain

variable {X : Type u} [PartialOrder X] [DecidableEq X]

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-- The map from a set to two disjoint copies that sends the elements of `A` to the first copy and
the others to the second one. -/
private def splitVertex (A : Set X) [DecidablePred (· ∈ A)] : X ↪ X ⊕ X where
  toFun x := if x ∈ A then Sum.inl x else Sum.inr x
  inj' x y h := by
    have key : ∀ x, Sum.elim id id (if x ∈ A then Sum.inl x else Sum.inr x) = x := fun x => by
      split_ifs <;> rfl
    rw [← key x, ← key y]
    exact congrArg _ h

private theorem map_splitVertex {A B : Set X} [DecidablePred (· ∈ A)]
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    (Δ[A ∪ B]).map (splitVertex A) = (Δ[A]).join Δ[B] := by
  rw [← map_join_fullSub_orderComplex fun a ha b hb => Or.inl (h a ha b hb)]
  have key : ∀ s ∈ (Δ[A]).join Δ[B], (s.image (Sum.elim id id)).image (splitVertex A) = s := by
    intro s hs
    obtain ⟨-, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hs
    rw [Finset.image_image]
    refine (Finset.image_congr (g := id) fun x hx => ?_).trans Finset.image_id
    rcases x with x | x
    · have hx' := Finset.mem_toLeft.2 hx
      rcases hl with hl | hl
      · simp [hl] at hx'
      · exact ite_eq_left ((mem_fullSub_orderComplex.1 hl).2.2 x hx')
    · have hx' := Finset.mem_toRight.2 hx
      rcases hr with hr | hr
      · simp [hr] at hx'
      · refine ite_eq_right fun hA => ?_
        exact lt_irrefl x (h x hA x ((mem_fullSub_orderComplex.1 hr).2.2 x hx'))
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
    rwa [key r hr]
  · exact fun hs => ⟨_, mem_map_iff.2 ⟨s, hs, rfl⟩, key s hs⟩

private theorem exists_image_eq {γ γ' : Type*} [DecidableEq γ'] {M : PreAbstractSimplicialComplex γ}
    {f : γ ↪ γ'} {s : Finset γ'} (h : s = ∅ ∨ s ∈ M.map f) :
    ∃ r, (r = ∅ ∨ r ∈ M) ∧ r.image f = s := by
  rcases h with h | h
  · exact ⟨∅, Or.inl rfl, by rw [h, Finset.image_empty]⟩
  · obtain ⟨r, hr, h⟩ := mem_map_iff.1 h
    exact ⟨r, Or.inr hr, h⟩

/-- The join of the images of two complexes under injective maps. -/
theorem map_join_sumMap {α β α' β' : Type*} [DecidableEq α'] [DecidableEq β']
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (c : α ↪ α')
    (d : β ↪ β') : (K.join L).map (c.sumMap d) = (K.map c).join (L.map d) := by
  have hl (t : Finset (α ⊕ β)) : (t.image (c.sumMap d)).toLeft = t.toLeft.image c := by
    ext x
    simp
  have hr (t : Finset (α ⊕ β)) : (t.image (c.sumMap d)).toRight = t.toRight.image d := by
    ext x
    simp
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 ht
    refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨h₁.image _, ?_, ?_⟩
    · rw [hl, Finset.image_eq_empty]
      exact h₂.imp id fun h => mem_map_iff.2 ⟨_, h, rfl⟩
    · rw [hr, Finset.image_eq_empty]
      exact h₃.imp id fun h => mem_map_iff.2 ⟨_, h, rfl⟩
  · intro hs
    obtain ⟨h₁, h₂, h₃⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hs
    obtain ⟨r, hr', hrs⟩ := exists_image_eq h₂
    obtain ⟨r', hr'', hrs'⟩ := exists_image_eq h₃
    have himg : (r.disjSum r').image (c.sumMap d) = s := by
      ext x
      rcases x with x | x
      · rw [← Finset.mem_toLeft, hl, Finset.toLeft_disjSum, hrs, Finset.mem_toLeft]
      · rw [← Finset.mem_toRight, hr, Finset.toRight_disjSum, hrs', Finset.mem_toRight]
    refine ⟨_, PreAbstractSimplicialComplex.mem_join_iff.2 ⟨?_, ?_, ?_⟩, himg⟩
    · rw [← himg] at h₁
      exact Finset.image_nonempty.1 h₁
    · rwa [Finset.toLeft_disjSum]
    · rwa [Finset.toRight_disjSum]

/-- The suspension of the image of a complex under an injective map. -/
theorem map_suspension {α β : Type*} [DecidableEq β] (L : PreAbstractSimplicialComplex α)
    (c : α ↪ β) :
    (suspension L).map (c.sumMap (Function.Embedding.refl Bool)) = suspension (L.map c) := by
  rw [suspension, map_join_sumMap, map_embedding_refl, suspension]

/-- **The general homotopy complementation formula** (A. Björner, J. W. Walker, *A homotopy
complementation formula for partially ordered sets*). Let `S` be a subset of a poset and `F ⊆ S` a
finite antichain such that the order complex of `S \ F` is contractible. Then the order complex of
`S` is homotopy equivalent to the wedge, over the elements `y` of `F`, of the suspensions of the
joins `Δ(S_{< y}) * Δ(S_{> y})`. -/
theorem nonempty_homotopyEquiv_onePointWedge_of_isAntichain {S F : Set X} (hFS : F ⊆ S) [Finite F]
    (hF : IsAntichain (· ≤ ·) F) [ContractibleSpace (Poly Δ[S \ F])] :
    Nonempty (Poly Δ[S] ≃ₕ Poly (onePointWedge.{u}
      (fun y : F => suspension ((Δ[S ∩ Set.Iio y.1]).join Δ[S ∩ Set.Ioi y.1]))
        fun _ => Sum.inr true)) := by
  classical
  have : ContractibleSpace (Poly (fullSub Δ[S] Fᶜ)) := by
    have h : fullSub Δ[S] Fᶜ = Δ[S \ F] := SetLike.ext fun s => by
      rw [mem_fullSub, mem_fullSub, mem_fullSub, and_assoc, ← Set.subset_inter_iff]
      rfl
    rw [h]
    infer_instance
  obtain ⟨e⟩ := nonempty_homotopyEquiv_onePointWedge_suspension (N := Δ[S]) (F := F)
    (Lk := fun y => Δ[S ∩ Set.Iio y.1 ∪ S ∩ Set.Ioi y.1])
    (fun s hs a ha b hb haF hbF => by
      by_contra hne
      rcases (mem_fullSub_orderComplex.1 hs).2.1 a ha b hb with h | h
      · exact hF haF hbF hne h
      · exact hF hbF haF (Ne.symm hne) h)
    (fun y hy => singleton_mem_fullSub_orderComplex.2 (hFS hy))
    fun y s => by
      rw [mem_fullSub_orderComplex, mem_fullSub_orderComplex]
      constructor
      · rintro ⟨hne, hch, hS⟩
        have hy : ∀ a ∈ s, a ∈ S ∧ (a < y.1 ∨ y.1 < a) := fun a ha =>
          (hS a ha).elim (fun h => ⟨h.1, Or.inl h.2⟩) fun h => ⟨h.1, Or.inr h.2⟩
        refine ⟨hne, fun h => (hy _ h).2.elim (lt_irrefl _) (lt_irrefl _),
          Finset.insert_nonempty _ _, fun a ha b hb => ?_, fun a ha => ?_⟩
        · rcases Finset.mem_insert.1 ha with rfl | ha' <;>
            rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact Or.inl le_rfl
          · exact (hy b hb').2.symm.imp le_of_lt le_of_lt
          · exact (hy a ha').2.imp le_of_lt le_of_lt
          · exact hch a ha' b hb'
        · rcases Finset.mem_insert.1 ha with rfl | ha'
          exacts [hFS y.2, (hy a ha').1]
      · rintro ⟨hne, hys, -, hch, hS⟩
        refine ⟨hne, fun a ha b hb => hch a (Finset.mem_insert_of_mem ha) b
          (Finset.mem_insert_of_mem hb), fun a ha => ?_⟩
        have haS := hS a (Finset.mem_insert_of_mem ha)
        have hay : a ≠ y.1 := fun h => hys (h ▸ ha)
        rcases hch a (Finset.mem_insert_of_mem ha) y.1 (Finset.mem_insert_self _ _) with h | h
        · exact Or.inl ⟨haS, lt_of_le_of_ne h hay⟩
        · exact Or.inr ⟨haS, lt_of_le_of_ne h hay.symm⟩
  obtain ⟨e'⟩ := nonempty_homeomorph_onePointWedge_map.{u}
    (fun y : F => suspension Δ[S ∩ Set.Iio y.1 ∪ S ∩ Set.Ioi y.1]) (fun _ => Sum.inr true)
    (fun _ => (Sum.inr true : (X ⊕ X) ⊕ Bool))
    (fun y => (splitVertex (S ∩ Set.Iio y.1)).sumMap (Function.Embedding.refl Bool)) fun _ => rfl
  have h : (fun y : F => (suspension Δ[S ∩ Set.Iio y.1 ∪ S ∩ Set.Ioi y.1]).map
      ((splitVertex (S ∩ Set.Iio y.1)).sumMap (Function.Embedding.refl Bool))) =
      fun y : F => suspension ((Δ[S ∩ Set.Iio y.1]).join Δ[S ∩ Set.Ioi y.1]) := by
    funext y
    rw [map_suspension,
      map_splitVertex fun a (ha : a ∈ S ∩ Set.Iio y.1) b (hb : b ∈ S ∩ Set.Ioi y.1) =>
      lt_trans ha.2 hb.2]
  rw [h] at e'
  exact ⟨e.trans e'.toHomotopyEquiv⟩

end Antichain

end TopComb
