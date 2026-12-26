module

public import TopComb.SimpleHomotopyTypes.Approximations
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Attaching a cone along a homotopy class

Let `T` be a finite simplicial complex, `K` a finite simplicial complex and `ψ` a homotopy class of
maps `|T| → |K|`. The relation `Att T K ψ L j` says that the complex `L`, with the class
`j : |K| → |L|`, is the result of attaching a cone over `T` to `K` along `ψ`, up to simple classes.

* `TopComb.SimpleHomotopy.exists_att`: existence;
* `TopComb.SimpleHomotopy.Att.simpleUnder`: **uniqueness and naturality**: a simple class
  `φ : |K| → |K'|` extends to a simple class of the results for `ψ` and `φ ∘ ψ`;
* `TopComb.SimpleHomotopy.exists_literal`: every class `|T| → |K|` becomes the inclusion of a
  subcomplex after an expansion of `K`;
* `TopComb.SimpleHomotopy.att_coneOn`: if `T` is a subcomplex of `K`, the result is `K` with a cone
  over `T`;
* `TopComb.SimpleHomotopy.Att.comm`: two cones can be attached in either order.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

section Att

variable {τ : Type} {T : AbstractSimplicialComplex τ} {α β γ δ : Type}
  {K : PreAbstractSimplicialComplex α} {K' : PreAbstractSimplicialComplex β}
  {L : PreAbstractSimplicialComplex γ} {L' : PreAbstractSimplicialComplex δ}

open scoped Classical in
/-- `Att T K ψ L j`: up to simple classes, `L` is the finite complex `K` with a cone over `T`
attached along the class `ψ : |T| → |K|`, and `j` is the class of the inclusion of `|K|`. -/
def Att (T : AbstractSimplicialComplex τ) (K : PreAbstractSimplicialComplex α)
    (ψ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K)) (L : PreAbstractSimplicialComplex γ)
    (j : Cls (Poly K) (Poly L)) : Prop :=
  K.faces.Finite ∧ ∃ (r : ℕ) (φ : IteratedVertex r τ T → α)
    (g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)), cls g = ψ ∧ Approx r φ g ∧
      SimpleUnder (attachIncl φ (iter T r) K) j

theorem Att.of_approx (hK : K.faces.Finite) {r : ℕ} {φ : IteratedVertex r τ T → α}
    {g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)} [d : DecidableEq α]
    [d' : DecidableEq (IteratedVertex r τ T)] (h : Approx r φ g) {j : Cls (Poly K) (Poly L)}
    (hj : SimpleUnder (attachIncl φ (iter T r) K) j) : Att T K (cls g) L j := by
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : d' = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact ⟨hK, r, φ, g, rfl, h, hj⟩

variable {ψ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K)} {j : Cls (Poly K) (Poly L)}

theorem Att.finite (h : Att T K ψ L j) : K.faces.Finite := h.1

theorem Att.finite_right (h : Att T K ψ L j) : L.faces.Finite := by
  obtain ⟨-, r, φ, g, -, -, χ, hχ, -⟩ := h
  exact hχ.finite.2

/-- The result is only determined up to simple classes. -/
theorem Att.right (h : Att T K ψ L j) {j' : Cls (Poly K) (Poly L')} (h' : SimpleUnder j j') :
    Att T K ψ L' j' := by
  obtain ⟨hK, r, φ, g, h₁, h₂, h₃⟩ := h
  exact ⟨hK, r, φ, g, h₁, h₂, h₃.trans h'⟩

/-- **Existence.** -/
theorem exists_att [Finite τ] (hK : K.faces.Finite)
    (ψ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K)) :
    ∃ (γ : Type) (L : PreAbstractSimplicialComplex γ) (j : Cls (Poly K) (Poly L)),
      Att T K ψ L j := by
  classical
  obtain ⟨g, rfl⟩ := exists_cls ψ
  obtain ⟨r, φ, h⟩ := exists_approx g
  exact ⟨_, _, _, .of_approx hK h
    (.refl (finite_attachCone (finite_iter T (Set.toFinite _) r) hK h.maps) _)⟩

/-- Uniqueness of the result. -/
theorem Att.simpleUnder_same [Finite τ] (h : Att T K ψ L j) {j' : Cls (Poly K) (Poly L')}
    (h' : Att T K ψ L' j') : SimpleUnder j j' := by
  classical
  obtain ⟨hK, r, φ, g, h₁, h₂, h₃⟩ := h
  obtain ⟨-, r', φ', g', h₁', h₂', h₃'⟩ := h'
  exact h₃.symm.trans ((simpleUnder_of_homotopic hK (SimpleHomotopy.cls_eq.1 (h₁.trans h₁'.symm))
    h₂ h₂').trans h₃')

theorem Approx.comp_polyMap [DecidableEq α] [DecidableEq β] {r : ℕ} {φ : IteratedVertex r τ T → α}
    {g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)} (h : Approx r φ g) {e : α → β}
    (he : MapsFaces e K K') : Approx r (e ∘ φ) ((polyMap e he).comp g) := by
  refine ⟨he.comp h.maps, fun x => ?_⟩
  rw [← polyMap_comp he h.maps]
  exact support_polyMap_mono he (h.support_subset x)

/-- **Naturality.** Let `φ : |K| → |K'|` be a simple class. The results of attaching a cone along
`ψ` and along `φ ∘ ψ` are joined by a simple class that extends `φ`. -/
theorem Att.simpleUnder [Finite τ] {φ : Cls (Poly K) (Poly K')} (hφ : IsSimple K K' φ)
    (h : Att T K ψ L j) {j' : Cls (Poly K') (Poly L')} (h' : Att T K' (φ ⊚ ψ) L' j') :
    SimpleUnder j (j' ⊚ φ) := by
  classical
  have hT : T.faces.Finite := Set.toFinite _
  induction hφ generalizing γ δ with
  | @incl α K K' hK hc =>
    obtain ⟨hK', r, f, g, rfl, h₂, h₃⟩ := h
    have h₄ : Approx r f ((polyIncl hc.le).comp g) :=
      ⟨fun σ hσ => hc.le (h₂.maps σ hσ), fun x => h₂.support_subset x⟩
    have h₅ : Att T K (cls (polyIncl hc.le) ⊚ cls g) (attachCone f (iter T r) K)
        (attachIncl f (iter T r) K) :=
      .of_approx hK h₄ (.refl (finite_attachCone (finite_iter T hT r) hK h₄.maps) _)
    exact h₃.symm.trans ((simpleUnder_attachCone_base (finite_iter T hT r) hK h₂.maps hc).trans
      ((h₅.simpleUnder_same h').comp_right _))
  | @relabel α β d K hK e he =>
    obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    obtain ⟨-, r, f, g, rfl, h₂, h₃⟩ := h
    have h₄ := h₂.comp_polyMap (mapsFaces_map e K)
    have h₅ : Att T (K.map e) (cls (polyMap e (mapsFaces_map e K)) ⊚ cls g)
        (attachCone (e ∘ f) (iter T r) (K.map e)) (attachIncl (e ∘ f) (iter T r) (K.map e)) :=
      .of_approx (finite_faces_map hK e) h₄
        (.refl (finite_attachCone (finite_iter T hT r) (finite_faces_map hK e) h₄.maps) _)
    exact h₃.symm.trans ((simpleUnder_attachCone_map (finite_iter T hT r) hK h₂.maps e he).trans
      ((h₅.simpleUnder_same h').comp_right _))
  | @comp α β γ' K L₁ M φ χ hχ hφ ih₁ ih₂ =>
    obtain ⟨_, N, i, hN⟩ := exists_att hφ.finite.2 (φ ⊚ ψ)
    rw [comp_assoc] at h'
    have h₁ := (ih₂ h hN).trans ((ih₁ hN h').comp_right φ)
    rwa [comp_assoc] at h₁
  | @inv α β K L₁ φ χ hφ h₁ h₂ ih =>
    have h₃ : Att T L₁ (φ ⊚ χ ⊚ ψ) L j := by rwa [comp_comp_eq h₂, one_comp]
    have h₄ := (ih h' h₃).comp_right χ
    rw [comp_assoc, h₂, comp_one] at h₄
    exact h₄.symm

/-- Replacing `K` along a simple class. -/
theorem Att.left [Finite τ] {ψ' : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K')}
    {j' : Cls (Poly K') (Poly L')} (h : Att T K' ψ' L' j') {φ : Cls (Poly K) (Poly K')}
    (hφ : IsSimple K K' φ) (hψ : φ ⊚ ψ = ψ') : Att T K ψ L' (j' ⊚ φ) := by
  obtain ⟨_, N, i, hN⟩ := exists_att hφ.finite.1 ψ
  subst hψ
  exact hN.right (hN.simpleUnder hφ h)

end Att

/-! ### Subcomplexes -/

section Literal

variable {τ : Type} {T : AbstractSimplicialComplex τ} {α : Type} [DecidableEq α]
  {K L : PreAbstractSimplicialComplex α}

theorem mapsFaces_of_map_le {S : PreAbstractSimplicialComplex τ} {e : τ → α} (h : S.map e ≤ K) :
    MapsFaces e S K := fun σ hσ => h (mem_map_iff.2 ⟨σ, hσ, rfl⟩)

theorem map_le_of_mapsFaces {S : PreAbstractSimplicialComplex τ} {e : τ → α}
    (h : MapsFaces e S K) : S.map e ≤ K := fun σ hσ => by
  obtain ⟨σ, hσ', rfl⟩ := mem_map_iff.1 hσ
  exact h σ hσ'

theorem singleton_notMem_sup_coneOn {S : PreAbstractSimplicialComplex α} {u v : α} (huv : v ≠ u)
    (hS : S ≤ K) (hu : ({u} : Finset α) ∉ K) : ({u} : Finset α) ∉ K ⊔ coneOn S v := fun h => by
  rcases h with h | h
  · exact hu h
  · rcases mem_coneOn_iff.1 h with h | h | ⟨σ, -, h⟩
    · exact hu (hS h)
    · exact huv (Finset.singleton_injective h).symm
    · exact huv (Finset.mem_singleton.1 (h ▸ Finset.mem_insert_self v σ))

/-- **Attaching a cone along the inclusion of a subcomplex.** -/
theorem att_coneOn [Finite τ] (hK : K.faces.Finite) {e : τ → α} (he : Function.Injective e)
    (h : T.toPreAbstractSimplicialComplex.map e ≤ K) {v : α} (hv : ({v} : Finset α) ∉ K)
    (hL : L = K ⊔ coneOn (T.toPreAbstractSimplicialComplex.map e) v) :
    Att T K (cls (polyMap e (mapsFaces_of_map_le h))) L
      (cls (polyIncl (hL ▸ le_sup_left : K ≤ L))) := by
  classical
  subst hL
  have hT : T.faces.Finite := Set.toFinite _
  have h₁ : Approx (T := T) 0 e (polyMap e (mapsFaces_of_map_le h)) :=
    ⟨mapsFaces_of_map_le h, fun x => (congrArg (fun y =>
      (polyMap e (mapsFaces_of_map_le h) y).1.1.support) (iterHomeo_zero T x)).superset⟩
  have h₂ : SimpleUnder (attachIncl e T.toPreAbstractSimplicialComplex K) _ :=
    (simpleUnder_attachCone_relabel (f := id) hT hK e he (mapsFaces_of_map_le h)).trans
      (simpleUnder_attachCone_coneOn hK h hv)
  exact Att.of_approx (T := T) (r := 0) hK h₁ (d' := fun a b => Classical.propDecidable (a = b)) h₂

theorem cls_pick [DecidableEq τ] (hT : T.faces.Finite) :
    cls (polyMap (pick T) mapsFaces_pick) = cls (sdHomeo T : C(_, _)) := by
  have := compactSpace_poly (finite_sd hT)
  exact SimpleHomotopy.cls_eq.2 (homotopic_of_common_face _ _ fun x =>
    ⟨_, (sdHomeo T x).2, support_pick_subset x, subset_rfl⟩)

/-- Every simplicial map of an iterated subdivision of `T` to `K` becomes homotopic to the inclusion
of a subcomplex isomorphic to `T` after an expansion of `K`. -/
theorem exists_literal_of_iter (hK : K.faces.Finite) (r : ℕ) {τ : Type}
    (T : AbstractSimplicialComplex τ) (hT : T.faces.Finite) {f : IteratedVertex r τ T → α}
    (hf : MapsFaces f (iter T r) K) :
    ∃ (ρ : Type) (_ : DecidableEq ρ) (R : PreAbstractSimplicialComplex ρ) (κ : α → ρ) (e : τ → ρ)
      (hκ : MapsFaces κ K R) (he : MapsFaces e T.toPreAbstractSimplicialComplex R),
      Function.Injective κ ∧ Function.Injective e ∧ R.faces.Finite ∧ CollapsesTo R (K.map κ) ∧
      (∀ s : Finset τ, s.image e ∈ R → s ∈ T) ∧
      cls (polyMap κ hκ) ⊚ cls (polyMap f hf) =
        cls (polyMap e he) ⊚ cls (iterHomeo T r : C(_, _)) := by
  classical
  induction r generalizing τ with
  | zero =>
    let f' : τ → α := f
    have hf' : MapsFaces f' T.toPreAbstractSimplicialComplex K := hf
    refine ⟨τ ⊕ α, inferInstance, cyl f' T.toPreAbstractSimplicialComplex K, Sum.inr, Sum.inl,
      mapsFaces_of_map_le map_inr_le_cyl, mapsFaces_of_map_le (map_inl_le_cyl hf'),
      Sum.inr_injective, Sum.inl_injective, finite_cyl hT hK, collapsesTo_cyl_base hT hK,
      fun s hs => ?_, ?_⟩
    · have h₁ : (s.image (Sum.inl : τ → τ ⊕ α)).toLeft = s := by ext; simp
      exact h₁ ▸ hs.2.1 (h₁.symm ▸ Finset.image_nonempty.1 hs.1)
    have h₁ : (iterHomeo T 0 : C(Poly (iter T 0), Poly T.toPreAbstractSimplicialComplex)) =
        ContinuousMap.id (Poly T.toPreAbstractSimplicialComplex) :=
      ContinuousMap.ext fun x => iterHomeo_zero T x
    have h₂ : cls (polyMap (Sum.inr : α → τ ⊕ α) (mapsFaces_of_map_le map_inr_le_cyl)) ⊚
        cls (polyMap f' hf') =
          cls (polyMap Sum.inl (mapsFaces_of_map_le (map_inl_le_cyl hf'))) := by
      rw [cls_polyMap_comp]
      refine cls_polyMap_eq hT _ _ fun σ hσ => ?_
      have hne : (σ.image (Sum.inr ∘ f') ∪ σ.image (Sum.inl : τ → τ ⊕ α)).Nonempty :=
        ((nonempty_of_mem hσ).image _).mono Finset.subset_union_left
      have hl : (σ.image (Sum.inr ∘ f') ∪ σ.image (Sum.inl : τ → τ ⊕ α)).toLeft = σ := by ext; simp
      have hr : (σ.image (Sum.inr ∘ f') ∪ σ.image (Sum.inl : τ → τ ⊕ α)).toRight = σ.image f' := by
        ext; simp
      refine ⟨hne, hl.symm ▸ aug_of_mem hσ, ?_⟩
      rw [hl, hr, Finset.union_self]
      exact aug_of_mem (hf' σ hσ)
    exact h₂.trans ((comp_one _).symm.trans (congrArg _ (congrArg cls h₁.symm)))
  | succ r ih =>
    obtain ⟨ρ, _, R, κ, e, hκ, he, hκi, hei, hR, hRK, -, h⟩ := ih T.barycentricSubdivision
      (finite_sd hT) (f := f) hf
    let g : τ ⊕ Face T → ρ ⊕ τ := Sum.elim Sum.inr (Sum.inl ∘ e)
    have hg : Function.Injective g := by
      rintro (a | a) (b | b) hab
      · simpa [g] using hab
      · simp [g] at hab
      · simp [g] at hab
      · have : e a = e b := by simpa [g] using hab
        rw [hei this]
    let G : PreAbstractSimplicialComplex (ρ ⊕ τ) := (sdCyl T).map g ⊔ R.map Sum.inl
    have hGR : CollapsesTo G (R.map Sum.inl) := by
      have h₁ := collapsesTo_sup ((collapsesTo_sdCyl_right hT).map g hg) (R.map Sum.inl) ?_
      · have h₂ : ((sd T).map Sum.inr).map g ⊔ R.map Sum.inl =
            (R.map Sum.inl : PreAbstractSimplicialComplex (ρ ⊕ τ)) := by
          refine sup_eq_right.2 fun σ hσ => ?_
          obtain ⟨σ, hσ', rfl⟩ := mem_map_iff.1 hσ
          obtain ⟨σ, hσ'', rfl⟩ := mem_map_iff.1 hσ'
          refine mem_map_iff.2 ⟨_, he σ hσ'', ?_⟩
          rw [Finset.image_image, Finset.image_image]
          rfl
        rwa [h₂] at h₁
      · intro σ hσ hσ'
        obtain ⟨s, hs, rfl⟩ := mem_map_iff.1 hσ
        refine mem_map_iff.2 ⟨s, mem_map_inr.2 ?_, rfl⟩
        have h₂ : s.toLeft = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
          have h₃ := (mem_map_inl.1 hσ').2
          refine Finset.notMem_empty a (h₃ ▸ Finset.mem_toRight.2 ?_)
          exact Finset.mem_image.2 ⟨.inl a, Finset.mem_toLeft.1 ha, rfl⟩
        refine ⟨hs.2.2.1 ?_, h₂⟩
        obtain ⟨a | b, hx⟩ := hs.1
        · exact (Finset.notMem_empty a (h₂ ▸ Finset.mem_toLeft.2 hx)).elim
        · exact ⟨b, Finset.mem_toRight.2 hx⟩
    have hgG : MapsFaces g (sdCyl T) G := fun σ hσ => .inl (mem_map_iff.2 ⟨σ, hσ, rfl⟩)
    have hRG : MapsFaces Sum.inl R G := fun σ hσ => .inr (mem_map_iff.2 ⟨σ, hσ, rfl⟩)
    have hTG : MapsFaces (Sum.inr : τ → ρ ⊕ τ) T.toPreAbstractSimplicialComplex G :=
      hgG.comp (f := Sum.inl) fun σ hσ => map_inl_le_sdCyl (mem_map_iff.2 ⟨σ, hσ, rfl⟩)
    refine ⟨ρ ⊕ τ, inferInstance, G, Sum.inl ∘ κ, Sum.inr, hRG.comp hκ, hTG,
      Sum.inl_injective.comp hκi, Sum.inr_injective, ?_, ?_, fun s hs => ?_, ?_⟩
    · exact (finite_faces_map (finite_sdCyl hT) g).union (finite_faces_map hR _)
    · have h₁ := hGR.trans (hRK.map (Sum.inl : ρ → ρ ⊕ τ) Sum.inl_injective)
      rwa [map_map] at h₁
    · have hne := Finset.image_nonempty.1 (nonempty_of_mem hs)
      rcases hs with hs | hs
      · obtain ⟨t, ht, h₁⟩ := mem_map_iff.1 hs
        have h₂ : s ⊆ t.toLeft := fun a ha => by
          obtain ⟨b | b, hb, h₃⟩ := Finset.mem_image.1 (h₁ ▸ Finset.mem_image_of_mem Sum.inr ha)
          · obtain rfl : b = a := by simpa [g] using h₃
            exact Finset.mem_toLeft.2 hb
          · simp [g] at h₃
        exact mem_of_subset (ht.2.1 (hne.mono h₂)) h₂ hne
      · obtain ⟨a, ha⟩ := hne
        have h₁ : a ∈ (s.image (Sum.inr : τ → ρ ⊕ τ)).toRight := by simpa using ha
        exact (Finset.notMem_empty a ((mem_map_inl.1 hs).2 ▸ h₁)).elim
    · have h₁ : cls (polyMap Sum.inl hRG) ⊚ cls (polyMap e he) =
          cls (polyMap Sum.inr hTG) ⊚ cls (sdHomeo T : C(_, _)) := by
        have h₂ := congrArg (cls (polyMap g hgG) ⊚ ·) (cls_inr_sdCyl hT)
        rw [cls_polyMap_comp, ← comp_assoc, cls_polyMap_comp, cls_pick hT] at h₂
        rw [cls_polyMap_comp]
        exact h₂
      have h₃ : (iterHomeo T (r + 1) :
          C(Poly (iter T (r + 1)), Poly T.toPreAbstractSimplicialComplex)) =
          (sdHomeo T : C(Poly (sd T), Poly T.toPreAbstractSimplicialComplex)).comp
            (iterHomeo T.barycentricSubdivision r : C(Poly (iter T.barycentricSubdivision r), _)) :=
        ContinuousMap.ext (by intro x; exact iterHomeo_succ T r x)
      have h₄ : cls (iterHomeo T (r + 1) :
            C(Poly (iter T (r + 1)), Poly T.toPreAbstractSimplicialComplex)) =
          cls (sdHomeo T : C(Poly (sd T), Poly T.toPreAbstractSimplicialComplex)) ⊚
          cls (iterHomeo T.barycentricSubdivision r :
            C(Poly (iter T.barycentricSubdivision r), Poly (sd T))) := by
        rw [h₃, cls_comp]
        rfl
      have h₅ := congrArg (cls (polyMap Sum.inl hRG) ⊚ ·) h
      rw [← comp_assoc, ← comp_assoc, h₁, cls_polyMap_comp, comp_assoc] at h₅
      exact h₅.trans (congrArg _ h₄.symm)

theorem mem_of_image_mem {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {R : PreAbstractSimplicialComplex ι}
    {s : Finset ι} (h : s.image Sum.inl ∈ R.map (Sum.inl : ι → ι ⊕ κ)) : s ∈ R := by
  obtain ⟨t, ht, h₁⟩ := mem_map_iff.1 h
  rwa [← Finset.image_injective Sum.inl_injective h₁]

/-- **Realizing classes by subcomplexes.** For two classes `ψ₁ : |T₁| → |K|` and
`ψ₂ : |T₂| → |K|` there is a simple class `κ : |K| → |R|` such that `κ ∘ ψ₁` and `κ ∘ ψ₂` are the
classes of inclusions of subcomplexes. The vertex type has two spare elements, and all faces of `R`
with vertices in `T₂` are faces of `T₂`. -/
theorem exists_literal₂ {τ₁ τ₂ : Type} [Finite τ₁] [Finite τ₂] {T₁ : AbstractSimplicialComplex τ₁}
    {T₂ : AbstractSimplicialComplex τ₂} (hK : K.faces.Finite)
    (ψ₁ : Cls (Poly T₁.toPreAbstractSimplicialComplex) (Poly K))
    (ψ₂ : Cls (Poly T₂.toPreAbstractSimplicialComplex) (Poly K)) :
    ∃ (ρ : Type) (_ : DecidableEq ρ) (R : PreAbstractSimplicialComplex ρ) (v w : ρ)
      (κ : Cls (Poly K) (Poly R)) (e₁ : τ₁ → ρ) (e₂ : τ₂ → ρ)
      (h₁ : T₁.toPreAbstractSimplicialComplex.map e₁ ≤ R)
      (h₂ : T₂.toPreAbstractSimplicialComplex.map e₂ ≤ R),
      v ≠ w ∧ ({v} : Finset ρ) ∉ R ∧ ({w} : Finset ρ) ∉ R ∧ IsSimple K R κ ∧
      Function.Injective e₁ ∧ Function.Injective e₂ ∧
      (∀ s : Finset τ₂, s.image e₂ ∈ R → s ∈ T₂) ∧
      κ ⊚ ψ₁ = cls (polyMap e₁ (mapsFaces_of_map_le h₁)) ∧
      κ ⊚ ψ₂ = cls (polyMap e₂ (mapsFaces_of_map_le h₂)) := by
  classical
  have key : ∀ {τ : Type} [Finite τ] (T : AbstractSimplicialComplex τ) {α : Type} [DecidableEq α]
      {K : PreAbstractSimplicialComplex α} (_ : K.faces.Finite)
      (ψ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K)),
      ∃ (ρ : Type) (_ : DecidableEq ρ) (R : PreAbstractSimplicialComplex ρ) (κ : α → ρ) (e : τ → ρ)
        (hκ : MapsFaces κ K R) (he : MapsFaces e T.toPreAbstractSimplicialComplex R),
        Function.Injective κ ∧ Function.Injective e ∧ IsSimple K R (cls (polyMap κ hκ)) ∧
          (∀ s : Finset τ, s.image e ∈ R → s ∈ T) ∧
          cls (polyMap κ hκ) ⊚ ψ = cls (polyMap e he) := by
    intro τ _ T α _ K hK ψ
    have hT : T.faces.Finite := Set.toFinite _
    obtain ⟨g, rfl⟩ := exists_cls ψ
    obtain ⟨r, φ, hφ⟩ := exists_approx g
    obtain ⟨ρ, _, R, κ, e, hκ, he, hκi, hei, hR, hRK, hs, h⟩ :=
      exists_literal_of_iter hK r T hT hφ.maps
    refine ⟨ρ, inferInstance, R, κ, e, hκ, he, hκi, hei, ?_, hs, ?_⟩
    · have h₁ := (IsSimple.incl hR hRK).comp (IsSimple.relabel hK κ hκi.injOn)
      rwa [cls_comp, polyIncl_comp_polyMap] at h₁
    · rw [hφ.cls_eq hT, ← comp_assoc] at h
      have h₁ := congrArg (· ⊚ cls ((iterHomeo T r).symm :
        C(Poly T.toPreAbstractSimplicialComplex, Poly (iter T r)))) h
      rwa [comp_assoc, comp_symm_homeomorph, comp_one, comp_assoc, comp_symm_homeomorph,
        comp_one] at h₁
  obtain ⟨ρ₁, _, R₁, κ₁, e₁, hκ₁, he₁, hκ₁i, he₁i, h₁, -, h₁'⟩ := key T₁ hK ψ₁
  obtain ⟨ρ₂, _, R₂, κ₂, e₂, hκ₂, he₂, hκ₂i, he₂i, h₂, hs₂, h₂'⟩ :=
    key T₂ h₁.finite.2 (cls (polyMap κ₁ hκ₁) ⊚ ψ₂)
  let l : ρ₂ → ρ₂ ⊕ Bool := Sum.inl
  have hl : MapsFaces l R₂ (R₂.map l) := mapsFaces_map l R₂
  have hv : ∀ b, ({.inr b} : Finset (ρ₂ ⊕ Bool)) ∉ R₂.map l := fun b hb => by
    have h : b ∈ (({.inr b} : Finset (ρ₂ ⊕ Bool))).toRight := by simp
    exact Finset.notMem_empty b ((mem_map_inl.1 hb).2 ▸ h)
  have hm₁ : MapsFaces (l ∘ κ₂ ∘ e₁) T₁.toPreAbstractSimplicialComplex (R₂.map l) :=
    hl.comp (hκ₂.comp he₁)
  have hm₂ : MapsFaces (l ∘ e₂) T₂.toPreAbstractSimplicialComplex (R₂.map l) := hl.comp he₂
  refine ⟨ρ₂ ⊕ Bool, inferInstance, R₂.map l, .inr true, .inr false,
    cls (polyMap l hl) ⊚ cls (polyMap κ₂ hκ₂) ⊚ cls (polyMap κ₁ hκ₁), l ∘ κ₂ ∘ e₁, l ∘ e₂,
    map_le_of_mapsFaces hm₁, map_le_of_mapsFaces hm₂, by simp, hv _, hv _, ?_,
    Sum.inl_injective.comp (hκ₂i.comp he₁i),
    Sum.inl_injective.comp he₂i, fun s hs => hs₂ s ?_, ?_, ?_⟩
  · exact (IsSimple.relabel h₂.finite.2 l Sum.inl_injective.injOn).comp (h₂.comp h₁)
  · rw [← Finset.image_image] at hs
    exact mem_of_image_mem (κ := Bool) hs
  · rw [comp_assoc, comp_assoc, h₁', cls_polyMap_comp, cls_polyMap_comp]
  · rw [comp_assoc, comp_assoc, h₂', cls_polyMap_comp]

/-- **Two cones can be attached in either order.** -/
theorem Att.comm {τ₁ τ₂ β γ : Type} [Finite τ₁] [Finite τ₂] {T₁ : AbstractSimplicialComplex τ₁}
    {T₂ : AbstractSimplicialComplex τ₂} {L₁ : PreAbstractSimplicialComplex β}
    {L₂ : PreAbstractSimplicialComplex γ}
    {ψ₁ : Cls (Poly T₁.toPreAbstractSimplicialComplex) (Poly K)}
    {ψ₂ : Cls (Poly T₂.toPreAbstractSimplicialComplex) (Poly K)} {j₁ : Cls (Poly K) (Poly L₁)}
    {j₂ : Cls (Poly L₁) (Poly L₂)} (h₁ : Att T₁ K ψ₁ L₁ j₁) (h₂ : Att T₂ L₁ (j₁ ⊚ ψ₂) L₂ j₂) :
    ∃ (δ : Type) (M : PreAbstractSimplicialComplex δ) (i : Cls (Poly K) (Poly M))
      (i' : Cls (Poly M) (Poly L₂)),
      Att T₂ K ψ₂ M i ∧ Att T₁ M (i ⊚ ψ₁) L₂ i' ∧ i' ⊚ i = j₂ ⊚ j₁ := by
  classical
  obtain ⟨ρ, _, R, v, w, κ, e₁, e₂, he₁, he₂, hvw, hv, hw, hκ, hi₁, hi₂, -, hψ₁, hψ₂⟩ :=
    exists_literal₂ h₁.finite ψ₁ ψ₂
  have hR := hκ.finite.2
  let C₁ := coneOn (T₁.toPreAbstractSimplicialComplex.map e₁) v
  let C₂ := coneOn (T₂.toPreAbstractSimplicialComplex.map e₂) w
  have hw' := singleton_notMem_sup_coneOn hvw he₁ hw
  have hv' := singleton_notMem_sup_coneOn hvw.symm he₂ hv
  have hf₁ : (R ⊔ C₁).faces.Finite := finite_sup_coneOn hR he₁ v
  have hf₂ : (R ⊔ C₂).faces.Finite := finite_sup_coneOn hR he₂ w
  have a₁ := att_coneOn hR hi₁ he₁ hv rfl
  have a₂ := att_coneOn hR hi₂ he₂ hw rfl
  have b₁ := att_coneOn hf₂ hi₁ (he₁.trans le_sup_left) hv' (sup_right_comm R C₁ C₂)
  have b₂ := att_coneOn hf₁ hi₂ (he₂.trans le_sup_left) hw' rfl
  rw [← hψ₁] at a₁
  rw [← hψ₂] at a₂
  obtain ⟨φ₁, hφ₁, h₃⟩ := h₁.simpleUnder hκ a₁
  have h₇ : φ₁ ⊚ j₁ ⊚ ψ₂ = cls (polyMap e₂ (mapsFaces_of_map_le (he₂.trans le_sup_left))) := by
    rw [comp_comp_eq h₃, comp_assoc, hψ₂, cls_comp, polyIncl_comp_polyMap]
  rw [← h₇] at b₂
  obtain ⟨φ₂, hφ₂, h₄⟩ := h₂.simpleUnder hφ₁ b₂
  obtain ⟨φ₃, hφ₃, h₅, -⟩ := hφ₂.exists_inv
  refine ⟨ρ, R ⊔ C₂, _, φ₃ ⊚ cls (polyIncl (le_sup_left.trans_eq (sup_right_comm R C₂ C₁))),
    a₂.left hκ rfl, ?_, ?_⟩
  · rw [comp_assoc, hψ₁, cls_comp, polyIncl_comp_polyMap]
    exact b₁.right (hφ₃.simpleUnder _)
  · rw [comp_assoc, ← comp_assoc (cls (polyIncl _)), cls_comp, polyIncl_comp]
    have h₆ := congrArg (φ₃ ⊚ · ⊚ j₁) h₄
    rw [comp_assoc φ₂, comp_comp_eq h₅, one_comp, comp_assoc, h₃, ← comp_assoc (cls _), cls_comp,
      polyIncl_comp] at h₆
    exact h₆.symm

end Literal

end TopComb.SimpleHomotopy
