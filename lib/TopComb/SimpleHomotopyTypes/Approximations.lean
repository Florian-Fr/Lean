module

public import TopComb.SimpleHomotopyTypes.Subdivisions
public import TopComb.TransformationGroups.ExercisesIEquivariantApproximation
import TopComb.Nerve.FiberLemma
import TopComb.Nerve.MappingCylinder
import TopComb.AntipodalCoincidence.FineMap

/-!
# Simplicial approximations and attached cones

Let `T` be a finite simplicial complex and `K` a simplicial complex.

* `TopComb.SimpleHomotopy.Approx`: a simplicial map `φ : T⁽ʳ⁾ → K` of the `r`-th barycentric
  subdivision is a simplicial approximation of `g : |T| → |K|` if `|φ|(x)` lies in the carrier
  of `g(x)` for all `x`;
* `TopComb.SimpleHomotopy.exists_approx`: the existence of simplicial approximations;
* `TopComb.SimpleHomotopy.simpleUnder_of_homotopic`: attaching a cone along simplicial
  approximations of homotopic maps gives the same result up to simple classes.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike Topology

namespace TopComb.SimpleHomotopy

/-! ### The subdivision homeomorphisms -/

section Homeo

theorem realizationHomeomorph_symm_val {ι : Type*} (K : AbstractSimplicialComplex ι)
    (x : Poly K.toPreAbstractSimplicialComplex) :
    ((realizationHomeomorph K).symm x).1 = x.1.1 := by
  rw [← realizationHomeomorph_val, Homeomorph.apply_symm_apply]

variable {τ : Type} (T : AbstractSimplicialComplex τ)

/-- The homeomorphism of the polyhedron of the barycentric subdivision with `|T|`. -/
def sdHomeo : Poly (sd T) ≃ₜ Poly T.toPreAbstractSimplicialComplex :=
  (realizationHomeomorph _).symm.trans
    (T.barycentricSubdivisionRealizationHomeomorph.trans (realizationHomeomorph T))

/-- The iterated barycentric subdivision as a precomplex. -/
abbrev iter (r : ℕ) : PreAbstractSimplicialComplex (IteratedVertex r τ T) :=
  (iteratedSubdivision r T).toPreAbstractSimplicialComplex

/-- The homeomorphism of the polyhedron of the iterated barycentric subdivision with `|T|`. -/
def iterHomeo (r : ℕ) : Poly (iter T r) ≃ₜ Poly T.toPreAbstractSimplicialComplex :=
  (realizationHomeomorph _).symm.trans
    ((iteratedSubdivisionHomeomorph r T).trans (realizationHomeomorph T))

theorem iterHomeo_zero (x : Poly (iter T 0)) : iterHomeo T 0 x = x :=
  (realizationHomeomorph T).apply_symm_apply x

theorem iterHomeo_succ (r : ℕ) (x : Poly (iter T (r + 1))) :
    iterHomeo T (r + 1) x = sdHomeo T (iterHomeo T.barycentricSubdivision r x) := by
  change _ = realizationHomeomorph T (T.barycentricSubdivisionRealizationHomeomorph
    ((realizationHomeomorph _).symm (realizationHomeomorph _ _)))
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem finite_iter (hT : T.faces.Finite) (r : ℕ) : (iter T r).faces.Finite := by
  induction r generalizing τ with
  | zero => exact hT
  | succ r ih => exact ih _ (finite_sd hT)

theorem card_le_of_mem_iter {D : ℕ} (hD : ∀ σ ∈ T, σ.card ≤ D) (r : ℕ)
    {σ : Finset (IteratedVertex r τ T)} (hσ : σ ∈ iter T r) : σ.card ≤ D := by
  induction r generalizing τ with
  | zero => exact hD σ hσ
  | succ r ih =>
    exact ih T.barycentricSubdivision (fun _ h =>
      TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision hD h) hσ

variable {T}

/-- The choice of vertices is a simplicial approximation of the subdivision homeomorphism. -/
theorem support_pick_subset [DecidableEq τ] (x : Poly (sd T)) :
    (polyMap (pick T) mapsFaces_pick x).1.1.support ⊆ (sdHomeo T x).1.1.support := by
  rw [support_polyMap]
  intro v hv
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hv
  have h := AntipodalCoincidence.subset_support_barycentricSubdivisionRealizationMap
    ((realizationHomeomorph _).symm x) (F := F) (by rwa [realizationHomeomorph_symm_val])
  have h₁ : (sdHomeo T x).1.1 = (T.barycentricSubdivisionRealizationHomeomorph
    ((realizationHomeomorph _).symm x)).1 := realizationHomeomorph_val T _
  rw [h₁, barycentricSubdivisionRealizationHomeomorph_apply]
  exact h (pick_mem T F)

end Homeo

/-! ### Replacing simplicial maps by maps of subdivisions -/

section Refine

variable {β : Type} [DecidableEq β] {K : PreAbstractSimplicialComplex β}

theorem support_polyMap_mono {α : Type*} {S : PreAbstractSimplicialComplex α} {f : α → β}
    (hf : MapsFaces f S K) {x y : Poly S} (h : x.1.1.support ⊆ y.1.1.support) :
    (polyMap f hf x).1.1.support ⊆ (polyMap f hf y).1.1.support := by
  rw [support_polyMap, support_polyMap]
  exact Finset.image_subset_image h

/-- A simplicial map of `T` can be replaced by a simplicial map of an iterated barycentric
subdivision, up to simple classes. -/
theorem exists_simpleUnder_iter (hK : K.faces.Finite) (r : ℕ) {τ : Type} [dτ : DecidableEq τ]
    (T : AbstractSimplicialComplex τ) (hT : T.faces.Finite) {f : τ → β}
    (hf : MapsFaces f T.toPreAbstractSimplicialComplex K)
    [d : DecidableEq (IteratedVertex r τ T)] :
    ∃ (f' : IteratedVertex r τ T → β) (hf' : MapsFaces f' (iter T r) K),
      SimpleUnder (attachIncl f T.toPreAbstractSimplicialComplex K) (attachIncl f' (iter T r) K) ∧
      ∀ x, (polyMap f' hf' x).1.1.support ⊆ (polyMap f hf (iterHomeo T r x)).1.1.support := by
  induction r generalizing τ with
  | zero =>
    obtain rfl : dτ = d := Subsingleton.elim _ _
    refine ⟨f, hf, .refl (finite_attachCone hT hK hf) _, fun x => ?_⟩
    rw [iterHomeo_zero]
    exact subset_rfl
  | succ r ih =>
    obtain ⟨f', hf', h₁, h₂⟩ := ih T.barycentricSubdivision (finite_sd hT)
      (hf.comp mapsFaces_pick) (d := d)
    refine ⟨f', hf', (simpleUnder_sd hT hK hf).trans h₁, fun x => (h₂ x).trans ?_⟩
    rw [iterHomeo_succ, ← polyMap_comp hf mapsFaces_pick]
    exact support_polyMap_mono hf (support_pick_subset _)

end Refine

/-! ### Simplicial approximations -/

section Approx

variable {τ β : Type} [DecidableEq β] {T : AbstractSimplicialComplex τ}
  {K : PreAbstractSimplicialComplex β}

/-- The simplicial map `φ` of the `r`-th barycentric subdivision of `T` is a **simplicial
approximation** of `g : |T| → |K|`: the point `|φ|(x)` lies in the carrier of `g(x)` for
all `x`. -/
structure Approx (r : ℕ) (φ : IteratedVertex r τ T → β)
    (g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)) : Prop where
  maps : MapsFaces φ (iter T r) K
  support_subset : ∀ x, (polyMap φ maps x).1.1.support ⊆ (g (iterHomeo T r x)).1.1.support

/-- Every face is the support of a point. -/
theorem exists_support_eq {ι : Type} {S : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ S) : ∃ x : Poly S, x.1.1.support = σ := by
  let F : Face (⊤ : AbstractSimplicialComplex ι) := ⟨σ, nonempty_of_mem hσ⟩
  let x := barycentricSubdivisionRealizationMap (⊤ : AbstractSimplicialComplex ι)
    (_root_.AbstractSimplicialComplex.vertex _ F)
  have hx : x.1.support = σ := by
    rw [barycentricSubdivisionRealizationMap_val, vertex_val,
      barycentricSubdivisionLinearMap_single]
    exact AntipodalCoincidence.support_faceBarycenter F
  exact ⟨⟨x, by rwa [mem_poly, hx]⟩, hx⟩

theorem Approx.cls_eq {r : ℕ} {φ : IteratedVertex r τ T → β}
    {g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)} (h : Approx r φ g)
    (hT : T.faces.Finite) :
    cls (polyMap φ h.maps) = cls g ⊚ cls (iterHomeo T r : C(_, _)) := by
  have := compactSpace_poly (finite_iter T hT r)
  exact SimpleHomotopy.cls_eq.2 (homotopic_of_common_face _ _ fun x =>
    ⟨_, (g (iterHomeo T r x)).2, h.support_subset x, subset_rfl⟩)

/-- Simplicial approximations of the same map on the same subdivision are contiguous. -/
theorem Approx.simpleUnder {r : ℕ} {φ φ' : IteratedVertex r τ T → β}
    {g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)} (h : Approx r φ g) (h' : Approx r φ' g)
    (hT : T.faces.Finite) (hK : K.faces.Finite) [DecidableEq (IteratedVertex r τ T)] :
    SimpleUnder (attachIncl φ (iter T r) K) (attachIncl φ' (iter T r) K) := by
  refine simpleUnder_of_contiguous (finite_iter T hT r) hK fun σ hσ => ?_
  obtain ⟨x, rfl⟩ := exists_support_eq hσ
  have h₁ := h.support_subset x
  have h₂ := h'.support_subset x
  rw [support_polyMap] at h₁ h₂
  exact mem_of_subset (g (iterHomeo T r x)).2 (Finset.union_subset h₁ h₂)
    ((nonempty_of_mem x.2).image φ |>.mono Finset.subset_union_left)

/-- Simplicial approximations on finer subdivisions. -/
theorem Approx.exists_add (hK : K.faces.Finite) (s r : ℕ) {τ : Type}
    {T : AbstractSimplicialComplex τ} (hT : T.faces.Finite) {φ : IteratedVertex r τ T → β}
    {g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)} (h : Approx r φ g)
    [DecidableEq (IteratedVertex r τ T)] [DecidableEq (IteratedVertex (s + r) τ T)] :
    ∃ φ' : IteratedVertex (s + r) τ T → β, Approx (s + r) φ' g ∧
      SimpleUnder (attachIncl φ (iter T r) K) (attachIncl φ' (iter T (s + r)) K) := by
  induction r generalizing τ with
  | zero =>
    obtain ⟨f', hf', h₁, h₂⟩ := exists_simpleUnder_iter hK s T hT h.maps
      (dτ := ‹DecidableEq (IteratedVertex 0 τ T)›) (d := ‹DecidableEq (IteratedVertex (s + 0) τ T)›)
    refine ⟨f', ⟨hf', fun x => (h₂ x).trans ?_⟩, h₁⟩
    exact (h.support_subset (iterHomeo T s x)).trans
      (congrArg (fun y => (g y).1.1.support) (iterHomeo_zero T (iterHomeo T s x))).subset
  | succ r ih =>
    have h₁ : Approx (T := T.barycentricSubdivision) r φ
        (g.comp (sdHomeo T : C(_, _))) := ⟨h.maps, fun x =>
        (h.support_subset x).trans
          (congrArg (fun y => (g y).1.1.support) (iterHomeo_succ T r x)).subset⟩
    let _ : DecidableEq (IteratedVertex r (Face T) T.barycentricSubdivision) :=
      ‹DecidableEq (IteratedVertex (r + 1) τ T)›
    let _ : DecidableEq (IteratedVertex (s + r) (Face T) T.barycentricSubdivision) :=
      ‹DecidableEq (IteratedVertex (s + (r + 1)) τ T)›
    obtain ⟨φ', h₂, h₃⟩ := ih (T := T.barycentricSubdivision) (finite_sd hT) h₁
    exact ⟨φ', ⟨h₂.maps, fun x => (h₂.support_subset x).trans
      (congrArg (fun y => (g y).1.1.support) (iterHomeo_succ T (s + r) x)).superset⟩, h₃⟩

/-- Two simplicial approximations of the same map give the same result up to simple classes. -/
theorem Approx.simpleUnder' {r r' : ℕ} {φ : IteratedVertex r τ T → β}
    {φ' : IteratedVertex r' τ T → β} {g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)}
    (h : Approx r φ g) (h' : Approx r' φ' g) (hT : T.faces.Finite) (hK : K.faces.Finite)
    [DecidableEq (IteratedVertex r τ T)] [DecidableEq (IteratedVertex r' τ T)] :
    SimpleUnder (attachIncl φ (iter T r) K) (attachIncl φ' (iter T r') K) := by
  have key : ∀ n, n = r + r' → ∃ ψ : IteratedVertex n τ T → β, Approx n ψ g ∧
      @SimpleUnder _ _ _ _ _ _ (attachIncl φ' (iter T r') K)
        (@attachIncl _ _ (Classical.decEq _) _ ψ (iter T n) K) := by
    rintro n rfl
    let _ : DecidableEq (IteratedVertex (r + r') τ T) := Classical.decEq _
    exact h'.exists_add hK r r' hT (T := T)
  obtain ⟨ψ, h₁, h₂⟩ := key (r' + r) (add_comm _ _)
  let _ : DecidableEq (IteratedVertex (r' + r) τ T) := Classical.decEq _
  obtain ⟨ψ', h₃, h₄⟩ := h.exists_add hK r' r hT
  exact (h₄.trans (h₃.simpleUnder h₁ hT hK)).trans h₂.symm

/-- **Simplicial approximations exist**, for all maps of a homotopy near a given parameter. -/
theorem exists_approx_nhds [Finite τ] (H : C(unitInterval × Poly T.toPreAbstractSimplicialComplex,
    Poly K)) (t₀ : unitInterval) :
    ∃ (r : ℕ) (φ : IteratedVertex r τ T → β), ∀ᶠ t in 𝓝 t₀,
      Approx r φ (H.comp ((ContinuousMap.const _ t).prodMk (.id _))) := by
  have hT : T.faces.Finite := Set.toFinite _
  have : CompactSpace T.Realization := T.compactSpace_realization_of_finite_faces hT
  let e := realizationHomeomorph T
  let V : β → Set (Poly K) := fun w => {y | w ∈ y.1.1.support}
  have hV : ∀ w, IsOpen (V w) := fun w => by
    have h : V w = Subtype.val ⁻¹' ((⊤ : AbstractSimplicialComplex β).openStarRealization w) := by
      ext y
      exact (mem_openStarRealization_iff_mem_support _).symm
    rw [h]
    exact (isOpen_openStarRealization _ w).preimage continuous_subtype_val
  have h₁ : ∀ x : T.Realization, ∃ (w : β) (J : Set unitInterval) (O : Set T.Realization),
      J ∈ 𝓝 t₀ ∧ IsOpen O ∧ x ∈ O ∧ ∀ t ∈ J, ∀ y ∈ O, H (t, e y) ∈ V w := fun x => by
    obtain ⟨w, hw⟩ := nonempty_of_mem (H (t₀, e x)).2
    have h : (fun p : unitInterval × T.Realization => H (p.1, e p.2)) ⁻¹' V w ∈ 𝓝 (t₀, x) :=
      ((hV w).preimage (by fun_prop)).mem_nhds hw
    obtain ⟨J, hJ, O, hO, h⟩ := mem_nhds_prod_iff.1 h
    obtain ⟨O', hO', h₁, h₂⟩ := mem_nhds_iff.1 hO
    exact ⟨w, J, O', hJ, h₁, h₂, fun t ht y hy => by
      have h₃ := h (Set.mk_mem_prod ht (hO' hy))
      exact h₃⟩
  choose w J O hJ hO hxO hH using h₁
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO fun x _ =>
    Set.mem_iUnion.2 ⟨x, hxO x⟩
  obtain ⟨r, hr⟩ := exists_iteratedSubdivision_star_subset T (fun i : s => O i)
    (fun i => hO i) (by
      refine Set.eq_univ_of_univ_subset fun x hx => ?_
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hs hx)
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  choose i hi using hr
  refine ⟨r, fun v => w (i v), ?_⟩
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ s, t ∈ J x := (s.eventually_all).2 fun x _ => hJ x
  filter_upwards [hev] with t ht
  have key : ∀ x : Poly (iter T r), x.1.1.support.image (fun v => w (i v)) ⊆
      (H (t, iterHomeo T r x)).1.1.support := fun x u hu => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    refine hH (i v) t (ht _ (i v).2) _ (hi v ?_)
    rw [mem_openStarRealization_iff_mem_support]
    change v ∈ ((realizationHomeomorph _).symm x).1.support
    rwa [realizationHomeomorph_symm_val]
  have hmaps : MapsFaces (fun v => w (i v)) (iter T r) K := fun σ hσ => by
    obtain ⟨x, rfl⟩ := exists_support_eq hσ
    exact mem_of_subset (H (t, iterHomeo T r x)).2 (key x) ((nonempty_of_mem x.2).image _)
  exact ⟨hmaps, fun x => by
    rw [support_polyMap]
    exact key x⟩

/-- **The simplicial approximation theorem.** -/
theorem exists_approx [Finite τ] (g : C(Poly T.toPreAbstractSimplicialComplex, Poly K)) :
    ∃ (r : ℕ) (φ : IteratedVertex r τ T → β), Approx r φ g := by
  obtain ⟨r, φ, h⟩ := exists_approx_nhds (g.comp .snd) 0
  exact ⟨r, φ, h.self_of_nhds⟩

/-- **Homotopic attaching maps.** Attaching a cone along simplicial approximations of homotopic maps
gives the same result up to simple classes. -/
theorem simpleUnder_of_homotopic [Finite τ] (hK : K.faces.Finite)
    {g g' : C(Poly T.toPreAbstractSimplicialComplex, Poly K)} (hg : g.Homotopic g') {r r' : ℕ}
    {φ : IteratedVertex r τ T → β} {φ' : IteratedVertex r' τ T → β} (h : Approx r φ g)
    (h' : Approx r' φ' g') [d₁ : DecidableEq (IteratedVertex r τ T)]
    [DecidableEq (IteratedVertex r' τ T)] :
    SimpleUnder (attachIncl φ (iter T r) K) (attachIncl φ' (iter T r') K) := by
  classical
  have hT : T.faces.Finite := Set.toFinite _
  obtain ⟨H⟩ := hg
  let Ht : unitInterval → C(Poly T.toPreAbstractSimplicialComplex, Poly K) := fun t =>
    H.toContinuousMap.comp ((ContinuousMap.const _ t).prodMk (.id _))
  -- the parameters for which all approximations give the same result as `φ`
  let A : Set unitInterval := {t | ∃ (s : ℕ) (ψ : IteratedVertex s τ T → β), Approx s ψ (Ht t) ∧
    ∀ _ : DecidableEq (IteratedVertex s τ T),
      SimpleUnder (attachIncl φ (iter T r) K) (attachIncl ψ (iter T s) K)}
  have hloc : ∀ t₀, ∀ᶠ t in 𝓝 t₀, (t ∈ A ↔ t₀ ∈ A) := fun t₀ => by
    obtain ⟨s, ψ, hψ⟩ := exists_approx_nhds H.toContinuousMap t₀
    have h₀ : Approx s ψ (Ht t₀) := hψ.self_of_nhds
    have hiff : ∀ t, Approx s ψ (Ht t) →
        (t ∈ A ↔ SimpleUnder (attachIncl φ (iter T r) K) (attachIncl ψ (iter T s) K)) :=
      fun t ht => ⟨fun ⟨_, _, h₁, h₂⟩ => (h₂ _).trans (h₁.simpleUnder' ht hT hK),
        fun h₁ => ⟨s, ψ, ht, fun d => by
          rwa [Subsingleton.elim d fun a b => Classical.propDecidable (a = b)]⟩⟩
    filter_upwards [hψ] with t ht
    rw [hiff t ht, hiff t₀ h₀]
  have hA : IsClopen A := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t₀ ht₀ => ?_⟩, isOpen_iff_mem_nhds.2 fun t₀ ht₀ => ?_⟩
    · filter_upwards [hloc t₀] with t ht h₁
      exact ht₀ (ht.1 h₁)
    · filter_upwards [hloc t₀] with t ht
      exact ht.2 ht₀
  have h0 : Ht 0 = g := ContinuousMap.ext fun x => H.apply_zero x
  have h1 : Ht 1 = g' := ContinuousMap.ext fun x => H.apply_one x
  have h0A : (0 : unitInterval) ∈ A :=
    ⟨r, φ, h0 ▸ h, fun d => by
    obtain rfl : d = d₁ := Subsingleton.elim _ _
    exact h.simpleUnder' h hT hK⟩
  have h1A : (1 : unitInterval) ∈ A := (hA.eq_univ ⟨0, h0A⟩) ▸ Set.mem_univ _
  obtain ⟨s, ψ, h₁, h₂⟩ := h1A
  exact (h₂ inferInstance).trans (h₁.simpleUnder' (h1 ▸ h') hT hK)

end Approx

end TopComb.SimpleHomotopy
