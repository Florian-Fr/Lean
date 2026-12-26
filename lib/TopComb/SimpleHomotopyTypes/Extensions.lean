module

public import TopComb.SimpleHomotopyTypes.Twists
import TopComb.Nerve.Gluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Extensions of maps over attached cones

* `TopComb.SimpleHomotopy.exists_polyMap_glue`: maps of `|A|` and `|B|` that agree on `|A| ∩ |B|`
  define a map of `|A ⊔ B|`;
* `TopComb.SimpleHomotopy.Att.isNull_comp`: the attaching class becomes null after attaching the
  cone;
* `TopComb.SimpleHomotopy.Att.exists_extend`: a class `|K| → Z` whose composite with the attaching
  class is null extends over the cone;
* `TopComb.SimpleHomotopy.Att.simplyConnectedSpace`: attaching a cell of dimension at least `2` to a
  simply connected complex gives a simply connected complex.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike Topology
open Set TauCeti

namespace TopComb.SimpleHomotopy

/-- Maps of `|A|` and `|B|` that agree on the common points define a map of `|A ⊔ B|`. -/
theorem exists_polyMap_glue {α : Type*} {Z : Type*} [TopologicalSpace Z]
    {A B : PreAbstractSimplicialComplex α} (f : C(Poly A, Z)) (g : C(Poly B, Z))
    (h : ∀ x (hA : x ∈ poly ⊤ A) (hB : x ∈ poly ⊤ B), f ⟨x, hA⟩ = g ⟨x, hB⟩) :
    ∃ F : C(Poly (A ⊔ B), Z), F.comp (polyIncl le_sup_left) = f ∧
      F.comp (polyIncl le_sup_right) = g := by
  classical
  let F : Poly (A ⊔ B) → Z := fun x => if hx : x.1 ∈ poly ⊤ A then f ⟨x.1, hx⟩ else
    g ⟨x.1, x.2.resolve_left hx⟩
  have hF₁ : ∀ x (hx : x.1 ∈ poly ⊤ A), F x = f ⟨x.1, hx⟩ := fun x hx => dite_eq_left hx
  have hF₂ : ∀ x (hx : x.1 ∈ poly ⊤ B), F x = g ⟨x.1, hx⟩ := fun x hx => by
    by_cases hx' : x.1 ∈ poly ⊤ A
    · exact (hF₁ x hx').trans (h _ _ _)
    · exact dite_eq_right hx'
  have hA : IsClosed {x : Poly (A ⊔ B) | x.1 ∈ poly ⊤ A} :=
    (isClosed_setOf_support_mem (le_top A)).preimage continuous_subtype_val
  have hB : IsClosed {x : Poly (A ⊔ B) | x.1 ∈ poly ⊤ B} :=
    (isClosed_setOf_support_mem (le_top B)).preimage continuous_subtype_val
  have h₁ : ContinuousOn F {x | x.1 ∈ poly ⊤ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun x : {x : Poly (A ⊔ B) | x.1 ∈ poly ⊤ A} =>
      f ⟨x.1.1, x.2⟩ by fun_prop).congr fun x => (hF₁ x.1 x.2).symm
  have h₂ : ContinuousOn F {x | x.1 ∈ poly ⊤ B} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun x : {x : Poly (A ⊔ B) | x.1 ∈ poly ⊤ B} =>
      g ⟨x.1.1, x.2⟩ by fun_prop).congr fun x => (hF₂ x.1 x.2).symm
  refine ⟨⟨F, ?_⟩, ContinuousMap.ext fun x => hF₁ _ x.2, ContinuousMap.ext fun x => hF₂ _ x.2⟩
  rw [← continuousOn_univ]
  exact (h₁.union_of_isClosed h₂ hA hB).mono fun x _ => x.2

variable {τ α γ : Type} {T : AbstractSimplicialComplex τ} {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex γ}
  {ψ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K)} {j : Cls (Poly K) (Poly L)}

/-- A map of a complex whose restriction to a subcomplex is homotopic to a constant map extends to
the union with a cone over the subcomplex. -/
theorem exists_extend_coneOn [DecidableEq α] [DecidableEq τ] {Z : Type*} [TopologicalSpace Z]
    {e : τ → α} (he : Function.Injective e)
    (h : T.toPreAbstractSimplicialComplex.map e ≤ K) {v : α} (hv : ({v} : Finset α) ∉ K)
    (f : C(Poly K, Z)) (hf : IsNull (cls (f.comp (polyMap e (mapsFaces_of_map_le h))))) :
    ∃ F : C(Poly (K ⊔ coneOn (T.toPreAbstractSimplicialComplex.map e) v), Z),
      F.comp (polyIncl le_sup_left) = f := by
  obtain ⟨g, hg⟩ := exists_extend_cone _ hf
  have hev : ∀ x, e x ≠ v := fun x hx => hv (h (mem_map_iff.2
    ⟨{x}, T.singleton_mem x, by simp [hx]⟩))
  let e' : τ ⊕ Unit ↪ α := ⟨Sum.elim e fun _ => v, he.sumElim
    (fun _ _ _ => rfl) fun a _ => hev a⟩
  have hmap : (cone T).toPreAbstractSimplicialComplex.map e' =
      coneOn (T.toPreAbstractSimplicialComplex.map e) v := by
    refine (map_coneOn _ _ _).trans ?_
    rw [map_map]
    rfl
  let ε := (relabelHomeomorph (cone T).toPreAbstractSimplicialComplex e').trans
    (congrHomeomorph hmap)
  have hε : ∀ x, (ε x).1.1 = Finsupp.mapDomain e' x.1.1 := fun x =>
    relabelingHomeomorph_val _ _ _ _ _
  obtain ⟨F, hF, -⟩ := exists_polyMap_glue f (g.comp ⟨ε.symm, ε.symm.continuous⟩) fun x hA hB => by
    have hx : x.1.support ∈ T.toPreAbstractSimplicialComplex.map e := by
      refine (mem_coneOn_iff.1 (show x.1.support ∈ coneOn _ v from hB)).resolve_right ?_
      rintro (h' | ⟨ρ, -, h'⟩)
      · exact hv (h' ▸ hA)
      · exact notMem_of_singleton_notMem' hv hA (h' ▸ Finset.mem_insert_self v ρ)
    obtain ⟨y, hy⟩ := exists_polyMap_eq he (mapsFaces_of_map_le h) (z := ⟨x, hA⟩) hx
    have h₁ : ε (polyMap Sum.inl mapsFaces_cone y) = ⟨x, hB⟩ := poly_ext <| by
      rw [hε, polyMap_val, ← Finsupp.mapDomain_comp]
      exact (polyMap_val e (mapsFaces_of_map_le h) y).symm.trans
        (congrArg (fun z : Poly K => z.1.1) hy)
    have h₂ : ε.symm ⟨x, hB⟩ = polyMap Sum.inl mapsFaces_cone y := ε.symm_apply_eq.2 h₁.symm
    rw [← hy]
    exact (DFunLike.congr_fun hg y).symm.trans (congrArg g h₂.symm)
  exact ⟨F, hF⟩

theorem Att.exists_coneOn [Finite τ] (h : Att T K ψ L j) :
    ∃ (ρ : Type) (_ : DecidableEq ρ) (R : PreAbstractSimplicialComplex ρ) (v : ρ)
      (e : τ → ρ) (he : T.toPreAbstractSimplicialComplex.map e ≤ R) (κ : Cls (Poly K) (Poly R))
      (μ : Cls (Poly L) (Poly (R ⊔ coneOn (T.toPreAbstractSimplicialComplex.map e) v))),
      ({v} : Finset ρ) ∉ R ∧ Function.Injective e ∧ IsSimple K R κ ∧ IsSimple L _ μ ∧
      μ ⊚ j = cls (polyIncl le_sup_left) ⊚ κ ∧
      κ ⊚ ψ = cls (polyMap e (mapsFaces_of_map_le he)) := by
  classical
  obtain ⟨ρ, _, R, v, -, κ, e, -, h₁, -, -, hv, -, hκ, he, -, -, hψ, -⟩ :=
    exists_literal₂ h.finite ψ ψ
  have a := att_coneOn hκ.finite.2 he h₁ hv rfl
  rw [← hψ] at a
  obtain ⟨μ, hμ, h₅⟩ := h.simpleUnder hκ a
  exact ⟨ρ, inferInstance, R, v, e, h₁, κ, μ, hv, he, hκ, hμ, h₅, hψ⟩

/-- The attaching class becomes null after attaching the cone. -/
theorem Att.isNull_comp [Finite τ] (h : Att T K ψ L j) : IsNull (j ⊚ ψ) := by
  classical
  obtain ⟨ρ, _, R, v, e, he', κ, μ, hv, he, hκ, hμ, h₁, h₂⟩ := h.exists_coneOn
  obtain ⟨μ', -, h₃, -⟩ := hμ.exists_inv
  have h₄ : j ⊚ ψ = μ' ⊚ cls (polyIncl le_sup_left) ⊚
      cls (polyMap e (mapsFaces_of_map_le he')) := by
    rw [← h₂, ← comp_assoc (cls _) κ, ← h₁, comp_assoc, comp_comp_eq h₃, one_comp]
  rw [h₄]
  refine IsNull.comp_left ?_ _
  have h₅ : MapsFaces (Sum.elim e fun _ => v) (cone T).toPreAbstractSimplicialComplex
      (R ⊔ coneOn (T.toPreAbstractSimplicialComplex.map e) v) := fun s hs => by
    refine .inr ?_
    rcases mem_coneOn_iff.1 ((mem_cone T).1 hs) with h | rfl | ⟨r, h, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 h
      exact mem_coneOn_iff.2 (.inl (mem_map_iff.2 ⟨t, ht, by rw [Finset.image_image]; rfl⟩))
    · exact mem_coneOn_iff.2 (.inr (.inl (by simp)))
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 h
      refine mem_coneOn_iff.2 (.inr (.inr ⟨_, mem_map_iff.2 ⟨t, ht, rfl⟩, ?_⟩))
      rw [Finset.image_insert, Finset.image_image]
      rfl
  have h₆ : cls (polyIncl (le_sup_left : R ≤ R ⊔ coneOn _ v)) ⊚
      cls (polyMap e (mapsFaces_of_map_le he')) =
      cls (polyMap _ h₅) ⊚ cls (polyMap Sum.inl mapsFaces_cone) := by
    rw [cls_polyMap_comp, cls_comp, polyIncl_comp_polyMap]
    rfl
  rw [h₆]
  exact (isNull_cls.2 ((id_nullhomotopic _).comp_right (polyMap _ h₅))).comp_right _

/-- **Extension.** A class whose composite with the attaching class is null extends over the
cone. -/
theorem Att.exists_extend [Finite τ] (h : Att T K ψ L j) {Z : Type*} [TopologicalSpace Z]
    {θ : Cls (Poly K) Z} (hθ : IsNull (θ ⊚ ψ)) : ∃ θ' : Cls (Poly L) Z, θ' ⊚ j = θ := by
  classical
  obtain ⟨ρ, _, R, v, e, he', κ, μ, hv, he, hκ, hμ, h₁, h₂⟩ := h.exists_coneOn
  obtain ⟨κ', -, h₃, -⟩ := hκ.exists_inv
  obtain ⟨f, hf⟩ := exists_cls (θ ⊚ κ')
  obtain ⟨F, hF⟩ := exists_extend_coneOn he he' hv f (by
    rwa [← cls_comp, hf, ← h₂, comp_assoc, comp_comp_eq h₃, one_comp])
  refine ⟨cls F ⊚ μ, ?_⟩
  rw [comp_assoc, h₁, comp_comp_eq (cls_comp F _), hF, hf, comp_assoc, h₃, comp_one]

/-- The polyhedron of the boundary of an `m`-dimensional simplex. -/
abbrev SphPoly (m : ℕ) : Type := Poly (Sph m).toPreAbstractSimplicialComplex

/-- The unit sphere of dimension `n`. -/
local notation "UnitSphere" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The polyhedron of the boundary of a simplex is homeomorphic to a sphere. -/
theorem nonempty_homeomorph_sph (n : ℕ) :
    Nonempty (SphPoly (n + 1) ≃ₜ
      UnitSphere n) := by
  obtain ⟨t⟩ := nonempty_homeomorph_simplexBoundary_sphere (n := n)
    (V := (Finset.univ : Finset (Fin (n + 2)))) (by simp) (le_top _)
  have h : (Sph (n + 1)).toPreAbstractSimplicialComplex.map Subtype.val =
      simplexBoundary Finset.univ := (PreCx.toCx_map _).trans (SetLike.ext fun s =>
        mem_simplexBoundary.symm)
  exact ⟨((relabelHomeomorph _ (Function.Embedding.subtype _)).trans (congrHomeomorph h)).trans t⟩

/-- Maps of the circle to a simply connected space are homotopic to constant maps. -/
theorem isNull_circle {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (θ : Cls (SphPoly 2) Z) : IsNull θ := by
  obtain ⟨t⟩ : Nonempty (SphPoly 2 ≃ₜ
    UnitSphere 1) := nonempty_homeomorph_sph 1
  obtain ⟨f, hf⟩ := exists_cls (θ ⊚ cls (t.symm : C(UnitSphere 1, SphPoly 2)))
  have h₁ : IsNull (cls f) := by
    let p := (GenLoop.sphereEquiv 1 Z _).symm ⟨f, rfl⟩
    have hp : GenLoop.toSphere p = f := by
      rw [← GenLoop.coe_sphereEquiv_apply, Equiv.apply_symm_apply]
    have : Subsingleton (HomotopyGroup (Fin 1) Z (f (TauCeti.sphereNorthPole 1))) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (x := f (TauCeti.sphereNorthPole 1))).subsingleton
    have h₃ : ∀ a : HomotopyGroup (Fin 1) Z (f (TauCeti.sphereNorthPole 1)), a = 1 := fun a =>
      Subsingleton.elim a 1
    rw [isNull_cls, ← hp]
    exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).1 (h₃ ⟦p⟧)
  have h₂ := h₁.comp_right (cls (t : C(SphPoly 2, UnitSphere 1)))
  rwa [hf, comp_assoc, symm_comp_homeomorph, comp_one] at h₂

theorem Att.pathConnectedSpace {m : ℕ}
    {ψ : Cls (SphPoly m) (Poly K)} (h : Att (Sph m) K ψ L j)
    (hm : 1 ≤ m) [PathConnectedSpace (Poly K)] : PathConnectedSpace (Poly L) := by
  obtain ⟨f, hf⟩ := exists_cls j
  obtain ⟨t⟩ := nonempty_homeomorph_sph 0
  let p := t.symm (TauCeti.sphereNorthPole 0)
  have key : ∀ x, ∃ a, Joined (f a) x := fun x => by
    obtain ⟨θ, hθ⟩ := h.exists_lift (T := Sph 1)
      (fun s hs => (card_le_of_mem_sph hs).trans hm) (cls (.const _ x))
    obtain ⟨g, rfl⟩ := exists_cls θ
    rw [← hf, cls_comp] at hθ
    exact ⟨g p, joined_of_cls_eq hθ p⟩
  obtain ⟨a₀⟩ := PathConnectedSpace.nonempty (X := Poly K)
  refine ⟨⟨f a₀⟩, fun x y => ?_⟩
  obtain ⟨a, ha⟩ := key x
  obtain ⟨b, hb⟩ := key y
  exact ha.symm.trans (((PathConnectedSpace.joined a b).map f.continuous).trans hb)

/-- Attaching a cell of dimension at least `2` to a simply connected complex gives a simply
connected complex. -/
theorem Att.simplyConnectedSpace {m : ℕ}
    {ψ : Cls (SphPoly m) (Poly K)} (h : Att (Sph m) K ψ L j)
    (hm : 2 ≤ m) [SimplyConnectedSpace (Poly K)] : SimplyConnectedSpace (Poly L) := by
  have := h.pathConnectedSpace (by omega)
  obtain ⟨t⟩ : Nonempty (SphPoly 2 ≃ₜ
    UnitSphere 1) := nonempty_homeomorph_sph 1
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := Poly L)
  have : Subsingleton (HomotopyGroup (Fin 1) (Poly L) x) := by
    refine subsingleton_of_forall_eq 1 fun a => ?_
    induction a using Quotient.inductionOn with | h p =>
    refine (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).2 ?_
    obtain ⟨θ, hθ⟩ := h.exists_lift (T := Sph 2) (fun s hs => (card_le_of_mem_sph hs).trans hm)
      (cls ((GenLoop.toSphere p).comp (t : C(SphPoly 2, UnitSphere 1))))
    have h₁ := ((isNull_circle θ).comp_left j).comp_right
      (cls (t.symm : C(UnitSphere 1, SphPoly 2)))
    rw [hθ, ← cls_comp, comp_assoc, comp_symm_homeomorph, comp_one] at h₁
    exact isNull_cls.1 h₁
  have := (HomotopyGroup.pi1EquivFundamentalGroup (X := Poly L) (x := x)).symm.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup x

end TopComb.SimpleHomotopy
