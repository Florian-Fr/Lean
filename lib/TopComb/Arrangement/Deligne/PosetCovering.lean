module

public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Category.Preorder
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
public import TopComb.EquivariantComparison.FreePosetMap
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering

/-!
# Coverings of order complexes

Let `f : E → P` be a monotone map of posets such that for every `e` the elements above `e` are
mapped bijectively to the elements above `f e`, and let a group `G` act on `E` by order
automorphisms such that the action is free and its orbits are the fibers of `f`. Then the map of the
realizations of the order complexes is a covering with the group `G`.

Such maps are given by functors: if `F : P ⥤ 𝒢` is a functor from a poset to a groupoid and `X` an
object of `𝒢`, then the pairs of an element `p` of `P` and a morphism `X ⟶ F p` form a poset, and
the group is the vertex group `X ⟶ X`.

## Main definitions

* `ArrowPoset F X`: the poset of the pairs `(p, g : X ⟶ F.obj p)`.

## Main results

* `isQuotientCoveringMap_realizationMap_orderComplexMap`: the general statement on coverings;
* `isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset`: **if the order complex of
  `ArrowPoset F X` is contractible and `𝒢` is connected, then the order complex of `P` is an
  Eilenberg–Mac Lane space of type `K(X ⟶ X, 1)`.**
-/

@[expose] public section

open Set CategoryTheory Topology TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open scoped Topology Topology.Homotopy

namespace TopComb

section Covering

variable {G : Type*} [Group G] {E P : Type*} [PartialOrder E] [PartialOrder P] [MulAction G E]
  [CovariantClass G E (· • ·) (· ≤ ·)]

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

private theorem exists_least_of_mem_orderComplex {σ : Finset P} (hσ : σ ∈ orderComplex P) :
    ∃ q ∈ σ, ∀ q' ∈ σ, q ≤ q' := by
  rw [mem_orderComplex_iff] at hσ
  obtain ⟨q, hq, hq'⟩ := σ.exists_minimal hσ.1
  exact ⟨q, hq, fun q' h => (hσ.2.total hq h).elim id fun h' => hq' h h'⟩

/-- **Coverings of order complexes.** Let `f : E → P` be a surjective monotone map such that for
every `e` the elements above `e` are mapped bijectively to the elements above `f e`. If a group `G`
acts freely on `E` by order automorphisms and the orbits are the fibers of `f`, then the map of the
realizations of the order complexes is a quotient covering map for the group `G`. -/
theorem isQuotientCoveringMap_realizationMap_orderComplexMap [DecidableEq P] (f : E →o P)
    (hsurj : Function.Surjective f) (hex : ∀ e p, f e ≤ p → ∃ e', e ≤ e' ∧ f e' = p)
    (huniq : ∀ e e₁ e₂, e ≤ e₁ → e ≤ e₂ → f e₁ = f e₂ → e₁ = e₂)
    (horb : ∀ e₁ e₂, f e₁ = f e₂ ↔ e₁ ∈ MulAction.orbit G e₂)
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) :
    IsQuotientCoveringMap (orderComplexMap f).realizationMap G := by
  classical
  -- lifts of simplices
  have hlift : ∀ σ : Face (orderComplex P), ∃ s : P → E,
      σ.1.image s ∈ orderComplex E ∧ ∀ p ∈ σ.1, f (s p) = p := by
    intro σ
    obtain ⟨p₀, hp₀, hle⟩ := exists_least_of_mem_orderComplex σ.2
    obtain ⟨e₀, rfl⟩ := hsurj p₀
    choose s hs hs' using hex e₀
    let t : P → E := fun p => if h : f e₀ ≤ p then s p h else e₀
    have ht : ∀ p ∈ σ.1, e₀ ≤ t p ∧ f (t p) = p := fun p hp => by
      simp only [t, hle p hp, dite_true]
      exact ⟨hs _ _, hs' _ _⟩
    refine ⟨t, ?_, fun p hp => (ht p hp).2⟩
    have hσ := mem_orderComplex_iff.1 σ.2
    refine mem_orderComplex_iff.2 ⟨hσ.1.image _, ?_⟩
    have hmono : ∀ p ∈ σ.1, ∀ q ∈ σ.1, p ≤ q → t p ≤ t q := by
      intro p hp q hq hpq
      obtain ⟨e', h1, h2⟩ := hex (t p) q (by rwa [(ht p hp).2])
      rwa [← huniq e₀ e' (t q) ((ht p hp).1.trans h1) (ht q hq).1 (h2.trans (ht q hq).2.symm)]
    rw [Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ -
    exact (hσ.2.total hp hq).imp (hmono p hp q hq) (hmono q hq p hp)
  choose s hs hs' using hlift
  have hfac : ∀ (σ : Face (orderComplex P)) (x : StandardSimplex σ.1),
      (orderComplexMap f).realizationMap (faceInclusion (orderComplex E) ⟨σ.1.image (s σ), hs σ⟩
        (StandardSimplex.map x (s σ))) = faceInclusion (orderComplex P) σ x := by
    intro σ x
    refine Subtype.ext ?_
    rw [SimplicialMap.realizationMap_val, faceInclusion_val, faceInclusion_val,
      StandardSimplex.map_val,
      ← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr fun p hp => ?_).trans Finsupp.mapDomain_id
    rw [coe_orderComplexMap]
    exact hs' σ p (StandardSimplex.support_subset x hp)
  have hval : ∀ (g : G) (x : (orderComplex E).Realization),
      (g • x).1 = Finsupp.mapDomain (g • ·) x.1 := fun g x => realizationMulAction_smul_val _ g x
  have hsupp : ∀ x : (orderComplex E).Realization,
      ((orderComplexMap f).realizationMap x).1.support = x.1.support.image f := fun x => by
    rw [support_realizationMap, coe_orderComplexMap]
  have hquot : IsQuotientMap (orderComplexMap f).realizationMap := by
    refine isQuotientMap_iff_isClosed.2 ⟨fun x => ?_, fun t => ⟨fun ht =>
      ht.preimage (orderComplexMap f).realizationMap.continuous, fun ht => ?_⟩⟩
    · exact ⟨_, (hfac (carrier _ x) ⟨x.1, mem_convexHull_carrier _ x⟩).trans
        (Subtype.ext (faceInclusion_val _ _ _))⟩
    · refine isClosed_iff_faceInclusion.2 fun σ => ?_
      have h := ht.preimage ((continuous_faceInclusion (orderComplex E)
        ⟨σ.1.image (s σ), hs σ⟩).comp (StandardSimplex.continuous_map (σ := σ.1) (s σ)))
      convert h using 1
      ext x
      simp only [mem_preimage, Function.comp_apply, hfac]
  refine { hquot with
    continuous_const_smul := (continuousConstSMul_realization _ G).1
    apply_eq_iff_mem_orbit := fun {x y} => ⟨fun h => ?_, ?_⟩
    disjoint := fun x => ?_ }
  · obtain ⟨a, ha, hle⟩ := exists_least_of_mem_orderComplex (support_mem _ x)
    obtain ⟨b, hb, hle'⟩ := exists_least_of_mem_orderComplex (support_mem _ y)
    have hS : x.1.support.image f = y.1.support.image f := by rw [← hsupp, ← hsupp, h]
    have hab : f a = f b := by
      obtain ⟨b', hb', hb''⟩ := Finset.mem_image.1 (hS ▸ Finset.mem_image_of_mem f ha)
      obtain ⟨a', ha', ha''⟩ := Finset.mem_image.1 (hS ▸ Finset.mem_image_of_mem f hb)
      exact le_antisymm (ha'' ▸ f.monotone (hle _ ha')) (hb'' ▸ f.monotone (hle' _ hb'))
    obtain ⟨g, rfl⟩ := (horb a b).1 hab
    refine ⟨g, Subtype.ext ?_⟩
    have hfg : ∀ e, f (g • e) = f e := fun e => (horb _ _).2 ⟨g, rfl⟩
    have hinj : InjOn f {e | g • b ≤ e} := fun e₁ h₁ e₂ h₂ h => huniq _ _ _ h₁ h₂ h
    change (g • y).1 = x.1
    refine Finsupp.mapDomain_injOn _ hinj ?_ (fun e he => hle e he) ?_
    · intro e he
      rw [hval, Finset.mem_coe] at he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
      exact smul_le_smul_of_covariant g (hle' _ he')
    · have h1 := congrArg Subtype.val h
      rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
        coe_orderComplexMap] at h1
      rw [hval, ← Finsupp.mapDomain_comp, h1]
      exact Finsupp.mapDomain_congr fun e _ => hfg e
  · rintro ⟨g, rfl⟩
    refine Subtype.ext ?_
    change ((orderComplexMap f).realizationMap (g • y)).1 = _
    rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val, hval,
      ← Finsupp.mapDomain_comp,
      coe_orderComplexMap]
    exact Finsupp.mapDomain_congr fun e _ => (horb _ _).2 ⟨g, rfl⟩
  · obtain ⟨v, hv, -⟩ := exists_least_of_mem_orderComplex (support_mem _ x)
    have hcont : Continuous fun y : (orderComplex E).Realization => y.1 v :=
      (continuous_apply v).comp (continuous_realization_coe _)
    refine ⟨{y | 0 < y.1 v}, (isOpen_Ioi.preimage hcont).mem_nhds
      (Realization.pos_of_mem_support _ x hv), ?_⟩
    rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    have h1 : v ∈ (g • y).1.support := Finsupp.mem_support_iff.2 (ne_of_gt hy')
    rw [hval] at h1
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
    have h2 : v ∈ y.1.support := Finsupp.mem_support_iff.2 (ne_of_gt hy)
    have hfw : f v = f w := (horb _ _).2 ⟨g, hwv⟩
    have h3 : v = w := by
      rcases le_or_le_of_mem_orderComplex (support_mem _ y) h2 hw with h | h
      · exact huniq v v w le_rfl h hfw
      · exact huniq w v w h le_rfl hfw
    subst h3
    exact hfree g v hwv

end Covering

/-! ### Functors to groupoids -/

section Arrows

variable {P : Type*} [PartialOrder P] {C : Type*} [Category* C]

/-- **The poset of arrows** from an object `X` to the values of a functor `F` on a poset `P`: the
pairs of an element `p` of `P` and a morphism `X ⟶ F.obj p`, where `(p, g) ≤ (q, h)` if `p ≤ q` and
`h` is the composition of `g` with `F p ⟶ F q`. -/
@[ext] structure ArrowPoset (F : P ⥤ C) (X : C) where
  /-- The element of the poset. -/
  base : P
  /-- The morphism. -/
  hom : X ⟶ F.obj base

namespace ArrowPoset

variable {F : P ⥤ C} {X : C}

instance : PartialOrder (ArrowPoset F X) where
  le a b := ∃ h : a.base ≤ b.base, a.hom ≫ F.map (homOfLE h) = b.hom
  le_refl a := ⟨le_rfl, by
    have h : homOfLE (le_refl a.base) = 𝟙 a.base := rfl
    rw [h, F.map_id, Category.comp_id]⟩
  le_trans a b c h h' := ⟨h.1.trans h'.1, by
    rw [← h'.2, ← h.2, Category.assoc, ← F.map_comp]
    rfl⟩
  le_antisymm := by
    rintro ⟨p, g⟩ ⟨q, h⟩ ⟨h1, h2⟩ ⟨h3, -⟩
    obtain rfl : p = q := le_antisymm h1 h3
    have h5 : g = h := by
      have h6 : g ≫ F.map (homOfLE h1) = h := h2
      rw [← h6]
      exact ((congrArg (g ≫ ·) (F.map_id p)).trans (Category.comp_id g)).symm
    rw [h5]

theorem le_iff {a b : ArrowPoset F X} :
    a ≤ b ↔ ∃ h : a.base ≤ b.base, a.hom ≫ F.map (homOfLE h) = b.hom := Iff.rfl

/-- The projection to the poset. -/
def proj (F : P ⥤ C) (X : C) : ArrowPoset F X →o P := ⟨base, fun _ _ h => h.1⟩

theorem eq_of_le_of_le {e a b : ArrowPoset F X} (ha : e ≤ a) (hb : e ≤ b) (h : a.base = b.base) :
    a = b := by
  obtain ⟨p, g⟩ := a
  obtain ⟨q, g'⟩ := b
  obtain rfl : p = q := h
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨_, h4⟩ := hb
  exact congrArg (mk p) (h2.symm.trans h4)

end ArrowPoset

variable {G : Type*} [Groupoid G] {F : P ⥤ G} {X : G}

namespace ArrowPoset

/-- The vertex group of `X` acts on the poset of arrows. -/
instance : MulAction (X ⟶ X) (ArrowPoset F X) where
  smul g a := ⟨a.base, g ≫ a.hom⟩
  one_smul a := congrArg (mk a.base) (Category.id_comp a.hom)
  mul_smul g h a := congrArg (mk a.base) (Category.assoc g h a.hom)

theorem smul_def (g : X ⟶ X) (a : ArrowPoset F X) : g • a = ⟨a.base, g ≫ a.hom⟩ := rfl

instance : CovariantClass (X ⟶ X) (ArrowPoset F X) (· • ·) (· ≤ ·) where
  elim g a b h := ⟨h.1, by
    change (g ≫ a.hom) ≫ F.map _ = g ≫ b.hom
    rw [← h.2, Category.assoc]⟩

end ArrowPoset

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-- **The covering given by a functor to a connected groupoid**: the projection of the poset of
arrows gives a covering of the order complex of the poset, with the vertex group of `X`. -/
theorem isQuotientCoveringMap_arrowPoset [DecidableEq P] (hG : ∀ Y : G, Nonempty (X ⟶ Y)) :
    IsQuotientCoveringMap (orderComplexMap (ArrowPoset.proj F X)).realizationMap (X ⟶ X) := by
  refine isQuotientCoveringMap_realizationMap_orderComplexMap (ArrowPoset.proj F X)
    (fun p => ⟨⟨p, (hG _).some⟩, rfl⟩)
    (fun e p h => ⟨⟨p, e.hom ≫ F.map (homOfLE h)⟩, ⟨h, rfl⟩, rfl⟩)
    (fun e a b ha hb h => ArrowPoset.eq_of_le_of_le ha hb h) (fun a b => ⟨fun h => ?_, ?_⟩)
    fun g a h => ?_
  · obtain ⟨p, g⟩ := a
    obtain ⟨q, g'⟩ := b
    obtain rfl : p = q := h
    refine ⟨g ≫ Groupoid.inv g', congrArg (ArrowPoset.mk p) ?_⟩
    simp
  · rintro ⟨g, rfl⟩
    rfl
  · obtain ⟨p, a⟩ := a
    have h1 : g ≫ a = a := eq_of_heq ((ArrowPoset.mk.injEq ..).mp h).2
    rw [← cancel_mono a, h1]
    exact (Category.id_comp a).symm

/-- **Asphericity from a contractible poset of arrows.** Let `F` be a functor from a poset `P` to a
connected groupoid and let `X` be an object of the groupoid. If the order complex of the poset of
the arrows from `X` to the values of `F` is contractible, then the order complex of `P` is an
Eilenberg–Mac Lane space of type `K(X ⟶ X, 1)`. -/
theorem isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset (hG : ∀ Y : G, Nonempty (X ⟶ Y))
    (hc : ContractibleSpace (orderComplex (ArrowPoset F X)).Realization)
    (x : (orderComplex P).Realization) :
    IsEilenbergMacLaneSpaceOne (X ⟶ X) (orderComplex P).Realization x := by
  classical
  have h := isQuotientCoveringMap_arrowPoset (F := F) hG
  obtain ⟨e, he⟩ := h.surjective x
  exact h.isEilenbergMacLaneSpaceOne he fun n => inferInstance

end Arrows

end TopComb
