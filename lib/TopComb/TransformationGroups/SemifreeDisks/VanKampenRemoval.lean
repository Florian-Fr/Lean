module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Pushout
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Removing a subset from a simply connected space

Let the interiors of `A` and `B` cover a simply connected space `X`. If the inclusion of `A ∩ B`
into `B` induces an equivalence of fundamental groupoids, then `A` is simply connected
(`simplyConnectedSpace_of_interior_cover`). This is the two-set theorem of Seifert and van Kampen
in the form of R. Brown. It is applied to the complement `A` of a closed set and a tube `B` around
it: if `B` is a product `T × Q` and `A ∩ B` the part `T × P`, where `P` and `Q` are simply
connected, the hypothesis holds (`fullyFaithful_of_fst`).
-/

@[expose] public section

open CategoryTheory Set FundamentalGroupoid

noncomputable section

namespace TopComb.SemifreeDisks

universe u

section Projection

variable {T P : Type u} [TopologicalSpace T] [TopologicalSpace P] [SimplyConnectedSpace P]

/-- The projection of a product with a simply connected factor is full on fundamental
groupoids. -/
instance full_map_fst : (FundamentalGroupoid.map (ContinuousMap.fst : C(T × P, T))).Full where
  map_surjective {x y} f := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    let g : Path.Homotopic.Quotient x.2 y.2 := ⟦PathConnectedSpace.somePath x.2 y.2⟧
    exact ⟨Path.Homotopic.prod f g, Path.Homotopic.projLeft_prod f g⟩

/-- The projection of a product with a simply connected factor is faithful on fundamental
groupoids. -/
instance faithful_map_fst :
    (FundamentalGroupoid.map (ContinuousMap.fst : C(T × P, T))).Faithful where
  map_injective {x y} f g h := by
    have h₁ : Path.Homotopic.projLeft f = Path.Homotopic.projLeft g := h
    have h₂ : Path.Homotopic.projRight f = Path.Homotopic.projRight g := Subsingleton.elim _ _
    rw [← Path.Homotopic.prod_projLeft_projRight f, ← Path.Homotopic.prod_projLeft_projRight g,
      h₁, h₂]

end Projection

section Homeomorph

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem map_comp_map (g : C(Y, Z)) (f : C(X, Y)) :
    FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map g = FundamentalGroupoid.map (g.comp f) :=
  (FundamentalGroupoid.map_comp g f).symm

theorem map_homeomorph_comp_symm (e : X ≃ₜ Y) :
    FundamentalGroupoid.map (e : C(X, Y)) ⋙ FundamentalGroupoid.map (e.symm : C(Y, X)) = 𝟭 _ := by
  rw [map_comp_map, ← FundamentalGroupoid.map_id]
  congr 1
  ext x
  exact e.symm_apply_apply x

theorem faithful_map_homeomorph (e : X ≃ₜ Y) :
    (FundamentalGroupoid.map (e : C(X, Y))).Faithful := by
  have : (FundamentalGroupoid.map (e : C(X, Y)) ⋙
      FundamentalGroupoid.map (e.symm : C(Y, X))).Faithful := by
    rw [map_homeomorph_comp_symm]; infer_instance
  exact Functor.Faithful.of_comp _ (FundamentalGroupoid.map (e.symm : C(Y, X)))

theorem full_map_homeomorph (e : X ≃ₜ Y) : (FundamentalGroupoid.map (e : C(X, Y))).Full := by
  have : (FundamentalGroupoid.map (e : C(X, Y)) ⋙
      FundamentalGroupoid.map (e.symm : C(Y, X))).Full := by
    rw [map_homeomorph_comp_symm]; infer_instance
  have := faithful_map_homeomorph e.symm
  exact Functor.Full.of_comp_faithful _ (FundamentalGroupoid.map (e.symm : C(Y, X)))

end Homeomorph

section Removal

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- If `B` is a product `T × Q` in which `A ∩ B` is a product `T × P` over the same factor `T`,
and `P` and `Q` are simply connected, the inclusion of `A ∩ B` into `B` is fully faithful on
fundamental groupoids. -/
theorem fullyFaithful_of_fst {T P Q : Type u} [TopologicalSpace T] [TopologicalSpace P]
    [TopologicalSpace Q] [SimplyConnectedSpace P] [SimplyConnectedSpace Q]
    (e : ↥B ≃ₜ T × Q) (e' : ↥(A ∩ B) ≃ₜ T × P)
    (he : ∀ x : ↥(A ∩ B), (e ⟨x, x.2.2⟩).1 = (e' x).1) :
    (FundamentalGroupoid.map (ContinuousMap.inclusion
      (inter_subset_right (s := A) (t := B)))).Full ∧
    (FundamentalGroupoid.map
      (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B)))).Faithful := by
  set i := FundamentalGroupoid.map
    (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B)))
  set p := FundamentalGroupoid.map (e : C(↥B, T × Q)) ⋙
    FundamentalGroupoid.map (ContinuousMap.fst : C(T × Q, T))
  set p' := FundamentalGroupoid.map (e' : C(↥(A ∩ B), T × P)) ⋙
    FundamentalGroupoid.map (ContinuousMap.fst : C(T × P, T))
  have hp : i ⋙ p = p' := by
    simp only [i, p, p', map_comp_map]
    congr 1
    ext x
    exact he x
  have := faithful_map_homeomorph e
  have := faithful_map_homeomorph e'
  have := full_map_homeomorph e'
  have h₁ : (i ⋙ p).Full := by rw [hp]; infer_instance
  have h₂ : (i ⋙ p).Faithful := by rw [hp]; infer_instance
  exact ⟨Functor.Full.of_comp_faithful i p, Functor.Faithful.of_comp i p⟩

/-- **Removing a subset from a simply connected space.** Let the interiors of `A` and `B` cover a
simply connected space `X`, and let every point of `B` be joined in `B` to a point of `A ∩ B`. If
the inclusion of `A ∩ B` into `B` is fully faithful on fundamental groupoids and `A` is nonempty,
then `A` is simply connected. -/
theorem simplyConnectedSpace_of_interior_cover [SimplyConnectedSpace X]
    (hCover : interior A ∪ interior B = univ) (hA : A.Nonempty)
    (hB : ∀ x : B, ∃ y : ↥(A ∩ B), Joined x ⟨y, y.2.2⟩)
    [(FundamentalGroupoid.map
      (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B)))).Full]
    [(FundamentalGroupoid.map
      (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B)))).Faithful] :
    SimplyConnectedSpace A := by
  classical
  set i : FundamentalGroupoid ↥(A ∩ B) ⥤ FundamentalGroupoid B :=
    FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right) with hi
  set j : FundamentalGroupoid ↥(A ∩ B) ⥤ FundamentalGroupoid A :=
    FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left)
  have hc : ∀ x : FundamentalGroupoid B, ∃ (y : FundamentalGroupoid ↥(A ∩ B))
      (_ : x ⟶ i.obj y), ∀ hx : x.as.1 ∈ A, y = ⟨⟨x.as.1, hx, x.as.2⟩⟩ := by
    intro x
    by_cases hx : x.as.1 ∈ A
    · exact ⟨⟨⟨x.as.1, hx, x.as.2⟩⟩, 𝟙 x, fun _ => rfl⟩
    · obtain ⟨y, ⟨γ⟩⟩ := hB x.as
      exact ⟨⟨y⟩, ⟦γ⟧, fun h => absurd h hx⟩
  choose s c hs using hc
  have hsi : ∀ z, s (i.obj z) = z := fun z => hs (i.obj z) z.as.2.1
  -- conjugation makes the chosen morphisms trivial over `A ∩ B`
  let c' : ∀ x, x ⟶ i.obj (s x) := fun x =>
    if h : ∃ z, i.obj z = x then eqToHom (by obtain ⟨z, rfl⟩ := h; rw [hsi]) else c x
  have hc' : ∀ z, c' (i.obj z) = eqToHom (by rw [hsi]) := fun z => dite_eq_left ⟨z, rfl⟩
  let G : FundamentalGroupoid B ⥤ FundamentalGroupoid ↥(A ∩ B) :=
    { obj := s
      map := fun {x y} f => i.preimage (inv (c' x) ≫ f ≫ c' y)
      map_id := fun x => i.map_injective (by simp)
      map_comp := fun f g => i.map_injective (by simp) }
  have hG : i ⋙ G = 𝟭 _ := by
    refine CategoryTheory.Functor.ext hsi fun x y f => i.map_injective ?_
    simp [G, hc', eqToHom_map]
  have hj : j ⋙ 𝟭 _ = i ⋙ (G ⋙ j) := by
    rw [← Functor.assoc, hG]; rfl
  let R := TauCeti.FundamentalGroupoid.glueTwo hCover (𝟭 (FundamentalGroupoid A)) (G ⋙ j) hj
  have hR : FundamentalGroupoid.map (ContinuousMap.subtypeVal A) ⋙ R = 𝟭 _ :=
    TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glueTwo_left hCover _ _ hj
  have hfaith : (FundamentalGroupoid.map (ContinuousMap.subtypeVal A)).Faithful := by
    have : (FundamentalGroupoid.map (ContinuousMap.subtypeVal A) ⋙ R).Faithful := by
      rw [hR]; infer_instance
    exact Functor.Faithful.of_comp _ R
  have hobj : ∀ a : FundamentalGroupoid A,
      R.obj ((FundamentalGroupoid.map (ContinuousMap.subtypeVal A)).obj a) = a := fun a =>
    Functor.congr_obj hR a
  obtain ⟨a₀, ha₀⟩ := hA
  have hjoin : ∀ a b : A, Joined a b := fun a b => by
    let f : (FundamentalGroupoid.map (ContinuousMap.subtypeVal A)).obj ⟨a⟩ ⟶
        (FundamentalGroupoid.map (ContinuousMap.subtypeVal A)).obj ⟨b⟩ :=
      ⟦PathConnectedSpace.somePath a.1 b.1⟧
    let g : (⟨a⟩ : FundamentalGroupoid A) ⟶ ⟨b⟩ :=
      eqToHom (hobj ⟨a⟩).symm ≫ R.map f ≫ eqToHom (hobj ⟨b⟩)
    exact ⟨Quotient.out (s := Path.Homotopic.setoid a b) g⟩
  have : PathConnectedSpace A := ⟨⟨⟨a₀, ha₀⟩⟩, hjoin⟩
  refine simply_connected_iff_paths_homotopic.2 ⟨this, fun x y => ⟨fun f g => ?_⟩⟩
  exact (FundamentalGroupoid.map (ContinuousMap.subtypeVal A)).map_injective
    (X := ⟨x⟩) (Y := ⟨y⟩) (Subsingleton.elim (α := Path.Homotopic.Quotient x.1 y.1) _ _)

end Removal

end TopComb.SemifreeDisks
