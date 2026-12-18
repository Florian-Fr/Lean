module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Category.Preorder

@[expose] public section

/-!
# Limits of systems with approximate inverses

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.6.4 (p. 137). Let `D` be a
directed set and `θ : A → B` a homomorphism of inverse (or direct) systems based on `D`. If for
each index `α` there are an index `β ≥ α` and a map `h_{α,β} : B_β → A_α` (`B_α → A_β` for direct
systems) such that both triangles with `θ` and the bonding maps commute, then the induced map
`θ : lim A → lim B` (`lim→ A → lim→ B`) is an isomorphism.

The book proves the inverse case elementwise, for abelian groups. The statements here hold in
any category with the limits (colimits) in question: the inverse of `lim θ` is induced by the maps
`h_{α,β}`, which are compatible after composing with one more bonding map.

* `TopComb.Cech.isIso_colimMap_of_approx`: the direct case.
* `TopComb.Cech.isIso_limMap_of_approx`: the inverse case.
-/

noncomputable section

open CategoryTheory Limits Opposite

namespace TopComb.Cech

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Preorder D] [IsDirected D (· ≤ ·)] {C : Type u₂} [Category.{v₂} C]

section Direct

variable {F F' : D ⥤ C} (θ : F ⟶ F')

omit [IsDirected D (· ≤ ·)] in
/-- Approximate inverses of a map of direct systems are compatible with the colimit of `F`:
`h_{α, β(α)}` followed by the colimit map is `F'(α ≤ γ)` followed by `h_{γ, β(γ)}` and the
colimit map, whenever `β(α) ≤ γ`. -/
theorem approx_comp_colimit_ι [HasColimit F] {β : D → D} (hβ : ∀ α, α ≤ β α)
    (k : ∀ α, F'.obj α ⟶ F.obj (β α))
    (hk₁ : ∀ α, θ.app α ≫ k α = F.map (homOfLE (hβ α)))
    (hk₂ : ∀ α, k α ≫ θ.app (β α) = F'.map (homOfLE (hβ α))) (α γ : D) (h : β α ≤ γ) :
    k α ≫ colimit.ι F (β α) =
      F'.map (homOfLE ((hβ α).trans h)) ≫ k γ ≫ colimit.ι F (β γ) := by
  rw [← colimit.w F (homOfLE h), ← colimit.w F (homOfLE (hβ γ)), ← hk₁,
    Category.assoc, θ.naturality_assoc, reassoc_of% (hk₂ α), ← F'.map_comp_assoc, homOfLE_comp]

/-- **Lemma III.6.4, direct limits** (Bredon, *Introduction to Compact Transformation Groups*,
Lemma III.6.4, p. 137): let `θ : F → F'` be a map of direct systems over a directed set `D`. If
for each `α` there are `β ≥ α` and `h_{α,β} : F'_α → F_β` with `h_{α,β} θ_α = F(α ≤ β)` and
`θ_β h_{α,β} = F'(α ≤ β)`, then `lim→ θ : lim→ F → lim→ F'` is an isomorphism. -/
theorem isIso_colimMap_of_approx [HasColimit F] [HasColimit F']
    (h : ∀ α, ∃ (β : D) (hαβ : α ≤ β) (k : F'.obj α ⟶ F.obj β),
      θ.app α ≫ k = F.map (homOfLE hαβ) ∧ k ≫ θ.app β = F'.map (homOfLE hαβ)) :
    IsIso (colimMap θ) := by
  choose β hβ k hk₁ hk₂ using h
  have key := approx_comp_colimit_ι θ hβ k hk₁ hk₂
  let c : Cocone F' :=
    { pt := colimit F
      ι :=
        { app α := k α ≫ colimit.ι F (β α)
          naturality α α' f := by
            obtain ⟨γ, hγ, hγ'⟩ := directed_of (· ≤ ·) (β α) (β α')
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            rw [key _ _ hγ, key _ _ hγ', ← F'.map_comp_assoc]
            rfl } }
  refine ⟨⟨colimit.desc F' c, ?_, ?_⟩⟩
  · refine colimit.hom_ext fun α => ?_
    rw [ι_colimMap_assoc, colimit.ι_desc, Category.comp_id]
    change θ.app α ≫ k α ≫ colimit.ι F (β α) = _
    rw [← Category.assoc, hk₁, colimit.w]
  · refine colimit.hom_ext fun α => ?_
    rw [colimit.ι_desc_assoc, Category.comp_id]
    change (k α ≫ colimit.ι F (β α)) ≫ colimMap θ = _
    rw [Category.assoc, ι_colimMap, ← Category.assoc, hk₂, colimit.w]

end Direct

section Inverse

variable {F F' : Dᵒᵖ ⥤ C} (θ : F ⟶ F')

omit [IsDirected D (· ≤ ·)] in
/-- Approximate inverses of a map of inverse systems are compatible with the limit of `F'`:
the limit map followed by `h_{α, β(α)}` is the limit map followed by `h_{γ, β(γ)}` and
`F(α ≤ γ)`, whenever `β(α) ≤ γ`. -/
theorem limit_π_comp_approx [HasLimit F'] {β : D → D} (hβ : ∀ α, α ≤ β α)
    (k : ∀ α, F'.obj (op (β α)) ⟶ F.obj (op α))
    (hk₁ : ∀ α, θ.app (op (β α)) ≫ k α = F.map (homOfLE (hβ α)).op)
    (hk₂ : ∀ α, k α ≫ θ.app (op α) = F'.map (homOfLE (hβ α)).op) (α γ : D) (h : β α ≤ γ) :
    limit.π F' (op (β α)) ≫ k α =
      limit.π F' (op (β γ)) ≫ k γ ≫ F.map (homOfLE ((hβ α).trans h)).op := by
  rw [← limit.w F' (homOfLE h).op, ← limit.w F' (homOfLE (hβ γ)).op, ← hk₂, Category.assoc,
    Category.assoc, Category.assoc, ← θ.naturality_assoc, hk₁, ← F.map_comp, ← op_comp,
    homOfLE_comp]

/-- **Lemma III.6.4** (Bredon, *Introduction to Compact Transformation Groups*, Lemma III.6.4,
p. 137): let `θ : F → F'` be a map of inverse systems over a directed set `D`. If for each `α`
there are `β ≥ α` and `h_{α,β} : F'_β → F_α` with `h_{α,β} θ_β = F(α ≤ β)` and
`θ_α h_{α,β} = F'(α ≤ β)`, then `lim θ : lim F → lim F'` is an isomorphism. -/
theorem isIso_limMap_of_approx [HasLimit F] [HasLimit F']
    (h : ∀ α, ∃ (β : D) (hαβ : α ≤ β) (k : F'.obj (op β) ⟶ F.obj (op α)),
      θ.app (op β) ≫ k = F.map (homOfLE hαβ).op ∧ k ≫ θ.app (op α) = F'.map (homOfLE hαβ).op) :
    IsIso (limMap θ) := by
  choose β hβ k hk₁ hk₂ using h
  have key := limit_π_comp_approx θ hβ k hk₁ hk₂
  let c : Cone F :=
    { pt := limit F'
      π :=
        { app α := limit.π F' (op (β α.unop)) ≫ k α.unop
          naturality α α' f := by
            obtain ⟨γ, hγ, hγ'⟩ := directed_of (· ≤ ·) (β α.unop) (β α'.unop)
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
            rw [key _ _ hγ, key _ _ hγ', Category.assoc, Category.assoc, ← F.map_comp]
            rfl } }
  refine ⟨⟨limit.lift F c, ?_, ?_⟩⟩
  · refine limit.hom_ext fun α => ?_
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    change limMap θ ≫ limit.π F' (op (β α.unop)) ≫ k α.unop = _
    rw [limMap_π_assoc, hk₁, limit.w]
  · refine limit.hom_ext fun α => ?_
    rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π, Category.id_comp]
    change (limit.π F' (op (β α.unop)) ≫ k α.unop) ≫ θ.app α = _
    rw [Category.assoc, hk₂, limit.w]

end Inverse

end TopComb.Cech
