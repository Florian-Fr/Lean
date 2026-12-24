module

public import TopComb.EquivariantHomotopy.FamilyHomology.Triple

/-!
# Halo retracts and excision for the union of two subspaces

Let `A` be a `G`-subspace of a `G`-space `X`. We call `A` a **halo retract** if there are an
invariant continuous function `u` on `X` with `u = 0` on `A` and a `G`-homotopy `R_t : X → X` with
`R_0 = id`, `R_t(A) ⊆ A` and `R_1({u < 1}) ⊆ A` (`IsGHaloRetract`). Closed `G`-cofibrations have
this property. It is what is needed for excision at subspaces which are not neighbourhoods:

* `GHomologyTheory.bijective_map_within_of_halo`: if `W = B ∪ C` and `C` is a halo retract of `W` by
  a homotopy preserving `B`, then `h_q(B, B ∩ C) ≅ h_q(W, C)`;
* `GHomologyTheory.bijective_map_within_of_halo'`: then also `h_q(C, B ∩ C) ≅ h_q(W, B)`.

In both cases the map in question is a retract of an excision isomorphism for the open set
`{u < 1}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval

namespace TopComb

universe v u

variable {G : Type u} [Group G]

/-- A `G`-subspace `A ⊆ X` is a **halo retract** if there are an invariant continuous function `u`
on `X` which is `0` on `A` and a homotopy `R_t : X → X` through `G`-maps with `R_0 = id`,
`R_t(A) ⊆ A` for all `t`, and `R_1(x) ∈ A` whenever `u(x) < 1`. -/
def IsGHaloRetract {X : Type*} [TopologicalSpace X] [MulAction G X] (A : SubMulAction G X) :
    Prop :=
  ∃ (u : C(X, ℝ)) (R : C(I × X, X)), (∀ (g : G) x, u (g • x) = u x) ∧ (∀ x ∈ A, u x = 0) ∧
    (∀ t (g : G) x, R (t, g • x) = g • R (t, x)) ∧ (∀ x, R (0, x) = x) ∧
    (∀ t, ∀ x ∈ A, R (t, x) ∈ A) ∧ ∀ x, u x < 1 → R (1, x) ∈ A

/-- The empty subspace is a halo retract. -/
theorem isGHaloRetract_bot {X : Type*} [TopologicalSpace X] [MulAction G X] :
    IsGHaloRetract (⊥ : SubMulAction G X) :=
  ⟨.const X 1, .snd, fun _ _ => rfl, fun _ h => h.elim, fun _ _ _ => rfl, fun _ => rfl,
    fun _ _ h => h, fun _ h => (lt_irrefl _ h).elim⟩

variable [TopologicalSpace G]

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) {W : Type u} [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] {B C : SubMulAction G W}

/-- The open `G`-subspace `{u < 1}` of an invariant continuous function `u`. -/
abbrev haloSub (u : C(W, ℝ)) (hu : ∀ (g : G) x, u (g • x) = u x) : SubMulAction G W where
  carrier := {x | u x < 1}
  smul_mem' g x hx := by
    change u (g • x) < 1
    rw [hu]
    exact hx

/-- **Excision for the union of two `G`-subspaces.** Let `W = B ∪ C`, and let `C` be a halo retract
of `W` by a homotopy which preserves `B`. Then `h_q(B, B ∩ C) → h_q(W, C)` is an isomorphism. -/
theorem bijective_map_within_of_halo (hBC : ∀ x, x ∈ B ∨ x ∈ C) (u : C(W, ℝ)) (R : C(I × W, W))
    (hu : ∀ (g : G) x, u (g • x) = u x) (hu0 : ∀ x ∈ C, u x = 0)
    (hRG : ∀ t (g : G) x, R (t, g • x) = g • R (t, x)) (hR0 : ∀ x, R (0, x) = x)
    (hRB : ∀ t, ∀ x ∈ B, R (t, x) ∈ B) (hRC : ∀ t, ∀ x ∈ C, R (t, x) ∈ C)
    (hR1 : ∀ x, u x < 1 → R (1, x) ∈ C) (q : ℤ) :
    Bijective (h.map q (GTopPair.withinToPair B C)) := by
  let O : SubMulAction G W := haloSub u hu
  have hCO : C ≤ O := fun x hx => by
    change u x < 1
    rw [hu0 x hx]
    exact one_pos
  let r : EquivariantMap G W W := ⟨⟨fun x => R (1, x), by fun_prop⟩, hRG 1⟩
  let F : EquivariantHomotopy (EquivariantMap.id G W) r :=
    ⟨⟨⟨⇑R, R.continuous⟩, hR0, fun _ => rfl⟩, fun t g x => hRG t g x⟩
  have hexc : Bijective (h.map q (GTopPair.withinToPair B O)) := by
    refine h.excision q ⟨W, O⟩ B ?_
    have hO : IsOpen (O : Set W) := isOpen_lt u.continuous continuous_const
    rw [hO.interior_eq]
    refine (closure_minimal (t := {x | u x = 0}) (fun x hx => ?_)
      (isClosed_eq u.continuous continuous_const)).trans fun x hx => ?_
    · exact hu0 x ((hBC x).resolve_left hx)
    · change u x < 1
      rw [show u x = 0 from hx]
      exact one_pos
  refine bijective_of_retract
    (i := h.map q (GTopPair.withinIncl (le_refl B) fun x _ hx => hCO hx))
    (r := h.map q (GTopPair.withinMap r (hRB 1) fun x _ hx => hR1 x hx))
    (j := h.map q (GTopPair.changeSub hCO))
    (s := h.map q (⟨r, hR1⟩ : (⟨W, O⟩ : GTopPair G) ⟶ ⟨W, C⟩)) ?_ ?_ ?_ ?_ hexc
  · refine h.map_map_of_gHomotopic q (GTopPair.GHomotopic.symm ?_)
    exact GTopPair.gHomotopic_withinMap F hRB (fun t x _ hx => hRC t x hx) (fun _ h => h)
      (fun _ _ h => h) (hRB 1) fun x _ hx => hRC 1 x hx
  · exact h.map_map_of_gHomotopic q (GTopPair.GHomotopic.symm
      ⟨R, hR0, fun _ => rfl, hRG, hRC⟩)
  · intro a
    rw [map_map, map_map]
    rfl
  · intro a
    rw [map_map, map_map]
    rfl

/-- The second form of excision for the union of two `G`-subspaces: under the same assumptions
`h_q(C, B ∩ C) → h_q(W, B)` is an isomorphism. -/
theorem bijective_map_within_of_halo' (hBC : ∀ x, x ∈ B ∨ x ∈ C) (u : C(W, ℝ))
    (R : C(I × W, W)) (hu : ∀ (g : G) x, u (g • x) = u x) (hu0 : ∀ x ∈ C, u x = 0)
    (hRG : ∀ t (g : G) x, R (t, g • x) = g • R (t, x)) (hR0 : ∀ x, R (0, x) = x)
    (hRB : ∀ t, ∀ x ∈ B, R (t, x) ∈ B) (hRC : ∀ t, ∀ x ∈ C, R (t, x) ∈ C)
    (hR1 : ∀ x, u x < 1 → R (1, x) ∈ C) (q : ℤ) :
    Bijective (h.map q (GTopPair.withinToPair C B)) := by
  let O : SubMulAction G W := haloSub u hu
  have hCO : C ≤ O := fun x hx => by
    change u x < 1
    rw [hu0 x hx]
    exact one_pos
  let r : EquivariantMap G W W := ⟨⟨fun x => R (1, x), by fun_prop⟩, hRG 1⟩
  let F : EquivariantHomotopy (EquivariantMap.id G W) r :=
    ⟨⟨⟨⇑R, R.continuous⟩, hR0, fun _ => rfl⟩, fun t g x => hRG t g x⟩
  have hexc : Bijective (h.map q (GTopPair.withinToPair O B)) := by
    refine h.excision q ⟨W, B⟩ O ?_
    have hO : IsOpen (O : Set W) := isOpen_lt u.continuous continuous_const
    rw [hO.isClosed_compl.closure_eq]
    refine subset_interior_iff.2 ⟨{x | 0 < u x}, isOpen_lt continuous_const u.continuous,
      fun x hx => ?_, fun x hx => ?_⟩
    · exact one_pos.trans_le (not_lt.1 (show ¬ u x < 1 from hx))
    · refine (hBC x).resolve_right fun hC => ?_
      have : 0 < u x := hx
      rw [hu0 x hC] at this
      exact lt_irrefl _ this
  refine bijective_of_retract
    (i := h.map q (GTopPair.withinIncl hCO fun x _ hx => hx))
    (r := h.map q (GTopPair.withinMap r hR1 fun x _ hx => hRB 1 x hx))
    (j := h.map q (𝟙 (⟨W, B⟩ : GTopPair G)))
    (s := h.map q (⟨r, hRB 1⟩ : (⟨W, B⟩ : GTopPair G) ⟶ ⟨W, B⟩)) ?_ ?_ ?_ ?_ hexc
  · refine h.map_map_of_gHomotopic q (GTopPair.GHomotopic.symm ?_)
    exact GTopPair.gHomotopic_withinMap F hRC (fun t x _ hx => hRB t x hx) (fun _ h => h)
      (fun _ _ h => h) (hRC 1) fun x _ hx => hRB 1 x hx
  · exact h.map_map_of_gHomotopic q (GTopPair.GHomotopic.symm
      ⟨R, hR0, fun _ => rfl, hRG, hRB⟩)
  · intro a
    rw [map_map, map_map]
    rfl
  · intro a
    rw [map_map, map_map]
    rfl

end GHomologyTheory

end TopComb
